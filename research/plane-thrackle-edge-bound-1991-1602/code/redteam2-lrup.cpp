// Independent binary LRUP checker for the PySAT API clause-numbering convention.
// Each admitted clause either comes from the DIMACS input or is checked by RUP.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int read_signed(FILE* proof) {
    uint64_t bits = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        const int byte = getc_unlocked(proof);
        require(byte != EOF, "incomplete binary integer");
        bits |= uint64_t(byte & 127) << shift;
        if (!(byte & 128)) {
            require((bits >> 1) <= std::numeric_limits<int>::max(), "integer too large");
            const int magnitude = int(bits >> 1);
            require(magnitude || (!shift && !bits), "bad encoded zero");
            return bits & 1 ? -magnitude : magnitude;
        }
    }
    throw std::runtime_error("binary integer too long");
}

class Checker {
    int variables;
    std::vector<Clause> originals;
    std::vector<Clause> live{1};
    size_t next_original = 0;
    int last_id = 0;
    std::vector<int8_t> values;
    std::vector<int> assigned;

    void admit_originals(int through) {
        while (last_id < through && next_original < originals.size()) {
            ++last_id;
            require(size_t(last_id) == live.size(), "inconsistent original clause ID");
            live.push_back(std::move(originals[next_original++]));
        }
        if (last_id < through) {
            live.resize(size_t(through) + 1);
            last_id = through;
        }
    }

    bool assign(int lit) {
        const int variable = std::abs(lit);
        const int8_t sign = lit > 0 ? 1 : -1;
        if (!values[variable]) {
            values[variable] = sign;
            assigned.push_back(variable);
        }
        return values[variable] == sign;
    }

    bool conflict(const Clause& addition, const Clause& hints) {
        bool contradicted = false;
        for (const int lit : addition) {
            if (!assign(-lit)) {
                contradicted = true;
                break;
            }
        }
        for (const int hint : hints) {
            require(hint > 0 && hint <= last_id && !live[hint].empty(), "unknown RUP hint");
            if (contradicted) continue;
            int unit = 0;
            bool satisfied = false, multiple = false;
            for (const int lit : live[hint]) {
                const int value = values[std::abs(lit)];
                if (value == (lit > 0 ? 1 : -1)) {
                    satisfied = true;
                    break;
                }
                if (!value) {
                    multiple |= unit != 0 && unit != lit;
                    unit = lit;
                }
            }
            if (satisfied) continue;
            require(!multiple, "nonunit RUP hint");
            contradicted = !unit || !assign(unit);
        }
        for (const int variable : assigned) values[variable] = 0;
        assigned.clear();
        return contradicted;
    }

  public:
    explicit Checker(const char* cnf_path) {
        std::ifstream input(cnf_path);
        std::string p, cnf;
        int clauses = 0;
        require(bool(input >> p >> cnf >> variables >> clauses) && p == "p" &&
                cnf == "cnf" && variables > 0 && clauses > 0, "invalid DIMACS header");
        values.resize(size_t(variables) + 1);
        originals.reserve(clauses);
        for (int i = 0; i < clauses; ++i) {
            Clause clause;
            int lit;
            do {
                require(bool(input >> lit) && lit >= -variables && lit <= variables, "bad DIMACS literal");
                if (lit) clause.push_back(lit);
            } while (lit);
            require(!clause.empty(), "empty input clause");
            originals.push_back(std::move(clause));
        }
        require(!(input >> p) && input.eof(), "extra DIMACS tokens");
    }

    void replay(FILE* proof) {
        size_t additions = 0, deletions = 0;
        Clause hints;
        for (int record; (record = getc_unlocked(proof)) != EOF;) {
            if (record == 'd') {
                for (int id; (id = read_signed(proof));) {
                    require(id > 0, "negative deletion ID");
                    // Deleting an ID beyond the currently admitted input is unnecessary
                    // for soundness. Reserve only the genuine remaining original IDs.
                    if (id > last_id && next_original < originals.size()) {
                        const int reach = last_id + int(originals.size() - next_original);
                        admit_originals(id < reach ? id : reach);
                    }
                    if (id <= last_id) Clause().swap(live[id]);
                }
                ++deletions;
                continue;
            }

            require(record == 'a', "unknown record type");
            const int id = read_signed(proof);
            require(id > last_id, "addition ID is not strictly increasing");
            // Refuse memory allocations from a corrupted proof ID.
            require(id < 50000000, "addition ID outside audit limit");
            admit_originals(id - 1);

            Clause addition;
            for (int lit; (lit = read_signed(proof));) {
                require(lit >= -variables && lit <= variables, "proof literal outside formula range");
                addition.push_back(lit);
            }
            hints.clear();
            for (int hint; (hint = read_signed(proof));) {
                require(hint > 0, "RAT hint encountered, this checker accepts RUP only");
                hints.push_back(hint);
            }
            ++additions;
            if (!conflict(addition, hints)) {
                std::cerr << "Addition " << additions << ", ID " << id << '\n';
                throw std::runtime_error("RUP failed to derive a conflict");
            }
            if (addition.empty()) {
                std::cout << "VERIFIED: " << additions << " RUP additions, " << deletions
                          << " deletion records, empty clause ID " << id
                          << ", " << next_original << " original clauses used or admitted\n";
                return;
            }
            live.push_back(std::move(addition));
            last_id = id;
        }
        throw std::runtime_error("no empty clause");
    }
};

int main(int argc, char** argv) {
    try {
        require(argc == 3, "usage: redteam2-lrup FORMULA.cnf PROOF.lrat");
        Checker checker(argv[1]);
        FILE* proof = std::fopen(argv[2], "rb");
        require(proof != nullptr, "cannot open proof");
        checker.replay(proof);
        std::fclose(proof);
    } catch (const std::exception& error) {
        std::cerr << "REJECTED: " << error.what() << '\n';
        return 1;
    }
}
