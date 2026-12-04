# A group with a surjective word evaluation from a finite alphabet is finite exactly when its identity language is regular

## Source and exact scope

The 2022 MathOverflow problem asks for applications in pure mathematics of Kleene’s theorem equating the languages recognized by finite automata with those described by regular expressions. It suggests monoid generation as a possible direction. The catalogue credits TomKern for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/430232)

The two comments posted on 11 September 2022 discuss direct automaton or semigroup proofs and Brzozowski’s minimization algorithm. [First comment](https://mathoverflow.net/questions/430232#comment1106983_430232) and [second comment](https://mathoverflow.net/questions/430232#comment1106996_430232)

The checked declaration formalizes Anisimov’s theorem. Label the letters of a finite alphabet by elements of a group. Evaluate a word by multiplying its labels in order, using the identity for the empty word. Suppose every group element occurs as the value of some word. A deterministic finite automaton recognizes exactly the words with identity value if and only if the group is finite.

This is a supporting result for the source problem. It gives a group-theoretic application of regular language theory by working directly with deterministic finite automata.

The Lean statement comes from the upstream repository at commit `213d6f035142bd7594055ae4757848a3752793a1` (statement credited to @marcusbuffett).

**Theorem.** Let $A$ be a finite alphabet, let $G$ be a group, and let $\ell\colon A\to G$. On the set $A^*$ of finite words, define $E(a_1\cdots a_n)=\ell(a_1)\cdots\ell(a_n)$ and $E(\varepsilon)=1$ for the empty word $\varepsilon$. If $E\colon A^*\to G$ is surjective, then the identity language $\{w\in A^*:E(w)=1\}$ is regular if and only if $G$ is finite.

## Proof

Write $uv$ for the concatenation of words $u$ and $v$. Evaluating $uv$ first lists the group elements assigned to the letters of $u$ and then those assigned to the letters of $v$. Associativity of multiplication and the empty-product convention give $E(uv)=E(u)E(v)$.

### A regular identity language forces finiteness

Suppose a deterministic finite automaton $M$ recognizes the identity language. Write $q(w)$ for the state reached from its start state by reading $w$. Recognition means that $q(w)$ is accepting exactly when $E(w)=1$. Reading a concatenation $uv$ reaches the same state as starting at $q(u)$ and then reading $v$, since the transitions are applied in order. Consequently, equal states after two words stay equal when the same suffix is read from both.

By surjectivity, choose a representative word $r(g)$ with $E(r(g))=g$ for each $g\in G$. We show that $g\mapsto q(r(g))$ is injective. Suppose $q(r(g))=q(r(h))$. Surjectivity also gives a word $v$ with $E(v)=h^{-1}$. Then $E(r(h)v)=hh^{-1}=1$, so $q(r(h)v)$ is accepting. The common suffix $v$ gives $q(r(g)v)=q(r(h)v)$, so $q(r(g)v)$ is accepting as well. Hence $E(r(g)v)=gh^{-1}=1$. Multiplying on the right by $h$ gives $g=h$. The group thus injects into the finite state set of $M$ and is finite.

### A finite group gives a recognizing automaton

Suppose $G$ is finite. Let $n=|G|$, let $S=\{0,\ldots,n-1\}$ and choose a bijection $e\colon G\to S$. Define a deterministic finite automaton with state set $S$, start state $e(1)$ and sole accepting state $e(1)$. Its transition from $s$ on letter $a$ is $e(e^{-1}(s)\ell(a))$.

For every word $w$ and every $g\in G$, reading $w$ from $e(g)$ ends at $e(gE(w))$. For the empty word this follows from $E(\varepsilon)=1$. For a word $aw$ with first letter $a$, the first transition takes $e(g)$ to $e(g\ell(a))$. The induction hypothesis for the suffix $w$, applied from this state, gives $e((g\ell(a))E(w))$. By associativity and $E(aw)=\ell(a)E(w)$, this is $e(gE(aw))$.

In particular, reading $w$ from $e(1)$ ends at $e(E(w))$. By injectivity of $e$, this is the accepting state $e(1)$ exactly when $E(w)=1$. Thus the automaton recognizes the identity language, proving regularity.

## Lean statements

- `OMA.S_mo_430232.evalWord` defines word evaluation as the product of the list obtained by applying the letter assignment to each letter.
- `OMA.S_mo_430232.main` states the equivalence between regularity of the identity language and finiteness of the group, for a finite alphabet and a surjective word evaluation. [Lean statement](statement.lean)
- `OMA.S_mo_430232.evalWord_append_mo430232` proves that evaluating a concatenation gives the product of the two evaluations.
- `OMA.solution` proves the type of `OMA.S_mo_430232.main`. It uses state equality after a common suffix to prove finiteness and constructs an automaton on the finite set of group indices to prove regularity. [Lean proof](proof.lean)
