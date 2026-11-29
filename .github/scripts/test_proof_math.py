import unittest

from check_proof_math import check_text


class ProofMathTest(unittest.TestCase):
    def test_raw_proof_delimiters(self):
        for text in (r"Let \(a_{k,n}\) count fillings.", "\\[\n\\begin{aligned}a &= b\\end{aligned}\n\\]"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "PROOF.md:1"):
                check_text("PROOF.md", text)

    def test_math_and_literal_examples(self):
        tick = chr(96)
        code = tick * 4 + "tex\n" + tick * 3 + "\n\\[x\\]\n" + tick * 4
        check_text("PROOF.md", "\n".join([
            r"Let $a_{k,n}$ count fillings.", "$$", r"\begin{aligned} a &= b \\[2pt] c &= d \end{aligned}", "$$",
            tick + r"\(literal\)" + tick, "~~~latex", r"\[literal\]", "~~~", code,
        ]))


if __name__ == "__main__":
    unittest.main()
