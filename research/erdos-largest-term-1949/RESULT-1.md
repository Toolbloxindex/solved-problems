# Exact census for Erdős’s largest-term problem below \(10^{1000}\)

**Theorem (computer-assisted, machine-reviewed only).** There are exactly **130** ordered pairs of integers \((m,n)\) with \(3\le m<10^{1000}\), \(n\ge1\), and
\[
 2(m-2)^n < (m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n.
\]
They are precisely the first two columns of [`data/census-1000.tsv`](data/census-1000.tsv). Exactly 50 of these have \(m<10^{399}\), and exactly 80 have \(10^{399}\le m<10^{1000}\). The strict \(m\)-cutoff imposes no separate bound on \(n\).

The previous same-domain exact census located is Elham Mehdi-Nezhad and Amir M. Rahimi, [arXiv:2611.28637v1, Theorem 9](https://arxiv.org/html/2611.28637v1#Thmtheorem9). This result concerns a finite census, not whether infinitely many pairs exist. See [REPORT.md](REPORT.md) for proof, artifact verification and limits, and [LITERATURE.md](LITERATURE.md) for historical and priority checks. AI-assisted reduction, code, replay and exposition; no human review or Lean proof yet.
