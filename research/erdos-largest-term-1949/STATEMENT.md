There are exactly **130** ordered pairs of integers \((m,n)\) with \(3\le m<10^{1000}\), \(n\ge1\), and
\[
 2(m-2)^n < (m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n.
\]
They are precisely the first two columns of [`data/census-1000.tsv`](data/census-1000.tsv). Exactly 50 of these have \(m<10^{399}\), and exactly 80 have \(10^{399}\le m<10^{1000}\). The strict \(m\)-cutoff imposes no separate bound on \(n\).
