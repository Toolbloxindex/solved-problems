**Theorem 1 (exact computation).** There are exactly **398** ordered pairs of integers \((m,n)\) with \(3\le m<10^{3000}\), \(n\ge1\),
\[
 2(m-2)^n<(m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n. \tag{1}
\]
The nested exact counts are 50 for \(m<10^{399}\) and 130 for \(m<10^{1000}\). Thus 268 pairs have \(10^{1000}\le m<10^{3000}\). The theorem uses both strict inequalities and places the cutoff only on \(m\).

**Theorem 2 (multiplicity and the logarithmic bound).** Let \(p_j/q_j=[0;a_1,\ldots,a_j]\) be the regular convergents of \(L=\log 2\), starting at \(p_0/q_0=0/1\). Let \(J\) consist of even \(j\) with positive even \(p_j\) and odd \(q_j\). For \(j\in J\), \(q_j\ge10^6\), the number of positive odd \(t\) giving a solution via \((m,n)=((tq_j+3)/2,tp_j/2)\) is
\[
 C\sqrt{a_{j+1}}+E_j,\qquad |E_j|<4,\qquad
 C=\tfrac12\left(\sqrt{L/3}-\sqrt{4L(25/12-3L)}\right)>0. \tag{2}
\]
Write \(N(X)\) for the number of pairs satisfying (1) with \(m\le X\). Then
\[
 N(X)=O(\log X)\quad\Longleftrightarrow\quad
 \sum_{\substack{j\in J\\q_j\le Q}}\sqrt{a_{j+1}}=O(\log Q). \tag{3}
\]
The same equivalence holds for the count of distinct \(m\le X\) with a witness \(n\) when the second inequality is weak, which is the form considered by Best and te Riele. Their argument for Theorem 7 counts reduced convergents and leaves their multiplicities uncontrolled. Equation (3) supplies the condition those multiplicities must satisfy. The condition and the infinitude question remain unresolved here.
