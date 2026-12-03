# A counterexample to the existence of left adjoints for Heyting algebra coproduct maps

## Source and exact scope

In MathOverflow problem 462061, user713327 asks whether the canonical map from the first Heyting algebra into the coproduct of two Heyting algebras always has both a left and a right adjoint. The problem also asks the stronger question of whether the dual map of Esakia spaces is always open. [MathOverflow problem 462061](https://mathoverflow.net/questions/462061)

The formal statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @jeremyfo). It uses coproducts in the category of Heyting algebras and Heyting homomorphisms. Here $\bot$ and $\top$ are bottom and top, $\wedge$ and $\vee$ are meet and join, and implication $\to$ is characterized by $z\le a\to b$ if and only if $z\wedge a\le b$.

The construction gives a coproduct element for which there is no least element of the first factor whose image lies above it. This failure on the left refutes the assertion that the first map always has both adjoints between the underlying orders. It also answers the problem's stronger question about openness, since an open Esakia dual map would supply a left order adjoint.

**Counterexample.** It is false that for every pair of Heyting algebras $A,B$ in a fixed universe and every coproduct cocone $(C,i,j)$ for $A,B$, the first map $i$ has both a left and a right order adjoint. The assertion being refuted requires functions $\ell,r\colon C\to A$ satisfying the following for every $x\in C$ and $a\in A$.

$$
\ell(x)\le a \Longleftrightarrow x\le i(a),
\qquad
i(a)\le x \Longleftrightarrow a\le r(x).
$$

In the constructed cocone, a single element $x$ already prevents any $\ell$ from satisfying the first equivalence for every $a$.

## Proof

### A coproduct by evaluation of terms

For any $A,B$, take the terms with a symbol for each element of each algebra, constants $\bot,\top$, and binary operations $\wedge,\vee,\to$. A target consists of a Heyting algebra $T$ in the same universe with homomorphisms from $A$ and $B$ to $T$. Evaluate terms by using those maps on the symbols and the Heyting operations of $T$ on the rest. Identify two terms if they have equal evaluations in every target. This is an equivalence relation, and equal evaluations are preserved by each term operation, so the operations descend to the quotient $C$.

Evaluating a class at all targets gives an injective map into the family of coordinate values, since equality at every target is exactly the defining equivalence. Give $C$ the order of coordinatewise comparison. Its meet, join, and bounds are coordinatewise, so they satisfy the bounded distributive lattice laws. Its implication is also coordinatewise, and the defining adjunction for implication holds in $C$ because it holds at each target. This gives the Heyting algebra structure on $C$ used below.

The symbol maps $i\colon A\to C$ and $j\colon B\to C$ are homomorphisms because at every target they evaluate to the two given homomorphisms. For any target, evaluation on classes is a homomorphism extending those maps. Any homomorphism with the prescribed values on the symbols has the same value as evaluation on all classes. Indeed, it preserves the constants and the three binary operations, so equality follows by induction on a representative term. This is the coproduct universal property.

### Lower sets and sequences

Use $\mathbb N=\{0,1,\ldots\}$ as a set of nodes with the order $s\preceq t$ defined by $s=t$ or $s+2\le t$, where $\le$ on indices is the usual numerical order. Equality gives reflexivity. Two strict steps increase the index by at least four, which gives transitivity together with the cases involving equality. Two opposite comparisons can hold only at equal indices. Let $H$ be the Heyting algebra of lower sets in this order, with inclusion as order, intersection as meet, union as join, and bounds $\varnothing$ and $\mathbb N$. For lower sets $U,V$,

$$
t\in U\to V
\quad\Longleftrightarrow\quad
\text{for every }s\preceq t, s\in U\text{ implies }s\in V.
$$

The principal lower set of $t$ is contained in a lower set precisely when that set contains $t$. By the implication adjunction, containment of the principal lower set in $U\to V$ is equivalent to containment of its intersection with $U$ in $V$. This gives the displayed formula.

Put $S=\{0\}$, which is a lower set because the only node below $0$ is $0$. In any Heyting algebra, define two terms in a parameter $z$ by

$$
U_0(z)=z\to\bot,\qquad V_0(z)=z,\qquad
U_{n+1}(z)=U_n(z)\to V_n(z),\qquad
V_{n+1}(z)=U_n(z)\vee V_n(z).
$$

The values at $S$ are given by

$$
U_n(S)=\{t:t<n\}\cup\{n+1\},\qquad
V_n(S)=\{t:t<n+1\}.
$$

For $n=0$, the implication formula says that $t\in S\to\varnothing$ exactly when $0\not\preceq t$. Since $0\preceq t$ holds precisely for $t=0$ or $t\ge 2$, the result is $\{1\}$. The formula for $V_0(S)$ follows from its definition. For the induction step the only node of $U_n(S)$ outside $V_n(S)$ is $n+1$. Thus $t$ belongs to the next implication exactly when $n+1\not\preceq t$. The excluded indices are $n+1$ and all $t\ge n+3$, leaving the indices below $n+1$ and the single index $n+2$. The next join is the union, consisting of all indices below $n+2$. This proves both formulas.

Take $A=H^{\mathbb N}$ with pointwise operations. Define $p\in A$ by $p(k)=S$ and $q\in A$ by

$$
q(k)=\{t:k\not\preceq t\}.
$$

The set $q(k)$ is lower by transitivity of $\preceq$. For $n\in\mathbb N$ let $d_n=V_n(p)\to q$. The operations are pointwise, so the recurrence for the two terms gives $V_n(p)(k)=V_n(S)$ at each $k$. Consequently

$$
d_n(k)=\top\quad(k\ge n+1),\qquad d_k(k)\ne\top\quad(k\in\mathbb N).
$$

For the first assertion, an index $t\in V_n(S)$ satisfies $t<n+1\le k$, which rules out $k\preceq t$. Hence $V_n(S)\subseteq q(k)$ and the implication equals $\top$. For the second, $k\in V_k(S)$ and $k\notin q(k)$, so inclusion fails. In each case we use the implication adjunction with $z=\top$, which gives $a\to b=\top$ exactly when $a\le b$.

### The quotient by eventual equality

Let $B$ be the algebra of germs of sequences in $A$, identifying sequences that agree from some index onward. The operations descend from the pointwise ones, as finitely many eventual equalities hold together beyond the maximum of their thresholds. The order on germs is eventual pointwise comparison, which is independent of the representatives. Two opposite comparisons give eventual equality, so the order is antisymmetric. This order gives the pointwise lattice operations on representatives, since eventual lower or upper bounds on two sequences can be checked beyond a common threshold. The distributive laws descend by equality on representatives. Also, eventual validity of $a(k)\le b(k)\to c(k)$ is equivalent to eventual validity of $a(k)\wedge b(k)\le c(k)$ by the implication adjunction in $H$. Thus $B$ is a Heyting algebra and the quotient map $\pi\colon A\to B$ is a Heyting homomorphism.

Each $\pi(d_n)$ is $\top$ by the eventual top value of $d_n$. There is no $a\in A$ satisfying both $\pi(a)=\top$ and $a\le d_n$ for every $n$. In fact, $\pi(a)=\top$ gives an index $k$ from which all entries of $a$ are $\top$. The inequality with $n=k$, evaluated at $k$, forces $\top=a(k)\le d_k(k)$, contradicting $d_k(k)\ne\top$.

### The obstruction to the left adjoint

Use the coproduct $(C,i,j)$ constructed above for these $A,B$. Write $f=i$ and $g=j\circ\pi$, two homomorphisms from $A$ to $C$. Define

$$
E(a,b)=(a\to b)\wedge(b\to a),\qquad
x=E(f(p),g(p))\wedge E(f(q),g(q)).
$$

If $x\le E(a,b)$, the implication adjunction gives $x\wedge a\le b$ and $x\wedge b\le a$. Each meet is also at most $x$, so $x\wedge a=x\wedge b$. In particular the images of $p$ under $f,g$ have equal meets with $x$, and the same is true of $q$.

Suppose $x\wedge a=x\wedge a'$ and $x\wedge b=x\wedge b'$. Then

$$
(x\wedge(a\to b))\wedge a'
=(x\wedge a)\wedge(a\to b)
\le x\wedge b=x\wedge b'\le b'.
$$

The inequality uses $a\wedge(a\to b)\le b$, a consequence of the implication adjunction. The adjunction now gives $x\wedge(a\to b)\le a'\to b'$. Since the left side is also at most $x$, it lies below $x\wedge(a'\to b')$. Interchanging the primed and unprimed entries gives equality. Agreement after meeting with $x$ is preserved by joins as well, by distributivity.

Because $f,g$ preserve bottom and implication, the agreement for $p$ gives agreement for $U_0(p)$ and $V_0(p)$. The implication and join steps just proved propagate this through the recurrence to $U_n(p)$ and $V_n(p)$ for every $n$. Using agreement for $q$ in one more implication yields $x\wedge f(d_n)=x\wedge g(d_n)$. Here $g(d_n)=j(\pi(d_n))=\top$, so $x\le f(d_n)$ for every $n$.

Evaluation in the target $B$ with maps $\pi$ and $\mathrm{id}_B$ gives a homomorphism $e\colon C\to B$. For every $a\in A$ it satisfies $e(f(a))=e(g(a))=\pi(a)$. Applying $e$ to the formula for $x$ therefore gives $e(x)=\top$, since each implication becomes an element implying itself.

If the left adjoint equivalence held at $x$, set $a=\ell(x)$. The equivalence applied to $a\le a$ gives $x\le f(a)$. The homomorphism $e$ is monotone because it preserves meets, so $\top=e(x)\le e(f(a))=\pi(a)$ and hence $\pi(a)=\top$. The equivalence applied to $x\le f(d_n)$ gives $a\le d_n$ for all $n$. These two properties contradict the obstruction in $A$. In particular, the set $\{a\in A:x\le f(a)\}$ contains every $d_n$ and has no least element, since a least element would satisfy the same two properties.

### The inclusion and its Esakia dual

The first coproduct map $f$ is injective. The algebra $B$ is nontrivial because the constant bottom and constant top sequences differ at every index. In $B$, take a maximal proper filter $F$, which exists by Zorn's lemma. It is prime by distributivity, so its characteristic map to the two-element algebra preserves the bounded lattice operations. If $b\notin F$, maximality gives an $m\in F$ with $m\wedge b=\bot$, hence $b\to\bot\in F$. It follows that $b\to c$ belongs to $F$ whenever $b\notin F$ or $c\in F$. Conversely, if $b$ and $b\to c$ both belong to $F$, then $c\in F$ because $b\wedge(b\to c)\le c$. Thus the characteristic map also preserves implication. Composing with the bound-preserving map from the two-element algebra to $A$ gives a Heyting homomorphism $B\to A$, since $\bot\to a=\top$ and $\top\to a=a$. Together with $\mathrm{id}_A$, it induces a coproduct homomorphism $C\to A$ that is a left inverse of $f$.

Under Esakia duality the first coproduct map corresponds to inverse image on clopen upsets along a continuous order-preserving map. If this dual map were open, the image of a clopen upset would be open, and compactness of the upset and Hausdorffness of the target would make the image closed. The back condition for Esakia morphisms makes this image an upset, since whenever $y$ lies above the image of a point $z$, there is a point above $z$ mapping to $y$. Writing $h$ for the dual map, $h[U]\subseteq V$ holds exactly when $U\subseteq h^{-1}[V]$. This would make direct image on clopen upsets a left adjoint to inverse image. The absence of a left adjoint in the constructed example therefore implies that its dual map fails to be open.

## Lean statements

- `OMA.S_mo_462061.main` states the positive universal assertion about the two order adjoints for the first leg of every binary colimit cocone. [Lean statement](statement.lean)
- `OMA.Mo462061.Cop` is the quotient of terms by equality at all targets. `OMA.Mo462061.copDesc` gives the evaluation homomorphism and `OMA.Mo462061.copCofan_colimit` establishes the coproduct property.
- `OMA.Mo462061.mem_lower_imp` gives the membership rule for lower-set implication. `OMA.Mo462061.ladder_index` computes the two lower sets in the recurrence, and `OMA.Mo462061.ladder_apply` identifies them with its coordinate values on the constant sequence. `OMA.Mo462061.d_eq_top` and `OMA.Mo462061.d_not_top` give the eventual and diagonal values of the sequences $d_n$.
- `OMA.Mo462061.germ_top_iff` characterizes a sequence with top germ. `OMA.Mo462061.germ_d` gives the top germs of the $d_n$, and `OMA.Mo462061.no_lower_germ` rules out a common lower bound with top germ.
- `OMA.Mo462061.restricted_of_le_agrees` gives equality after meeting with $x$ from the two implications. `OMA.Mo462061.restricted_imp` propagates that equality through implication, and `OMA.Mo462061.restricted_ladder` propagates it through the recurrence.
- `OMA.disproof` negates the proposition stated by `OMA.S_mo_462061.main` by deriving a contradiction from a left adjoint for the constructed coproduct. The statements about injectivity and the Esakia dual above connect this order-theoretic counterexample to the source problem. [Lean proof](proof.lean)
