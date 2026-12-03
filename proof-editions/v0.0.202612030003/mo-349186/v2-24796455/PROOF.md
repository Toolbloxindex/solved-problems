# The clock of type $\omega+3$ yields cofinally large computably unsimplifiable well-orders

## Source and exact scope

[Noah Schweber's MathOverflow problem (2019)](https://mathoverflow.net/questions/349186) asks for a fixed computable well-order to serve as the clock of an Ehrenfeucht–Fraïssé game. A presentation consists of a computable domain in $\mathbb N$ and a computable strict comparison that well-orders it. At each move Challenger chooses a clock value below all earlier values and an element on either side. Duplicator answers on the other side. A winning strategy is a total computable response function, legal on all reachable legal challenges, whose terminal pairings preserve equality and strict order. Call an order unsimplifiable for the clock if no computable order of strictly smaller type admits such a winning strategy. The Church–Kleene ordinal $\omega_1^{CK}$ is the supremum of the types of computable well-orders.

**Theorem.** There exists a computable clock $X$ such that for every ordinal $\alpha<\omega_1^{CK}$ there is an $X$-unsimplifiable computable well-order $A$ with $\alpha<\operatorname{type}(A)<\omega_1^{CK}$.

## Proof

### A computable order with noncomputable ranks

Enumerate partial computable programs. For each natural number $n$ make a row of labels containing $(n,0)$ and containing $(n,k+1)$ exactly if the bounded evaluator first reports output zero for program $n$ on input $n$ at stage $k$. The bounded test is computable, and each row has one or two labels. Order labels lexicographically by their two natural indices. This is a computable order of type $\omega$. Let $r(x)$ be the zero-based rank of a valid label $x$, extended to be zero for invalid labels. Its rank is at most $2n+1$ in row $n$. The difference between the ranks of $(n+1,0)$ and $(n,0)$, minus one, records whether program $n$ on input $n$ gives zero. This function could not be computable: if it were represented by program $n$ at its own index, it would equal zero exactly when that program did not output zero. Thus $r$ is noncomputable.

For integers $0<i<j$, there is no computable assignment of each valid label $x$ to a valid label $y$ and an offset $0\le e<j$ satisfying
$$
i\,r(x)=j\,r(y)+e.
$$
Indeed, the next rank $r(y)$ strictly drops whenever $r(x)>0$ and stays zero once it reaches zero. From $x$ follow the assignment $2n+1$ times, using the computable bound from its row $n$. The final rank is zero. Then work backwards along those finitely many steps, recovering each preceding rank from the next rank and the recorded offset by the displayed equation. This computes $r(x)$ for every valid label, a contradiction.

### Inflating a presentation

Given a computable well-order $C$, replace each element with natural code $n$ by one row. In that row put $n+1$ copies of each valid label, ordered first by label and then by offset $0\le e<n+1$. The row order is type $\omega$, with position $(n+1)r(x)+e$ for label $x$ and offset $e$. Membership and comparison in the resulting order $A$ are computable since they only use row comparison, label comparison and finite offsets. The lexicographic sum is a well-order and has type at least that of $C$, by selecting row minima. Within a row the open interval between distinct positions is finite, and between elements of different increasing rows it is infinite because it contains a tail of the earlier row.

### What the clock forces

Use type $\omega+3$, presented with natural-number codes $3,4,\ldots$ in increasing order and three last values ordered $2<_{X}1<_{X}0$. Lean checked the comparisons of the three last values. Suppose a computable strategy wins against a computable well-order $B$. Every reachable position already preserves equality and strict order. To see this, continue any legal history to a terminal history using well-foundedness of the clock. A disagreement could never be repaired by adding pairs.

After any history using only the three last clock values, matching pairs also preserve the cardinality of each open interval between two selected elements. If one side contained more elements than the other, Challenger could pick one more distinct element than the smaller finite cardinality, using a long enough finite decreasing sequence of natural-part clock values. Their distinctness and the endpoint comparisons would require at least that many elements in the smaller interval. Applying this argument in both directions includes the case of one finite and one infinite interval.

Suppose two histories using only clock codes $0,1$ pair two elements of $A$ with the same element of $B$. A move at clock code $2$ can send any point of the first element's row through the strategy to $B$ in the first history, then send that answer back to $A$ in the second history. Interval cardinalities and order relative to the original pair are preserved on both moves. Hence the resulting point lies in the second row, at the same signed position relative to its original element. Applying this to position zero in both directions shows that the original elements have equal positions in their rows. If the two row codes differed, use the smaller code $n$ first and the larger $m$ second. Applying the two moves to the offset-zero copy of each label yields a computable assignment with $i=n+1$, $j=m+1$ in the forbidden equation above, since the positions now agree exactly. Thus the original elements belong to the same row.

### The embedding into any comparison order

For each row $n$ play its minimum $a_n$ at clock code $0$ from the empty history, and call the reply $b_n$. For $n<_{C}m$, continue the history for $a_n$ by challenging with $b_m$ in $B$ at clock code $1$. The new reply in $A$ must belong to row $m$: it is paired with $b_m$, which is also paired with $a_m$ in its own one-move history. The preceding argument applies to these two histories. The order and infinite interval from $a_n$ to the new reply therefore imply $b_n<b_m$ with an infinite interval between them.

Map each element of row $n$ to its response at clock code $2$ after the one-move history pairing $a_n$ and $b_n$. Position zero maps to $b_n$, and every positive position $k$ maps to a point above $b_n$ whose open interval from $b_n$ has size $k-1$. These images are strictly ordered within the row, since nested initial intervals cannot have decreasing sizes and equal endpoints give equal sizes. They all lie below each later $b_m$, because an initial interval reaching $b_m$ would already include infinitely many points. Therefore the map embeds $A$ in $B$, proving $\operatorname{type}(A)\le\operatorname{type}(B)$.

Finally choose a computable $C$ of type strictly above the given $\alpha$ by the supremum definition. Every computable order has type strictly below $\omega_1^{CK}$ because adjoining a top element gives another computable presentation of strictly larger type. The inflated $A$ has the required bounds, and the embedding argument makes it unsimplifiable for the fixed clock.

## Lean statements

`OMA.S_mo_349186.main` states cofinal unsimplifiability. `mo349186_labels_separate` proves the obstruction to matching different label multiplicities. `mo349186_shared_label` forces row equality across histories, and `mo349186_inflate_minimal` proves the order-type inequality. `OMA.solution` uses them with the fixed clock. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-349186/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-349186/proof.lean)
