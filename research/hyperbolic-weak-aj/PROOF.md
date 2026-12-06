## Proof

### An all-color identity

The continued fraction $[2,1,1,1,2]=21/8$ specifies the marked plat. The braid has writhe $-1$. In the fusion basis, the equal-label Racah identity turns the five-block contraction into a Gaussian-binomial state sum. At color $n$ this is a finite expansion in the Newton basis $\prod_{i=1}^{k}(X-q^i-q^{-i})$ evaluated at $X=q^n+q^{-n}$, where $q=t^{-4}$. The expansion gives the actual cyclotomic coefficients as a single terminating sum with a four-component rational transfer.

A characteristic-zero telescoping certificate verifies the order-six relation for those coefficients, including the lower endpoint at the first positive summation index. Newton divided differences then transfer this relation to an order-eight Jones operator. After eliminating 28 shifts, six Laurent polynomial residuals remain. The degree and norm bounds reduce their vanishing to 18 exhaustive modular grids. Exact checks of the first 33 windows eliminate a possible boundary polynomial. Together these steps give the recurrence for the actual Jones sequence in every positive color.

### Excluding lower orders

Any smaller eventual annihilator of least order is a right factor of the order-eight operator. The companion matrix propagates its solution plane. Bounding the polynomial exterior coordinates at zero and infinity gives a meridian span of at most 220 for a representative at each possible order below eight. The endpoint coefficients never vanish at positive colors, so the specialized plane propagates back to color one. A matrix of 1,768 columns, formed from the first color windows and powers of $M$, has determinant 15998 at $t=3$ modulo 65537. The certificate also gives determinant 11371 at $t=27$. Full rank excludes every such lower-order relation over the stated complex coefficient field.

### Matching the classical boundary curve

Use the Schubert word for $b(21,13)$ and its Riley quotient to compute the characteristic polynomial of preferred-longitude multiplication. The full multiplicity-counted polynomial is $(L-1)F_3^2F_4$. Its full square-free polynomial is $(L-1)F_3F_4$. The longitude inversion under reflection and the inverse-meridian convention for the recurrence give the matching coordinates. Exact cross-products at all nine shifts compare this full polynomial with the primitive $t=-1$ specialization.

The PDF gives the state sum, the telescope and its endpoints, the meridian span bounds and the exact inputs and outputs of each computation.
