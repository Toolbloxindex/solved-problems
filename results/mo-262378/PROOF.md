# No low-exponent Hilbert transform bound agreeing with the $L^2$ transform

For no $0<p,q<1$ does the Hilbert transform have a bounded extension $L^p(\mathbb R)\to L^q(\mathbb R)$ agreeing with its sign Fourier multiplier on inputs in $L^p\cap L^2$. Multiplication of the Fourier symbol by a constant of modulus one does not affect the conclusion.

## Proof

Take $f=1_{[0,1]}$. It belongs to $L^p\cap L^2\cap L^1$. If an extension as above existed, the $L^2$ output $g$ on this input would be in $L^q$ as well. Then $g\in L^1$, because $|g|\le |g|^q$ where $|g|\le1$ and $|g|\le |g|^2$ where $|g|>1$.

The Fourier transforms of the two $L^1$ functions are continuous and agree almost everywhere with their $L^2$ transforms. The sign multiplier gives $\widehat g=\widehat f$ almost everywhere on the positive half-line and $\widehat g=-\widehat f$ almost everywhere on the negative half-line. Continuity makes each equality hold everywhere on its half-line. Taking limits to zero from both sides gives $\widehat f(0)=0$. But $\widehat f(0)=\int f=1$. This contradiction rules out the extension.

[Source problem on MathOverflow](https://mathoverflow.net/questions/262378)
