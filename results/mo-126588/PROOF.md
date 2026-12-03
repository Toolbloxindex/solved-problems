# Vanishing group homology and nonvanishing presentation homology

Take $G=C_2\times C_2$ and use coefficients in $\mathbb F_3$. Averaging over the four elements of $G$ makes the trivial $\mathbb F_3[G]$-module projective, so $H_2(G;\mathbb F_3)=0$. We show that every finite presentation of $G$ has more relators than generators.

Write $G=\mathbb F_2^2$ additively. For $c=(c_1,c_2,c_3)\in\mathbb F_2^3$, give $G\times\mathbb F_2$ the multiplication
$$
(x,a)(y,b)=(x+y,a+b+c_1x_1y_1+c_2x_2y_2+c_3x_1y_2).
$$
Bilinearity gives associativity, and projection to $G$ is a central extension. Fix a presentation with $m$ generators and $n$ relators. Each $c$, together with one choice of second coordinate for each generator lift, determines a homomorphism from the free group to the corresponding extension. Record the second coordinates of the $n$ lifted relators and of two fixed words representing $(1,0)$ and $(0,1)$.

This recording is injective on the $2^{m+3}$ choices. Indeed, the second coordinate of any word depends linearly on $c$ and on the chosen generator coordinates. If two recordings agree, their difference therefore yields lifts in the extension for the difference parameter, with all relators lifting to the identity and the two selected words having second coordinate zero. That lift descends to a section defined on $G$. The images of its two basis elements square to the identity and commute. The two squares force $c_1=c_2=0$, and commutativity forces $c_3=0$. The section then has second coordinate zero throughout $G$, so every generator coordinate in the difference is zero as well.

There are only $2^{n+2}$ possible recordings. It follows that $m+3\le n+2$, hence $n>m$. The presentation complex has one 2-cell per relator and one 1-cell per generator, with no 3-cells. Over $\mathbb F_3$ its second boundary map has nonzero kernel by the dimension inequality, and this kernel is its second homology. [Original MathOverflow problem](https://mathoverflow.net/questions/126588)
