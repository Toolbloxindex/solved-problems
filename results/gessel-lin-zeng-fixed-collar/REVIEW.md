# Independent fixed-collar manuscript review

Reviewer role: the deep research lane, reviewing the exact standalone manuscript prepared by the separate short research lane.

## Exact claim

Let $`A_{r,i}`$ be the equally weighted Jacobi–Stirling internal-descent polynomials, and $`D_L f=(1+Lx)f+x(1-x)f'`$. Set $`q=D_{3n-3}A_{n-1,0}`$, $`p=D_{3n-3}D_{3n-4}A_{n,4}`$, and $`A=p(1)/q(1)`$. For some $`\epsilon>0`$ and every sufficiently large integer $`n`$, the residue of $`p(t/(t-1))/[A(t-1)q(t/(t-1))]`$ at every compact pole satisfying $`1-t\le\epsilon^2/(1+\epsilon^2)`$ exceeds $`5/(4n^2)`$. The source's full sufficient comparison concerns $`D_{3k-7}A_{k-1,4}`$ and $`A_{k-2,0}`$ for every $`k\ge5`$. [Ma–Wang, Remark 1](https://arxiv.org/html/2610.03111v1#S4)

## Closest prior work

Ma–Wang prove five deletion families. The earlier endpoint result gives a logarithmic window of interlacing for the final partner at the most-negative endpoint. The previous written residue proof covers intermediate ordinals through $`\sqrt n(\log n)^{1/5}`$. The current theorem gives a lower bound on a collar of fixed width. The dated independent-preprint and repository-branch sweep, and the reviewer's renewed source search, found no matching theorem. [Ma–Wang](https://arxiv.org/abs/2610.03111) · [Earlier endpoint result](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

## Weakest step

Split the reflected sine before taking absolute values. Under $`U=u/\lambda_\sigma`$ the error has exactly the same modulus factor $`|\lambda_\sigma|^{-(2b-1)}`$ as the leading gamma integral. The real beta exponent has a strict saddle at $`h=x/(2\sqrt{1+x^2})`$ because its derivative is $`2(xc_R-h)/(c_R^2\lambda_\sigma)`$ and $`\Re\lambda_\sigma>0`$. Its curvature has uniformly negative real part for small $`x`$, so the modulus integral has the same Gaussian width as the complex leading term. At the two gamma connectors the rates at $`U/n=1,3`$ are $`r-2-2\log(r/2)>0`$. Their $`O(\epsilon n)`$ perturbations and the exterior contributions remain exponentially smaller than the retained $`e^{-O(\epsilon^2 n)}`$ scale. This comparison justifies the relative error without a cancellation assumption on the original unrotated integral.

## Independent check

The normalized beta prefactors for shapes $`n+1`$ and $`n`$ have exact constant ratio $`(2n-1)/(2n)`$ by the beta recurrence. The $`x`$-derivative of the saddle exponent is $`2c_R(L_R+\sigma i\pi)/\lambda_\sigma`$; the additional Euler factor therefore contributes $`\lambda_\sigma^{-1}`$. With the shape change this gives the transfer $`(1-4h_*^2)/\lambda_\sigma^3`$. On the real axis the two transfers are conjugate. At a literal denominator zero the imaginary part of its leading amplitude is of the order of the error, while its derivative retains a positive phase slope. The compact change gives $`dz/dw=-2w`$ and then the positive factor $`c/[A(n^2+w^2)]`$. Thus the sign is that of $`-\Im[T_+(\ell-i\pi/2)^4]`$. Its unperturbed value is $`2\pi\ell(\ell^2-\pi^2/4)`$, and the transfer changes it by $`O(x\ell^4)`$, absorbed uniformly as $`x\log(1/x)\to0`$. The appendix's nested count at the reviewed growing-window boundary includes every pole $`w<\sqrt n/\log n`$, and its residue floor applies there.

## Verdict

Pass for the eventual fixed-collar floor on the literal intermediate measure. The proof leaves the full final comparison open. The finite coefficient and transfer calculations support the normalization checks. The relative contour argument supplies the uniform theorem.

## Publication formatting

The publisher converted the reviewed Markdown to GitHub math formatting. The verification manifest records both the original review digests and the release digests.
