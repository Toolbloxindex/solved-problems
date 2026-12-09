# Choi-Pauli tail bounds at entangling depth two

**Abstract.** We prove stretched-exponential decay of the high-weight Pauli coefficients of the Choi matrix of a single-output quantum channel implemented by two layers of generalized Toffoli gates. The exponent is proportional to the square root of the weight cutoff, with a prefactor linear in the number of generalized Toffoli gates. The estimate holds for any number of auxiliary qubits in an arbitrary fixed joint state. The proof combines first-layer gate deletion with a weighted Parseval inequality for operators on separate blocks.

A depth-two quantum circuit built from arbitrary one-qubit gates and disjoint layers of generalized Toffoli gates has a stretched-exponential Choi-Pauli tail. The bound is uniform in the number of auxiliary qubits and also holds for arbitrary fixed quantum advice. This proves the entangling-depth-two case of Conjecture 1 of Nadimpalli, Parham, Vasconcelos and Yuen. Their Theorem 18 establishes a Pauli tail estimate with an auxiliary-state purity factor. Joshi, Tal, Vasconcelos and Wright remove auxiliary-count dependence for the scalar Fourier spectrum of the acceptance probability at depth two. The proof here uses first-layer gate deletion, as in those works, and an operator-valued weighted Parseval inequality to control all Choi coefficients, including off-diagonal ones. [Nadimpalli–Parham–Vasconcelos–Yuen, §1.5 and Theorem 18](https://arxiv.org/html/2311.09631v4), [Joshi–Tal–Vasconcelos–Wright, Theorem 5.1](https://arxiv.org/html/2512.14643v4#S5.Thmtheorem1).

**Theorem 1.** Let \(U\) act on \(n\ge1\) input qubits and any finite number of auxiliary qubits in a fixed state \(\psi\), independent of the input. Suppose \(U\) has at most two layers of disjoint generalized controlled-phase gates and arbitrary one-qubit gates before, between and after the layers. Let \(s\) count the generalized controlled-phase gates, let \(\mathcal E\) retain one output qubit, and let \(\Phi_{\mathcal E}\) be the unnormalized Choi matrix. With \(\widehat{\Phi}(P)=2^{-(n+1)}\operatorname{Tr}(P\Phi)\), for every integer \(1\le k\le n+1\),
\[
\sum_{|P|>k} |\widehat{\Phi_{\mathcal E}}(P)|^2
\le (48s+27)\,2^{-\sqrt{k}}.
\]
There are no restrictions on the discarded output registers. Conjugating the target by Hadamards converts a generalized Toffoli into a generalized controlled-phase gate and preserves the count of layers of multi-qubit gates.

## Proof

Write \(X\) for the input register and \(A\) for the auxiliary register. For an operator \(B\) on \(X\otimes A\), its compression to \(X\) is the map
\[
\mathcal C_\psi(B)=\operatorname{Tr}_A[(I_X\otimes\psi)B].
\]
This is equivalently \(J^\dagger (B\otimes I_R)J\), where \(J:v\mapsto v\otimes|\psi_{\rm pur}\rangle_{AR}\) and \(|\psi_{\rm pur}\rangle\) is any purification of \(\psi\). Put \(\|F\|_{2,X}^2=2^{-n}\operatorname{Tr}(F^\dagger F)\), also for a rectangular map \(F\) with domain \(X\).

For an output Pauli \(Q\), write \(F_Q=\mathcal C_\psi(U^\dagger Q_t U)\), with \(t\) the output wire. Write \(\widehat F_Q(P)=2^{-n}\operatorname{Tr}(P F_Q)\). Expanding the unnormalized Choi matrix as \(\sum_{x,y}|x\rangle\langle y|\otimes\mathcal E(|x\rangle\langle y|)\) gives \(\operatorname{Tr}((P\otimes Q)\Phi)=\sum_{x,y}P_{yx}(F_Q)_{yx}=\operatorname{Tr}(P^T F_Q)\). Thus \(\widehat\Phi(P\otimes Q)=\widehat F_Q(P^T)/2\), where \(P^T=\pm P\). Since \(F_I=I\), for \(k\ge1\) the tail equals \(\frac14\sum_{Q\in\{X,Y,Z\}}\sum_{|P|\ge k}|\widehat F_Q(P)|^2\). Here and below a Pauli's weight counts its nonidentity factors.

### Deleting wide first-layer gates

Fix an integer \(L\ge1\). Replace each first-layer controlled-phase gate with more than \(L\) input wires by the identity. Denote the resulting circuit by \(U'\) and write \(F'_Q\) for the resulting compressed observable. Each deleted gate acts as \(I-2\Pi_g\), where \(\Pi_g\) projects its support onto all ones. The \(\Pi_g\) commute. The square of the norm difference of the two first layers on any vector is at most four times the expectation of \(\sum_g\Pi_g\) on that vector. Indeed in their common eigenbasis the difference is zero if no deleted gate fires and has absolute value at most two otherwise. The retained gates and all later gates cancel in this norm comparison.

Just before the first controlled-phase layer, the normalized trace on \(X\) after pre-rotations is \(I_X/2^n\) and remains independent of the auxiliary state. Thus the expectation of \(\Pi_g\) is at most \(2^{-r_g}\), for \(r_g\) input wires in its support. Summing gives
\[
\left\|\big((U-U')\otimes I_R\big)J\right\|_{2,X}^2\le4s\,2^{-L}.
\]
The two maps from \(X\) obtained by following \(J\) by \(U\) or \(U'\) are isometries. Expanding the difference of the two compressed observables into two terms and using \(\|Q_t\|_\infty=1\) gives
\[
\|F_Q-F'_Q\|_{2,X}\le 4\sqrt{s\,2^{-L}}.
\]

### Weighted Parseval on the first-layer blocks

Partition the wires into retained first-layer gate supports and singletons for the other wires. Each block contains at most \(L\) input wires. The first layer and the one-qubit layers before and between the entangling layers together factor over these blocks.

Absorb the last one-qubit layer into the output observable \(B_t\), with \(B\) Hermitian of operator norm one. In the second entangling layer only the gate containing \(t\) can affect \(B_t\). If its other wires form \(S\), write \(D_S=\bigotimes_{i\in S}|1\rangle\langle1|_i\). Backward conjugation through that gate gives
\[
B_t\otimes I+(ZBZ-B)_t\otimes D_S,
\]
with identities on unspecified wires. If no such gate exists, only the first term occurs. Each term is a tensor product over the first-layer partition, and stays so after conjugation through the first-layer block unitaries. On each block other than the one containing \(t\), its factor is a positive contraction. On the block containing \(t\), its factor is Hermitian with norm at most one for the first term and at most two for the second.

For a Hermitian block operator \(H=\sum_P P\otimes H_P\), define
\[
S_z(H)=\sum_P z^{|P|}H_P^2 .
\]
The sum ranges over Paulis on the input wires of the block. The coefficient \(H_I\) is the normalized partial trace over the block input. All coefficients are Hermitian. Normalized partial trace of \(H^2\) gives \(\sum_P H_P^2\) by orthogonality. When \(0\le H\le I\), this sum is at most \(H_I\), and \(0\le H_I\le I\). Taking \(z=2^{1/L}\), we have \(z^{|P|}\le2\). Consequently
\[
S_z(H)\le H_I^2+2(H_I-H_I^2)=I-(I-H_I)^2\le I.
\]
For a Hermitian block with norm at most \(b\), the same partial trace identity gives \(S_z(H)\le 2b^2 I\). These inequalities also apply to blocks with no input wires.

For a tensor product of block factors \(H_j\), the input Pauli coefficient after compression is \(\operatorname{Tr}(\psi\,\bigotimes_j H_{j,P_j})\). For any Hermitian \(M\), \(|\operatorname{Tr}(\psi M)|^2\le\operatorname{Tr}(\psi M^2)\). Applying this to each coefficient and summing yields
\[
\sum_P z^{|P|}
  |\widehat{\mathcal C_\psi(\bigotimes_j H_j)}(P)|^2
\le \operatorname{Tr}\!\left(\psi\bigotimes_j S_z(H_j)\right).
\]
Since tensor products preserve the stated bounds on positive factors, the right side is at most \(2b^2\) when the exceptional block has norm at most \(b\). In particular this estimate takes the expectation in \(\psi\) just once and permits entanglement across all blocks.

The triangle inequality for the weighted Euclidean norm gives total squared weighted norm at most \((\sqrt2+\sqrt8)^2=18\) for \(F'_Q\). Thus its squared tail on degrees at least \(k\) is at most \(18\,2^{-k/L}\).

### Combining the estimates

By Parseval, discarding the low degrees of the difference \(F_Q-F'_Q\) can only decrease its squared normalized Hilbert–Schmidt norm. Applying \((u+v)^2\le2u^2+2v^2\) to the two tail norms proves
\[
\sum_{|P|\ge k}|\widehat F_Q(P)|^2
 \le 32s\,2^{-L}+36\,2^{-k/L}.
\]
Summing over the three nonidentity output Paulis and dividing by four gives \(24s\,2^{-L}+27\,2^{-k/L}\). For \(L=\lfloor\sqrt{k}\rfloor\) we have \(L>\sqrt{k}-1\) and \(k/L\ge\sqrt{k}\), proving the claim.

**Corollary 2.** In the same setting, put \(h=1+\log_2(24(s+1))\). The tail is at most \(28\,2^{-\min(\sqrt{k}/2,k/(2h))}\), and \(\sum_P |P|\,|\widehat\Phi(P)|^2=O(1+\log(s+1))\).

Indeed, for \(t=\min(\sqrt{k}/2,k/(2h))\) choose \(L=\lceil h-1+t\rceil\). Then \(24s\,2^{-L}\le2^{-t}\), and \(tL\le th+t^2\le 3k/4\), so \(27\,2^{-k/L}\le27\,2^{-t}\). Summing the tail bounds over integer \(k\ge1\) proves the second claim. The sum of \(2^{-\sqrt{k}/2}\) is bounded by an absolute constant, and the sum of \(2^{-k/(2h)}\) is \(O(h)\). The \(k=0\) tail is at most \(3/4\), since each \(F_Q\) is a contraction.

## Verification

Written proof with independent machine review. Human specialist review and Lean formalization are pending.

OpenAI Codex (GPT-6, 9 December 2026 UTC) developed the proof, code and draft and prepared this edition. Gemini 4 Neon via Antigravity independently reviewed the argument and ran separate finite checks. The finite replay checks normalization and sampled circuits. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
