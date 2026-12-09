# Secure omniscience duality for finite linear sources with independent user annihilators and a four-direction separation for source-field linear discussion

## Statements

For a finite linear source with $m\ge 2$ terminals, write $A$ for the joint form space, $U_i$ for terminal $i$'s form space and $E$ for the wiretapper's form space intersected with $A$. If the annihilators of the $U_i$ in the dual of $A$ have direct sum, put $L=\sum_i(U_i\cap E)$, $a_i=\operatorname{codim}_A(U_i+L)$ and $t=\max\{\max_i a_i,\sum_i a_i/(m-1)\}$. In units of $\log_2 q$ bits for a field with $q$ elements, the wiretap key capacity is $C_W=\dim A-\dim L-t$ and minimum omniscience leakage is $R_L=t-\dim E+\dim L$. Hence $R_L=H(Z_V\mid Z_w)-C_W$, where $Z_V$ denotes the joint legitimate observations and $Z_w$ the wiretapper's observation. This covers every triangle pairwise independent network, with arbitrary edge dimensions and arbitrary linear wiretapper.

For independent uniform $X,Y$ over a field with $q\ge 3$ elements, let the three terminals observe $X,Y,X+Y$ and the wiretapper observe $X+\lambda Y$ for $\lambda\notin\{0,1\}$. Fixed-coefficient linear discussion over that field with independent uniform private field symbols has zero asymptotic key capacity, even with nonlinear key extraction, and minimum leakage $\log_2 q$ bits per sample. Unrestricted discussion has key capacity at least $2/q^2$ bits per sample and achieves leakage at most $\log_2 q-2/q^2$ bits per sample.

## Proofs

The accompanying LaTeX source and paper give the full proofs. The following argument outlines how the two results arise.

## The quotient and an aligned transcript

The direct-sum hypothesis on the annihilators means the joint source decomposes into a part seen by every terminal and independent parts each missed by precisely one terminal. The three parts missed in a triangle network are the independent sources on the opposite edges.

Each form in $U_i\cap E$ can be disclosed by terminal $i$ without leaking anything to the wiretapper. Quotient by their span $L$. In the quotient, terminal $i$ misses a space of dimension $a_i$, and any two terminals jointly see the whole source. The remaining wiretapper space projects injectively onto each missing space. Giving $L$ to the terminals and retaining only $L$ at the wiretapper upper-bounds key capacity by a private-key capacity. The conditional omniscience region gives the sum-rate minimum $t$ because its only positive requirements are that the other terminals together send at least $a_i$ to terminal $i$.

For the construction, take a transcript space of dimension $t$ after scaling to integral dimensions and choosing a sufficiently large extension field. Assign terminal $i$ a coordinate subspace of dimension $t-a_i$ using successive intervals in cyclic order. These subspaces span the transcript space and have zero common intersection. A polynomial-evaluation subspace of dimension $\dim(E/L)$ meets each coordinate span trivially. Embed the transcript space into the quotient source so that the evaluation subspace maps onto the wiretapper space and each coordinate subspace maps into the corresponding terminal's observation. The embedded transcript then gives every terminal its missing coordinates, and its complement gives a perfect key. This attains the private-key upper bound and the general leakage lower bound.

## Four distinct observation directions

Modulo the wiretapper's form space, the three user form spaces project isomorphically to the same block coordinate space. For any fixed linear transcript, the transmitted source-only forms determine a subspace of those block coordinates. Every form common to two terminal views belongs to the sum of the transcript and the wiretapper's form space. Conditional on the common linear forms, the terminal views are independent, so the wiretapper can predict any key that two terminals agree on reliably. The same inclusion forces full conditional leakage when the terminals recover the whole source.

For the nonlinear protocol, the terminals each send a flag testing whether their observation is one of its values at $(0,0)$ and $(-\lambda,1)$. The three flags accept just those two states. They have the same wiretapper symbol and each terminal can distinguish them. This preserves one uniform secret bit on a fraction $2/q^2$ of the samples. The terminals reveal the full source on the other samples to attain omniscience. Repetition and a fixed-length selection of accepted samples attain the stated key-rate lower bound with strong secrecy. The paper gives the full converse, including private uniform discussion symbols and nonlinear key extraction.

## Verification

The written proofs have received independent AI review. The finite checks and replay commands are in [the replay notes](REPLAY.md). Human specialist review and Lean verification are pending.

OpenAI Codex developed the proofs, verification code and exposition. Gemini 4 Neon independently reviewed the proofs and checked finite examples. The author takes responsibility for the content as published.

## References

1. Vippathalla, Chan, Kashyap and Zhou, *Secret Key Agreement via Secure Omniscience* (2023), [Theorems 1–4, Introduction and Conjecture 1, arXiv v2](https://arxiv.org/abs/2112.00394v2).
2. Csiszár and Narayan, *Secrecy Capacities for Multiple Terminals* (2004), [Proposition 1 and Theorems 2–4](https://doi.org/10.1109/TIT.2004.838380).
3. Chan, Kashyap, Vippathalla and Zhou, *Secure Information Exchange for Omniscience* (2020), [two-terminal finite linear result, abstract](https://doi.org/10.1109/ISIT44484.2020.9174231).
4. Vippathalla, Chan, Kashyap and Zhou, *Secret Key Agreement and Secure Omniscience of Tree-PIN Source with Linear Wiretapper* (2021), [Theorem 1](https://arxiv.org/pdf/2102.01771v1#page=4).
5. Vippathalla, Chan, Kashyap and Zhou, *Positivity of Secret Key Capacity for Hypergraphical Sources with a Linear Wiretapper* (2022), [positivity and minimally connected subclass, abstract](https://doi.org/10.1109/ITW54588.2022.9965830).
