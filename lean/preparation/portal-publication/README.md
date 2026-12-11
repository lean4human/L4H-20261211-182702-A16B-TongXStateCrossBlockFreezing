# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cross-block coherence in Tong and colleagues’ X-state freezing theorems

## Original statement

    For the real channel and block-pure test family below, the channel maps every X-state to an X-state and freezes the unified conjugate imaginarity on every test state if and only if there are a real orthogonal block permutation $U$ and a real positive semidefinite matrix $G$ indexed by the blocks, with $G_{ss}=1$, such that on every complex matrix $X$,
    $$
    \Phi(X)=U\left(\sum_{s,t}G_{st}P_sXP_t\right)U^{T}.
    $$
    Here $U$ maps each pair block orthogonally onto a pair block and acts as the identity on the central line when present. For every such representation, $\Phi$ is conjugation on the full matrix algebra by a real orthogonal matrix if and only if $\operatorname{rank}G=1$. In this case signs on the input blocks can be absorbed into the conjugating matrix. If $\operatorname{rank}G>1$, at least one cross-block sector has $|G_{st}|<1$, so a nonzero coherence in that sector is attenuated. Every diagonal block has multiplier one.
    
    With at least two blocks, the real trace-preserving pinching channel $\Pi(X)=\sum_s P_sXP_s$ fixes every X-state and annihilates all cross-block sectors. It corresponds to $G=I$ and is a counterexample to the full-channel unitary requirement in the printed Theorems Two and Three. With one block the Gram factor is necessarily $[1]$.

## Source or original work

    Qingchen Tong, Yijie Zheng, Chuanfa Wu and Zhaoqi Wu, arXiv:2612.16373v1, Section Four, subsection Three, Theorems Two and Three and Appendix C. The corrected classification and the pinching counterexample appear in the Trureturing library note on cross-block coherences.

## Definitions and assumptions

    Let $d\ge 1$ and fix the reference basis $e_1,\ldots,e_d$. Use the orbits of $i\mapsto d+1-i$ as blocks and let $P_s$ be the corresponding orthogonal projections. An X-state is a positive semidefinite complex matrix of trace one with zero entries between different blocks. The map $\Phi$ acts on the full complex matrix algebra in dimension $d$ and has a real Kraus representation with $\sum_k K_k^T K_k=I$.
    
    Fix $0<\alpha<1$ and $0<\beta\le 1$. Set $Q_\alpha(\rho)=\operatorname{Tr}(\rho^\alpha\bar\rho^{1-\alpha})$ and
    $$
    M_{\alpha,\beta}(\rho)=\frac{1-Q_\alpha(\rho)^\beta}{(1-\alpha)\beta}.
    $$
    The bar is entrywise conjugation and powers are spectral, including at zero eigenvalues. Fix any weights $w_s>0$ with $\sum_s w_s=1$. The test states are $\rho=\bigoplus_s w_s\rho_s$, with independently variable pure nonreal states $\rho_s$ on the pair blocks and the unique trace-one state on the central line when present. Freezing means $M_{\alpha,\beta}(\Phi(\rho))=M_{\alpha,\beta}(\rho)$ for every such $\rho$ at this fixed parameter pair. The original even family takes each weight to be $2/d$. The original odd family uses $2/d$ on pairs and $1/d$ at the center.
