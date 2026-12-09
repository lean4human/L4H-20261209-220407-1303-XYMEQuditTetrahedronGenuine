# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Xie–Younis–Mei–Eberly conjecture on zero entropic tetrahedron volume for four qudits

## Original statement

    For every integer $d\ge 2$ and every unit pure state $\psi$ of four parties with local Hilbert space $\mathbb C^d$, suppose an admissible fill exists and every admissible fill has volume zero. Must $\psi$ be biseparable, meaning a product across some nonempty proper bipartition of the four parties?
    
    This is the “only vanishes for biseparable states” direction of the paper's genuineness criterion. The equal-dimension formulation includes $d=2$, discussed in the four-qubit part of the paper, and $d>2$, addressed in its scalability conjecture.

## Source or original work

    Songbo Xie, Daniel Younis, Yuhan Mei and Joseph H. Eberly, Multipartite Entanglement: A Journey Through Geometry, arXiv:2304.03281v2 (2024), Entropy 26(3), 217. DOI 10.3390/e26030217. arXiv:2304.03281v2, p. 5, “Scalability,” second paragraph, ending “Consequently, we conjecture that our tetrahedron measure is also applicable to qudit systems.” See p. 1, “Introduction,” for the genuine requirement, p. 2, Eqs. (2)–(4), for the volume and fill equations, and p. 3, criterion (A), case (c), for the four-qubit argument.

## Definitions and assumptions

    Label the parties $A,B,C,D$, ordered as written. Write $S_X=-\operatorname{Tr}(\rho_X\log_2\rho_X)$ for the von Neumann entropy of the reduced density matrix of $\psi$ on $X$, with zero eigenvalues contributing zero. The six coordinates $\sigma_{ij}$, one for each unordered pair, are nonnegative and indexed symmetrically. An admissible fill is such a vector $\sigma$ together with a real $\lambda$ satisfying the following equations for every face $i$.
    $$
    \sigma_{ij}+\sigma_{ik}+\sigma_{il}=S_i\qquad
    (\{j,k,l\}=\{A,B,C,D\}\setminus\{i\}).
    $$
    
    Put $p=\sqrt{\sigma_{AB}\sigma_{CD}}$, $q=\sqrt{\sigma_{AC}\sigma_{BD}}$, $r=\sqrt{\sigma_{AD}\sigma_{BC}}$. The three remaining equations are
    $$
    \begin{aligned}
    -p+q+r &= \lambda S_{AB},\\
    p-q+r &= \lambda S_{AC},\\
    p+q-r &= \lambda S_{AD}.
    \end{aligned}
    $$
    
    The volume in Equation (2) is
    $$
    V(\sigma)=\frac{\sqrt{2}}{3}\sqrt{2\sum_{i<j}\sigma_{ij}}\,
      \bigl((p+q+r)(-p+q+r)(p-q+r)(p+q-r)\bigr)^{1/4}.
    $$
    
    In the computational basis the unit norm condition is $\sum_x|\psi(x)|^2=1$. The parameter may be zero ($\lambda=0$). The assertion is conditional on existence and does not assume uniqueness of the fill.
