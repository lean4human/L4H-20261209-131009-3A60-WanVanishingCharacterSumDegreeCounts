# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wan’s Problem 5.2 on exact-degree counts for vanishing exponential sums

## Original statement

    Let \(F=\mathbb F_q\) be a finite field of characteristic \(p\), and fix a nontrivial additive character \(\psi_0:\mathbb F_p\to\mathbb C^\times\). Write
    \[
    S_q(f)=\sum_{x\in F}\psi_0(\operatorname{Tr}_{F/\mathbb F_p}(f(x))),\qquad
    M_r(q)=\#\{f\in F[t]:\deg f=r,\ S_q(f)=0\}.
    \]
    Wan's Problem 5.2 asks for \(M_r(q)\) at each \(0\le r\le q-1\), or for its distribution as \(r\) varies. The following finite coefficient formula specifies a count at every degree.
    
    Put \(N=q-1\), \(m=[F:\mathbb F_p]\) and \(\zeta=\psi_0(1)\). Reduce exponent labels using \(\lambda(0)=0\) and \(\lambda(n)=1+((n-1)\bmod N)\) for \(n>0\). At cutoff \(r\), take
    \[
    A_r=\{\lambda(e p^i):0\le e\le r,\ 0\le i<m\},\qquad d_r=|A_r|.
    \]
    For \(r<N\), let \(D_r\) consist of the words \(w:F\to\mathbb F_p\) whose embedded interpolant over \(F\) of degree at most \(N\) has support in
    \[
    \{j:0\le j<N,\ j=0\ \text{or}\ N-j\notin A_r\}.
    \]
    At \(r=N\), let \(D_N=\{0\}\). Use one variable \(X_a\) per prime-field symbol \(a\), and let \([c]\) extract the coefficient of \(\prod_{a\in\mathbb F_p}X_a^{q/p}\). Define
    \[
    U_r=\frac{p^{m(r+1)-d_r}}{p^{q-d_r}}\,[c]\sum_{w\in D_r}\prod_{x\in F}
       \left(\sum_{a\in\mathbb F_p}\zeta^{\overline{w(x)a}}X_a\right),
    \]
    where \(\overline b\) is the representative of \(b\in\mathbb F_p\) in \(\{0,\ldots,p-1\}\).
    
    Show that \(U_r\) counts the polynomials of degree at most \(r\) with \(S_q(f)=0\). In particular, \(M_0(q)=U_0=0\) and \(M_r(q)=U_r-U_{r-1}\) for \(1\le r\le q-1\). At the final cutoff recover Wan's total (5.1),
    \[
    U_{q-1}=\left(\frac qp\right)^q\binom{q}{q/p,\ldots,q/p},
    \]
    with \(p\) entries in the multinomial.

## Source or original work

    Daqing Wan, Higher Kloosterman Sums in Finite Semi-Simple Algebras, arXiv:2611.37138v1 (27 November 2026), DOI 10.48550/arXiv.2611.37138. §5, p. 11, Problem 5.2 and the preceding definition of M_r(q) and equation (5.1). The standard character is defined on p. 10.

## Definitions and assumptions

    Here \(q=p^m\) for any prime \(p\) and \(m\ge 1\). The degree is the degree in \(F[t]\) before evaluation. The zero polynomial has degree \(-\infty\), and its sum is \(q\). The character on \(F\) is the fixed standard character \(\psi_0\circ\operatorname{Tr}_{F/\mathbb F_p}\). All exact degrees from \(0\) through \(q-1\) are included.
