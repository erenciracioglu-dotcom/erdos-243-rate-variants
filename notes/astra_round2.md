I do not prove the full conjecture or the one-sided \(C/n\) criterion. I get a scale-sensitive necessary condition (B3), a partial bounded-rise theorem for rise \(3\), and an obstruction to smooth \(C/n\) asymptotics for every \(C>1\).

## 1. A scale-sensitive obstruction

Call a step \(j\) exceptional if it is of one of the following types:
\[
\begin{array}{ll}
\text{(i)} & \delta_j\ge 4;\\
\text{(ii)} & 3\mid v_j,\quad 2\nmid v_j a_{j+1},\quad
 u_j\equiv 2\pmod 3,\quad \delta_j<0,\quad \delta_j\equiv 5\pmod 6.
\end{array}
\]

**Theorem.** In every counterexample there are scales \(X\to\infty\), primes \(p\to\infty\) with \(p=o(\sqrt X)\), and intervals \([s,t]\) such that
\[
\begin{split}
&u_s=(2/3+o(1))X,\qquad u_t=(1+o(1))X,\qquad
 2X/3\le u_j\le(1+o(1))X\quad(s\le j\le t),\\
&p\mid v_j\quad(s\le j\le t),\qquad h_j=1\quad(s\le j<t).
\end{split}
\]
Writing \(E\) for the exceptional steps in \([s,t)\), one has, with an absolute constant \(K\),
\[
 u_t-u_s\ \le\ Kp(1+|E|)+\sum_{j\in E}\max(\delta_j,0).                 \tag{1}
\]
In particular \(|E|\to\infty\) on these single cancellation-free climbs.

Here are two consequences:

* If \(\delta_j\le 3\) on all sufficiently late \(h_j=1\) steps of a counterexample, then on the indicated climbs the number of steps of type (ii), divided by \(\sqrt X\), **tends to infinity**. Also, for every fixed \(L\), there are runs of \(L\) consecutive \(h_j=1,\ \delta_j=3\) steps arbitrarily late.
* **Sylvester-tail criterion:** Suppose the upward jumps of the reduced numerator on late \(h_j=1\) steps are at most \(3\). If, for all sufficiently large \(m\),
\[
       a_m\equiv5\pmod6\quad\Longrightarrow\quad a_{m+1}\le a_m^2,
\]
then there is a Sylvester tail. There is no restriction on \(h_j\) at cancellation steps.

The point in (1) is to use just **one** protected prime at the scale \(X\). A fixed auxiliary congruence, not involving any other primes of the denominator, controls what a bounded-jump path can do near multiples of this prime.

### Obtaining the climbs

Assume there is no Sylvester tail. Fix \(0<\alpha<\log 2\). For all large \(n\) and every \(i\in[n,2n)\), some exact prime power \(p_i^{f_i}\Vert a_{i+1}\) exceeds \(B=\exp(\alpha n)\). Indeed, an integer all of whose exact prime powers are at most \(B\) has log at most \(B\log B\), whereas \(\log a_{i+1}\gg 2^n\).

Throughout this block \(h_i<B\), by \(\log h_i=o(i)\). Consequently \(v_{p_i}(v_i)<f_i\), since otherwise \(p_i^{f_i}\mid\gcd(v_i,a_{i+1})\mid h_i\). By L4, \(p_i^{f_i}\Vert v_{i+1}\), and the exponent cannot drop below \(f_i\) during the rest of the block. In particular the primes selected in the block are distinct: a repeat selection would give \(\gcd(v_j,a_{j+1})>B\) at the second selection. Taking the largest selected prime and writing \(k=i+1\) at its selection, we thus obtain
\[
 p\to\infty,\qquad p^e\Vert v_k,\qquad p^e>B,\qquad u_k=o(B).
\]
The last estimate uses \(\log u_k=o(k)\) and \(k\le 2n\).

Set \(b_k=\min_{j\ge k}u_j\), so \(b_k\to\infty\), and take
\[
 X=\tfrac14 b_k p^{e+1}.
\]
Then \(u_k=o(X)\) and \(p=o(\sqrt X)\). Let \(t\) be the first index from \(k\) on with \(u_t\ge X\), which exists because \(u_j\to\infty\). For \(k\le j<t\),
\[
 h_j=\frac{(1+\epsilon_j)u_j}{u_{j+1}}\le \frac{2X}{b_k}<p^{e+1}.
\]
Thus \(p\mid v_j\) all the way through \(t\). Take \(s\) one past the last index before \(t\), from \(k\) on, with \(u_j<2X/3\). The upper bound \(u_{j+1}\le(1+\epsilon_j)u_j\) gives the asserted endpoint estimates. A step with \(h_j\ge2\) from \([s,t)\) would land at most at \((1+o(1))X/2<2X/3\), which proves the clean-climb claims.

### A finite congruence filter

Fix an integer \(b\ge6\). There are a modulus \(M_b\) and a residue \(Y_b\bmod M_b\) with the following property. Consider an \(h_j=1\) path on which \(v_j\) is odd at all vertices and \(\delta_j\le3\) at all steps. Suppose it crosses from \(u\le Y-b\) to \(u\ge Y+b\), where \(Y\equiv Y_b\bmod M_b\). On the passage from the last vertex at or below \(Y-b\) before the first vertex at or above \(Y+b\), the steps are either **all \(+1\)** or **all \(+3\)**.

To construct the filter, for every integer \(z\) with \(|z|<b\) and every
\[
 d\in\{3\}\ \cup\ \{d\in\mathbb Z:-(2b+6)^2\le d<0\}
\]
choose a separate odd prime \(\ell_{z,d}\) at which \(d\) is a quadratic nonresidue. Impose \(Y\equiv-z\bmod \ell_{z,d}\) by CRT, and take \(M_b\) to be the product of the primes.

For completeness, the needed prime existence for any nonsquare \(d\ne0\) follows by writing \(d\) as a square times a squarefree integer \(d_0\). If an odd prime \(r\mid d_0\), choose a positive odd \(N\equiv1\bmod8\) which is a nonresidue modulo \(r\) and is \(1\) modulo every other odd prime dividing \(d\) or in a prescribed finite exclusion list. Then \((d/N)=-1\) by quadratic reciprocity, and \(N\) is coprime to the excluded primes (also to \(r\)). If \(d_0\in\{-1,2,-2\}\), use a residue of \(N\bmod8\) making the symbol \(-1\) instead. A prime factor of \(N\) supplies the desired new prime.

To verify the filter, \(a_{j+1}\) is odd since \(v_{j+1}=v_j a_{j+1}\) is odd. Thus \(\delta_j=(a_{j+1}-1)u_j-v_j\) is odd. On the specified passage every step has absolute value at most \(2b+6\): all internal vertices are strictly between the two thresholds, and the entering and exiting steps are positive and at most \(3\). At each internal vertex \(u_i\), the ledger congruence with \(h_{i-1}=1\) says
\[
                  \delta_{i-1}\delta_i\ \text{is a square modulo }u_i.
\]
Here \(u_i=Y+z\) with \(|z|<b\), so the imposed prime divisors rule out a negative product and also the product \(3\). The first step was positive. Hence all steps are positive, belong to \(\{1,3\}\), and cannot switch between these values. This proves the filter.

### Bounding a climb without exceptional steps

Consider any subinterval of the clean climb containing no exceptional step. I claim its **net rise** is at most \(Kp\), uniformly in its length. We may take \(p>3\) coprime to \(M_6\).

Because \(v_{j+1}=v_j a_{j+1}\), acquisition of \(2\) or \(3\) in the denominator is irreversible on this interval. Split its vertices into at most three consecutive parts, in the following order, allowing empty parts:

1. \(2\nmid v,\ 3\nmid v\).
2. \(2\nmid v,\ 3\mid v\).
3. \(2\mid v\).

In part 1, take the first \(Y\) greater than the starting numerator plus \(6\) with \(p\mid Y\) and \(Y\equiv Y_6\bmod M_6\). It is within \(pM_6\) of that lower threshold. The path cannot reach \(Y+6\). Indeed, apply the filter. A \(+1\) passage hits \(Y\), impossible since \(p\mid v\) and \(\gcd(u,v)=1\). A \(+3\) passage contains at least two consecutive \(+3\)'s, which acquire \(3\) in the denominator. To see this, \(u\) on such a run is nonzero modulo \(3\) by \(\gcd(u,\delta)=1\), and constant modulo \(3\). For \(z=v/u\bmod3\), a \(+3\) step gives
\[
 a=(v+u+3)/u\equiv z+1\pmod3,\qquad z_{\rm next}=z(z+1)\pmod3.
\]
Both nonzero residues reach zero in at most two iterations. So the net rise in part 1 is at most \(pM_6+12\).

In part 2, \(u\bmod3\) is either \(1\) or \(2\). All internal steps are odd and at most \(3\). A transition \(2\to1\bmod3\) would have \(\delta\equiv5\bmod6\), hence \(\delta<0\), and would be exceptional of type (ii). Thus there is at most one residue change, from \(1\) to \(2\). In a fixed residue class all steps are multiples of \(3\) and at most \(3\). They cannot cross the next multiple of \(p\) in the class, which lies within \(3p\) above the starting value. This bounds the net rise in part 2 by \(6p+3\).

In part 3 all numerators are odd, so internal steps are even and at most \(2\). The next odd multiple of \(p\) cannot be crossed; net rise is at most \(2p\). The at most two steps between parts contribute at most \(3\) each. This proves the claim with an absolute \(K\).

Removing the exceptional steps leaves at most \(1+|E|\) such subintervals. Adding back those steps proves (1). Since every upward step on \([s,t)\) is \(o(X)\) uniformly by \(\epsilon_j\to0\), bounded \(|E|\) would contradict \(u_t-u_s\sim X/3\).

If there are no steps of type (i), the sum in (1) is zero, giving \(|E|\gg X/p\), as claimed. For the run assertion, on such a climb discard the terminal part with \(2\mid v\); its net rise is at most \(2p\), and its entering step contributes at most \(3\). Thus the odd-denominator part has net rise \(\gg X\). Apply the filter there with \(b=3L+6\), at a multiple \(Y\) of \(p\) in the specified class. For fixed \(L\) this is possible since \(pM_b=o(X)\) and eventually \(p\nmid M_b\). Only the \(+3\) passage is possible, and its length exceeds \(L\).

Finally, at a type (ii) step on the climb,
\[
 u_{j+1}\equiv a_{j+1}u_j\pmod3,\qquad u_j\equiv2,\qquad u_{j+1}\equiv1\pmod3,
\]
so \(a_{j+1}\equiv5\bmod6\). Also \(\epsilon_j\le-1/u_j\) and \(u_j=o(a_{j+1})\). In the ledger formula for \(a_{j+2}/a_{j+1}^2\), the excess of \(1/(1+\epsilon_j)\) over \(1\) is at least \(1/u_j\), more than the subtracted \(1/a_{j+1}\). Thus \(a_{j+2}>a_{j+1}^2\) at every sufficiently late such step. This proves the stated Sylvester-tail criterion.

### A variant for arbitrary bounded rise

For any fixed \(D\ge1\), put \(M=\operatorname{lcm}(1,\ldots,D)\). If \(\delta_j\le D\) on late \(h_j=1\) steps in a counterexample, the same climbs must contain a number of steps with
\[
                         a_{j+1}\not\equiv1\pmod M
\]
whose ratio to \(\sqrt X\) tends to infinity. In particular, bounded reduced rise by \(D\) suffices if \(a_n\equiv1\bmod M\) eventually.

Indeed, on any subinterval with all \(a_{j+1}\equiv1\bmod M\), the residue of \(v_j\) is constant and \(\delta_j\equiv-v_j\bmod M\). If there is a positive step \(d\), it is the only possible positive step size, since \(M\ge D\). All steps are multiples of \(d\), since \(d\mid M\). For \(p>D\) the next multiple of \(p\) in the starting class modulo \(d\) is at distance at most \(dp\), and cannot be crossed. Thus each such subinterval has net rise at most \(Dp\), also true if it has no positive step. Each of the separating steps contributes at most \(D\); the conclusion follows from \(u_t-u_s\sim X/3\) and \(p=o(\sqrt X)\).

## 2. A partial result in the \(C/n\) regime

Here is a different obstruction, directly in terms of \(g_n=a_{n+1}/a_n^2\). It requires precision on **both** sides of the rate.

**Smooth-rate theorem.** Let \(C>1\) and \(d=\lfloor C\rfloor\). Suppose
\[
 g_n=1-\frac Cn+\sum_{j=2}^{d}\frac{\beta_j}{n^j}+o(n^{-C})
                                                               \tag{2}
\]
for fixed real coefficients. If \(C\) is not an integer, then \(S\) is irrational. If \(C=m\) is an integer, rationality requires that \(T_n\) eventually be a polynomial in \(n\) of degree \(m\). In the particular case
\[
                         g_n=1-\frac mn+o(n^{-m-1})
                                                               \tag{3}
\]
\(S\) is irrational also in the integer case.

**Proof.** Suppose \(S\) rational. Write \(\rho_n=T_{n+1}/T_n\). The ratio identity in the question and the growth of \(a_n\) give
\[
 \rho_n=1/g_{n+1}+O(1/a_{n+1}).
\]
In fact \(g_{n+1}=1/\rho_n+O(1/a_{n+1})\), and both \(g_{n+1},\rho_n\) tend to \(1\). Replacing \(g_{n+1}\) by the explicit part of (2) at \(n+1\) and taking the reciprocal gives a rational function \(f\) such that
\[
 \rho_n=f(n)+o(n^{-C}),\qquad f(z)=1+C/z+O(z^{-2}).
\]
Here and below rational function means over \(\mathbb R\). Since \(\min(2,C)>1\), the logarithms of \(\rho_n/(1+1/n)^C\) are absolutely summable. In particular \(T_n/n^C\) has a finite strictly positive limit.

Let \(\Delta\) denote forward difference. Define rational functions
\[
 F_0(z)=1,\qquad F_{i+1}(z)=f(z)F_i(z+1)-F_i(z).
\]
Then \(F_i(z)=O(z^{-i})\) by induction: \(F_i(z+1)-F_i(z)=O(z^{-i-1})\) by expansion at infinity, and \((f(z)-1)F_i(z+1)\) obeys the same bound. A second induction gives, for each fixed \(i\),
\[
 \frac{\Delta^i T_n}{T_n}=F_i(n)+o(n^{-C}).
\]
Indeed the next quotient is \(\rho_n\) times the shifted quotient minus the unshifted quotient, and all the factors multiplying the errors are bounded. At \(i=d+1>C\) we get \(\Delta^{d+1}T_n=o(1)\). Being integral, this difference eventually vanishes. Hence \(T_n\) is eventually a polynomial of degree at most \(d\) (by the forward-difference formula, or successive summation). Its growth \(T_n\sim A n^C\), \(A>0\), is impossible for nonintegral \(C\) and forces degree \(m\) for \(C=m\).

Under (3) we moreover have
\[
 \rho_n=\frac{n+1}{n+1-m}+o(n^{-m-1}).
\]
Thus \((n+1-m)T_{n+1}-(n+1)T_n=o(1)\) and is eventually zero. Solving this ratio gives \(T_n=B\,n(n-1)\cdots(n-m+1)\) eventually, with \(B>0\) rational. Since \(c_n\mid T_{n+j}\) for every \(j\ge0\), we have \(c_n\mid\Delta^mT_n=B m!\) eventually. The chain \(c_n\mid c_{n+1}\) stabilizes at some \(c\), and \(h_n=1\) thereafter.

Now the late \(a_{n+1}\) are pairwise coprime, since \(v_{n+1}=v_na_{n+1}\) and \(\gcd(v_n,a_{n+1})=1\). Choose a prime \(p\) of one such \(a_{n+1}\) not dividing the denominator of \(B/c\); there are infinitely many primes to choose from. Then \(p\) remains in every subsequent \(v_j\). But \(u_j=(B/c)j(j-1)\cdots(j-m+1)\) is divisible by \(p\) at every sufficiently large multiple \(j\) of \(p\), a contradiction. \(\square\)

## Remaining gap and counterexample assessment

For B2, even with rise at most \(3\), I cannot rule out the negative \(2\to1\bmod3\) resets in part 2 of the climb. The theorem forces many resets as well as arbitrarily long flat \(+3\) runs; it does not show that these two requirements are incompatible. For B1, the one-sided rate bound gives no small error in the finite differences used in (2).

I see no credible construction of an infinite counterexample. In particular, prescribing flat runs and inserting the required resets is not a construction: the square congruence used in the filter is only necessary, and does not allow one to prescribe the actual next centered residue.

ASTRA_DONE exit=0 seconds=1818
