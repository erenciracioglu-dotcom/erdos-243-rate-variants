I do not resolve the full conjecture. I get the following one-sided rate theorem. Write \(L_j(x)=\log_j x\) for the \(j\)-fold iterated natural logarithm, and \(\Pi_j(x)=\prod_{i=1}^j L_i(x)\), with \(\Pi_0=1\).

**Rate theorem.** For any fixed \(r\ge 1\), a Sylvester tail is forced if, eventually,
\[
\frac{a_{n+1}}{a_n^2}\ \ge\
1-\sum_{j=0}^{r}\frac{1}{n\Pi_j(n)}-O(n^{-2}).
\]
In particular the endpoint \(c=1\) works, even with the additional losses \(1/(n\log n),\,1/(n\log n\log\log n),\ldots\) through any fixed depth.

I also get two results without a rate hypothesis:

* A Sylvester tail is forced if \(\delta_n\le 2\) eventually **just on the steps with \(h_n=1\)**. Another sufficient condition is that for some fixed \(d\ge1\), on those steps \(\delta_n\in d\mathbb Z\) and \(\delta_n\le d\). In particular, eventual constant drift \(\delta_n=d\) is impossible for a counterexample, even with unbounded cancellations.
* If \(\delta_n\) is merely bounded above in a counterexample, then
  \[
  \max_{j<N}h_j\ \gg\ \big(\log \max_{j\le N}u_j\big)^2.
  \]
  In particular bounded upward drift and bounded \(h_n\) cannot coexist.

Here are the proofs.

### Checking the reductions

Put \(a=a_{n+1}\). Since \(a_{j+1}\ge 2a_j\) eventually, \(R_n=1/a+O(1/a_{n+2})\). Thus
\[
\frac{w_n}{u_n}=\frac{a R_{n+1}}{R_n}\sim\frac{a^2}{a_{n+2}}\longrightarrow1.
\]
The reduction formulas in (1) follow by subtracting \(1/a\). In particular \((w_n,u_n)=1\); modulo \(w_n\) we have \(v_n\equiv u_n a\), giving
\[
h_n=(w_n,v_n a)=(w_n,a^2)=(w_n,v_n^2).
\]
Also \(v_n/u_n=a-1-\epsilon_n\), and
\[
\frac{v_{n+1}}{u_{n+1}}=\frac{a^2}{1+\epsilon_n}-a,
\]
which gives the gap identity in (2). For (5), directly
\[
h_n\delta_{n+1}=w_n(a_{n+2}-1)-v_n a\equiv \delta_n a^2\pmod{w_n}.
\]
Multiplication by \(\delta_n\), a unit modulo \(w_n\), gives the other form. The identities in (6) follow from \(c_n=P_n/v_n\) and \(T_{n+1}=aT_n-P_n\).

The single-index Sylvester equivalence in (2) needs an **eventual** qualification. Once \(|\epsilon_j|<1\) for all \(j\ge n\), \(u_n=1\) implies \(\delta_n=0\) by integrality, hence \(u_{n+1}=1\), and this continues forever. Conversely \(\delta_n=0\) always gives \(u_n=1\) by coprimality, and a Sylvester tail starting at \(a_{n+1}\) gives \(R_n=1/(a_{n+1}-1)\) by telescoping. An early zero need not propagate. Likewise in (7) the rounding rule is eventual; in fact once \(|\epsilon_n|<1/2\), \(a_{n+1}\) is uniquely the nearest integer to \(1+v_n/u_n\). It is the *distance* to an integer that tends to zero.

Consequently, in a counterexample,
\[
u_n\longrightarrow\infty,\qquad \log u_n=o(n),\qquad \log h_n=o(n).
\tag{8}
\]
Indeed, bounded \(u_n\) on a subsequence would give \(\delta_n=0\) there eventually. The growth bounds follow from \(u_{n+1}\le w_n=(1+o(1))u_n\) and \(h_n\le w_n\). We will also use
\[
\log a_n\asymp 2^n.
\tag{9}
\]
In fact \(2^{-n}\log a_n\) converges, by telescoping its successive differences \(2^{-n-1}\log(a_{n+1}/a_n^2)\). The limit is positive: starting the telescoping at \(m\), the limit times \(2^m\) differs from \(\log a_m\) by at most \(\sup_{j\ge m}|\log(a_{j+1}/a_j^2)|\).

### A finite-horizon denominator obstruction

Take \(R_0=S\), and define
\[
U=\max_{0\le j\le N}u_j,\quad H=\max_{0\le j<N}h_j,\quad
D=\max\big(\{1\}\cup\{\delta_j:0\le j<N\}\big).
\]
I claim the quantitative bound
\[
\log(2U)\ \ll\ \min\big\{2^D H,\ 2^D(1+\log c_N),\ 4^D\sqrt H\big\}.
\tag{10}
\]
The implied constant may depend on the sequence, not on \(N\).

The valuation fact behind the proof is as follows. Write \(e=\nu_p(v_j)\), \(f=\nu_p(a_{j+1})\). If \(e\ne f\), the exponent in \(v_{j+1}\) is \(\max(e,f)\), by subtraction of fractions with different denominator exponents at \(p\). If \(e=f>0\), a decrease below \(e\) requires \(p^{e+1}\mid h_j\), since \(v_{j+1}=v_j a_{j+1}/h_j\). Also \(\gcd(v_j,a_{j+1})\mid h_j\).

We use three ways to assign primes to terms \(a_i\) up to time \(N\). An assigned prime must divide \(a_i\) and remain in every \(v_j\) for \(i\le j\le N\).

1. If \(a_i>A=\operatorname{lcm}(1,\ldots,H)\), take a prime power \(p^f\Vert a_i\) with \(p^f>H\). The exponent in \(v_{i-1}\) is less than \(f\), by the gcd bound, so it becomes \(f\) in \(v_i\). Thereafter no \(a_j\) up to time \(N\) can have exponent at least \(f\), again by the gcd bound; the denominator exponent stays \(f\). All primes assigned this way are distinct.

2. If \(a_i>A=c_N\), it has some prime exponent strictly larger than in every other member of the indexed list \(Q,a_1,\ldots,a_N\). Indeed, if it has no such exponent, then \(a_i\) divides \(P_N/\operatorname{lcm}(Q,a_1,\ldots,a_N)\), which divides \(c_N\) since \(v_N\mid\operatorname{lcm}(Q,a_1,\ldots,a_N)\). At the indicated prime, \(-1/a_i\) is the unique summand of least valuation in \(S-\sum_{\ell\le j}1/a_\ell\) for \(i\le j\le N\). So the prime remains, and again the assigned primes are distinct.

3. Use the threshold
   \[
   A=H\prod_{p\le\sqrt H}p^{\lfloor\log_p H\rfloor}.
   \]
   If \(a_i>A\) has a prime power exceeding \(H\), use rule 1's prime-power argument. Otherwise the part supported on primes \(p>\sqrt H\) is squarefree and exceeds \(H\). Some such \(p\) does not divide \(v_{i-1}\), by the gcd bound. It enters \(v_i\) and cannot disappear by time \(N\): a valuation decrease from any positive exponent would require \(h_j\ge p^2>H\). These latter assignments are distinct from each other, and the prime-power assignments are distinct from each other. Thus each prime is assigned at most twice.

For clarity, \(\log A\ll H\) for the first threshold and \(\log A\ll\sqrt H\) for the third. For the first estimate, the ratio of the lcms up to \(2m\) and \(m\) divides \(\binom{2m}{m}\): each prime power in \((m,2m]\) contributes a factor of its prime to the binomial coefficient by the factorial valuation formula, and there is at most one such power per prime. Summing the log bound over dyadic intervals gives \(\log\operatorname{lcm}(1,\ldots,t)\ll t\). It follows that \(\pi(t)\ll t/\log t\), by counting primes above \(\sqrt t\) using their logarithms and bounding the others by \(\sqrt t\). Thus the log of the third threshold is at most \((1+\pi(\sqrt H))\log H\ll\sqrt H\) for large \(H\).

Now let \(m\) be the first index with \(a_m>A\); by (9), \(2^m\ll1+\log A\). Use \(t=D\) consecutive terms starting there for rules 1 and 2, or \(t=2D\) for rule 3. Write \(b=m+t-1\). If \(b\le N\), we obtain \(D\) distinct primes \(p_1,\ldots,p_D\) remaining in all \(v_j\) for \(b\le j\le N\). Their product \(M\) has
\[
\log M\le \sum_{i=m}^b\log a_i\ll 2^{m+t}.
\]
All upward jumps of \(u_j\) are at most \(D\). Put \(U_b=\max_{j\le b}u_j\le u_0+Db\). By the Chinese remainder theorem choose \(U_b\le Y<U_b+M\) with \(p_\ell\mid Y+\ell\) for \(1\le\ell\le D\). No \(u_j\) from time \(b\) through \(N\) can equal any of \(Y+1,\ldots,Y+D\), by reducedness. It cannot jump over them either. Hence \(U\le U_b+M\). If \(b>N\), simply \(U\le u_0+Db\). In both cases \(\log(2U)\ll 2^t(1+\log A)\), giving (10).

In particular (8) and (10) exclude bounded \(D,H\), and the \(4^D\sqrt H\) bound gives the claimed necessary growth of the cancellations for bounded upward drift.

### Proof of the rate theorem

The gap identity gives
\[
\frac{a_{n+2}}{a_{n+1}^2}=\frac1{1+\epsilon_n}-\frac1{a_{n+1}}
+\frac{1+\epsilon_{n+1}}{a_{n+1}^2}\le \frac1{1+\epsilon_n}
\]
eventually. Thus the theorem's hypothesis, by inversion (the square of the total loss is \(O(n^{-2})\)), gives
\[
\epsilon_n\le b_n:=\frac{1+g(n)}{n},\qquad
g(n)=\sum_{j=1}^r\frac1{\Pi_j(n)}+\frac{C}{n}
\tag{11}
\]
eventually, for some \(C>0\). Here \(g\) is decreasing and \(g(n)\ll1/\log n\).

Suppose there is no Sylvester tail. First \(u_n\ge n/2\) eventually: once (11) holds with \(b_n\le2/n\), a value \(u_n<n/2\) implies \(\delta_n<1\), hence \(u_{n+1}\le u_n\), and the same bound propagates, contradicting (8).

Next, if at any sufficiently late \(m\) the integer \(K=\lceil u_m/m\rceil\) satisfies \(K g(m)<1\), we have an invariant \(u_n\le Kn\) for \(n\ge m\). Indeed, under that bound,
\[
\delta_n\le K(1+g(n))<K+1,
\]
so \(\delta_n\le K\) and \(u_{n+1}\le K(n+1)\). But then \(h_n\le K(n+1)/u_{n+1}\le 2K\), contradicting (10) with bounded \(D,H\). We conclude that \(K g(m)\ge1\) at every sufficiently late \(m\), and in particular
\[
x_n:=b_nu_n\ \ge\ u_n/n\ \ge\ 1/g(n)-1\ \gg\ \log n .
\tag{12}
\]

The next step uses the loss from rounding an integer increment, not just the multiplicative growth bound. Start at a sufficiently large \(n_0\) with \(F_{n_0}=1\) and set \(F_{n+1}=F_n(1+b_n)\). By summing \(b_n\) and comparing with the integrals of \(1/(x\Pi_j(x))\),
\[
F_{n+1}\ll n\Pi_r(n).
\]
Since \(u_{n+1}-u_n\) is an integer at most \(x_n\),
\[
\frac{u_n}{F_n}-\frac{u_{n+1}}{F_{n+1}}
=\frac{x_n-(u_{n+1}-u_n)}{F_{n+1}}
\ \ge\ \frac{\{x_n\}}{F_{n+1}}.
\tag{13}
\]
Thus the series on the right converges, and \(u_n\ll F_n\), so \(x_n\ll\Pi_r(n)\).

On the other hand \(u_{n+1}\le u_n+x_n\) gives
\[
\frac{u_{n+1}}{n+1}-\frac{u_n}{n}\le \frac{g(n)}{n+1}\frac{u_n}{n}.
\]
Using that \(1+g(n)\) decreases, we get
\[
x_{n+1}-x_n\le\frac{g(n)x_n}{n+1}\ll\frac{x_n}{n\log n}.
\tag{14}
\]
In particular upward jumps of \(x_n\) are \(o(1)\).

For every sufficiently large integer \(k\), (12) forces an upward crossing of \([k+1/4,k+3/4]\). More precisely, take \(t\) the first index reaching at least \(k+3/4\), and \(s\) one plus the last index before \(t\) below \(k+1/4\). Since upward jumps are eventually less than \(1/8\), \(x_t-x_s>1/4\), and \(k+1/4\le x_n<k+3/4\) for \(s\le n<t\). By (14),
\[
\sum_{n=s}^{t-1}\frac1{n\log n}\gg\frac1k .
\]
Throughout these indices \(\log n\ll k\) by (12), so \(\Pi_r(n)\ll(\log n)\Pi_{r-1}(k)\). The contribution to the series in (13) is therefore at least
\[
\sum_{n=s}^{t-1}\frac{\{x_n\}}{F_{n+1}}
\gg \frac1{k\Pi_{r-1}(k)}.
\]
The index sets used for different \(k\) are disjoint, because the \(x_n\)-windows are disjoint. The last lower bounds sum to infinity by the integral test. This contradicts (13) and proves the theorem.

### A single protected prime for small drift

Here is a common proof of the two drift conditions stated at the start. Assume that on all sufficiently late \(h_n=1\) steps, \(\delta_n\in d\mathbb Z\), with upper bound \(d\); **if \(d\) is odd we can allow upper bound \(2d\)**. Taking \(d=1\) gives the unrestricted lower drift and upper bound \(2\).

Suppose again that (8) holds. For every sufficiently large \(N\), \(v_N\) has a prime power divisor \(p^e>2^{N/2}\) with \(p\nmid 2d\). Indeed, use \(H'=\lceil 2^{N/2}\rceil\), which bounds all \(h_j\) up to \(N-1\) by (8). The last \(1+\omega(2d)\) terms up to \(a_N\), where \(\omega\) counts distinct prime divisors, all exceed \(\operatorname{lcm}(1,\ldots,H')\) by (9) and the lcm estimate. The prime-power argument in rule 1 gives that many distinct primes with powers exceeding \(H'\) in \(v_N\). Choose one not dividing \(2d\).

Fix such an \(N,p,e\). While \(p\) stays in the denominators, any consecutive run of \(h_n=1\) steps starting at numerator \(b\) can raise the numerator by at most \(2dp\) above \(b\). In fact the numerators stay in \(b\bmod d\). For the upper bound \(d\), choose a multiple of \(p\) in that class in \((b,b+dp]\); it cannot be hit or jumped over. For the upper bound \(2d\) with \(d\) odd, choose an **odd** multiple \(M\) of \(p\) in the class in \((b,b+2dp]\), possible by CRT. The only way to jump over \(M\) is from \(M-d\) to \(M+d\). This is impossible since \(M-d\) and the drift \(2d\) are both even, whereas \((u_n,\delta_n)=1\).

Take \(N\) large enough that \(w_n\le 3u_n/2\) from then on. Every \(h_n>1\) step contracts \(u_n\) by a factor at most \(3/4\). Consequently as long as \(p\) remains, all numerators are at most \(K=u_N+8dp\): the first run peaks below \(K\), and each contraction followed by a run peaks at most at \(3K/4+2dp\le K\).

In fact the exponent in \(v_n\) never drops below \(e\). At the first step making it do so, the numerator before the step is at most \(K\) by the preceding argument. The valuation fact would require \(h_n\ge p^{e+1}\), whereas
\[
h_n\le w_n\le 3K/2 <p^{e+1}.
\]
The strict inequality holds for sufficiently large \(N\) since \(p^e>2^{N/2}\), \(u_N=o(2^{N/2})\), and \(d\) is fixed. Thus the bound \(u_n\le K\) lasts forever, contradicting (8).

The gap for arbitrary bounded drift is that a jump of size \(3\), unlike one of size \(2\), can skip an odd multiple of the protected prime without violating coprimality. The multi-prime obstruction (10) replaces that single forbidden value by a whole forbidden interval, but with unbounded \(h_n\) the primes may be lost before the interval is reached. Conversely, with \(h_n=1\) alone the primes persist but the upward jumps need not be bounded. Neither case is ruled out here in general.

ASTRA_DONE exit=0 seconds=1282
