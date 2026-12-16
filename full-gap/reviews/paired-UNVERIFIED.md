> **UNFINISHED · UNVERIFIED · no reliance on this proposed test.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

> **UNFINISHED AND UNVERIFIED.** Preserved at the stopping point. Treat all claims below as provisional. No proof is supplied.

# A further sufficient test for the paired cross term

Independent addition to the [review](paired-partial.md). This is a deduction using [Sawin, Theorem 1.7, pp. 5–6](https://arxiv.org/pdf/2102.09730v2#page=5), with both representations on the two factors trivial. I checked the theorem and its definitions at that source. This test concerns the paired scalar in [the frozen note](../notes/paired.md). It does not require a new result on short inverse sums. The consequence is a larger permissible pair of lower cutoffs in the surviving convolution. The sign correlation on that convolution remains open.

## Statement

Use exactly the setting and brackets of §1 of the review, including $q=729$, $z=\lceil n^{4/5}\rceil$, $\sigma=10^{-6}$, $.599n<r,s<.864n$ in either order, $a=n-r,b=n-s$, $\ell=a+2U,m=b+2V\le .6n$ (both bounded by $.6n$), and integer $U,V\ge .04n$. Set $\gamma=\sigma/2$ and
\[
 T_*=m+\gamma n,\qquad X_*=a-\gamma n,\qquad Y_*=r-2U-\gamma n.
\]
These are real bounds on degrees. Fix $u,v>1/27$ and $\eta>0$, independent of $n$. Put $P=u+v+2uv$. In place of (39) it suffices to have
\[
 X_*+Y_*\ge T_*,\qquad
 T_*\log(27P)-X_*\log(27u)-Y_*\log(27v)\ \le -\eta n\log729. \tag{A}
\]
One may also swap $(a,r,U)$ with $(b,s,V)$ and negate the shift. Then for every fixed $D>0$,
\[
 [M_U,M_V]=O_{q,D,u,v,\eta}(n^{-D}),\qquad
 [\mu,\mu]=[L_U,L_V]+O_{q,D,u,v,\eta}(n^{-D}).
\]
The second conclusion uses paired (38) and its swap. Uniform finite menus of tests can be used in (43). Impose both inequalities in (A). The box alone can allow $n-2U-m<0$.
