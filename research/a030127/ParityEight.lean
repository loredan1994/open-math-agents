import ParityCriterion
import ParityNormalize

/-!
# First numerator at orders 16k, modulo eight

Mathematical derivation for Paul D. Hanna's OEIS A030127. The unweighted
initial block and its geometric differences appear in Hernandez Juan,
*A Note on Somos Sequences*, section 2.1. The binary-index calculation
below starts from that recurrence. The checked declarations ParityNormalize.normalized and ParityCriterion.half_sum
formalize the block and its binary-digit evaluation. ParityCriterion.half_sum_family
specializes the calculation to the family n=112·2^r.

Take n=16k, h=n/2=8k, q=h/2-1=4k-1 (k≥2). Let Q be the numerator at
2n. Then
    Q/4 = bitLength(q)+popcount(q) (mod 2).
In particular n=112·2^r, r≥0, always fails at exactly 2n since q=27 at
r=0, and doubling k replaces q by 2q+1, raising both bit counts by one.

**Block differences.** Put A=h-1 and c_t=S(n+t)-1 for 0≤t<n. On expanding
the defining sum with all earlier factors written as 1+c, we have
    c_t=A+sum_{i<t} c_i+g_t.
Here g_t=0 for t<h; g_{h+s}=c_s + A sum_{i=0}^s 2^i c_{2s-i}
for 0≤s<h. Indeed the two intervals of positive-block indices in the two
factors cover [0,t) and overlap precisely at s when t≥h (one linear term
is counted twice). Both factors have nonnegative indices in exactly those
pairs with one index i∈[0,s] and other index 2s-i. As c_i=A·2^i for i<h,
this is the claimed quadratic correction. In particular g_h=A+A²=Ah.

For t≥1 c_t is even by the single-defect parity lemma. Set u_t=c_t/2 in
Z/4, with virtual u_t=0 for t≤0 (c_0 itself is odd). We use u_1=-1,
u_2=-2 and u_3=...=u_h=0. Extend the following G by zero for s≤0.
For 0<s<h, the correction g_{h+s}/2 in Z/4 is
    G_s=u_s-u_{2s}-2u_{2s-1}.
(The quadratic expansion terms i≥2 vanish; if s=1 both retained terms
are present.) Since g_h is divisible by 8, G_0=0. By summing the linear
prefix recurrence or by induction,
    u_{h+s}=G_s+G_{s-1}+2G_{s-2}  (0≤s<h).
For example in the general solution an impulse g_j contributes g_j at t=j
and 2^{t-j-1}g_j at t>j.

**The binary indices.** Write W(d)=u_{n-2d} in Z/4 and
V(j)=u_{n-2j-1} in Z/2, using the virtual convention above. For
1≤d≤q, the displayed recurrence gives
    W(d)+W(2d)+W(2d+1)
      = [d=q] + 2(V(2d)+V(2d+1)+W(2d+2))  (mod 4).             (1)
Indeed s=h-2d is even and positive. The low-index source
u_s+u_{s-1}+2u_{s-2} equals 1 at s=2 and zero for all other even s≥2.
Outside this range the only nonzero W(d), d>q, is W(h-1)=u_2=2.
Reducing (1) modulo 2, W(d) is the indicator that d is a binary prefix of q.
This follows either by descending induction or by summing the binary tree:
the only source is q and every positive integer has a unique chain to 1.
Similarly, for 1≤j≤h−1,
    V(j)=W(2j+1)+W(2j+2)+[j=q]+[j=h−1]  (mod 2).              (2)
For s=h-2j-1≥1, (2) follows from G_s+G_{s-1} modulo two. The low-index
source u_s+u_{s-1} is nonzero exactly at s=1, i.e. j=q. For s<0 use the
initial u values: the only nonzero odd index is 1, attained at j=h−1.

**Summing (1).** Let D=floor(log2(q)), let P be the positive binary prefixes
of q, and put E=sum_{d=1}^q (V(2d)+V(2d+1)+W(2d+2)) in Z/2. With
alternating signs by tree depth, all interior W terms cancel. The single
boundary value 2 at h−1 contributes 2 regardless of sign, so
    W(1)=(-1)^D+2+2E  (mod 4).
Equation (2) summed over j=2..h−1 contains two exceptional source
indices q and h−1; they cancel. Its W terms cover each index ≥5 up to
2h once, accounting for every prefix there. The W(2d+2) terms add the
even prefixes ≥4 once again. Consequently
    E = #{odd prefixes ≥5} + [4∈P]  (mod 2).

**The numerator.** The products in Q are (1+2u_j)(1+2u_{n-j}), j=1..h.
The linear terms cover the entire range [1,n), with the duplicate at h
having u_h=0. In the cross term only j=1 has u_j odd. Thus
    Q/2 = sum_{t=1}^{n-1} u_t+2u_{n-1}  (mod 4).
The geometric part of the sum is -1-2=1 (mod 4). All interior G
coefficients in the sum vanish (1+1+2=0). Only G_{h-1}+2G_{h-2}
survives. Substituting their expressions and u_{n-1} modulo 2 gives
    Q/2 = 1+W(1)-2V(1)  (mod 4).
In (2) at j=1, V(1)=[3∈P]+[4∈P]. Hence E+V(1) counts the odd
non-leading prefixes, i.e. popcount(q)-1. Combining the formulas proves
    Q/2 = 1+(-1)^D+2+2(popcount(q)-1)  (mod 4),
which is exactly the claimed parity of Q/4. Since h is a multiple of 8,
whenever this parity is odd, Q/h is nonintegral. All earlier terms are
integers by HannaSomos.Common.integral_before.
-/
