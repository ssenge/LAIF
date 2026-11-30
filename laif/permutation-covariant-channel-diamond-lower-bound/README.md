# Learning permutation-covariant channels in diamond distance

30 Nov 2026

## Result

A channel on k qudits (local dimension d) is permutation-covariant if it commutes with every permutation of the k
subsystems, acting in the same way on input and output [1, Eq. (121)]. Such a channel is learned from n uses
(queries) of it, possibly adaptively and with an ancilla, and the estimate must lie within diamond distance delta of the
unknown channel with probability at least 2/3. We write d_dia = (1/2)||.||_dia.

| Task | Previous best bound | This folder |
|---|---|---|
| Permutation-covariant channels on k qudits, diamond distance delta, fixed d | O_d(k^{d^4-1}/delta^2) [1, Thm 10]; Omega_d(k^{d^4-1}/delta^{1/4}) [1, Cor 14] and Omega_d(k^{d^4-d^2}/delta^2), implied by the Choi trace distance bound [1, Thm 15] | Omega_d(k^{d^4-1}/delta^2), so Theta_d(k^{d^4-1}/delta^2) |

The optimal delta-dependence in diamond distance is asked in [1]. To our knowledge the matching lower bound is new.

**Theorem 1.** Fix d >= 2. There are k_0(d) and absolute constants delta_0, c > 0 such that for all k >= k_0(d) and
0 < delta <= delta_0, every procedure that learns permutation-covariant channels on k qudits to diamond distance delta
with success probability at least 2/3 uses

  n >= c * C(k + d^4 - 1, d^4 - 1) / delta^2  =  Omega_d(k^{d^4 - 1} / delta^2)

queries. Here C(k + d^4 - 1, d^4 - 1) is the dimension of the space of S_k-invariant operators on
((C^d)^{(x)k})^{(x)2}, the number of real parameters of the class up to lower-order terms. The bound holds even with
access to an isometric dilation of the channel. The constants are not optimized (delta_0 = 1/1000 and c of order
1e-21 suffice).

**Non-vacuity.** For every d >= 2 and k >= k_0(d) the hard channels below are permutation-covariant channels
on k qudits with pairwise diamond distance at least 2 delta, so the class contains an explicit family on which the
bound applies; for G trivial the discrimination bound of Proposition 2 reduces to the bound of [2, Thm 3.2].

## Proof

The proof combines a symmetric version of the discrimination bound of [2] with an explicit well-separated family of
covariant channels.

**Proposition 2 (covariant discrimination bound).** Let G be a compact group with unitary representations on H_A,
H_B and H_E, and let V0, Delta: H_A -> H_B (x) H_E be G-covariant isometries with V0^dag Delta = 0. Let G' be a compact
group of unitaries on (im V0)^perp that commute with G, extended by the identity on im V0, and put
m = dim span{U Delta : U in G'} >= 2. Let N be a set of distinct isometries V_U = sqrt(1 - eps^2) V0 + eps U Delta,
U in G', with |N| >= e^{Cm}. If n queries to the unknown V in N (adaptive, with ancilla) identify it with
probability at least 2/3, then n >= c' m / eps^2, where c' = min(1/(2e^4), C^2/32) as soon as
2 ln m + ln(9/2) <= Cm/2.

*Proof.* The proof of [2, Thm 3.2] goes through with Haar measure on G' in place of the full unitary group on the
complement and with m in place of d_1 d_2. The n-fold Choi state of V_U is
sum_i sqrt(C(n,i)) (1 - eps^2)^{(n-i)/2} eps^i U^{(x)n} |gamma_i>, since U fixes the Choi vector of V0. The comb
property of each |gamma_i><gamma_i| [2, Lemma 3.3] uses only V0^dag Delta = 0 and the isometry conditions, so it holds
for every pair (V0, U Delta), and so does that of the G'-twirls Gamma_i. The support of gamma_i lies in the
G'-invariant space H_i spanned by the symmetrized tensors with i factors from span{U Delta}, of dimension at most
C(m + i - 1, i); [2, Lemma 3.5] holds for every compact group, so <gamma_i|Gamma_i^{-1}|gamma_i> <= C(m + i - 1, i).
The weights of [2, Lemma 3.4], with m in place of d_1 d_2, give success probability at most
e^{-Cm} * 3 m^2 exp(sqrt(8 n eps^2 m)) for n <= m/(2e^4 eps^2), and the bound follows. Each V_U is a G-covariant
isometry, so its channel Tr_E V_U . V_U^dag is G-covariant. One use of the channel is one use of V_U with E discarded,
so the bound also holds for queries to the channel.

**Construction.** Let A = B = (C^d)^{(x)k} = sum_lambda P_lambda (x) Q_lambda (Schur-Weyl duality: P_lambda the Specht
module of dimension d_lambda, Q_lambda of dimension q_lambda). Split each Q_mu into orthogonal subspaces Q^0_mu, Q^1_mu
of dimension floor(q_mu/2), and put W_i = sum_mu P_mu (x) Q^i_mu, so W_0 and W_1 are orthogonal, S_k-invariant and
isomorphic. Let p_nu be the multiplicity of the irrep nu of S_k in W_1 (x) A^*, P_{lambda nu} the multiplicity of
P_lambda in W_1 (x) P_nu, and m_{lambda nu} = q_lambda P_{lambda nu} p_nu, so that m = sum_{lambda,nu} m_{lambda nu}
= sum_nu p_nu^2. The environment is E = sum_nu P_nu (x) C^{p_nu}. With beta_nu = p_nu^2/m,
pi_{lambda nu} = m_{lambda nu}/m, w_lambda = sum_nu pi_{lambda nu} and b_{lambda nu} = pi_{lambda nu}/w_lambda:

- V0: A -> W_0 (x) E is defined through its action on the test input sigma = sum_lambda w_lambda Pi_lambda/(d_lambda q_lambda):
  the purified output is sum_nu sqrt(beta_nu) |Omega_nu>, with |Omega_nu> the invariant maximally entangled vector
  between E_nu = P_nu (x) C^{p_nu} and the nu-isotypic part of W_0 (x) A^*.
- The family: on the sector P_lambda (x) Q_lambda, U Delta = sum_nu sqrt(b_{lambda nu}) J_{lambda nu} (I (x) t_{lambda nu}),
  where J_{lambda nu} embeds P_lambda (x) M_{lambda nu} into W_1 (x) E_nu, M_{lambda nu} = Hom_{S_k}(P_lambda, W_1 (x) E_nu),
  and the t_{lambda nu}: Q_lambda -> M_{lambda nu} are isometries. G' is the product of the unitary groups U(M_{lambda nu}).

**Lemma 3.** V0 and every U Delta are S_k-covariant isometries with orthogonal images, G' fixes im V0 and commutes
with S_k, and span{U Delta} has dimension m.

**Lemma 4 (separation formula).** For two members T, T' of the family and the test input
psi = (sqrt(sigma) (x) I)|Omega>,
  d_dia(E_T, E_T') >= eps sqrt(1 - eps^2) f(T, T'),   f = sum_nu sqrt(beta_nu/p_nu) ||Y_nu||_1,
where Y_nu stacks the reshaped differences sqrt(pi_{lambda nu}/q_lambda) (t_{lambda nu} - t'_{lambda nu}) over lambda
into a p_nu x p_nu matrix. The (W_0, W_1) block of the output carries eps sqrt(1 - eps^2) times the cross term, and the
dimensions d_lambda, d_nu cancel after realignment (Schur's lemma). Every entry of every Y_nu has the same scale 1/m,
since pi_{lambda nu}/(q_lambda P_{lambda nu} p_nu) = 1/m.

**Lemma 5 (random pairs).** For independent Haar-random T, T', E f >= 1/108 and P(f < 1/216) <= exp(-m/(24 * 216^2)).
f is sqrt(2/m)-Lipschitz for the metric sum_b N_b ||.||_HS,b^2 on the product of unitary groups U(N_b), which satisfies
a log-Sobolev inequality with constant 6 [3, Thm 15 and Cor 17]. The mean bound uses
||Y||_1 >= ||Y||_2^2/||Y||_op, E||Y_nu||_2^2 = 2 beta_nu and a net bound E||Y_nu||_op <= 54 sqrt(p_nu/m).

**Theorem 6 (separated family).** For eps in (0, 1/2] there are at least exp(m/(48 * 216^2)) - 1 members with pairwise
d_dia >= eps/250 (union bound over pairs).

**Lemma 7 (dimension).** m >= D/18 for k >= k_0(d), where D = C(k + d^4 - 1, d^4 - 1) = sum_nu f_nu^2 and f_nu is the
multiplicity of nu in B (x) A^* = (C^{d^2})^{(x)k}: floor(q/2) >= q/3 unless q = 1, which happens only for the
rectangular shape, whose contribution is O_d(k^{d^4 - d}).

*Proof of Theorem 1.* Put eps = 500 delta. An estimate within delta identifies the member of the family of Theorem 6
(nearest neighbour), and Proposition 2 with C = 1/(48 * 216^2) and Lemma 7 give the bound. Here k_0(d) is chosen so
that m >= D/18 and 2 ln m + ln(9/2) <= Cm/2 (which holds for m >= 1.8e8); for example, d = 2 and k = 20 satisfy both.

## Scope

- Claim with a written proof. Tight in k and delta for fixed d, k >= k_0(d) and delta <= 1/1000; the constants are far
  from optimal.
- The scripts check Lemmas 3 and 4 to 1e-7 for d = 2, k <= 4 and d = 3, k <= 3, and show f between 1.1 and 1.7 there,
  far above the 1/216 used in the proof.
- Not formalized in Lean.

## Scripts

- `sim/family_check.py`: builds the family for d = 2, k = 2, 3 and asserts isometry, covariance, orthogonality, the
  span dimension and the separation formula on random pairs.
- `sim/family_check_general.py d k [seed]`: the same for general d and k (tested for d = 2, k <= 4 and d = 3, k <= 3,
  with random splits Q^0, Q^1), plus the counts m = sum p_nu^2, D = sum f_nu^2 and the inequalities of Lemma 7.

## References

1. S. Yoshida, K. Okigami, P. M. Posta, D. Grinko. Optimal learning of covariant quantum states and channels. arXiv:2609.39280 (2026).
2. K. Chen, Z. Zhang, N. Yu. Optimal lower bound for quantum channel tomography in away-from-boundary regime. arXiv:2601.10683 (2026).
3. E. Meckes, M. Meckes. Spectral measures of powers of random matrices. arXiv:1210.2681 (2013).

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
