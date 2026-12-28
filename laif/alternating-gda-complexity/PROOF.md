# Alternating gradient descent-ascent: iteration complexity with exponent 5/4

Status marks: [proved], [sketched], [conjectured]. Exact check of the algebra: sim/check_identity.py; numerical sanity check: sim/check_traj.py.
They test 300 exact random instances of (I1), (I2), (R1)-(R6), and 300 random non-quadratic functions with 400 steps each for (1), (5), the contraction and the bound on V_0 in floating point.
Lower bound (sections 10 to 14): sim/cond8.py (condition (8), exact for N = 6, interval arithmetic for N = 7 to 25 and 40), sim/cycle.py (the cycles, floating point), sim/cases.py (the case split).
The proofs do not depend on the floating-point checks.

## 1. Model
f : R^m x R^n -> R is differentiable, with partial gradients g_x = grad_x f, g_y = grad_y f. Constants 0 < mu_x <= L_x, 0 < mu_y <= L_y, L_xy >= 0.
For all x, x', y, y':
- (A1) f(.,y) - (mu_x/2)|.|^2 is convex and -f(x,.) - (mu_y/2)|.|^2 is convex;
- (A2) |g_x(x,y)-g_x(x',y)| <= L_x|x-x'| and |g_y(x,y)-g_y(x,y')| <= L_y|y-y'|;
- (A3) |g_x(x,y)-g_x(x,y')| <= L_xy|y-y'| and |g_y(x,y)-g_y(x',y)| <= L_xy|x-x'|.

Condition numbers: k_x = L_x/mu_x, k_y = L_y/mu_y, k_xy = L_xy/sqrt(mu_x mu_y), k_m = max(k_x,k_y) >= 1.
Compared with 2402.10475 (Def. 2.1-2.5) only twice differentiability is dropped, so the class here contains theirs.

Algorithm (constant steps a, b > 0, arbitrary start):  x_{k+1} = x_k - a g_x(x_k,y_k),   y_{k+1} = y_k + b g_y(x_{k+1},y_k).

Saddle point. Adding the four strong convexity / concavity inequalities at z=(x,y), z'=(x',y') gives, for F = (g_x,-g_y),
<F(z)-F(z'),z-z'> >= mu_x|x-x'|^2 + mu_y|y-y'|^2. F is Lipschitz and strongly monotone, so z -> z - tF(z) is a contraction for small t > 0
and F has exactly one zero (x*,y*); by (A1) it is the unique saddle point. Shift coordinates and subtract a constant:
from now on (x*,y*) = (0,0), f(0,0) = 0, grad f(0,0) = 0.

## 2. Theorem [proved]
Let   a L_x <= 1/4,   b L_y <= 1/4,   ab L_xy^2 <= min{ 1/16, 1/sqrt(8 k_x), 1/sqrt(8 k_y) },   r = min(a mu_x, b mu_y).    (S)
With N_k = |x_k|^2/a + |y_k|^2/b, for every k >= 0:      N_k <= (10/3) (1 - r/6)^k N_0.

Corollary [proved]. Take a = t/mu_x, b = t/mu_y with t = min{ 1/(4k_x), 1/(4k_y), 1/(4k_xy), 1/(k_xy (8k_m)^{1/4}) } (drop the terms with k_xy if L_xy=0).
Then mu_x|x_k|^2+mu_y|y_k|^2 <= (10/3)(1-t/6)^k (mu_x|x_0|^2+mu_y|y_0|^2) and 1/t <= 4(k_x+k_y) + 6 k_xy k_m^{1/4}. Hence
      O( ( k_x + k_y + k_xy (k_x+k_y)^{1/4} ) log(1/eps) )   iterations suffice
to reduce mu_x|x|^2+mu_y|y|^2 by the factor eps. For |x|^2+|y|^2 replace log(1/eps) by log(1/eps) + log(max(mu_x,mu_y)/min(mu_x,mu_y)); see section 17.
If all three Lipschitz constants equal L and mu_x = mu_y = mu, k = L/mu, this is O(k^{5/4} log(1/eps)).
Proof. a L_x = t k_x <= 1/4, b L_y = t k_y <= 1/4, ab L_xy^2 = t^2 k_xy^2 <= min{1/16, 1/sqrt(8 k_m)}, so (S) holds, and r = t.
1/t is at most the sum of the four reciprocals, 4k_x+4k_y+(4+8^{1/4} k_m^{1/4})k_xy, and 4+8^{1/4}k_m^{1/4} <= 6 k_m^{1/4} because k_m >= 1, 8^{1/4} < 2. QED

Comparison. Previous proved bound: k_x + k_y + k_xy(sqrt k_x + sqrt k_y), 2402.10475 Theorem 4.1 / Corollary 4.2 (k^{3/2} for equal constants).
For bilinear coupling f(x)+x'By-g(y) a global O(k) rate is reported in 2102.09468 (Sec. 5, numerically solved SDP); the coupling here is general.
Numerical fits without proof: k^{1.385} (same paper, App. H) and k^{1.26} (2603.17053, Sec. 5.1).
Conjecture 8.1 of 2402.10475 asks for a function on which, for all constant steps, Alt-GDA needs k_x+k_y+k_xy(k_x+k_y)^p, p in (0,1/2):
the corollary excludes every p > 1/4 (take k_x = k_y = k_xy = k large). For 0 < p <= 1/4 see Corollary 3 in section 10.

## 3. Bregman distances
For fixed y: X_y(p;q) = f(p,y) - f(q,y) - <g_x(q,y), p-q>.  For fixed x: Y_x(p;q) = -f(x,p) + f(x,q) + <g_y(x,q), p-q>.
These are the Bregman distances of the convex functions f(.,y) (gradient L_x-Lipschitz) and -f(x,.) (gradient L_y-Lipschitz). Standard facts:
- (B1) 0 <= X_y(p;q) <= (L_x/2)|p-q|^2;
- (B2) X_y(p;q) + X_y(q;p) = <g_x(p,y)-g_x(q,y), p-q>;
- (B3) |g_x(p,y)-g_x(q,y)|^2 <= 2 L_x X_y(p;q), and also <= 2 L_x X_y(q;p); hence |g_x(p,y)-g_x(q,y)|^2 <= L_x <g_x(p,y)-g_x(q,y), p-q>;
and the same for Y_x with L_y and -g_y: Y_x(p;q)+Y_x(q;p) = -<g_y(x,p)-g_y(x,q), p-q>.
(B3 is the co-coercivity inequality for convex functions with Lipschitz gradient: minimise h(z)-<h'(q),z>, whose minimiser is q, by one gradient step from p.)

Notation at step k:  v_k = x_{k+1}-x_k = -a g_x(x_k,y_k),   u_k = y_{k+1}-y_k = b g_y(x_{k+1},y_k);
E^x_k = X_{y_k}(x_{k+1};x_k),  E^y_k = Y_{x_{k+1}}(y_{k+1};y_k),  D^x_k = X_{y_k}(0;x_k),  D^y_k = Y_{x_{k+1}}(0;y_k),  G_k = f(x_{k+1},0)-f(0,y_k).

## 4. First identity [proved]
Phi_k = |x_k|^2/(2a) + |y_k|^2/(2b) - f(x_k,y_k)/2.
(I1)   Phi_{k+1} - Phi_k = (E^x_k + E^y_k)/2 - D^x_k - D^y_k - G_k.
Proof. Write g = g_x(x_k,y_k), h = g_y(x_{k+1},y_k).
(|x_{k+1}|^2-|x_k|^2)/(2a) = -<g,x_k> + (a/2)|g|^2, and D^x_k = f(0,y_k)-f(x_k,y_k)+<g,x_k>, so -<g,x_k> = f(0,y_k)-f(x_k,y_k)-D^x_k.
(|y_{k+1}|^2-|y_k|^2)/(2b) = <h,y_k> + (b/2)|h|^2, and D^y_k = -f(x_{k+1},0)+f(x_{k+1},y_k)-<h,y_k>, so <h,y_k> = f(x_{k+1},y_k)-f(x_{k+1},0)-D^y_k.
By definition E^x_k = f(x_{k+1},y_k)-f(x_k,y_k)+a|g|^2 and E^y_k = -f(x_{k+1},y_{k+1})+f(x_{k+1},y_k)+b|h|^2, so
a|g|^2 + b|h|^2 = E^x_k + E^y_k - 2f(x_{k+1},y_k) + f(x_k,y_k) + f(x_{k+1},y_{k+1}).
Sum: [f(x_{k+1},y_k)-f(x_k,y_k)] - G_k - D^x_k - D^y_k + (E^x_k+E^y_k)/2 - f(x_{k+1},y_k) + f(x_k,y_k)/2 + f(x_{k+1},y_{k+1})/2.
Subtracting [f(x_{k+1},y_{k+1})-f(x_k,y_k)]/2 leaves (I1). QED

## 5. Second identity [proved]
Let M_k = f(x_{k+1},y_{k+1})-f(x_k,y_{k+1})-f(x_{k+1},y_k)+f(x_k,y_k) and W_k = |v_k|^2/a + |u_k|^2/b - M_k - E^x_k - E^y_k. Put
p = g_x(x_{k+1},y_k)-g_x(x_k,y_k),          c = g_x(x_{k+1},y_{k+1})-g_x(x_{k+1},y_k),
q = g_y(x_{k+1},y_{k+1})-g_y(x_{k+1},y_k),   d = g_y(x_{k+2},y_{k+1})-g_y(x_{k+1},y_{k+1}).
(I2)   W_{k+1} - W_k = -E^x_k - E^y_k - R_k + a<p,p+c> + b<q,q+d>,   where
R_k = X_{y_k}(x_k;x_{k+1}) + X_{y_{k+1}}(x_k;x_{k+1}) + X_{y_k}(x_{k+2};x_{k+1}) + Y_{x_{k+1}}(y_k;y_{k+1}) + Y_{x_{k+2}}(y_k;y_{k+1}) + Y_{x_{k+1}}(y_{k+2};y_{k+1}) >= 0.
Proof. By definition v_{k+1} = v_k - a(p+c) and u_{k+1} = u_k + b(q+d). Hence
(|v_{k+1}|^2-|v_k|^2)/a = -<p+c,v_k+v_{k+1}> = -2<p,v_k> + a<p,p+c> - <c,v_k> - <c,v_{k+1}>,
(|u_{k+1}|^2-|u_k|^2)/b =  <q+d,u_k+u_{k+1}> =  2<q,u_k> + b<q,q+d> + <d,u_k> + <d,u_{k+1}>.
Let N = f(x_{k+2},y_{k+1})-f(x_{k+1},y_{k+1})-f(x_{k+2},y_k)+f(x_{k+1},y_k). The definitions of X and Y, applied twice each, give
(R1) <c,v_k>     = M_k + X_{y_{k+1}}(x_k;x_{k+1}) - X_{y_k}(x_k;x_{k+1})      [base x_{k+1}: <g_x(x_{k+1},y),v_k> = f(x_{k+1},y)-f(x_k,y)+X_y(x_k;x_{k+1})]
(R2) <c,v_{k+1}> = N - X_{y_{k+1}}(x_{k+2};x_{k+1}) + X_{y_k}(x_{k+2};x_{k+1})  [<g_x(x_{k+1},y),v_{k+1}> = f(x_{k+2},y)-f(x_{k+1},y)-X_y(x_{k+2};x_{k+1})]
(R3) <d,u_k>     = N - Y_{x_{k+2}}(y_k;y_{k+1}) + Y_{x_{k+1}}(y_k;y_{k+1})      [<g_y(x,y_{k+1}),u_k> = f(x,y_{k+1})-f(x,y_k)-Y_x(y_k;y_{k+1})]
(R4) <d,u_{k+1}> = M_{k+1} + Y_{x_{k+2}}(y_{k+2};y_{k+1}) - Y_{x_{k+1}}(y_{k+2};y_{k+1})  [<g_y(x,y_{k+1}),u_{k+1}> = f(x,y_{k+2})-f(x,y_{k+1})+Y_x(y_{k+2};y_{k+1})]
(R5) <p,v_k> = E^x_k + X_{y_k}(x_k;x_{k+1}),     (R6) <q,u_k> = -E^y_k - Y_{x_{k+1}}(y_k;y_{k+1})     [by (B2)].
Note E^x_{k+1} = X_{y_{k+1}}(x_{k+2};x_{k+1}) and E^y_{k+1} = Y_{x_{k+2}}(y_{k+2};y_{k+1}). Insert everything: N cancels, and
|v_{k+1}|^2/a + |u_{k+1}|^2/b - |v_k|^2/a - |u_k|^2/b
 = (M_{k+1}-M_k) + (E^x_{k+1}-E^x_k) + (E^y_{k+1}-E^y_k) - E^x_k - E^y_k - R_k + a<p,p+c> + b<q,q+d>.
Moving the three differences to the left is (I2). QED

## 6. One-step inequality [proved]
Let C = b^2 L_y L_xy^2 and V_k = Phi_k + W_k - C|v_k|^2. Under (S):
(1)   V_{k+1} - V_k <= -(63/64)(D^x_k + D^y_k) - (mu_x/4)|x_{k+1}|^2 - (mu_y/4)|y_k|^2.
Proof. Let S^x = <p,v_k> = E^x_k + X_{y_k}(x_k;x_{k+1}) >= 0. By (B3) |p|^2 <= L_x S^x; by (A3) |c| <= L_xy|u_k|. So
a<p,p+c> <= a|p|^2 + |p|^2/(4L_x) + a^2 L_x|c|^2 <= (a L_x + 1/4) S^x + a^2 L_x L_xy^2|u_k|^2 <= S^x/2 + a^2 L_x L_xy^2|u_k|^2.
In the same way, with S^y = -<q,u_k> = E^y_k + Y_{x_{k+1}}(y_k;y_{k+1}) and |d| <= L_xy|v_{k+1}|:  b<q,q+d> <= S^y/2 + C|v_{k+1}|^2.
R_k contains X_{y_k}(x_k;x_{k+1}) and Y_{x_{k+1}}(y_k;y_{k+1}), so (I2) gives
W_{k+1} - W_k <= -(E^x_k+E^y_k)/2 + a^2 L_x L_xy^2|u_k|^2 + C|v_{k+1}|^2.
Add (I1): the terms (E^x_k+E^y_k)/2 cancel. The term C|v_{k+1}|^2 cancels against -C|v_{k+1}|^2 in V_{k+1}. Therefore
(2)   V_{k+1} - V_k <= -D^x_k - D^y_k - G_k + a^2 L_x L_xy^2|u_k|^2 + C|v_k|^2.
Since g_x(0,0)=0 and g_y(0,0)=0, (B3) and (A3) give
(3)   |v_k|^2 <= 2a^2|g_x(x_k,y_k)-g_x(0,y_k)|^2 + 2a^2|g_x(0,y_k)|^2 <= 4a^2 L_x D^x_k + 2a^2 L_xy^2|y_k|^2,
(4)   |u_k|^2 <= 2b^2|g_y(x_{k+1},y_k)-g_y(x_{k+1},0)|^2 + 2b^2|g_y(x_{k+1},0)|^2 <= 4b^2 L_y D^y_k + 2b^2 L_xy^2|x_{k+1}|^2.
Hence C|v_k|^2 <= 4(aL_x)(bL_y)(abL_xy^2) D^x_k + 2L_y (abL_xy^2)^2|y_k|^2 <= D^x_k/64 + (mu_y/4)|y_k|^2, using (abL_xy^2)^2 <= 1/(8k_y),
and a^2 L_x L_xy^2|u_k|^2 <= 4(aL_x)(bL_y)(abL_xy^2) D^y_k + 2L_x (abL_xy^2)^2|x_{k+1}|^2 <= D^y_k/64 + (mu_x/4)|x_{k+1}|^2.
Finally G_k >= (mu_x/2)|x_{k+1}|^2 + (mu_y/2)|y_k|^2 by (A1), f(0,0)=0 and grad f(0,0)=0. Insert in (2). QED

## 7. V_k is comparable to N_k [proved]
Bounds on f. Concavity in y: f(x,y) <= f(x,0) + <g_y(x,0),y> <= (L_x/2)|x|^2 + L_xy|x||y|. Convexity in x: f(x,y) >= f(0,y) + <g_x(0,y),x> >= -(L_y/2)|y|^2 - L_xy|x||y|.
By (S) sqrt(ab)L_xy <= 1/4, so L_xy|x||y| <= (sqrt(ab)L_xy/2)(|x|^2/a+|y|^2/b) <= (1/8)(|x|^2/a+|y|^2/b). Together with aL_x, bL_y <= 1/4:
-(1/16)|x_k|^2/a - N_k/16 <= -f(x_k,y_k)/2 <= (1/16)|y_k|^2/b + N_k/16.
Bound on M_k. M_k = int_0^1 <g_x(x_k+s v_k,y_{k+1})-g_x(x_k+s v_k,y_k), v_k> ds, so |M_k| <= L_xy|v_k||u_k| <= (1/8)(|v_k|^2/a+|u_k|^2/b).
By (B1) 0 <= E^x_k <= (aL_x/2)|v_k|^2/a <= (1/8)|v_k|^2/a and 0 <= E^y_k <= (1/8)|u_k|^2/b. Also aC = (bL_y)(abL_xy^2) <= 1/64.
Lower bound: V_k >= (1/2-1/16-1/16)N_k + (1-1/8-1/8-1/64)|v_k|^2/a + (1-1/8-1/8)|u_k|^2/b >= (3/8) N_k.                                   (5)
Upper bound: V_k <= (9/16)|x_k|^2/a + (5/8)|y_k|^2/b + (9/8)(|v_k|^2/a+|u_k|^2/b).                                                        (6)

## 8. End of the proof of the theorem [proved]
Contraction. |x_k|^2 <= 2|x_{k+1}|^2 + 2|v_k|^2, so (6) gives V_k <= (9/8)|x_{k+1}|^2/a + (5/8)|y_k|^2/b + (9/4)|v_k|^2/a + (9/8)|u_k|^2/b.
By (3), (4), (S): |v_k|^2/a <= D^x_k + (1/8)|y_k|^2/b and |u_k|^2/b <= D^y_k + (1/8)|x_{k+1}|^2/a. Therefore
V_k <= (9/4)(D^x_k+D^y_k) + (9/8+9/64)|x_{k+1}|^2/a + (5/8+9/32)|y_k|^2/b <= (9/4)(D^x_k+D^y_k) + (81/64)(|x_{k+1}|^2/a + |y_k|^2/b).
The decrease in (1) is at least (63/64)(D^x_k+D^y_k) + (r/4)(|x_{k+1}|^2/a+|y_k|^2/b). It is at least (r/6)V_k, because
(r/6)(9/4) <= 3/32 <= 63/64 (r <= aL_x <= 1/4) and (r/6)(81/64) = 27r/128 <= r/4. So V_{k+1} <= (1-r/6)V_k and V_k <= (1-r/6)^k V_0.
Start. |v_0|^2/a = a|g_x(x_0,y_0)|^2 <= 2(aL_x)^2|x_0|^2/a + 2(abL_xy^2)|y_0|^2/b <= N_0/8; |x_1|^2/a <= 2|x_0|^2/a + 2|v_0|^2/a <= (9/4)N_0;
|u_0|^2/b <= 2(bL_y)^2|y_0|^2/b + 2(abL_xy^2)|x_1|^2/a <= (1/8)(1+9/4)N_0 = (13/32)N_0. With (6): V_0 <= (5/8 + (9/8)(1/8+13/32))N_0 = (313/256)N_0 <= (5/4)N_0.
With (5): N_k <= (8/3)V_k <= (8/3)(5/4)(1-r/6)^k N_0 = (10/3)(1-r/6)^k N_0. QED

## 9. What is open
- Tightness of 5/4 [answered in section 10 for k_x = k_y <= k_xy]. Known lower bound used here for comparison: order k_x+k_y+k_xy from quadratics only (proof in section 17). The published numerical fit k^{1.26} (2603.17053) is
  for one family of certificates, so it is not a lower bound for the algorithm.
- The only terms of order larger than the dissipation are a<p,c> and b<q,d>; everything else in (I1)+(I2) has a sign. A better bound has to treat them.
- Constants are not optimised.

(Sections 10 to 15 were added later. They answer the first item of section 9: the exponent 5/4 is attained for equal constants.)

## 10. Lower bound: statement
Assume k_x, k_y >= 4 and L_xy > 0. Put k_* = min(k_x, k_y, k_xy) and   r* = min{ 2/k_x, 2/k_y, 12/(k_xy k_*^{1/4}) }  (so r* <= 1/2).

Theorem 2 [proved]. There are d, a non-quadratic C-infinity function f on R^d x R^d in the class (A1)-(A3) with the given five constants, with saddle point 0, a start z_0
and a number c > 0 such that FOR ALL constant steps a, b > 0 the iterates satisfy  |z_k| >= c (1-r*)^k  for all k >= 0.
More precisely: if min(a mu_x, b mu_y) > r*, then |z_k| >= c for all k, so Alt-GDA does not converge from z_0.
Consequently, for every choice of constant steps, reaching |z_k| <= eps needs at least  log(c/eps)/(1.4 r*)  iterations, and
      1/r* >= (1/16) ( k_x + k_y + k_xy min(k_x,k_y,k_xy)^{1/4} ).
(-log(1-r) <= 1.4 r for r <= 1/2. With R = 1/r* = max{k_x/2, k_y/2, k_xy k_*^{1/4}/12} the bracket is at most 2R+2R+12R.)

What c depends on. In the statement above f and z_0 are fixed before the steps, and c depends on all five constants without control (the number of summands of f comes from a compactness argument).
So this form is a statement for eps -> 0 with fixed constants; for a fixed eps and k -> infinity it says nothing. If the start may depend on the steps, the constant is universal:

Theorem 2' [proved]. For the same f (which does not depend on the steps) and for all a, b > 0 there is a start z_0 != 0 with  |z_k| >= (1/2)(1-r*)^k |z_0|  for all k >= 0.
Hence for every eps < 1/2 and every choice of constant steps, some start needs at least log(1/(2 eps))/(1.4 r*) iterations to reach |z_k| <= eps|z_0|.

When the new term matters. For k_x = k_y = k_xy = k the term k^{5/4}/12 exceeds the quadratic bound k/2 only for k > 1296. For smaller k Theorem 2 gives the quadratic order only.

Corollary 3 [proved]. Let 4 <= k_x = k_y = k <= k_xy (for example all Lipschitz constants equal and mu_x = mu_y). For fixed constants and eps -> 0:
 (i) the worst case over the class of the iteration complexity of Alt-GDA with the best constant steps is of exact order (k_x+k_y+k_xy(k_x+k_y)^{1/4}) log(1/eps), that is k^{5/4} log(1/eps) for
     equal constants. Upper bound: section 2. Lower bound: Theorem 2, with one f for all constant steps.
 (ii) in this range Conjecture 8.1 of 2402.10475 holds for every p in (0,1/4] and for no p > 1/4. So 1/4 is the largest exponent.
Proof of (ii). Let 0 < p <= 1/4 and k' = max(4, k^{4p}) <= k. Take the f of Theorem 2 for mu_x, mu_y, L_xy and the smaller constants k' mu_x, k' mu_y in place of L_x, L_y. It is in the given class,
because the class bounds the Lipschitz constants only from above. As k' <= k_xy, Theorem 2 gives the lower order k'+k_xy k'^{1/4} for all constant steps, and section 2 gives the same upper order for
the best steps. Here k^p <= k'^{1/4} <= sqrt(2) k^p and k' <= k_xy, so this is the order k_xy k^p; and k_x+k_y+k_xy(k_x+k_y)^p has the same order because k <= k_xy. All constants here are universal; f may depend on p.
f is C-infinity and not quadratic (summand f_3 in section 14), as the conjecture requires. For p > 1/4 no constant c0 > 0 works for all k:
section 2 bounds the best steps by a constant times k_xy k^{1/4} log(1/eps), which is below c0 k_xy (2k)^p log(1/eps) for large k. QED
For other ranges the conjecture is not settled here; see section 15.

Theorem 4 (attracting cycles) [proved]. Let a, b > 0 with aL_x <= 2, bL_y <= 2, t = sqrt(ab)L_xy <= 2, Lam = min(aL_x/2, bL_y/2, t). If
      max(a mu_x, b mu_y) <= (t/10)^4 Lam,                                                                                                   (7)
then there is a C-infinity f on R^2 x R^2 in the class for which Alt-GDA with steps a, b has a periodic orbit of some period N >= 6 that attracts an open set of starts.

## 11. Smooth convex-concave interpolation [proved]
Lemma 5. Let lam > 0 and let z_j = (x_j,y_j) (j = 1..J) be distinct points in R^m x R^n with numbers phi_j and vectors p_j in R^m, q_j in R^n. Suppose for all i != j
(8)   phi_j - phi_i - <p_i, x_j-x_i> - <q_j, y_j-y_i>  >  (lam/2)(|p_j-p_i|^2 + |q_j-q_i|^2).
Then there is a C-infinity function phi on R^m x R^n, convex in x and concave in y, with grad_x phi(z_j) = p_j, grad_y phi(z_j) = q_j, such that
 (i) grad_x phi(.,y) and grad_y phi(x,.) are (1/lam)-Lipschitz, grad_x phi(x,.) and grad_y phi(.,y) are (1/(2 lam))-Lipschitz;
 (ii) there is rho > 0 such that for |z-z_j| < rho:  grad_x phi(z) = p_j  and  grad_y phi(z) = q_j - (y-y_j)/lam.
Proof. Put w_j = y_j + lam q_j, l_j(x) = phi_j + <p_j,x-x_j> + (lam/2)(|p_j|^2+|q_j|^2), and for alpha in the simplex S of R^J
   Psi(alpha;x,y) = sum_j alpha_j l_j(x) - (lam/2)|sum_j alpha_j p_j|^2 - |y - sum_j alpha_j w_j|^2/(2 lam),     phi0(x,y) = max_{alpha in S} Psi(alpha;x,y).
Convexity/concavity: for fixed y, phi0 is a maximum of affine functions of x. Psi(.;x,.) is jointly concave in (alpha,y), so its partial maximum phi0(x,.) is concave.
Gradient: Psi(.;z) is concave in alpha and strictly concave as a function of (sum alpha_j p_j, sum alpha_j w_j), so these two sums have the same value, P(z) and W(z),
at all maximisers. By Danskin's theorem phi0 is differentiable with grad_x phi0 = P(z) and grad_y phi0 = Q(z) := (W(z)-y)/lam.
Lipschitz constants: let alpha, alpha' be maximisers at z, z', and write Dx = x'-x, DP = P(z')-P(z), and so on. First-order optimality at z in direction alpha'-alpha and
at z' in direction alpha-alpha' reads
   sum(alpha'_j-alpha_j) l_j(x) - lam<P,DP> + <y-W,DW>/lam <= 0,      -sum(alpha'_j-alpha_j) l_j(x') + lam<P',DP> - <y'-W',DW>/lam <= 0.
Add them: -<DP,Dx> + lam|DP|^2 + <DW-Dy,DW>/lam <= 0. Since DW = Dy + lam DQ, the last term is <DQ,Dy> + lam|DQ|^2. Hence
(9)   <DP,Dx> - <DQ,Dy> >= lam(|DP|^2+|DQ|^2).
Dy = 0 gives lam|DP|^2 <= |DP||Dx|, and lam|DQ|^2 <= |DP||Dx| - lam|DP|^2 <= |Dx|^2/(4 lam). Dx = 0 is symmetric. This is (i) for phi0.
Values at z_j: here y_j - w_j = -lam q_j, and the derivative of Psi(.;z_j) at the vertex e_j in direction e_i-e_j is
   l_i(x_j)-l_j(x_j) - lam<p_j,p_i-p_j> - <q_j,w_i-w_j> = -[ phi_j-phi_i-<p_i,x_j-x_i>-<q_j,y_j-y_i> - (lam/2)(|p_j-p_i|^2+|q_j-q_i|^2) ] < 0   by (8).
These are finitely many numbers which depend continuously on z, so they stay negative for |z-z_j| < 2rho with some rho > 0; as Psi is concave in alpha, e_j is then the only
maximiser. So P(z) = p_j and Q(z) = (w_j-y)/lam = q_j-(y-y_j)/lam there: (ii) for phi0, with radius 2rho.
Smoothing: let phi be the convolution of phi0 with an even C-infinity probability density supported in the ball of radius rho and radially symmetric. Convexity in x, concavity in y and the
Lipschitz constants in (i) are kept by averaging translates. For |z-z_j| < rho the gradient of phi0 is affine on the ball that is averaged, so its mean is its value at z: (ii). QED

## 12. The periodic orbit [proved]
Scaling. For steps a, b and f in the class put F(xi,eta) = f(sqrt(a) xi, sqrt(b) eta). Alt-GDA for f with steps a, b is Alt-GDA for F with unit steps, and F has the constants
m1 = a mu_x, m2 = b mu_y, l1 = aL_x, l2 = bL_y, t = sqrt(ab)L_xy. So it is enough to construct F.
Identify R^2 with C. Let N >= 6, theta = 2 pi/N, w = e^{i theta}, sigma = 1-cos theta in (0,1/2], beta = |1-w| = 2 sin(pi/N), so sigma = beta^2/2.
Let lam > 0 and suppose 0 < m1, m2 <= sigma^2/(64 lam). Put P = sigma/(8 lam).
Data, for k in Z/N (2N distinct points):
   A_k = (w^k, w^k):      value 0,      p = -m1 w^k,       q = -P w^k;
   B_k = (w^{k+1}, w^k):  value delta,  p = P w^{k+1},     q = m2 w^k,     with delta fixed below.
Lemma 6. These data satisfy (8) for a suitable delta.
Proof. Put c_n = 1-cos(n theta). For n not divisible by N, c_n >= sigma; and c_n + c_{n-1} >= sigma for every n, since n and n-1 are not both divisible by N.
First, m_i <= P sigma/8 <= P/16 and lam P = sigma/8 <= 1/16. In (8) take j first, i second.
 j = A_r, i = A_s (n = r-s):  left side (P-m1)c_n, right side lam(m1^2+P^2)c_n;  P-m1 >= 15P/16 > lam P^2(1+1/256) >= lam(P^2+m1^2).
 j = B_r, i = B_s (n = r-s):  left side (P-m2)c_n, right side lam(P^2+m2^2)c_n;  the same.
 j = A_r, i = B_s (n = r-s):  left side -delta + P(c_{n-1}+c_n) >= -delta + P sigma;   right side <= (lam/2)((P+m1)^2+(P+m2)^2) =: H.
 j = B_r, i = A_s (n = r-s):  left side delta - m1 c_{n+1} - m2 c_n >= delta - 2m1 - 2m2;  right side <= H.
A suitable delta exists if P sigma > 2(m1+m2) + 2H. With m = max(m1,m2): 2H <= 2 lam(P+m)^2 <= 2 lam P^2 (17/16)^2 = (289/8192) sigma^2/lam < 0.036 sigma^2/lam,
2(m1+m2) <= 4m <= 0.0625 sigma^2/lam, and P sigma = 0.125 sigma^2/lam. Take delta in the middle of the interval. QED
Let phi be the function of Lemma 5 for these data and
(10)   F(xi,eta) = Re( conj(xi)(1-w)eta ) + phi(xi,eta) + (m1/2)|xi|^2 - (m2/2)|eta|^2.
Then grad_xi F = (1-w)eta + grad_xi phi + m1 xi and grad_eta F = conj(1-w) xi + grad_eta phi - m2 eta.
Orbit: from (w^k,w^k):  xi+ = w^k - (1-w)w^k + m1 w^k - m1 w^k = w^{k+1};   eta+ = w^k + conj(1-w)w^{k+1} + m2 w^k - m2 w^k = w^k + w^{k+1} - w^k = w^{k+1}.
So unit-step Alt-GDA has the period-N orbit (w^k,w^k).
Constants of F: strong convexity m1, strong concavity m2, block constants 1/lam+m1 and 1/lam+m2, cross constant at most beta+1/(2 lam).

## 13. Proof of Theorem 4 [proved]
Let 1/lam = Lam = min(l1/2,l2/2,t) and let N be the smallest integer >= 6 with 2 sin(pi/N) <= t/2 (note t/2 <= 1 = 2 sin(pi/6)). Since sin(pi/(N+1)) >= (N/(N+1)) sin(pi/N),
beta >= (6/7)(t/2) = 3t/7. Then sigma^2/64 = beta^4/256 >= (81/2401) t^4/256 > (t/10)^4, so (7) gives m1, m2 <= sigma^2/(64 lam) and section 12 applies.
As k_x, k_y >= 2: 1/lam+m1 <= l1/2+l1/2 = l1 and 1/lam+m2 <= l2; the cross constant is at most t/2+t/2 = t. So f is in the class.
Attraction. By Lemma 5(ii), near A_k and B_k the partial gradients of F are affine with linear parts  m1 xi+(1-w)eta  and  conj(1-w)xi-(m2+Lam)eta, the same for every k. So the
deviation e = (e_xi,e_eta) from the orbit evolves, while small, by the constant complex matrix M:  e_xi+ = (1-m1)e_xi-(1-w)e_eta,  e_eta+ = (1-n)e_eta + conj(1-w)e_xi+,  n = m2+Lam.
Its trace is T = 2-m1-n-beta^2 and its determinant D = (1-m1)(1-n). Here Lam <= 1 and m1, m2 <= (1/5)^4 Lam <= 0.0016, so |D| < 1, 1-T+D = m1 n+beta^2 > 0 and
1+T+D = (2-m1)(2-n)-beta^2 >= 1.99*0.99-1 > 0. By the Jury criterion (T, D real) both eigenvalues lie in the open unit disc. So the orbit is attracting. QED

Lemma 7 (nearby steps) [proved]. Let f be the function just built for steps (a,b), and z_0 its orbit point. There are a neighbourhood U of (a,b) and c > 0 such that for all (a',b') in U
Alt-GDA for f with steps (a',b') started at z_0 satisfies |z'_k| >= c for all k.
Proof. Let e_k = z'_k-z_k. While the iterates and half-iterates stay in the balls of Lemma 5(ii), e_{k+1} = M'e_k + g_k, where M' depends only on (a',b'), M' -> M (in unscaled coordinates)
and sup_k|g_k| -> 0 as (a',b') -> (a,b) (g_k is N-periodic in k). Take a norm with ||M|| <= 1-2g, g > 0. For (a',b') close to (a,b), ||M'|| <= 1-g, so by induction
||e_k|| <= sup||g_k||/g for all k, and the half-iterates are close in the same way; for (a',b') close enough this is, after passing to the
Euclidean norm (which costs a constant factor), below the ball radius and below |z_0|/2. So |z'_k-z_k| <= |z_0|/2 and |z'_k| >= |z_0|/2 for all k. QED

## 14. Proof of Theorem 2 [proved]
A direct sum f(x,y) = sum_i f_i(x^i,y^i) of functions in the class is in the class, and Alt-GDA acts on each summand separately. Use these summands and starts:
 f_0 = (mu_x/2)x^2-(mu_y/2)y^2, start (1,1);   f_1 = (L_x/2)x^2-(L_y/2)y^2, start (1,1);   f_2 = (mu_x/2)x^2+L_xy xy-(mu_y/2)y^2, twice, starts (1,0) and (0,1);
 f_3 = (mu_x/2)x^2+(L_x-mu_x)(sqrt(1+x^2)-1)-(mu_y/2)y^2, start (0,0): its second derivative in x lies in (mu_x,L_x], so it is in the class; it only makes f non-quadratic for all constants
 (cycle summands cannot do this for small k: (7) with t <= 2 forces k_x, k_y >= 1250);
 and finitely many functions from Theorem 4, chosen below, each started at its orbit point. Let r = min(a mu_x, b mu_y).
Case r <= r*. In f_0, |x_k| = |1-a mu_x|^k and |y_k| = |1-b mu_y|^k, and one of them is (1-r)^k >= (1-r*)^k.
Case r > r* and (aL_x >= 2 or bL_y >= 2). In f_1, |x_k| = |1-aL_x|^k >= 1 or |y_k| = |1-bL_y|^k >= 1. If r* = 2/k_x or r* = 2/k_y, this covers all r > r*.
Otherwise r* = 12/(k_xy k_*^{1/4}); let K = { (a,b): r >= r*, aL_x <= 2, bL_y <= 2 }, a compact set, and t = sqrt(ab)L_xy.
 Points of K with t >= 2. For f_2 one step is a real matrix with determinant D = (1-a mu_x)(1-b mu_y) and trace T with 1+T+D = (2-a mu_x)(2-b mu_y)-t^2 < 4-4 = 0, so it has a real eigenvalue
 rho < -1. For a unit left eigenvector l, |<l,z_k>| = |rho|^k|<l,z_0>|, and |<l,z_0>| >= 1/sqrt 2 for one of the two starts. So |z_k| >= 1/sqrt 2.
 Points of K with t <= 2. Claim: (7) holds. Suppose not, and let r' = max(a mu_x,b mu_y), k = min(k_x,k_y); then t^2 = r r' k_xy^2 and r' > (t/10)^4 Lam.
   If Lam is aL_x/2 or bL_y/2, then Lam >= rk/2 and 2*10^4 r' > (r r')^2 k_xy^4 r k, so 2*10^4 > r^3 r' k k_xy^4 >= r^4 k k_xy^4 and r < 2^{1/4}*10/(k_xy k^{1/4}) < 12/(k_xy k_*^{1/4}).
   If Lam = t, then 10^4 r' > t^5 = (r r')^{5/2}k_xy^5, so 10^4 > r^{5/2} r'^{3/2} k_xy^5 >= r^4 k_xy^5 and r < 10/k_xy^{5/4} <= 10/(k_xy k_*^{1/4}).
   Both contradict r >= r*. So (7) holds, and Theorem 4 with Lemma 7 gives a function f_{(a,b)} and a neighbourhood of (a,b) in which its orbit stays away from 0.
   The set of these points is compact, so finitely many neighbourhoods cover it. The corresponding functions are the remaining summands.
With c the smallest of the finitely many constants (at most 1), |z_k| >= c(1-r*)^k in all cases. The saddle point of every summand is 0: clear for f_0, f_1, f_2, f_3;
for F in (10), the data are mapped to themselves by the rotation (xi,eta) -> (w xi, w eta) (A_k -> A_{k+1}, B_k -> B_{k+1}), so phi0, its radially symmetric mollification phi and F are
invariant under it; F has exactly one saddle point, which is therefore fixed by the rotation, and w != 1 forces it to be 0. QED

Proof of Theorem 2'. Give a non-zero start only to the summand that decides the case; the others stay at 0. Case r <= r*: start f_0 in the coordinate with factor 1-r, so |z_k| = (1-r)^k|z_0|.
Case aL_x >= 2 or bL_y >= 2: start f_1 in that coordinate, so |z_k| >= |z_0|. Points of K with t >= 2: start f_2 at a real eigenvector for rho < -1, so |z_k| >= |z_0|. Points of K with t <= 2: start the
cycle summand whose neighbourhood contains (a,b) at its orbit point. Its orbit z_k = (sqrt(a_1)w^k, sqrt(b_1)w^k), for the steps (a_1,b_1) it was built for, has constant norm, and by the proof of
Lemma 7 the iterates stay within |z_0|/2 of it. So |z_k| >= |z_0|/2. QED

Remark (starts) [proved]. The same f works, with a smaller c, for all starts in a small ball around z_0: in Lemma 7 allow a small e_0; for f_0 and f_1 the starts stay near (1,1); for f_2 use
|<l,z_0>| >= 1/2. It cannot work for all starts, since 0 itself is a start. For a start of another size R use R^2 f(z/R), which is in the same class.

## 15. What is settled and what is open
- Settled [proved]: for 4 <= k_x = k_y <= k_xy the worst-case complexity of Alt-GDA with the best constant steps is of exact order k_xy k_x^{1/4} log(1/eps) (fixed constants, eps -> 0); k^{5/4} log(1/eps)
  for equal constants. In this range Conjecture 8.1 of 2402.10475 holds exactly for p in (0,1/4]. For equal constants Alt-GDA lies strictly between Sim-GDA (k^2, 2402.10475 Theorem 3.3) and methods with order k.
- Not settled: Conjecture 8.1 for other ranges of the constants, because of the next two items.
- Open: k_x and k_y of different order. Upper bound k_xy max(k_x,k_y)^{1/4}, lower bound k_xy min(k_x,k_y)^{1/4}. [conjectured] The maximum is not the truth in general. Support: if k_y = 1 the class contains
  only bilinear couplings [proved: with m = -g_y-mu_y y, |m(y)-m(y')|^2+2mu_y<m(y)-m(y'),y-y'> <= 0 and m is monotone, so g_y = c(x)-mu_y y, f = h(x)+<c(x),y>-(mu_y/2)|y|^2, and convexity
  in x for all y forces c to be affine], and for bilinear coupling a rate of order k is reported numerically (2102.09468).
- Open: k_xy < min(k_x,k_y). Theorem 2 has k_xy^{5/4} there and the theorem of section 2 has k_xy k^{1/4}; the two differ in order only for k^{3/4} << k_xy << k. What stops the proof: the cross constant of phi in
  Lemma 5 is bounded only by 1/(2 lam), although the data need only a cross difference of size P/beta, which is much smaller.
- Not claimed: anything about step sizes that change with k, about random or averaged iterates, or about the best constants.

## 16. Relation to earlier work
- Cycles on roots of unity, their stability under perturbation and the use of interpolation to build the function are known for the heavy-ball method on smooth strongly convex functions
  (2307.11291). New here: the saddle-point version for Alt-GDA, the threshold mu of order s^4 L^5 that it gives, and one function for all constant steps by compactness and a direct sum.
- Periodic orbits as counterexamples, also with smooth strongly convex objectives, are studied for two-block ADMM in 2611.09169 (another method; abstract and one lemma statement seen, not the full text).
- The non-smooth case (lam = 0) of condition (8) is a known interpolation theorem for convex-concave functions (2603.17053, Theorem 1, and the earlier work cited there). That paper
  gives only necessary pairwise conditions in the smooth case; (8) is sufficient, not necessary.

## 17. Additions
1. Norm [proved]. The theorem of section 2 is stated in N_k = |x_k|^2/a+|y_k|^2/b, the corollary in mu_x|x|^2+mu_y|y|^2 (with a = t/mu_x, b = t/mu_y this is t N_k).
   In the Euclidean norm |z_k|^2 = |x_k|^2+|y_k|^2 the corollary gives  |z_k|^2 <= (10/3) R (1-t/6)^k |z_0|^2  with R = max(mu_x,mu_y)/min(mu_x,mu_y), because
   min(mu_x,mu_y)|z|^2 <= mu_x|x|^2+mu_y|y|^2 <= max(mu_x,mu_y)|z|^2. So for |z_k|^2 <= eps |z_0|^2 the factor log(1/eps) becomes log(1/eps)+log R; the rate per step is the same.
   For mu_x = mu_y nothing changes. In Corollary 3 "exact order" means fixed constants and eps -> 0, where the additive terms log R and log(1/c) do not matter.
2. Quadratic lower bound [proved]. Let K = max(k_x,k_y,k_xy) >= 4. There is one quadratic function in the class that needs order K log(1/eps),
   that is order (k_x+k_y+k_xy) log(1/eps), iterations for all constant steps.
   Proof. Take the direct sum of f_0, f_1 and the two copies of f_2 from section 14, with the starts given there. Put m1 = a mu_x, m2 = b mu_y, r = min(m1,m2).
   If aL_x >= 2 or bL_y >= 2, f_1 does not converge. If both are smaller but ab L_xy^2 >= 4 > (2-m1)(2-m2), one step on f_2 has a real eigenvalue < -1 (section 14) and f_2 does not converge.
   Otherwise r <= m1 < 2/k_x, r <= m2 < 2/k_y and r <= sqrt(m1 m2) = sqrt(ab)L_xy/k_xy < 2/k_xy, so r < 2/K <= 1/2, and f_0 has a coordinate equal to (1-r)^k >= (1-2/K)^k. QED
   For k_x, k_y >= 4 this order is also contained in Theorem 2.
3. Two further related works: 2610.06115 (a different algorithm, order k^2 on this class) and doi 10.20537/nd241215 (numerical estimates for bilinear coupling).
4. Prior numerics. For equal constants the exponent was anticipated numerically (k^{1.26}, 2603.17053, no proof). New are the proof, its validity for all condition numbers, and the
   separate dependence on k_x, k_y, k_xy.
