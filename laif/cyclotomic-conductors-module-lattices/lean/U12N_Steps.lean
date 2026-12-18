import Mathlib
import CycJ

/-!
# Theorem 21(a): the steps of the reduction that change for a general conductor c and a general modulus q

Setting: `D = n d` with `n = phi(c)`, a module lattice `L` of conductor `c` in a Euclidean space `E` of dimension `D`,
the isometry `zeta` of `E` with `Phi_c(zeta) = 0`, and the finite module `V = M/qM` over the finite ring `A = R_q`.

The steps that are changed, each proved here:

* the largest smooth sublattice of a module lattice is stable under `zeta` (a maximality argument, `smoothStable_of`);
* the dilations along `a` with the average over the `c` powers of `zeta` (Lemma 23): `DilationFacts`;
* the action of the ring on the ambient space (Lemma 24): `ActionFacts`;
* drawing generators of `M/qM` until the determinant is prime to `q` (Lemma 22 and Lemma 13(b)): the failure
  probability of the draw loop is at most `1/100` (`draw_step`) and the number of draws is polynomial (`tdraw_nat_le`);
* the lower bound `q >= 2 b ln(2D+4)/pi` with `b = beta D^{1/2}`, from `q >= C beta D^{1/2} ln D` (`qBound_step`);
* the count of primitive operations (`Plan`, `plan_cost_le`, `costBound_poly`).

Lean: cost model with named primitive costs. The primitives are
(1) one call of the oracle for `MSIS_{d,m,q,beta}` with success probability at least `delta`, of unit cost;
(2) one draw of a uniform tuple of `M/qM` together with the test `gcd(det, q) = 1`, of cost `dc`;
(3) one discrete Gaussian sample modulo the lattice, of cost `sc`;
(4) one arithmetic operation on rational numbers, of unit cost (bases, Gram-Schmidt, basis reduction, linear algebra).
-/

open Finset Matrix Polynomial
open CycF CycH

namespace U12N

/-! ## Step 1: the largest smooth sublattice of a module lattice is a module lattice -/

/-- Maximality argument. Let `T` be an automorphism of the additive group of `E` with inverse `U`, mapping the
lattice `L` into itself in both directions, and let `P` be a property of sublattices that `T` and `U` preserve.
If `S` is the largest sublattice of `L` with property `P`, then `T S = S`. -/
theorem largest_stable {E : Type*} [AddCommGroup E] (T U : E →ₗ[ℤ] E)
    (hUT : ∀ x, T (U x) = x)
    (L S : Submodule ℤ E) (P : Submodule ℤ E → Prop)
    (hP : ∀ S', P S' → P (S'.map T)) (hP' : ∀ S', P S' → P (S'.map U))
    (hL : L.map T ≤ L) (hL' : L.map U ≤ L) (hSL : S ≤ L) (hPS : P S)
    (hmax : ∀ S', S' ≤ L → P S' → S' ≤ S) :
    S.map T = S := by
  refine le_antisymm (hmax _ ((Submodule.map_mono hSL).trans hL) (hP S hPS)) ?_
  have h1 : S.map U ≤ S := hmax _ ((Submodule.map_mono hSL).trans hL') (hP' S hPS)
  intro x hx
  have hUx : U x ∈ S := h1 (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  exact Submodule.mem_map.mpr ⟨U x, hUx, hUT x⟩

/-- Stability of the largest `s`-smooth sublattice: for every `epsilon` and `s`, the largest sublattice `S` of `L`
with smoothing parameter `eta_epsilon(S) <= s` is mapped onto itself by `T`. -/
def SmoothStable {E : Type*} [AddCommGroup E] (η : ℝ → Submodule ℤ E → ℝ) (L : Submodule ℤ E)
    (T : E →ₗ[ℤ] E) : Prop :=
  ∀ (ε s : ℝ) (S : Submodule ℤ E), S ≤ L → η ε S ≤ s →
    (∀ S', S' ≤ L → η ε S' ≤ s → S' ≤ S) → S.map T = S

/-- The smoothing parameter is determined by the Euclidean structure, so it is unchanged by the isometry `T` and
its inverse `U`; hence the largest smooth sublattice of a module lattice is a module lattice. -/
theorem smoothStable_of {E : Type*} [AddCommGroup E] (η : ℝ → Submodule ℤ E → ℝ) (L : Submodule ℤ E)
    (T U : E →ₗ[ℤ] E) (hUT : ∀ x, T (U x) = x)
    (hηT : ∀ ε S, η ε (S.map T) = η ε S) (hηU : ∀ ε S, η ε (S.map U) = η ε S)
    (hL : L.map T ≤ L) (hL' : L.map U ≤ L) : SmoothStable η L T := by
  intro ε s S hSL hS hmax
  exact largest_stable T U hUT L S (fun S' => η ε S' ≤ s)
    (fun S' h => by simpa only [hηT] using h) (fun S' h => by simpa only [hηU] using h)
    hL hL' hSL hS hmax

/-! ## Step 2: the dilations of Lemma 23 -/

/-- Lemma 23 for the matrix `Z` of `zeta` in an orthonormal coordinate system: for every `a ≠ 0` the dilation
`Id + H_a`, with `H_a` the average over the `c` powers of `Z`, commutes with `Z`, changes norms by a factor in
`[1, 2]`, has `tr(P H_a) = |P a|^2/|a|^2` for the orthogonal projection `P` onto an invariant subspace, raises the
determinant on such a subspace by at least `1 + |P a|^2/|a|^2`, and multiplies the squared norms of vectors of an
invariant set `W` with `|<a,w>| <= theta |a||w|` by at most `1 + 3 theta^2`. -/
def DilationFacts {N : ℕ} (c : ℕ) (Z : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ a : Fin N → ℝ, a ≠ 0 →
    (Z * Dil c Z a = Dil c Z a * Z) ∧
    (∀ y, nsq y ≤ nsq (Dil c Z a *ᵥ y) ∧ nsq (Dil c Z a *ᵥ y) ≤ 4 * nsq y) ∧
    (∀ P : Matrix (Fin N) (Fin N) ℝ, Pᵀ = P → P * P = P → P * Z = Z * P →
      trace (P * Hmat c Z a) = nsq (P *ᵥ a) / nsq a) ∧
    (∀ {r : ℕ} (Q : Matrix (Fin N) (Fin r) ℝ), Qᵀ * Q = 1 → (Q * Qᵀ) * Z = Z * (Q * Qᵀ) →
      1 + nsq ((Q * Qᵀ) *ᵥ a) / nsq a ≤ det (Qᵀ * Dil c Z a * Q)) ∧
    (∀ (W : Set (Fin N → ℝ)) (θ : ℝ), (∀ w ∈ W, Z *ᵥ w ∈ W) →
      (∀ w ∈ W, (a ⬝ᵥ w) ^ 2 ≤ θ ^ 2 * nsq a * nsq w) →
      ∀ w ∈ W, nsq (Dil c Z a *ᵥ w) ≤ (1 + 3 * θ ^ 2) * nsq w)

/-- Lemma 23 holds for every orthogonal `Z` with `Z^c = 1`. -/
theorem dilationFacts {N c : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Zᵀ * Z = 1) (hpow : Z ^ c = 1)
    (hc : 0 < c) : DilationFacts c Z := by
  unfold DilationFacts
  intro a ha
  exact CycF.lemma23 hZ hpow hc ha

/-! ## Step 3: the action of the ring (Lemma 24) -/

/-- Lemma 24 for `y = p(zeta_c)` and `z = (z_i)`: (a) `M(conj y) = M(y)^T` and `|M(y)|^2 <= sum_sigma |sigma(y)|^2`;
(b) `Sigma_z = M(sum z_i conj z_i)` is symmetric, positive semidefinite, bounded by `n |z|^2`, with trace
`k' n |z|^2` on the span of a module lattice of rank `k'`; (c) `|X z|^2 <= n |z|^2 |X|_F^2`. -/
def ActionFacts {N : ℕ} (c : ℕ) (Z : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ p : ℝ[X], aeval Z (conjPoly c p) = (aeval Z p)ᵀ ∧ sigmaSq c (conjPoly c p) = sigmaSq c p ∧
    ∀ x, nsq (aeval Z p *ᵥ x) ≤ sigmaSq c p * nsq x) ∧
  (∀ {m : ℕ} (z : Fin m → ℝ[X]),
    CycF.Sigma Z z = aeval Z (∑ i, z i * conjPoly c (z i)) ∧ (CycF.Sigma Z z)ᵀ = CycF.Sigma Z z ∧
    (∀ x, 0 ≤ x ⬝ᵥ (CycF.Sigma Z z *ᵥ x)) ∧
    (∀ x, x ⬝ᵥ (CycF.Sigma Z z *ᵥ x) ≤ (∑ i, sigmaSq c (z i)) * nsq x) ∧
    (∀ (k' : ℕ) (P : Matrix (Fin N) (Fin N) ℝ), TraceFormula c k' Z P →
      trace (P * CycF.Sigma Z z) = k' * ∑ i, sigmaSq c (z i))) ∧
  (∀ {m : ℕ} (z : Fin m → ℝ[X]) (Y : Fin m → (Fin N → ℝ)),
    nsq (∑ i, aeval Z (z i) *ᵥ Y i) ≤ (∑ i, sigmaSq c (z i)) * ∑ i, nsq (Y i))

/-- Lemma 24 holds for every orthogonal `Z` with `Phi_c(Z) = 0`. -/
theorem actionFacts {N c : ℕ} (hc : 0 < c) {Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Zᵀ * Z = 1)
    (hΦ : aeval Z (cyclotomic c ℝ) = 0) : ActionFacts c Z :=
  CycF.lemma24 hc hZ hΦ

/-! ## Step 4: drawing generators of `M/qM` -/

/-- The number of draws `T = 2 C e^{4w} (ln (2q))^{1/2} (nd + ln (m/delta))` of the loop that draws generators. -/
noncomputable def Tdraw (Cd w q δ : ℝ) (m nd : ℕ) : ℝ :=
  2 * Cd * Real.exp (4 * w) * Real.sqrt (Real.log (2 * q)) * (nd + Real.log (m / δ))

/-- All `⌈T⌉` independent uniform draws of a `k`-tuple of `V = M/qM` fail to generate `V` with probability at most
`1/100`. -/
def DrawFail (A V : Type*) [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]
    (k : ℕ) (Cd w q δ : ℝ) (m nd : ℕ) : Prop :=
  (((CycH.Dist.uniform (Fin k → V)).pi ⌈Tdraw Cd w q δ m nd⌉₊).pr
    (fun f => ∀ i, ¬ Generates (A := A) (f i))) ≤ 1 / 100

/-- A uniform tuple generates `V = M/qM` with probability at least the proportion of invertible matrices of
`R_q^{k×k}` (Lemma 22(a)), which is at least `e^{-4w}/(2 ln^{1/2}(2q))` (Lemma 13(b)); so `⌈T⌉` draws all fail with
probability at most `1/100`. -/
theorem draw_step {A V : Type*} [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]
    {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) {Cd w q δ : ℝ} {m nd : ℕ}
    (h13 : Lemma13b A k (Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q)))))
    (hq : 2 ≤ q) (hC : 3 ≤ Cd) (hnd : 2 ≤ nd) (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    DrawFail A V k Cd w q δ m nd := by
  unfold DrawFail
  have h1 := draw_loop_fail e _ h13 ⌈Tdraw Cd w q δ m nd⌉₊
  obtain ⟨h2, h3⟩ := draws_enough (w := w) (q := q) (C := Cd) (δ := δ) (T := Tdraw Cd w q δ m nd)
    hq hC hnd hm hδ hδ1 le_rfl
  refine h1.trans (le_trans ?_ (h2.trans h3))
  apply Real.exp_le_exp.mpr
  have hb : 0 ≤ Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q))) := by positivity
  have h4 := mul_le_mul_of_nonneg_left (Nat.le_ceil (Tdraw Cd w q δ m nd)) hb
  linarith

/-- The number of draws is at most `128 ⌈2 C e^4⌉ (s+1)^14` when `n, nd <= s`, `ln (2q) <= s`, `ln (m/delta) <= s`,
`c <= 2 n^2` and `w <= log_2 c + 1`: a polynomial in `s`. -/
theorem tdraw_nat_le {Cd w q δ c : ℝ} {n m nd s : ℕ} (hC : 0 ≤ Cd) (hc1 : 1 ≤ c)
    (hcn : c ≤ 2 * (n : ℝ) ^ 2) (hw : w ≤ Real.logb 2 c + 1) (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : n ≤ s) (hnd : nd ≤ s) (hlq : Real.log (2 * q) ≤ s)
    (hlm : Real.log (m / δ) ≤ s) :
    ⌈Tdraw Cd w q δ m nd⌉₊ ≤ 128 * ⌈2 * Cd * Real.exp 4⌉₊ * (s + 1) ^ 14 := by
  have h1 : Tdraw Cd w q δ m nd ≤ 2 * Cd * Real.exp 4 * (2 * (n : ℝ) ^ 2) ^ 6 *
      (Real.log (2 * q) + 1) * (nd + Real.log (m / δ)) :=
    CycJ.draws_poly hC hc1 hcn hw hq hm hδ hδ1
  refine (Nat.ceil_mono h1).trans ?_
  rw [Nat.ceil_le]
  push_cast
  have hκ : 2 * Cd * Real.exp 4 ≤ (⌈2 * Cd * Real.exp 4⌉₊ : ℝ) := Nat.le_ceil _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hn' : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hnd' : (nd : ℝ) ≤ s := by exact_mod_cast hnd
  have hL0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hlm0 : 0 ≤ Real.log (m / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnd0 : (0 : ℝ) ≤ nd := Nat.cast_nonneg nd
  have hκ0 : (0 : ℝ) ≤ (⌈2 * Cd * Real.exp 4⌉₊ : ℝ) := Nat.cast_nonneg _
  have e2 : (2 * (n : ℝ) ^ 2) ^ 6 ≤ (2 * ((s : ℝ) + 1) ^ 2) ^ 6 := by
    have h5 : (n : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 6
  have e3 : Real.log (2 * q) + 1 ≤ (s : ℝ) + 1 := by linarith
  have e4 : (nd : ℝ) + Real.log (m / δ) ≤ 2 * ((s : ℝ) + 1) := by linarith
  calc 2 * Cd * Real.exp 4 * (2 * (n : ℝ) ^ 2) ^ 6 * (Real.log (2 * q) + 1) * (nd + Real.log (m / δ))
      ≤ (⌈2 * Cd * Real.exp 4⌉₊ : ℝ) * (2 * ((s : ℝ) + 1) ^ 2) ^ 6 * ((s : ℝ) + 1) *
          (2 * ((s : ℝ) + 1)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hκ e2 (by positivity) hκ0) e3 (by linarith)
          (by positivity)) e4 (by linarith) (by positivity)
    _ = 128 * (⌈2 * Cd * Real.exp 4⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 14 := by ring

/-! ## Step 5: the lower bound for `q` -/

/-- The condition `q >= 2 b ln(2D+4)/pi` for `b = beta D^{1/2}`. -/
def QBoundOK (β q : ℝ) (D : ℕ) : Prop :=
  2 * (β * Real.sqrt D) * Real.log (2 * D + 4) / Real.pi ≤ q

/-- `q >= C beta D^{1/2} ln D` with `C >= 2` and `D >= 2` implies `q >= 2 b ln(2D+4)/pi`, `b = beta D^{1/2}`
(`ln(2D+4) <= ln(4D) <= 3 ln D` and `pi > 3`). -/
theorem qBound_step {C β q : ℝ} {D : ℕ} (hC : 2 ≤ C) (hβ : 0 ≤ β) (hD : 2 ≤ D)
    (hq : C * β * Real.sqrt D * Real.log D ≤ q) : QBoundOK β q D := by
  unfold QBoundOK
  have hx : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : Real.log (2 * D + 4) ≤ 3 * Real.log D :=
    (Real.log_le_log (by positivity) (by linarith : (2 : ℝ) * D + 4 ≤ 4 * D)).trans
      (CycF.log_four_mul_le hx)
  have hl0 : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hb : 0 ≤ β * Real.sqrt D := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hbl : 0 ≤ β * Real.sqrt D * Real.log D := mul_nonneg hb hl0
  have h1 : 2 * (β * Real.sqrt D * Real.log D) ≤ q := by
    have := mul_le_mul_of_nonneg_right hC hbl
    nlinarith
  have hq0 : 0 ≤ q := by linarith
  have hpi := Real.pi_gt_three
  have k1 : 2 * (β * Real.sqrt D) * Real.log (2 * D + 4) ≤ 2 * (β * Real.sqrt D) * (3 * Real.log D) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) hb)
  have k2 : q * 3 ≤ q * Real.pi := mul_le_mul_of_nonneg_left hpi.le hq0
  rw [div_le_iff₀ (by linarith)]
  nlinarith [k1, h1, k2]

/-! ## Step 6: the count of primitive operations -/

/-- Counts of the primitive operations of one run: trials (one oracle call each), generator draws per trial,
Gaussian samples per trial and further arithmetic operations per trial. -/
structure Plan where
  trials : ℕ
  draws : ℕ
  samples : ℕ
  arith : ℕ

/-- Cost of a run: each trial makes one oracle call (unit cost), `draws` draws at cost `dc`, `samples` samples at
cost `sc` and `arith` further operations. -/
def Plan.cost (p : Plan) (dc sc : ℕ) : ℕ :=
  p.trials * (p.draws * dc + p.samples * sc + 1 + p.arith)

/-- Explicit bound for the cost from bounds `c (s+1)^e` for the six quantities. -/
theorem plan_cost_le {p : Plan} {s dc sc ct et cs es ca ea cdr edr cd ed csc esc : ℕ}
    (ht : p.trials ≤ ct * (s + 1) ^ et) (hs : p.samples ≤ cs * (s + 1) ^ es)
    (ha : p.arith ≤ ca * (s + 1) ^ ea) (hd : p.draws ≤ cdr * (s + 1) ^ edr)
    (hdc : dc ≤ cd * (s + 1) ^ ed) (hsc : sc ≤ csc * (s + 1) ^ esc) :
    p.cost dc sc ≤ ct * (s + 1) ^ et * (cdr * (s + 1) ^ edr * (cd * (s + 1) ^ ed) +
      cs * (s + 1) ^ es * (csc * (s + 1) ^ esc) + 1 + ca * (s + 1) ^ ea) := by
  unfold Plan.cost
  exact Nat.mul_le_mul ht (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul hd hdc) (Nat.mul_le_mul hs hsc)) le_rfl) ha)

/-- The bound of `plan_cost_le` is a polynomial in `s`. -/
theorem costBound_poly (ct et cs es ca ea cdr edr cd ed csc esc : ℕ) :
    CycJ.PolyBd (fun s : ℕ => ct * (s + 1) ^ et * (cdr * (s + 1) ^ edr * (cd * (s + 1) ^ ed) +
      cs * (s + 1) ^ es * (csc * (s + 1) ^ esc) + 1 + ca * (s + 1) ^ ea)) := by
  have hpb : ∀ c e : ℕ, CycJ.PolyBd (fun s : ℕ => c * (s + 1) ^ e) := fun c e => ⟨c, e, fun s => le_rfl⟩
  exact (hpb ct et).mul (((((hpb cdr edr).mul (hpb cd ed)).add ((hpb cs es).mul (hpb csc esc))).add
    (CycJ.PolyBd.const 1)).add (hpb ca ea))

end U12N
