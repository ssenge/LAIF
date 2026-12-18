import Mathlib

/-!
# Gaussian mass of a discrete subgroup and decoding success probability

Let `V = EuclideanSpace ℝ (Fin m)`, `s > 0`, and `ρ_s(x) = exp(-π ‖x‖^2 / s^2)`.
For discrete additive subgroups `Λ ≤ G` of `V` and a weight function `p : V → [0, 1]` satisfying
`∑_{w ∈ Λ} p(e + w) ≤ 1` for every `e ∈ V`, let `D_{G,s}(e) = ρ_s(e) / ρ_s(G)` and
`S = ∑_{e ∈ G} D_{G,s}(e) p(e)`. If `S > 0`, then `ρ_s(Λ) ≤ 1 / S` ([1, Theorem 19.6(a)]).

We also model a coset-invariant decoder as a family of probability measures `out e` on `V`
satisfying `out (e + w) = out e` for all `w ∈ Λ`, prove `∑_{w ∈ Λ} (out (e + w)) {e + w} ≤ 1`
from countable additivity on disjoint singletons, and instantiate the bound on `ℤ ≤ (1/2) ℤ`
in dimension one together with a counterexample when the coset-sum hypothesis is omitted.
-/

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Real

namespace U11M2

/-- The `m`-dimensional real Euclidean space. -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The Gaussian weight `ρ_s(x) = exp(-π ‖x‖^2 / s^2)`. -/
noncomputable def rho {m : ℕ} (s : ℝ) (x : Eu m) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- The Gaussian weight `ρ_s(x)` valued in `[0, ∞]`. -/
noncomputable def rhoE {m : ℕ} (s : ℝ) (x : Eu m) : ℝ≥0∞ :=
  ENNReal.ofReal (rho s x)

/-- The Gaussian mass `ρ_s(S) = ∑_{w ∈ S} ρ_s(w)` of an additive subgroup `S` of `Eu m`. -/
noncomputable def rhoMass {m : ℕ} (s : ℝ) (S : AddSubgroup (Eu m)) : ℝ≥0∞ :=
  ∑' w : S, rhoE s w.1

/-- The Gaussian mass `ρ_s(e + Λ) = ∑_{w ∈ Λ} ρ_s(e + w)` of the coset `e + Λ`. -/
noncomputable def cosetMass {m : ℕ} (s : ℝ) (Λ : AddSubgroup (Eu m)) (e : Eu m) : ℝ≥0∞ :=
  ∑' w : Λ, rhoE s (e + w.1)

/-- The discrete Gaussian probability mass `D_{G,s}(e) = ρ_s(e) / ρ_s(G)` on `G`. -/
noncomputable def dGauss {m : ℕ} (s : ℝ) (G : AddSubgroup (Eu m)) (e : Eu m) : ℝ≥0∞ :=
  rhoE s e / rhoMass s G

/-- The success probability `S = ∑_{e ∈ G} D_{G,s}(e) p(e)` in `[0, ∞]`. -/
noncomputable def successProb {m : ℕ} (s : ℝ) (G : AddSubgroup (Eu m)) (p : Eu m → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e : G, dGauss s G e.1 * p e.1

lemma rho_pos {m : ℕ} (s : ℝ) (x : Eu m) : 0 < rho s x :=
  Real.exp_pos _

lemma rho_nonneg {m : ℕ} (s : ℝ) (x : Eu m) : 0 ≤ rho s x :=
  (rho_pos s x).le

@[simp]
lemma rho_zero {m : ℕ} (s : ℝ) : rho s (0 : Eu m) = 1 := by
  simp [rho]

@[simp]
lemma rhoE_zero {m : ℕ} (s : ℝ) : rhoE s (0 : Eu m) = 1 := by
  simp [rhoE]

lemma one_le_rhoMass {m : ℕ} (s : ℝ) (S : AddSubgroup (Eu m)) : 1 ≤ rhoMass s S := by
  have h0 : rhoE s ((0 : S).1) ≤ ∑' w : S, rhoE s w.1 :=
    ENNReal.le_tsum (f := fun w : S => rhoE s w.1) (0 : S)
  simpa [rhoMass] using h0

lemma rhoMass_ne_zero {m : ℕ} (s : ℝ) (S : AddSubgroup (Eu m)) : rhoMass s S ≠ 0 := by
  intro h
  have h1 := one_le_rhoMass s S
  rw [h] at h1
  exact not_le_of_gt zero_lt_one h1

/-! ### Discreteness, countability, and finiteness of the Gaussian mass -/

private def intEquivBoolNat : ℤ ≃ Bool × ℕ where
  toFun
    | Int.ofNat n => (false, n)
    | Int.negSucc n => (true, n)
  invFun
    | (false, n) => Int.ofNat n
    | (true, n) => Int.negSucc n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro ⟨(_ | _), n⟩ <;> rfl

private lemma tsum_int_gauss_ne_top {α : ℝ} (hα : 0 < α) :
    (∑' k : ℤ, ENNReal.ofReal (Real.exp (-α * (k : ℝ) ^ 2))) ≠ ⊤ := by
  set f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-α * (k : ℝ) ^ 2))
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-α))
  have hr_lt : r < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hgeom_ne : (∑' n : ℕ, r ^ n) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr_lt).ne'
  have hnat : ∀ n : ℕ, f (Int.ofNat n) ≤ r ^ n := by
    intro n
    show ENNReal.ofReal (Real.exp (-α * ((n : ℤ) : ℝ) ^ 2)) ≤ (ENNReal.ofReal (Real.exp (-α))) ^ n
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h' : n ≤ n * n := Nat.le_mul_self n
      have h'' : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h'
      nlinarith
    have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
    rw [hcast]
    nlinarith
  have hneg : ∀ n : ℕ, f (Int.negSucc n) ≤ r ^ n := by
    intro n
    show ENNReal.ofReal (Real.exp (-α * ((Int.negSucc n : ℤ) : ℝ) ^ 2)) ≤
      (ENNReal.ofReal (Real.exp (-α))) ^ n
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
      simp [Int.cast_negSucc]
    have hnsq : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [hcast]
    nlinarith
  have hsum : ∑' k : ℤ, f k ≤ (∑' n : ℕ, r ^ n) + (∑' n : ℕ, r ^ n) := by
    calc ∑' k : ℤ, f k
        = ∑' p : Bool × ℕ, f (intEquivBoolNat.symm p) := (intEquivBoolNat.symm.tsum_eq f).symm
      _ = ∑' b : Bool, ∑' n : ℕ, f (intEquivBoolNat.symm (b, n)) := ENNReal.tsum_prod'
      _ = (∑' n : ℕ, f (Int.negSucc n)) + (∑' n : ℕ, f (Int.ofNat n)) := by
            rw [tsum_fintype, Fintype.sum_bool]
            rfl
      _ ≤ (∑' n : ℕ, r ^ n) + (∑' n : ℕ, r ^ n) :=
            add_le_add (ENNReal.tsum_le_tsum hneg) (ENNReal.tsum_le_tsum hnat)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hgeom_ne, hgeom_ne⟩) hsum

private lemma tsum_fin_prod (f : ℤ → ℝ≥0∞) :
    ∀ m : ℕ, ∑' z : Fin m → ℤ, ∏ i : Fin m, f (z i) = (∑' k : ℤ, f k) ^ m
  | 0 => by
      rw [tsum_fintype]
      simp
  | m + 1 => by
      let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)
      calc ∑' z : Fin (m + 1) → ℤ, ∏ i : Fin (m + 1), f (z i)
          = ∑' p : ℤ × (Fin m → ℤ), ∏ i : Fin (m + 1), f (e p i) :=
              (e.tsum_eq (fun z : Fin (m + 1) → ℤ => ∏ i : Fin (m + 1), f (z i))).symm
        _ = ∑' a : ℤ, ∑' v : Fin m → ℤ, f a * ∏ i : Fin m, f (v i) := by
              rw [ENNReal.tsum_prod']
              refine tsum_congr fun a => tsum_congr fun v => ?_
              simp [e, Fin.prod_univ_succ]
        _ = ∑' a : ℤ, f a * (∑' v : Fin m → ℤ, ∏ i : Fin m, f (v i)) := by
              refine tsum_congr fun a => ?_
              rw [ENNReal.tsum_mul_left]
        _ = (∑' a : ℤ, f a) * (∑' v : Fin m → ℤ, ∏ i : Fin m, f (v i)) := by
              rw [ENNReal.tsum_mul_right]
        _ = (∑' a : ℤ, f a) * (∑' k : ℤ, f k) ^ m := by
              rw [tsum_fin_prod f m]
        _ = (∑' k : ℤ, f k) ^ (m + 1) := by
              rw [pow_succ']

private lemma exists_grid_injective {m : ℕ} (G : AddSubgroup (Eu m)) [DiscreteTopology G] :
    ∃ c : ℝ, 0 < c ∧ Function.Injective (fun g : G => fun i : Fin m => ⌊g.1 i / c⌋) := by
  have hopen : IsOpen ({(0 : G)} : Set G) := isOpen_discrete _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (Set.mem_singleton 0)
  set c : ℝ := δ / ((m : ℝ) + 1)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun g₁ g₂ h => ?_⟩
  have hcoord : ∀ i : Fin m, (g₁.1 i - g₂.1 i) ^ 2 ≤ c ^ 2 := by
    intro i
    have hi : ⌊g₁.1 i / c⌋ = ⌊g₂.1 i / c⌋ := congrFun h i
    set k : ℤ := ⌊g₁.1 i / c⌋
    have h1l : (k : ℝ) ≤ g₁.1 i / c := Int.floor_le _
    have h1u : g₁.1 i / c < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2l : (k : ℝ) ≤ g₂.1 i / c := by rw [hi]; exact Int.floor_le _
    have h2u : g₂.1 i / c < (k : ℝ) + 1 := by rw [hi]; exact Int.lt_floor_add_one _
    have hd1 : -1 < (g₁.1 i - g₂.1 i) / c := by
      rw [sub_div]; linarith
    have hd2 : (g₁.1 i - g₂.1 i) / c < 1 := by
      rw [sub_div]; linarith
    have hm1 : -c < g₁.1 i - g₂.1 i := by
      have := (lt_div_iff₀ hc).1 hd1; linarith
    have hm2 : g₁.1 i - g₂.1 i < c := by
      have := (div_lt_iff₀ hc).1 hd2; linarith
    nlinarith
  have hnorm_sq : ‖(g₁ - g₂).1‖ ^ 2 < δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin m, ((g₁ - g₂).1 i) ^ 2 ≤ (m : ℝ) * c ^ 2 := by
      calc ∑ i : Fin m, ((g₁ - g₂).1 i) ^ 2
          = ∑ i : Fin m, (g₁.1 i - g₂.1 i) ^ 2 := by rfl
        _ ≤ ∑ _i : Fin m, c ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ = (m : ℝ) * c ^ 2 := by simp
    have hm_lt : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hc_sq : ((m : ℝ) + 1) ^ 2 * c ^ 2 = δ ^ 2 := by
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [c]
      field_simp [hne]
    have hmul : (m : ℝ) * c ^ 2 < ((m : ℝ) + 1) ^ 2 * c ^ 2 :=
      mul_lt_mul_of_pos_right hm_lt (sq_pos_of_pos hc)
    linarith
  have hnorm : ‖(g₁ - g₂).1‖ < δ := by
    have h0 : 0 ≤ ‖(g₁ - g₂).1‖ := norm_nonneg _
    nlinarith
  have hmem : g₁ - g₂ ∈ Metric.ball (0 : G) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, AddSubgroup.coe_zero, dist_zero_right]
    exact hnorm
  have hzero : g₁ - g₂ = 0 := Set.mem_singleton_iff.1 (hball hmem)
  exact sub_eq_zero.1 hzero

/-- Every discrete additive subgroup of `Eu m` is countable. -/
theorem countable_of_discrete {m : ℕ} (G : AddSubgroup (Eu m)) [DiscreteTopology G] :
    Countable G := by
  obtain ⟨_, _, hinj⟩ := exists_grid_injective G
  exact Function.Injective.countable hinj

/-- Every discrete additive subgroup of `Eu m` has finite Gaussian mass at any width `s > 0`. -/
theorem rhoMass_ne_top {m : ℕ} (G : AddSubgroup (Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) : rhoMass s G ≠ ⊤ := by
  obtain ⟨c, hc, hinj⟩ := exists_grid_injective G
  set grid : G → (Fin m → ℤ) := fun g i => ⌊g.1 i / c⌋
  set α : ℝ := Real.pi * c ^ 2 / (2 * s ^ 2)
  have hα : 0 < α := by positivity
  set C : ℝ := Real.exp (Real.pi * (m : ℝ) * c ^ 2 / s ^ 2)
  have hpt : ∀ g : G,
      rhoE s g.1 ≤ ENNReal.ofReal C *
        ∏ i : Fin m, ENNReal.ofReal (Real.exp (-α * (grid g i : ℝ) ^ 2)) := by
    intro g
    have hcoord : ∀ i : Fin m, (c ^ 2 / 2) * (grid g i : ℝ) ^ 2 - c ^ 2 ≤ (g.1 i) ^ 2 := by
      intro i
      have hl : (grid g i : ℝ) ≤ g.1 i / c := Int.floor_le _
      have hu : g.1 i / c < (grid g i : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : c * (grid g i : ℝ) ≤ g.1 i := by
        have := (le_div_iff₀ hc).1 hl; linarith
      have h2 : g.1 i < c * (grid g i : ℝ) + c := by
        have := (div_lt_iff₀ hc).1 hu; linarith
      have hdiff : (g.1 i - c * (grid g i : ℝ)) ^ 2 ≤ c ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * g.1 i - c * (grid g i : ℝ))]
    have hsum : (c ^ 2 / 2) * (∑ i : Fin m, (grid g i : ℝ) ^ 2) - (m : ℝ) * c ^ 2 ≤
        ‖g.1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hexp : -Real.pi * ‖g.1‖ ^ 2 / s ^ 2 ≤
        Real.pi * (m : ℝ) * c ^ 2 / s ^ 2 + ∑ i : Fin m, (-α * (grid g i : ℝ) ^ 2) := by
      have hps : 0 < Real.pi / s ^ 2 := by positivity
      have hmul : Real.pi / s ^ 2 *
          ((c ^ 2 / 2) * (∑ i : Fin m, (grid g i : ℝ) ^ 2) - (m : ℝ) * c ^ 2) ≤
          Real.pi / s ^ 2 * ‖g.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hps.le
      have hrew : ∑ i : Fin m, (-α * (grid g i : ℝ) ^ 2) =
          -(Real.pi / s ^ 2 * ((c ^ 2 / 2) * ∑ i : Fin m, (grid g i : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        simp only [α]
        ring
      rw [hrew]
      have h1 : Real.pi / s ^ 2 * ((c ^ 2 / 2) * (∑ i : Fin m, (grid g i : ℝ) ^ 2) - (m : ℝ) * c ^ 2) =
          Real.pi / s ^ 2 * ((c ^ 2 / 2) * ∑ i : Fin m, (grid g i : ℝ) ^ 2) -
            Real.pi * (m : ℝ) * c ^ 2 / s ^ 2 := by ring
      have h2 : -Real.pi * ‖g.1‖ ^ 2 / s ^ 2 = -(Real.pi / s ^ 2 * ‖g.1‖ ^ 2) := by ring
      linarith
    have hreal : rho s g.1 ≤ C * ∏ i : Fin m, Real.exp (-α * (grid g i : ℝ) ^ 2) := by
      unfold rho
      rw [← Real.exp_sum, ← Real.exp_add]
      exact Real.exp_le_exp.2 hexp
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hreal
  have hle : rhoMass s G ≤
      ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal (Real.exp (-α * (k : ℝ) ^ 2))) ^ m := by
    calc rhoMass s G
        ≤ ∑' g : G, ENNReal.ofReal C *
            ∏ i : Fin m, ENNReal.ofReal (Real.exp (-α * (grid g i : ℝ) ^ 2)) :=
            ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal C *
            ∑' g : G, ∏ i : Fin m, ENNReal.ofReal (Real.exp (-α * (grid g i : ℝ) ^ 2)) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C *
            ∑' z : Fin m → ℤ, ∏ i : Fin m, ENNReal.ofReal (Real.exp (-α * (z i : ℝ) ^ 2)) :=
            mul_le_mul_right
              (ENNReal.tsum_comp_le_tsum_of_injective hinj
                (fun z : Fin m → ℤ =>
                  ∏ i : Fin m, ENNReal.ofReal (Real.exp (-α * (z i : ℝ) ^ 2))))
              _
      _ = ENNReal.ofReal C *
            (∑' k : ℤ, ENNReal.ofReal (Real.exp (-α * (k : ℝ) ^ 2))) ^ m := by
            rw [tsum_fin_prod (fun k : ℤ => ENNReal.ofReal (Real.exp (-α * (k : ℝ) ^ 2))) m]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (tsum_int_gauss_ne_top hα))) hle

/-- The discrete Gaussian weights `D_{G,s}(e)` sum to `1` over any discrete subgroup `G`. -/
theorem dGauss_tsum_eq_one {m : ℕ} (G : AddSubgroup (Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) : ∑' e : G, dGauss s G e.1 = 1 := by
  unfold dGauss
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
  exact ENNReal.div_self (rhoMass_ne_zero s G) (rhoMass_ne_top G hs)

/-! ### Step (i): The hyperbolic cosine inequality -/

/-- For all `a, b ∈ Eu m`, `2 ρ_s(a) ρ_s(b) ≤ ρ_s(a + b) + ρ_s(a - b)` (since `cosh t ≥ 1`). -/
theorem rho_cosh {m : ℕ} (s : ℝ) (a b : Eu m) :
    2 * rho s a * rho s b ≤ rho s (a + b) + rho s (a - b) := by
  unfold rho
  set t : ℝ := 2 * Real.pi * ⟪a, b⟫ / s ^ 2
  have hadd : -Real.pi * ‖a + b‖ ^ 2 / s ^ 2 =
      (-Real.pi * ‖a‖ ^ 2 / s ^ 2) + (-Real.pi * ‖b‖ ^ 2 / s ^ 2) + (-t) := by
    rw [norm_add_sq_real]
    simp only [t]
    ring
  have hsub : -Real.pi * ‖a - b‖ ^ 2 / s ^ 2 =
      (-Real.pi * ‖a‖ ^ 2 / s ^ 2) + (-Real.pi * ‖b‖ ^ 2 / s ^ 2) + t := by
    rw [norm_sub_sq_real]
    simp only [t]
    ring
  rw [hadd, hsub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  have hcosh : (2 : ℝ) ≤ Real.exp (-t) + Real.exp t := by
    have h1 : (1 : ℝ) ≤ Real.cosh t := Real.one_le_cosh t
    rw [Real.cosh_eq] at h1
    linarith
  have hpos : 0 ≤ Real.exp (-Real.pi * ‖a‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖b‖ ^ 2 / s ^ 2) := by
    positivity
  calc 2 * Real.exp (-Real.pi * ‖a‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖b‖ ^ 2 / s ^ 2)
      = (Real.exp (-Real.pi * ‖a‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖b‖ ^ 2 / s ^ 2)) * 2 := by
          ring
    _ ≤ (Real.exp (-Real.pi * ‖a‖ ^ 2 / s ^ 2) * Real.exp (-Real.pi * ‖b‖ ^ 2 / s ^ 2)) *
          (Real.exp (-t) + Real.exp t) := mul_le_mul_of_nonneg_left hcosh hpos
    _ = _ := by ring

/-- Extended nonnegative real form of `rho_cosh`. -/
theorem rhoE_cosh {m : ℕ} (s : ℝ) (a b : Eu m) :
    2 * (rhoE s a * rhoE s b) ≤ rhoE s (a + b) + rhoE s (a - b) := by
  have hL : 2 * (rhoE s a * rhoE s b) = ENNReal.ofReal (2 * rho s a * rho s b) := by
    rw [rhoE, rhoE, ENNReal.ofReal_mul (mul_nonneg (by norm_num) (rho_nonneg s a)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat 2, mul_assoc]
  have hR : rhoE s (a + b) + rhoE s (a - b) =
      ENNReal.ofReal (rho s (a + b) + rho s (a - b)) := by
    rw [rhoE, rhoE, ENNReal.ofReal_add (rho_nonneg s (a + b)) (rho_nonneg s (a - b))]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal (rho_cosh s a b)

/-! ### Step (ii): Pointwise coset mass bound -/

/-- Translating a coset by an element of `Λ` leaves its Gaussian mass unchanged. -/
theorem cosetMass_add {m : ℕ} (s : ℝ) (Λ : AddSubgroup (Eu m)) (e : Eu m)
    {w : Eu m} (hw : w ∈ Λ) :
    cosetMass s Λ (e + w) = cosetMass s Λ e := by
  unfold cosetMass
  let eAdd : Λ ≃ Λ := Equiv.addLeft ⟨w, hw⟩
  rw [← eAdd.tsum_eq (fun w' : Λ => rhoE s (e + w'.1))]
  refine tsum_congr fun w' => ?_
  simp only [eAdd, Equiv.coe_addLeft, AddSubgroup.coe_add, add_assoc]

/-- For every `e ∈ Eu m`, `ρ_s(e) ρ_s(Λ) ≤ ρ_s(e + Λ)`. -/
theorem coset_mass_self {m : ℕ} (s : ℝ) (Λ : AddSubgroup (Eu m)) (e : Eu m) :
    rhoE s e * rhoMass s Λ ≤ cosetMass s Λ e := by
  have h2 : 2 * (rhoE s e * rhoMass s Λ) ≤ 2 * cosetMass s Λ e := by
    calc 2 * (rhoE s e * rhoMass s Λ)
        = ∑' w : Λ, 2 * (rhoE s e * rhoE s w.1) := by
            unfold rhoMass
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' w : Λ, (rhoE s (e + w.1) + rhoE s (e - w.1)) :=
            ENNReal.tsum_le_tsum fun w => rhoE_cosh s e w.1
      _ = (∑' w : Λ, rhoE s (e + w.1)) + (∑' w : Λ, rhoE s (e - w.1)) :=
            ENNReal.tsum_add
      _ = cosetMass s Λ e + cosetMass s Λ e := by
            congr 1
            unfold cosetMass
            rw [← (Equiv.neg Λ).tsum_eq (fun w : Λ => rhoE s (e + w.1))]
            refine tsum_congr fun w => ?_
            simp [sub_eq_add_neg]
      _ = 2 * cosetMass s Λ e := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 h2

/-- For every `e ∈ Eu m` and `w ∈ Λ`, `ρ_s(e + w) ρ_s(Λ) ≤ ρ_s(e + Λ)`. -/
theorem coset_mass {m : ℕ} (s : ℝ) (Λ : AddSubgroup (Eu m)) (e : Eu m)
    {w : Eu m} (hw : w ∈ Λ) :
    rhoE s (e + w) * rhoMass s Λ ≤ cosetMass s Λ e := by
  rw [← cosetMass_add s Λ e hw]
  exact coset_mass_self s Λ (e + w)

/-! ### Step (iii): Coset decomposition and Theorem 19.6(a) -/

/-- Decomposition of `G` into cosets of `Λ ≤ G` via chosen coset representatives. -/
noncomputable def cosetEquiv {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G) :
    (G ⧸ Λ.addSubgroupOf G) × Λ ≃ G where
  toFun p := Quotient.out p.1 + ⟨p.2.1, hΛG p.2.2⟩
  invFun g :=
    let c : G ⧸ Λ.addSubgroupOf G := QuotientAddGroup.mk g
    ⟨c, ⟨(g - Quotient.out c : G).1, by
      have hq : (QuotientAddGroup.mk g : G ⧸ Λ.addSubgroupOf G) =
          QuotientAddGroup.mk (Quotient.out c) :=
        (QuotientAddGroup.out_eq' c).symm
      change g - Quotient.out c ∈ Λ.addSubgroupOf G
      exact QuotientAddGroup.eq_iff_sub_mem.1 hq⟩⟩
  left_inv := by
    rintro ⟨c, w⟩
    have hmem : (Quotient.out c + ⟨w.1, hΛG w.2⟩ : G) - Quotient.out c ∈ Λ.addSubgroupOf G := by
      change ((Quotient.out c + ⟨w.1, hΛG w.2⟩ - Quotient.out c : G) : Eu m) ∈ Λ
      simp
    have hmk : (QuotientAddGroup.mk (Quotient.out c + ⟨w.1, hΛG w.2⟩) :
        G ⧸ Λ.addSubgroupOf G) = c := by
      calc (QuotientAddGroup.mk (Quotient.out c + ⟨w.1, hΛG w.2⟩) : G ⧸ Λ.addSubgroupOf G)
          = QuotientAddGroup.mk (Quotient.out c) := QuotientAddGroup.eq_iff_sub_mem.2 hmem
        _ = c := QuotientAddGroup.out_eq' c
    refine Prod.ext hmk (Subtype.ext ?_)
    dsimp only
    rw [hmk]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add]
    abel
  right_inv := by
    intro g
    apply Subtype.ext
    dsimp only
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub]
    abel

lemma cosetEquiv_apply {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    (c : G ⧸ Λ.addSubgroupOf G) (w : Λ) :
    (cosetEquiv hΛG (c, w) : Eu m) = (Quotient.out c : G).1 + w.1 :=
  rfl

/-- Coset decomposition of the weighted Gaussian sum on `G`: if `∑_{w ∈ Λ} p(e + w) ≤ 1` for all
`e`, then `(∑_{e ∈ G} ρ_s(e) p(e)) · ρ_s(Λ) ≤ ρ_s(G)`. -/
theorem tsum_mul_rhoMass_le {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    (s : ℝ) (p : Eu m → ℝ≥0∞) (hp : ∀ e : Eu m, ∑' w : Λ, p (e + w.1) ≤ 1) :
    (∑' e : G, rhoE s e.1 * p e.1) * rhoMass s Λ ≤ rhoMass s G := by
  let eG := cosetEquiv hΛG
  calc (∑' e : G, rhoE s e.1 * p e.1) * rhoMass s Λ
      = ∑' e : G, (rhoE s e.1 * p e.1) * rhoMass s Λ := ENNReal.tsum_mul_right.symm
    _ = ∑' q : (G ⧸ Λ.addSubgroupOf G) × Λ,
          (rhoE s (eG q).1 * p (eG q).1) * rhoMass s Λ :=
          (eG.tsum_eq (fun e : G => (rhoE s e.1 * p e.1) * rhoMass s Λ)).symm
    _ = ∑' c : G ⧸ Λ.addSubgroupOf G, ∑' w : Λ,
          (rhoE s ((Quotient.out c : G).1 + w.1) * rhoMass s Λ) *
            p ((Quotient.out c : G).1 + w.1) := by
          rw [ENNReal.tsum_prod']
          refine tsum_congr fun c => tsum_congr fun w => ?_
          simp only [eG, cosetEquiv_apply]
          ring
    _ ≤ ∑' c : G ⧸ Λ.addSubgroupOf G, ∑' w : Λ,
          cosetMass s Λ (Quotient.out c : G).1 * p ((Quotient.out c : G).1 + w.1) := by
          refine ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun w => ?_
          exact mul_le_mul_left (coset_mass s Λ (Quotient.out c : G).1 w.2) _
    _ = ∑' c : G ⧸ Λ.addSubgroupOf G,
          cosetMass s Λ (Quotient.out c : G).1 *
            (∑' w : Λ, p ((Quotient.out c : G).1 + w.1)) := by
          refine tsum_congr fun c => ?_
          rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' c : G ⧸ Λ.addSubgroupOf G, cosetMass s Λ (Quotient.out c : G).1 * 1 := by
          refine ENNReal.tsum_le_tsum fun c => ?_
          exact mul_le_mul_right (hp (Quotient.out c : G).1) _
    _ = ∑' c : G ⧸ Λ.addSubgroupOf G, ∑' w : Λ, rhoE s ((Quotient.out c : G).1 + w.1) := by
          refine tsum_congr fun c => ?_
          rw [mul_one]; rfl
    _ = ∑' q : (G ⧸ Λ.addSubgroupOf G) × Λ, rhoE s (eG q).1 := by
          rw [ENNReal.tsum_prod']
          refine tsum_congr fun c => tsum_congr fun w => ?_
          simp only [eG, cosetEquiv_apply]
    _ = rhoMass s G := eG.tsum_eq (fun e : G => rhoE s e.1)

/-- **Gaussian mass bound** ([1, Theorem 19.6(a)], extended real form): for discrete additive
subgroups `Λ ≤ G` of `Eu m`, `s > 0`, and `p : Eu m → [0, ∞]` satisfying
`∑_{w ∈ Λ} p(e + w) ≤ 1` for all `e`, if `S = ∑_{e ∈ G} D_{G,s}(e) p(e) > 0`, then
`ρ_s(Λ) ≤ S⁻¹`. -/
theorem thm196a_ennreal {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    [DiscreteTopology Λ] [DiscreteTopology G]
    {s : ℝ} (_hs : 0 < s) {p : Eu m → ℝ≥0∞}
    (hp : ∀ e : Eu m, ∑' w : Λ, p (e + w.1) ≤ 1)
    (_hS : 0 < successProb s G p) :
    rhoMass s Λ ≤ (successProb s G p)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  have hS_eq : successProb s G p = (∑' e : G, rhoE s e.1 * p e.1) * (rhoMass s G)⁻¹ := by
    unfold successProb dGauss
    simp_rw [div_eq_mul_inv, mul_right_comm]
    rw [ENNReal.tsum_mul_right]
  calc rhoMass s Λ * successProb s G p
      = ((∑' e : G, rhoE s e.1 * p e.1) * rhoMass s Λ) * (rhoMass s G)⁻¹ := by
          rw [hS_eq]; ring
    _ ≤ rhoMass s G * (rhoMass s G)⁻¹ :=
          mul_le_mul_left (tsum_mul_rhoMass_le hΛG s p hp) _
    _ ≤ 1 := ENNReal.mul_inv_le_one (rhoMass s G)

/-- **Gaussian mass bound** ([1, Theorem 19.6(a)]): for discrete additive subgroups `Λ ≤ G` of
`Eu m`, `s > 0`, and `p : Eu m → [0, 1]` with `∑_{w ∈ Λ} p(e + w) ≤ 1` for every `e`, if
`S = ∑_{e ∈ G} D_{G,s}(e) p(e) > 0`, then `ρ_s(Λ) ≤ S⁻¹`. -/
theorem thm196a {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    [DiscreteTopology Λ] [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) {p : Eu m → ℝ}
    (_hp0 : ∀ e, 0 ≤ p e) (_hp1 : ∀ e, p e ≤ 1)
    (hpsum : ∀ e : Eu m, ∑' w : Λ, ENNReal.ofReal (p (e + w.1)) ≤ 1)
    (hS : 0 < successProb s G (fun e => ENNReal.ofReal (p e))) :
    rhoMass s Λ ≤ (successProb s G (fun e => ENNReal.ofReal (p e)))⁻¹ :=
  thm196a_ennreal hΛG hs hpsum hS

/-- Real-valued form of [1, Theorem 19.6(a)]: `(ρ_s(Λ)).toReal ≤ 1 / S.toReal`. -/
theorem thm196a_real {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    [DiscreteTopology Λ] [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) {p : Eu m → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hpsum : ∀ e : Eu m, ∑' w : Λ, ENNReal.ofReal (p (e + w.1)) ≤ 1)
    (hS : 0 < successProb s G (fun e => ENNReal.ofReal (p e))) :
    (rhoMass s Λ).toReal ≤
      ((successProb s G (fun e => ENNReal.ofReal (p e))).toReal)⁻¹ := by
  have hle := thm196a hΛG hs hp0 hp1 hpsum hS
  have hne : (successProb s G (fun e => ENNReal.ofReal (p e)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 hS.ne'
  simpa [ENNReal.toReal_inv] using ENNReal.toReal_mono hne hle

/-! ### Coset-invariant decoders and `Decoder.sum_p_le` -/

/-- A coset-invariant decoder for `Λ` in `Eu m`: for each input vector `e`, a probability measure
`out e` on `Eu m` that depends only on the coset `e + Λ` ([1, Definition 19.3]). -/
structure Decoder {m : ℕ} (Λ : AddSubgroup (Eu m)) where
  /-- Output distribution on input coset `e + Λ`. -/
  out : Eu m → Measure (Eu m)
  /-- Each output distribution is a probability measure. -/
  prob : ∀ e, IsProbabilityMeasure (out e)
  /-- The output distribution depends only on the coset `e + Λ`. -/
  coset : ∀ e, ∀ w ∈ Λ, out (e + w) = out e

/-- The decoding probability `(out e) {e}` as an extended nonnegative real. -/
noncomputable def Decoder.pE {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) :
    ℝ≥0∞ :=
  D.out e {e}

/-- The decoding probability `(out e).real {e}` as a real number. -/
noncomputable def Decoder.p {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) : ℝ :=
  (D.out e).real {e}

/-- The decoding success probability on `G` at width `s`, in `[0, ∞]`. -/
noncomputable def Decoder.SE {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ)
    (G : AddSubgroup (Eu m)) (s : ℝ) : ℝ≥0∞ :=
  successProb s G D.pE

/-- The decoding success probability on `G` at width `s`, as a real number. -/
noncomputable def Decoder.S {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ)
    (G : AddSubgroup (Eu m)) (s : ℝ) : ℝ :=
  (D.SE G s).toReal

/-- The decoding failure probability `f = 1 - S` on `G` at width `s`. -/
noncomputable def Decoder.f {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ)
    (G : AddSubgroup (Eu m)) (s : ℝ) : ℝ :=
  1 - D.S G s

lemma Decoder.pE_ne_top {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) :
    D.pE e ≠ ⊤ := by
  have := D.prob e
  exact measure_ne_top (D.out e) {e}

lemma Decoder.pE_eq_ofReal_p {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) :
    ENNReal.ofReal (D.p e) = D.pE e := by
  have hne : D.out e {e} ≠ ⊤ := D.pE_ne_top e
  unfold Decoder.p Decoder.pE
  rw [measureReal_def, ENNReal.ofReal_toReal hne]

lemma Decoder.p_nonneg {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) :
    0 ≤ D.p e :=
  measureReal_nonneg

lemma Decoder.p_le_one {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (e : Eu m) :
    D.p e ≤ 1 := by
  have := D.prob e
  unfold Decoder.p
  rw [measureReal_def]
  have hle : D.out e {e} ≤ 1 := by
    calc D.out e {e} ≤ D.out e Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- For a discrete subgroup `Λ` and a coset-invariant decoder `D`, the events `{e + w}` for
`w ∈ Λ` are pairwise disjoint singletons under the same probability measure `D.out e`, so
`∑_{w ∈ Λ} (D.out (e + w)) {e + w} ≤ 1`. -/
theorem Decoder.sum_pE_le {m : ℕ} {Λ : AddSubgroup (Eu m)} [DiscreteTopology Λ]
    (D : Decoder Λ) (e : Eu m) :
    ∑' w : Λ, D.pE (e + w.1) ≤ 1 := by
  have : Countable Λ := countable_of_discrete Λ
  have := D.prob e
  have hdisj : Pairwise (Function.onFun Disjoint fun w : Λ => ({e + w.1} : Set (Eu m))) := by
    intro w₁ w₂ hne
    refine Set.disjoint_singleton.2 fun heq => hne ?_
    exact Subtype.ext (add_left_cancel heq)
  have hmeas : ∀ w : Λ, MeasurableSet ({e + w.1} : Set (Eu m)) :=
    fun _ => MeasurableSet.singleton _
  calc ∑' w : Λ, D.pE (e + w.1)
      = ∑' w : Λ, D.out e {e + w.1} := by
          refine tsum_congr fun w => ?_
          unfold Decoder.pE
          rw [D.coset e w.1 w.2]
    _ = D.out e (⋃ w : Λ, {e + w.1}) := (measure_iUnion hdisj hmeas).symm
    _ ≤ D.out e Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- Real-valued coset probability bound `∑_{w ∈ Λ} p(e + w) ≤ 1` for a coset-invariant decoder
([1, Definition 19.3]). -/
theorem Decoder.sum_p_le {m : ℕ} {Λ : AddSubgroup (Eu m)} [DiscreteTopology Λ]
    (D : Decoder Λ) (e : Eu m) :
    ∑' w : Λ, D.p (e + w.1) ≤ 1 := by
  have h1 := D.sum_pE_le e
  have h2 : (∑' w : Λ, D.pE (e + w.1)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have h3 : (∑' w : Λ, D.pE (e + w.1)).toReal = ∑' w : Λ, D.p (e + w.1) := by
    rw [ENNReal.tsum_toReal_eq (f := fun w : Λ => D.pE (e + w.1))
      (fun w => D.pE_ne_top (e + w.1))]
    refine tsum_congr fun w => ?_
    simp only [Decoder.p, Decoder.pE, measureReal_def]
  linarith

/-- Theorem 19.6(a) applied to a coset-invariant decoder ([1, Theorem 19.6(a)]). -/
theorem Decoder.thm196a {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    [DiscreteTopology Λ] [DiscreteTopology G]
    (D : Decoder Λ) {s : ℝ} (hs : 0 < s) (hS : 0 < D.SE G s) :
    rhoMass s Λ ≤ (D.SE G s)⁻¹ :=
  thm196a_ennreal hΛG hs D.sum_pE_le hS

/-- Real-valued form of Theorem 19.6(a) for a coset-invariant decoder ([1, Theorem 19.6(a)]). -/
theorem Decoder.thm196a_real {m : ℕ} {Λ G : AddSubgroup (Eu m)} (hΛG : Λ ≤ G)
    [DiscreteTopology Λ] [DiscreteTopology G]
    (D : Decoder Λ) {s : ℝ} (hs : 0 < s) (hS : 0 < D.S G s) :
    (rhoMass s Λ).toReal ≤ (D.S G s)⁻¹ := by
  have hSE : 0 < D.SE G s := pos_iff_ne_zero.2 fun h => by
    simp [Decoder.S, h] at hS
  have hle := D.thm196a hΛG hs hSE
  have hne : (D.SE G s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hSE.ne'
  simpa [Decoder.S, ENNReal.toReal_inv] using ENNReal.toReal_mono hne hle

/-! ### Concrete one-dimensional instance and counterexample -/

/-- The integer lattice `ℤ` embedded in `Eu 1`. -/
def zLat : AddSubgroup (Eu 1) where
  carrier := {x | ∃ k : ℤ, x 0 = k}
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by simp [hk, hl]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨-k, by simp [hk]⟩

/-- The half-integer lattice `(1/2) ℤ` embedded in `Eu 1`. -/
def halfZLat : AddSubgroup (Eu 1) where
  carrier := {x | ∃ k : ℤ, x 0 = (k : ℝ) / 2}
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by simp only [PiLp.add_apply, hk, hl, Int.cast_add, add_div]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨-k, by simp only [PiLp.neg_apply, hk, Int.cast_neg, neg_div]⟩

lemma zLat_le_halfZLat : zLat ≤ halfZLat := by
  rintro x ⟨k, hk⟩
  refine ⟨2 * k, ?_⟩
  push_cast
  linarith

instance instDiscreteTopologyHalfZLat : DiscreteTopology halfZLat := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  rw [Metric.isOpen_iff]
  intro b hb
  rw [Set.mem_singleton_iff.1 hb]
  refine ⟨1 / 2, by norm_num, fun c hc => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hc
  obtain ⟨ka, hka⟩ := a.2
  obtain ⟨kc, hkc⟩ := c.2
  have hsq : ‖c.1 - a.1‖ ^ 2 = (c.1 0 - a.1 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have h0 : 0 ≤ ‖c.1 - a.1‖ := norm_nonneg _
  have habs : |c.1 0 - a.1 0| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs, ← hsq]
    nlinarith
  have hkabs : |(kc - ka : ℝ)| < 1 := by
    have hdiff : c.1 0 - a.1 0 = (kc - ka : ℝ) / 2 := by linarith
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    linarith
  have hk_eq : kc = ka := by
    rw [abs_lt] at hkabs
    have hlt1 : (-1 : ℤ) < kc - ka := by exact_mod_cast hkabs.1
    have hlt2 : kc - ka < (1 : ℤ) := by exact_mod_cast hkabs.2
    omega
  rw [Set.mem_singleton_iff]
  apply Subtype.ext
  ext i
  fin_cases i
  change c.1 0 = a.1 0
  rw [hkc, hka, hk_eq]

instance instDiscreteTopologyZLat : DiscreteTopology zLat := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  rw [Metric.isOpen_iff]
  intro b hb
  rw [Set.mem_singleton_iff.1 hb]
  refine ⟨1, one_pos, fun c hc => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hc
  obtain ⟨ka, hka⟩ := a.2
  obtain ⟨kc, hkc⟩ := c.2
  have hsq : ‖c.1 - a.1‖ ^ 2 = (c.1 0 - a.1 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have h0 : 0 ≤ ‖c.1 - a.1‖ := norm_nonneg _
  have habs : |(kc - ka : ℝ)| < 1 := by
    have hdiff : c.1 0 - a.1 0 = (kc - ka : ℝ) := by linarith
    rw [← hdiff, ← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), sq_abs, ← hsq]
    nlinarith
  have hk_eq : kc = ka := by
    rw [abs_lt] at habs
    have hlt1 : (-1 : ℤ) < kc - ka := by exact_mod_cast habs.1
    have hlt2 : kc - ka < (1 : ℤ) := by exact_mod_cast habs.2
    omega
  rw [Set.mem_singleton_iff]
  apply Subtype.ext
  ext i
  fin_cases i
  change c.1 0 = a.1 0
  rw [hkc, hka, hk_eq]

/-- The Gaussian mass of `ℤ` at width `s = 1` is strictly greater than `1`. -/
theorem one_lt_rhoMass_zLat : 1 < rhoMass 1 zLat := by
  let e0 : zLat := 0
  let e1 : zLat := ⟨WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)), ⟨1, by simp⟩⟩
  have hne : e0 ≠ e1 := by
    intro h
    have h0 := congrArg (fun x : zLat => x.1 0) h
    simp [e0, e1] at h0
  have hsum : rhoE 1 e0.1 + rhoE 1 e1.1 ≤ rhoMass 1 zLat := by
    have hpair := ENNReal.sum_le_tsum (f := fun w : zLat => rhoE 1 w.1) ({e0, e1} : Finset zLat)
    simpa [Finset.sum_pair hne, rhoMass] using hpair
  have hpos : (0 : ℝ≥0∞) < rhoE 1 e1.1 := by
    unfold rhoE
    exact ENNReal.ofReal_pos.2 (rho_pos 1 e1.1)
  have he0 : rhoE 1 e0.1 = 1 := by simp [e0]
  rw [he0] at hsum
  have hlt : (1 : ℝ≥0∞) < 1 + rhoE 1 e1.1 := by
    simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top hpos
  exact lt_of_lt_of_le hlt hsum

/-- Nearest-integer representative `e ↦ e - ⌊e + 1/2⌋` in `[-1/2, 1/2)`. -/
noncomputable def roundOut (e : Eu 1) : Eu 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => e 0 - (⌊e 0 + 1 / 2⌋ : ℝ))

lemma roundOut_add_zLat (e : Eu 1) {w : Eu 1} (hw : w ∈ zLat) :
    roundOut (e + w) = roundOut e := by
  obtain ⟨k, hk⟩ := hw
  ext i
  fin_cases i
  simp only [roundOut, PiLp.toLp_apply, PiLp.add_apply, hk]
  have hfl : ⌊e 0 + (k : ℝ) + 1 / 2⌋ = ⌊e 0 + 1 / 2⌋ + k := by
    have : e 0 + (k : ℝ) + 1 / 2 = (e 0 + 1 / 2) + (k : ℝ) := by ring
    rw [this, Int.floor_add_intCast]
  rw [hfl]
  push_cast
  ring

/-- The deterministic nearest-integer rounding decoder for `zLat`. -/
noncomputable def roundDecoder : Decoder zLat where
  out e := Measure.dirac (roundOut e)
  prob e := Measure.dirac.isProbabilityMeasure
  coset e _ hw := by rw [roundOut_add_zLat e hw]

lemma roundDecoder_pE_zero : roundDecoder.pE 0 = 1 := by
  have hr : roundOut 0 = 0 := by
    ext i
    fin_cases i
    have h0 : ⌊(0 : ℝ) + 1 / 2⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
    simp only [roundOut, PiLp.toLp_apply, PiLp.zero_apply, h0, Int.cast_zero, sub_self]
  change Measure.dirac (roundOut 0) {0} = 1
  rw [hr]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton 0)

/-- Concrete instance of [1, Theorem 19.6(a)] for `m = 1`, `Λ = ℤ`, `G = (1/2) ℤ`, `s = 1`, and
the nearest-integer rounding decoder: all hypotheses hold, the success probability satisfies
`0 < S < 1`, and the conclusion `1 < ρ_1(ℤ) ≤ S⁻¹ < ∞` is a nontrivial inequality. -/
theorem thm196a_instance :
    zLat ≤ halfZLat ∧
    (0 : ℝ) < 1 ∧
    (∀ e : Eu 1, 0 ≤ roundDecoder.p e ∧ roundDecoder.p e ≤ 1) ∧
    (∀ e : Eu 1, ∑' w : zLat, ENNReal.ofReal (roundDecoder.p (e + w.1)) ≤ 1) ∧
    0 < roundDecoder.SE halfZLat 1 ∧
    roundDecoder.SE halfZLat 1 < 1 ∧
    1 < rhoMass 1 zLat ∧
    rhoMass 1 zLat ≤ (roundDecoder.SE halfZLat 1)⁻¹ ∧
    (roundDecoder.SE halfZLat 1)⁻¹ < ⊤ := by
  have hpsum : ∀ e : Eu 1, ∑' w : zLat, ENNReal.ofReal (roundDecoder.p (e + w.1)) ≤ 1 := by
    intro e
    simp_rw [roundDecoder.pE_eq_ofReal_p]
    exact roundDecoder.sum_pE_le e
  have hSpos : 0 < roundDecoder.SE halfZLat 1 := by
    have h0 : dGauss 1 halfZLat (0 : halfZLat).1 * roundDecoder.pE (0 : halfZLat).1 ≤
        roundDecoder.SE halfZLat 1 :=
      ENNReal.le_tsum (f := fun e : halfZLat => dGauss 1 halfZLat e.1 * roundDecoder.pE e.1)
        (0 : halfZLat)
    have hdg_pos : 0 < dGauss 1 halfZLat 0 := by
      unfold dGauss
      rw [rhoE_zero, one_div]
      exact ENNReal.inv_pos.2 (rhoMass_ne_top halfZLat one_pos)
    have hterm : 0 < dGauss 1 halfZLat (0 : halfZLat).1 * roundDecoder.pE (0 : halfZLat).1 := by
      change 0 < dGauss 1 halfZLat 0 * roundDecoder.pE 0
      rw [roundDecoder_pE_zero, mul_one]
      exact hdg_pos
    exact lt_of_lt_of_le hterm h0
  have hbound : rhoMass 1 zLat ≤ (roundDecoder.SE halfZLat 1)⁻¹ :=
    roundDecoder.thm196a zLat_le_halfZLat one_pos hSpos
  have hSlt : roundDecoder.SE halfZLat 1 < 1 := by
    have hinv : (1 : ℝ≥0∞) < (roundDecoder.SE halfZLat 1)⁻¹ :=
      lt_of_lt_of_le one_lt_rhoMass_zLat hbound
    rw [← ENNReal.inv_lt_inv, inv_one]
    exact hinv
  have hinv_lt_top : (roundDecoder.SE halfZLat 1)⁻¹ < ⊤ :=
    lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2 hSpos.ne')
  exact ⟨zLat_le_halfZLat, one_pos, fun e => ⟨roundDecoder.p_nonneg e, roundDecoder.p_le_one e⟩,
    hpsum, hSpos, hSlt, one_lt_rhoMass_zLat, hbound, hinv_lt_top⟩

/-- Necessity of the coset-sum hypothesis `∑_{w ∈ Λ} p(e + w) ≤ 1`: for `Λ = ℤ ≤ G = (1/2) ℤ`
and `s = 1`, taking `p ≡ 1` gives `S = 1 > 0` while `ρ_1(ℤ) > 1`, violating `ρ_1(ℤ) ≤ S⁻¹`. -/
theorem thm196a_fails_without_coset_sum :
    let p : Eu 1 → ℝ := fun _ => 1
    zLat ≤ halfZLat ∧
    (0 : ℝ) < 1 ∧
    (∀ e : Eu 1, 0 ≤ p e ∧ p e ≤ 1) ∧
    successProb 1 halfZLat (fun e => ENNReal.ofReal (p e)) = 1 ∧
    ¬ (rhoMass 1 zLat ≤ (successProb 1 halfZLat (fun e => ENNReal.ofReal (p e)))⁻¹) ∧
    ¬ ((rhoMass 1 zLat).toReal ≤
        ((successProb 1 halfZLat (fun e => ENNReal.ofReal (p e))).toReal)⁻¹) := by
  intro p
  have hS : successProb 1 halfZLat (fun e => ENNReal.ofReal (p e)) = 1 := by
    unfold successProb
    simp only [p, ENNReal.ofReal_one, mul_one]
    exact dGauss_tsum_eq_one halfZLat one_pos
  have hnotE : ¬ (rhoMass 1 zLat ≤ (successProb 1 halfZLat (fun e => ENNReal.ofReal (p e)))⁻¹) := by
    rw [hS, inv_one]
    exact not_le_of_gt one_lt_rhoMass_zLat
  have hnotR : ¬ ((rhoMass 1 zLat).toReal ≤
      ((successProb 1 halfZLat (fun e => ENNReal.ofReal (p e))).toReal)⁻¹) := by
    rw [hS, ENNReal.toReal_one, inv_one]
    have hlt : (1 : ℝ) < (rhoMass 1 zLat).toReal := by
      have hne : rhoMass 1 zLat ≠ ⊤ := rhoMass_ne_top zLat one_pos
      simpa using ENNReal.toReal_strict_mono hne one_lt_rhoMass_zLat
    exact not_le_of_gt hlt
  exact ⟨zLat_le_halfZLat, one_pos, fun _ => ⟨by norm_num, le_rfl⟩, hS, hnotE, hnotR⟩

end U11M2
