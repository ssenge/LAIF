import Mathlib
import U03T1_Correct
import U03T1_Cost

/-!
# Theorem 1: the hidden subgroup problem over `U₄(F_p)`

For primes `p ≥ 5` there is an algorithm with bounded error (success probability at least `0.76`)
making `O(√p · polylog p)` queries and `O(√p · polylog p)` further gates, assuming the three cited
statements `CitedR`, `CitedB`, `CitedQ` and the primitive-operation costs of `Prim`.
-/

namespace UnitriHSP
open U03T1

theorem SolverSpec.mono {G : Type} [Group G] {S : Type} {W : (G → S) → Law (List G)} {u u' : ℕ}
    (h : SolverSpec W u) (hu : u ≤ u') : SolverSpec W u' := by
  intro g T hg
  refine (h g T hg).trans (Law.pr_mono _ ?_)
  rintro L ⟨h1, h2⟩
  exact ⟨h1.trans hu, h2⟩

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- The number of search applications allowed: `⌈10 C √(27p/13)⌉`. -/
noncomputable def capOf (C : ℝ) (p : ℕ) : ℝ := (⌈10 * (C * Real.sqrt (27 * p / 13))⌉₊ : ℝ)

theorem capOf_bounds (C : ℝ) (hC : 1 ≤ C) (hp : 5 ≤ p) :
    10 * (C * Real.sqrt (27 * p / 13)) ≤ capOf C p ∧ capOf C p ≤ 15 * C * Real.sqrt p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 : Real.sqrt (27 * p / 13) ≤ 1.4412 * Real.sqrt p := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h2 : (2.23 : ℝ) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ 10 * (C * Real.sqrt (27 * p / 13)) by positivity)
  unfold capOf
  have h4 : C * Real.sqrt (27 * p / 13) ≤ C * (1.4412 * Real.sqrt p) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ C)]

theorem lam_ge_one (hp : 5 ≤ p) : 1 ≤ lam p := by
  unfold lam
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have : (5 : ℝ) ≤ p := by exact_mod_cast hp
  simpa using (by linarith : (2 : ℝ) ≤ p)

theorem ell_bounds (hp : 5 ≤ p) : 1 ≤ (ell p : ℝ) ∧ (ell p : ℝ) ≤ 2 * lam p := by
  have h2 : 0 < Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := p) (by norm_num) (by omega)
  have hl : 1 ≤ ell p := h2
  refine ⟨by exact_mod_cast hl, ?_⟩
  have hlam := lam_ge_one hp
  have hlt : ((ell p : ℝ) - 1) < lam p := by
    unfold lam
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : ((2 : ℝ) ^ ((ell p : ℝ) - 1)) = ((2 ^ (Nat.clog 2 p).pred : ℕ) : ℝ) := by
      have : ((ell p : ℝ) - 1) = (((Nat.clog 2 p).pred : ℕ) : ℝ) := by
        unfold ell
        obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 p = k + 1 := ⟨(Nat.clog 2 p).pred, (Nat.succ_pred_eq_of_pos h2).symm⟩
        rw [hk]; simp
      rw [this, Real.rpow_natCast]
      push_cast; rfl
    rw [this]
    exact_mod_cast h1
  linarith

/-- The primitives obtained from the cited statements. -/
theorem exists_prims {cm km cR kR cB kB C : ℝ} (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB)
    (hQ : CitedQ C) (hp : 5 ≤ p) (hm : (m : ℝ) ≤ cm * lam p ^ km) :
    ∃ P : Prims p m, PrimsSpec P C ∧ (∀ f, (P.red f).q ≤ cR * lam p ^ kR ∧ (P.red f).g ≤ cR * lam p ^ kR) ∧
      (∀ f H, Hides f H → 9 / 10 ≤ (P.red f).law.pr (RedCorrect H)) ∧ 1 ≤ P.uu ∧
      (P.uu : ℝ) ≤ cB * lam p ^ kB ∧ P.cap = capOf C p := by
  obtain ⟨red, hred1, hred2⟩ := hR p hp m hm
  obtain ⟨W10, u10, hu10, hu10', -, hs10⟩ := hB p hp m hm 1 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨W01, u01, hu01, hu01', -, hs01⟩ := hB p hp m hm 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨W11, u11, hu11, hu11', -, hs11⟩ := hB p hp m hm 1 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨hC, qs, hqs⟩ := hQ
  let uu := max u10 (max u01 u11)
  have hle10 : u10 ≤ uu := le_max_left _ _
  have hle01 : u01 ≤ uu := (le_max_left _ _).trans (le_max_right _ _)
  have hle11 : u11 ≤ uu := (le_max_right _ _).trans (le_max_right _ _)
  have huuR : (uu : ℝ) ≤ cB * lam p ^ kB := by
    rcases max_choice u10 (max u01 u11) with h | h
    · simp only [uu, h]; exact hu10'
    · simp only [uu, h]
      rcases max_choice u01 u11 with h' | h'
      · rw [h']; exact hu01'
      · rw [h']; exact hu11'
  refine ⟨⟨red, W10, W01, W11, qs, uu, capOf C p⟩, ⟨hs10.mono hle10, hs01.mono hle01, hs11.mono hle11,
    hC, hqs, (capOf_bounds C hC hp).1⟩, hred1, hred2, hu10.trans hle10, huuR, rfl⟩

/-- The algorithm with its declared worst-case costs: the reduction stage, two plain solves, the capped
search with one application cost per step, one final solve, and the output assembly. -/
noncomputable def algBox {cmul : ℝ} (cdm cS : ℝ) (prim : ∀ ℓ : ℝ, Prim cmul ℓ) (P : Prims p m)
    (f : U4 p → (Fin m → Bool)) : Box (List (U4 p)) :=
  let π := prim (ell p : ℝ)
  { law := algLaw P f
    q := (P.red f).q + 9 * P.uu * (P.cap + 3)
    g := (P.red f).g + 3 * π.solve1 P.uu m + P.cap * π.appl cdm cS P.uu m + (3 * P.uu + 1) }

/-- Theorem 1 with explicit costs. -/
theorem unitriangular_hsp_explicit (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ alg : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), (U4 p → (Fin m → Bool)) → Box (List (U4 p)),
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
        ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
          76 / 100 ≤ (alg p m f).law.pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
          (alg p m f).q ≤ cR * lam p ^ kR + 9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) ∧
          (alg p m f).g ≤ cR * lam p ^ kR + 3 * (cB * lam p ^ kB) + 1 +
            9 * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m +
            (4 + 14 * cS) * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m *
              (15 * C * Real.sqrt p) := by
  have hC : 1 ≤ C := hQ.1
  have key : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), ∃ P : Prims p m,
      5 ≤ p → (m : ℝ) ≤ cm * lam p ^ km →
      PrimsSpec P C ∧ (∀ f, (P.red f).q ≤ cR * lam p ^ kR ∧ (P.red f).g ≤ cR * lam p ^ kR) ∧
      (∀ f H, Hides f H → 9 / 10 ≤ (P.red f).law.pr (RedCorrect H)) ∧ 1 ≤ P.uu ∧
      (P.uu : ℝ) ≤ cB * lam p ^ kB ∧ P.cap = capOf C p := by
    intro p _ m
    by_cases h : 5 ≤ p ∧ (m : ℝ) ≤ cm * lam p ^ km
    · obtain ⟨P, hP⟩ := exists_prims hR hB hQ h.1 h.2
      exact ⟨P, fun _ _ => hP⟩
    · obtain ⟨_, qs, _⟩ := hQ
      refine ⟨⟨fun _ => ⟨Law.pure .cyc, 0, 0⟩, fun _ => ⟨Law.pure [], 0, 0⟩, fun _ => ⟨Law.pure [], 0, 0⟩,
        fun _ => ⟨Law.pure [], 0, 0⟩, qs, 1, 0⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose P hP using key
  refine ⟨fun p _ m f => algBox cdm cS prim (P p m) f, ?_⟩
  intro p _ hp m hm f H hf
  obtain ⟨hspec, hred, hredc, hu1, hu2, hcap⟩ := hP p m hp hm
  obtain ⟨hcap1, hcap2⟩ := capOf_bounds C hC hp
  rw [← hcap] at hcap1 hcap2
  have hel := ell_bounds hp
  have hlam := lam_ge_one hp
  have hu0 : (0 : ℝ) ≤ (P p m).uu := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hcap0 : 0 ≤ (P p m).cap := by
    have : 0 ≤ 10 * (C * Real.sqrt (27 * p / 13)) := by positivity
    linarith
  refine ⟨alg_good hp hf hspec (hredc f H hf), ?_, ?_⟩
  · show ((P p m).red f).q + 9 * (P p m).uu * ((P p m).cap + 3) ≤ _
    have h1 := (hred f).1
    have h2 : 9 * ((P p m).uu : ℝ) * ((P p m).cap + 3) ≤ 9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) := by
      have := mul_le_mul hu2 (by linarith : (P p m).cap + 3 ≤ 15 * C * Real.sqrt p + 3)
        (by linarith) (by positivity)
      nlinarith
    linarith
  · show ((P p m).red f).g + 3 * (prim (ell p : ℝ)).solve1 (P p m).uu m +
      (P p m).cap * (prim (ell p : ℝ)).appl cdm cS (P p m).uu m + (3 * (P p m).uu + 1) ≤ _
    have h1 := (hred f).2
    have hs1 := (prim (ell p : ℝ)).solve1_le hc hel.1 hu0 hm0 hd (cdm := cdm) (u := ((P p m).uu : ℝ)) (m := m)
    have ha1 := (prim (ell p : ℝ)).appl_le hc hel.1 (by exact_mod_cast hu1) hm0 hd hS (cdm := cdm) (u := ((P p m).uu : ℝ)) (m := m)
    have hv0 : 0 ≤ Prim.vconst cdm cmul (ell p : ℝ) m := by unfold Prim.vconst; nlinarith [hel.1]
    have hub : (0 : ℝ) ≤ cB * lam p ^ kB := by positivity
    set v := Prim.vconst cdm cmul (ell p : ℝ) m with hv
    set ub := cB * lam p ^ kB with hub'
    have e1 : 3 * (prim (ell p : ℝ)).solve1 (P p m).uu m ≤ 9 * ub * v := by
      have := mul_le_mul_of_nonneg_right hu2 hv0
      nlinarith
    have e2 : (P p m).cap * (prim (ell p : ℝ)).appl cdm cS (P p m).uu m ≤ (4 + 14 * cS) * ub * v * (15 * C * Real.sqrt p) := by
      have h3 : (4 + 14 * cS) * ((P p m).uu : ℝ) * v ≤ (4 + 14 * cS) * ub * v := by
        have := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ 4 + 14 * cS)
        nlinarith
      calc (P p m).cap * (prim (ell p : ℝ)).appl cdm cS (P p m).uu m
          ≤ (P p m).cap * ((4 + 14 * cS) * ((P p m).uu : ℝ) * v) := mul_le_mul_of_nonneg_left ha1 hcap0
        _ ≤ (15 * C * Real.sqrt p) * ((4 + 14 * cS) * ub * v) :=
          mul_le_mul hcap2 h3 (by positivity) (by positivity)
        _ = _ := by ring
    linarith [h1]

/-- **Theorem 1.** Assuming the cited statements, for every prime `p ≥ 5` there is an algorithm that solves the
hidden subgroup problem over `U₄(F_p)` with error at most `0.24`, using `O(√p · polylog p)` queries and
`O(√p · polylog p)` further gates (`λ = log₂ p`, the exponent `κ` and the constant `c` do not depend on `p`). -/
theorem theorem1_hsp (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ (c κ : ℝ), 0 ≤ c ∧
      ∃ alg : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), (U4 p → (Fin m → Bool)) → Box (List (U4 p)),
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
        ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
          76 / 100 ≤ (alg p m f).law.pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
          (alg p m f).q ≤ c * Real.sqrt p * lam p ^ κ ∧
          (alg p m f).g ≤ c * Real.sqrt p * lam p ^ κ := by
  obtain ⟨alg, halg⟩ := unitriangular_hsp_explicit cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB
    hc hd hS prim hR hB hQ
  have hC : 1 ≤ C := hQ.1
  obtain ⟨c, κ, hc0, hpoly⟩ := poly_bound cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB hC hc hd hS
  refine ⟨c, κ, hc0, alg, ?_⟩
  intro p _ hp m hm f H hf
  obtain ⟨h1, h2, h3⟩ := halg p hp m hm f H hf
  have hel := ell_bounds hp
  have hlam := lam_ge_one hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨q1, q2⟩ := hpoly (lam p) (Real.sqrt p) (ell p) m (cB * lam p ^ kB) (cR * lam p ^ kR) (15 * C * Real.sqrt p)
    hlam hs1 hel.1 hel.2 hm0 hm (by positivity) le_rfl (by positivity) le_rfl (by positivity) le_rfl
  exact ⟨h1, h2.trans q1, h3.trans q2⟩

end UnitriHSP
