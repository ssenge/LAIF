import Mathlib
import U03T1_Main
import U03T1_Nonvac

/-!
# Theorem 1 for the explicitly defined algorithm

This file proves the explicit and polynomial cost bounds of Theorem 1 directly for the
explicitly defined procedure `algBox` and its law `algLaw`, rather than for an existentially
quantified `Box`.

The primitive-cost parameter `prim` is restricted to nonnegative bit-lengths `0 ≤ ℓ`, since
`Prim cmul ℓ` requires `0 ≤ zc ≤ cmul * ℓ` and is therefore uninhabited for `ℓ < 0` when
`1 ≤ cmul`. On any total family `∀ ℓ : ℝ, Prim cmul ℓ`, `U03F.algBox` agrees definitionally
with `UnitriHSP.algBox`.
-/

namespace U03F

open UnitriHSP hiding algBox exists_prims
open U03T1

attribute [local instance] Classical.propDecidable

/-- The explicitly defined algorithm with its declared worst-case costs, parameterized by
primitive operation costs defined for nonnegative bit-lengths `0 ≤ ℓ`. -/
noncomputable def algBox {p : ℕ} [Fact p.Prime] {m : ℕ} {cmul : ℝ} (cdm cS : ℝ)
    (prim : ∀ ℓ : ℝ, 0 ≤ ℓ → Prim cmul ℓ) (P : Prims p m)
    (f : U4 p → (Fin m → Bool)) : Box (List (U4 p)) :=
  let π := prim (ell p : ℝ) (Nat.cast_nonneg _)
  { law := algLaw P f
    q := (P.red f).q + 9 * P.uu * (P.cap + 3)
    g := (P.red f).g + 3 * π.solve1 P.uu m + P.cap * π.appl cdm cS P.uu m + (3 * P.uu + 1) }

/-- On a total family `∀ ℓ : ℝ, Prim cmul ℓ`, `U03F.algBox` agrees definitionally with
`UnitriHSP.algBox`. -/
theorem algBox_eq_unitriHSP {p : ℕ} [Fact p.Prime] {m : ℕ} {cmul : ℝ} (cdm cS : ℝ)
    (prim : ∀ ℓ : ℝ, Prim cmul ℓ) (P : Prims p m) (f : U4 p → (Fin m → Bool)) :
    algBox cdm cS (fun ℓ _ => prim ℓ) P f = UnitriHSP.algBox cdm cS prim P f :=
  rfl

/-- For `1 ≤ cmul`, a family `∀ ℓ : ℝ, Prim cmul ℓ` over all real numbers is uninhabited,
since `0 ≤ zc ≤ cmul * ℓ` fails at `ℓ = -1`. -/
theorem prim_all_reals_false {cmul : ℝ} (hc : 1 ≤ cmul) (prim : ∀ ℓ : ℝ, Prim cmul ℓ) : False := by
  have h1 := (prim (-1)).zc_nn
  have h2 := (prim (-1)).zc_le
  linarith

/-- The law, declared query count, and declared gate count of `algBox` are fixed by definition
to the explicit formulas in terms of the primitives. -/
theorem algBox_costs_not_free {p : ℕ} [Fact p.Prime] {m : ℕ} {cmul : ℝ} (cdm cS : ℝ)
    (prim : ∀ ℓ : ℝ, 0 ≤ ℓ → Prim cmul ℓ) (P : Prims p m) (f : U4 p → (Fin m → Bool)) :
    (algBox cdm cS prim P f).law = algLaw P f ∧
    (algBox cdm cS prim P f).q = (P.red f).q + 9 * P.uu * (P.cap + 3) ∧
    (algBox cdm cS prim P f).g =
      (P.red f).g + 3 * (prim (ell p : ℝ) (Nat.cast_nonneg _)).solve1 P.uu m +
      P.cap * (prim (ell p : ℝ) (Nat.cast_nonneg _)).appl cdm cS P.uu m + (3 * P.uu + 1) :=
  ⟨rfl, rfl, rfl⟩

/-- The same definitional formulas hold for `UnitriHSP.algBox`. -/
theorem unitriHSP_algBox_costs_not_free {p : ℕ} [Fact p.Prime] {m : ℕ} {cmul : ℝ} (cdm cS : ℝ)
    (prim : ∀ ℓ : ℝ, Prim cmul ℓ) (P : Prims p m) (f : U4 p → (Fin m → Bool)) :
    (UnitriHSP.algBox cdm cS prim P f).law = algLaw P f ∧
    (UnitriHSP.algBox cdm cS prim P f).q = (P.red f).q + 9 * P.uu * (P.cap + 3) ∧
    (UnitriHSP.algBox cdm cS prim P f).g =
      (P.red f).g + 3 * (prim (ell p : ℝ)).solve1 P.uu m +
      P.cap * (prim (ell p : ℝ)).appl cdm cS P.uu m + (3 * P.uu + 1) :=
  ⟨rfl, rfl, rfl⟩

/-- Family of primitive records constructed from `CitedR`, `CitedB`, and `CitedQ`. -/
theorem exists_prims {cm km cR kR cB kB C : ℝ}
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
        PrimsSpec (P p m) C ∧
        (∀ f, ((P p m).red f).q ≤ cR * lam p ^ kR ∧ ((P p m).red f).g ≤ cR * lam p ^ kR) ∧
        (∀ f H, Hides f H → 9 / 10 ≤ ((P p m).red f).law.pr (RedCorrect H)) ∧
        1 ≤ (P p m).uu ∧
        ((P p m).uu : ℝ) ≤ cB * lam p ^ kB ∧
        (P p m).cap = capOf C p := by
  have key : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), ∃ P : Prims p m,
      5 ≤ p → (m : ℝ) ≤ cm * lam p ^ km →
      PrimsSpec P C ∧ (∀ f, (P.red f).q ≤ cR * lam p ^ kR ∧ (P.red f).g ≤ cR * lam p ^ kR) ∧
      (∀ f H, Hides f H → 9 / 10 ≤ (P.red f).law.pr (RedCorrect H)) ∧ 1 ≤ P.uu ∧
      (P.uu : ℝ) ≤ cB * lam p ^ kB ∧ P.cap = capOf C p := by
    intro p _ m
    by_cases h : 5 ≤ p ∧ (m : ℝ) ≤ cm * lam p ^ km
    · obtain ⟨P, hP⟩ := UnitriHSP.exists_prims hR hB hQ h.1 h.2
      exact ⟨P, fun _ _ => hP⟩
    · obtain ⟨_, qs, _⟩ := hQ
      refine ⟨⟨fun _ => ⟨Law.pure .cyc, 0, 0⟩, fun _ => ⟨Law.pure [], 0, 0⟩,
        fun _ => ⟨Law.pure [], 0, 0⟩, fun _ => ⟨Law.pure [], 0, 0⟩, qs, 1, 0⟩,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose P hP using key
  exact ⟨P, fun p _ hp m hm => hP p m hp hm⟩

/-- Explicit correctness and cost bounds for `algBox` given a primitive record `P` satisfying
the reduction, solver, search, and cap specifications. -/
theorem algBox_spec_of_prims {p : ℕ} [Fact p.Prime] {m : ℕ}
    {cR kR cB kB C cmul cdm cS : ℝ}
    (hcB : 0 ≤ cB) (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS)
    (prim : ∀ ℓ : ℝ, 0 ≤ ℓ → Prim cmul ℓ) (P : Prims p m)
    (hp : 5 ≤ p) (hspec : PrimsSpec P C)
    (hred : ∀ f, (P.red f).q ≤ cR * lam p ^ kR ∧ (P.red f).g ≤ cR * lam p ^ kR)
    (hredc : ∀ f H, Hides f H → 9 / 10 ≤ (P.red f).law.pr (RedCorrect H))
    (hu1 : 1 ≤ P.uu) (hu2 : (P.uu : ℝ) ≤ cB * lam p ^ kB) (hcap : P.cap = capOf C p)
    (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)) (hf : Hides f H) :
    (algBox cdm cS prim P f).law = algLaw P f ∧
    76 / 100 ≤ (algLaw P f).pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
    (algBox cdm cS prim P f).q ≤
      cR * lam p ^ kR + 9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) ∧
    (algBox cdm cS prim P f).g ≤
      cR * lam p ^ kR + 3 * (cB * lam p ^ kB) + 1 +
      9 * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m +
      (4 + 14 * cS) * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m *
        (15 * C * Real.sqrt p) := by
  have hC : 1 ≤ C := hspec.hC
  obtain ⟨hcap1, hcap2⟩ := capOf_bounds C hC hp
  rw [← hcap] at hcap1 hcap2
  have hel := ell_bounds hp
  have hlam := lam_ge_one hp
  have hu0 : (0 : ℝ) ≤ P.uu := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hcap0 : 0 ≤ P.cap := by
    have : 0 ≤ 10 * (C * Real.sqrt (27 * p / 13)) := by positivity
    linarith
  refine ⟨rfl, alg_good hp hf hspec (hredc f H hf), ?_, ?_⟩
  · show (P.red f).q + 9 * P.uu * (P.cap + 3) ≤ _
    have h1 := (hred f).1
    have h2 : 9 * (P.uu : ℝ) * (P.cap + 3) ≤
        9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) := by
      have := mul_le_mul hu2 (by linarith : P.cap + 3 ≤ 15 * C * Real.sqrt p + 3)
        (by linarith) (by positivity)
      nlinarith
    linarith
  · show (P.red f).g + 3 * (prim (ell p : ℝ) (Nat.cast_nonneg _)).solve1 P.uu m +
      P.cap * (prim (ell p : ℝ) (Nat.cast_nonneg _)).appl cdm cS P.uu m + (3 * P.uu + 1) ≤ _
    have h1 := (hred f).2
    have hs1 := (prim (ell p : ℝ) (Nat.cast_nonneg _)).solve1_le hc hel.1 hu0 hm0 hd
      (cdm := cdm) (u := (P.uu : ℝ)) (m := m)
    have ha1 := (prim (ell p : ℝ) (Nat.cast_nonneg _)).appl_le hc hel.1 (by exact_mod_cast hu1)
      hm0 hd hS (cdm := cdm) (u := (P.uu : ℝ)) (m := m)
    have hv0 : 0 ≤ Prim.vconst cdm cmul (ell p : ℝ) m := by unfold Prim.vconst; nlinarith [hel.1]
    have hub : (0 : ℝ) ≤ cB * lam p ^ kB := by positivity
    set v := Prim.vconst cdm cmul (ell p : ℝ) m with hv
    set ub := cB * lam p ^ kB with hub'
    have e1 : 3 * (prim (ell p : ℝ) (Nat.cast_nonneg _)).solve1 P.uu m ≤ 9 * ub * v := by
      have := mul_le_mul_of_nonneg_right hu2 hv0
      nlinarith
    have e2 : P.cap * (prim (ell p : ℝ) (Nat.cast_nonneg _)).appl cdm cS P.uu m ≤
        (4 + 14 * cS) * ub * v * (15 * C * Real.sqrt p) := by
      have h3 : (4 + 14 * cS) * (P.uu : ℝ) * v ≤ (4 + 14 * cS) * ub * v := by
        have := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ 4 + 14 * cS)
        nlinarith
      calc P.cap * (prim (ell p : ℝ) (Nat.cast_nonneg _)).appl cdm cS P.uu m
          ≤ P.cap * ((4 + 14 * cS) * (P.uu : ℝ) * v) := mul_le_mul_of_nonneg_left ha1 hcap0
        _ ≤ (15 * C * Real.sqrt p) * ((4 + 14 * cS) * ub * v) :=
          mul_le_mul hcap2 h3 (by positivity) (by positivity)
        _ = _ := by ring
    linarith [h1]

/-- Theorem 1 with explicit cost bounds for the explicitly defined algorithm `algBox` and its
law `algLaw`. -/
theorem algBox_spec (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, 0 ≤ ℓ → Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
        PrimsSpec (P p m) C ∧
        1 ≤ (P p m).uu ∧
        (P p m).cap = capOf C p ∧
        ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
          (algBox cdm cS prim (P p m) f).law = algLaw (P p m) f ∧
          76 / 100 ≤ (algLaw (P p m) f).pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
          (algBox cdm cS prim (P p m) f).q ≤
            cR * lam p ^ kR + 9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) ∧
          (algBox cdm cS prim (P p m) f).g ≤
            cR * lam p ^ kR + 3 * (cB * lam p ^ kB) + 1 +
            9 * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m +
            (4 + 14 * cS) * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m *
              (15 * C * Real.sqrt p) := by
  obtain ⟨P, hP⟩ := exists_prims hR hB hQ
  refine ⟨P, fun p _ hp m hm => ?_⟩
  obtain ⟨hspec, hred, hredc, hu1, hu2, hcap⟩ := hP p hp m hm
  exact ⟨hspec, hu1, hcap, fun f H hf =>
    algBox_spec_of_prims hcB hc hd hS prim (P p m) hp hspec hred hredc hu1 hu2 hcap f H hf⟩

/-- Theorem 1 in polynomial form for the explicitly defined algorithm `algBox` and its law
`algLaw`: for every prime `p ≥ 5` the success probability is at least `76 / 100` and the
declared query and gate counts are at most `c * √p * λ ^ κ` with `c, κ` independent of `p`. -/
theorem theorem1_hsp_explicit (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, 0 ≤ ℓ → Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ (c κ : ℝ), 0 ≤ c ∧
      ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
        ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
          PrimsSpec (P p m) C ∧
          1 ≤ (P p m).uu ∧
          (P p m).cap = capOf C p ∧
          ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
            (algBox cdm cS prim (P p m) f).law = algLaw (P p m) f ∧
            76 / 100 ≤ (algLaw (P p m) f).pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
            (algBox cdm cS prim (P p m) f).q ≤ c * Real.sqrt p * lam p ^ κ ∧
            (algBox cdm cS prim (P p m) f).g ≤ c * Real.sqrt p * lam p ^ κ := by
  obtain ⟨P, hP⟩ := algBox_spec cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB
    hc hd hS prim hR hB hQ
  have hC : 1 ≤ C := hQ.1
  obtain ⟨c, κ, hc0, hpoly⟩ := poly_bound cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB
    hC hc hd hS
  refine ⟨c, κ, hc0, P, ?_⟩
  intro p _ hp m hm
  obtain ⟨hspec, hu1, hcap, hmain⟩ := hP p hp m hm
  refine ⟨hspec, hu1, hcap, ?_⟩
  intro f H hf
  obtain ⟨hlaw, h1, h2, h3⟩ := hmain f H hf
  have hel := ell_bounds hp
  have hlam := lam_ge_one hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨q1, q2⟩ := hpoly (lam p) (Real.sqrt p) (ell p) m (cB * lam p ^ kB) (cR * lam p ^ kR)
    (15 * C * Real.sqrt p) hlam hs1 hel.1 hel.2 hm0 hm (by positivity) le_rfl (by positivity)
    le_rfl (by positivity) le_rfl
  exact ⟨hlaw, h1, h2.trans q1, h3.trans q2⟩

/-- Specialization of `algBox_spec` to `UnitriHSP.algBox` when `prim` is defined on all of `ℝ`. -/
theorem algBox_spec_orig (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
        PrimsSpec (P p m) C ∧
        1 ≤ (P p m).uu ∧
        (P p m).cap = capOf C p ∧
        ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
          (UnitriHSP.algBox cdm cS prim (P p m) f).law = algLaw (P p m) f ∧
          76 / 100 ≤ (algLaw (P p m) f).pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
          (UnitriHSP.algBox cdm cS prim (P p m) f).q ≤
            cR * lam p ^ kR + 9 * (cB * lam p ^ kB) * (15 * C * Real.sqrt p + 3) ∧
          (UnitriHSP.algBox cdm cS prim (P p m) f).g ≤
            cR * lam p ^ kR + 3 * (cB * lam p ^ kB) + 1 +
            9 * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m +
            (4 + 14 * cS) * (cB * lam p ^ kB) * Prim.vconst cdm cmul (ell p : ℝ) m *
              (15 * C * Real.sqrt p) :=
  algBox_spec cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB hc hd hS
    (fun ℓ _ => prim ℓ) hR hB hQ

/-- Specialization of `theorem1_hsp_explicit` to `UnitriHSP.algBox` when `prim` is defined on
all of `ℝ`. -/
theorem theorem1_hsp_explicit_orig (cm km cR kR cB kB C cmul cdm cS : ℝ)
    (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR) (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB)
    (hc : 1 ≤ cmul) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) (prim : ∀ ℓ : ℝ, Prim cmul ℓ)
    (hR : CitedR cm km cR kR) (hB : CitedB cm km cB kB) (hQ : CitedQ C) :
    ∃ (c κ : ℝ), 0 ≤ c ∧
      ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
        ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
          PrimsSpec (P p m) C ∧
          1 ≤ (P p m).uu ∧
          (P p m).cap = capOf C p ∧
          ∀ (f : U4 p → (Fin m → Bool)) (H : Subgroup (U4 p)), Hides f H →
            (UnitriHSP.algBox cdm cS prim (P p m) f).law = algLaw (P p m) f ∧
            76 / 100 ≤ (algLaw (P p m) f).pr (fun L => Subgroup.closure {x | x ∈ L} = H) ∧
            (UnitriHSP.algBox cdm cS prim (P p m) f).q ≤ c * Real.sqrt p * lam p ^ κ ∧
            (UnitriHSP.algBox cdm cS prim (P p m) f).g ≤ c * Real.sqrt p * lam p ^ κ :=
  theorem1_hsp_explicit cm km cR kR cB kB C cmul cdm cS hcm hkm hcR hkR hcB hkB hc hd hS
    (fun ℓ _ => prim ℓ) hR hB hQ

/-! ### Non-vacuity of all hypotheses and a failing cap instance -/

/-- Concrete primitive operation costs for `cmul = 1` and `0 ≤ ℓ`. -/
def unitPrim (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : Prim 1 ℓ where
  mulc := ℓ ^ 2
  addc := ℓ ^ 2
  zc := ℓ
  mulc_le := by simp
  addc_le := by simp
  zc_le := by simp
  mulc_nn := sq_nonneg ℓ
  addc_nn := sq_nonneg ℓ
  zc_nn := hℓ

/-- The table reduction satisfies `CitedR 1 0 1 0`. -/
theorem nonvac_citedR : CitedR 1 0 1 0 := by
  intro p _ _ m _
  refine ⟨fun f => ⟨Law.pure (RedOut.done (tableList f)), 0, 0⟩, ?_, ?_⟩
  · intro f
    simp only [Real.rpow_zero, mul_one]
    exact ⟨by norm_num, by norm_num⟩
  · intro f H hf
    exact table_red hf

/-- The exact search satisfies `CitedQ 1`. -/
theorem nonvac_citedQ : CitedQ 1 :=
  ⟨le_rfl, exactSearch, (tablePrims_spec (p := 5) (m := 0) le_rfl).qs⟩

private theorem exists_gen_over {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (K T : Subgroup G), K ≤ T → Nat.card T ∣ p ^ k * Nat.card K →
      ∃ L : List G, L.length ≤ k ∧ K ⊔ Subgroup.closure {x | x ∈ L} = T := by
  intro k
  induction k with
  | zero =>
    intro K T hKT hdvd
    simp only [pow_zero, one_mul] at hdvd
    have hle : Nat.card T ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos hdvd
    refine ⟨[], le_rfl, ?_⟩
    simp only [List.not_mem_nil, Set.ofPred_false, Subgroup.closure_empty, sup_bot_eq]
    exact Subgroup.eq_of_le_of_card_ge hKT hle
  | succ k ih =>
    intro K T hKT hdvd
    by_cases hEq : K = T
    · refine ⟨[], Nat.zero_le _, ?_⟩
      simp only [List.not_mem_nil, Set.ofPred_false, Subgroup.closure_empty, sup_bot_eq, hEq]
    · have hex : ∃ x ∈ T, x ∉ K := by
        by_contra h
        push Not at h
        exact hEq (le_antisymm hKT fun x hx => h x hx)
      obtain ⟨x, hxT, hxK⟩ := hex
      let K' : Subgroup G := K ⊔ Subgroup.closure {x}
      have hKK' : K < K' := lt_of_le_of_ne le_sup_left fun h =>
        hxK (by rw [h]; exact Subgroup.mem_sup_right (S := K) (Subgroup.subset_closure (Set.mem_singleton x)))
      have hK'T : K' ≤ T :=
        sup_le hKT ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hxT))
      have hcard_lt : Nat.card K < Nat.card K' := Subgroup.card_lt_of_lt hKK'
      obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hKK'.le
      obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hK'T
      have hKpos : 0 < Nat.card K := Nat.card_pos
      have ha_gt : 1 < a := by
        by_contra ha1
        have : a ≤ 1 := by omega
        have : Nat.card K' ≤ Nat.card K := by rw [ha]; nlinarith
        omega
      have hab : a * b ∣ p ^ (k + 1) := by
        have h1 : Nat.card K * (a * b) ∣ Nat.card K * p ^ (k + 1) := by
          rw [← mul_assoc, ← ha, ← hb, mul_comm (Nat.card K)]
          exact hdvd
        exact (mul_dvd_mul_iff_left hKpos.ne').mp h1
      have ha_dvd : a ∣ p ^ (k + 1) := dvd_trans (dvd_mul_right a b) hab
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
      have hp_dvd_a : p ∣ a := by
        cases j with
        | zero => simp only [pow_zero] at hj; omega
        | succ j' => exact ⟨p ^ j', by rw [hj, pow_succ']⟩
      obtain ⟨a', ha'⟩ := hp_dvd_a
      have hdiv' : Nat.card T ∣ p ^ k * Nat.card K' := by
        obtain ⟨c, hc⟩ := hab
        refine ⟨c * a', ?_⟩
        have hp1 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        calc p ^ k * Nat.card K'
            = p ^ k * (Nat.card K * (p * a')) := by rw [ha, ha']
          _ = (p * p ^ k) * Nat.card K * a' := by ring
          _ = (a * b * c) * Nat.card K * a' := by rw [← hp1, hc]
          _ = (Nat.card K * a * b) * (c * a') := by ring
          _ = Nat.card T * (c * a') := by rw [hb, ha]
      obtain ⟨L', hlen', hgen'⟩ := ih K' T hK'T hdiv'
      refine ⟨x :: L', by simp; omega, ?_⟩
      have hset : {y : G | y ∈ x :: L'} = {x} ∪ {y : G | y ∈ L'} := by
        ext y; simp
      rw [hset, Subgroup.closure_union, ← sup_assoc]
      exact hgen'

private theorem card_Gd (p : ℕ) [Fact p.Prime] (u w : ZMod p) : Nat.card (Gd p u w) = p ^ 5 := by
  have e : Gd p u w ≃ ZMod p × ZMod p × ZMod p × ZMod p × ZMod p :=
    { toFun := fun g => (g.v.1, g.v.2.1, g.v.2.2.1, g.v.2.2.2, g.k)
      invFun := fun x => ⟨(x.1, x.2.1, x.2.2.1, x.2.2.2.1), x.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-- Every subgroup of `Gd p u w` has a generating list of length at most `5`. -/
theorem exists_five_gens {p : ℕ} [Fact p.Prime] {u w : ZMod p} (T : Subgroup (Gd p u w)) :
    ∃ L : List (Gd p u w), L.length ≤ 5 ∧ Subgroup.closure {x | x ∈ L} = T := by
  have hcard : Nat.card T ∣ p ^ 5 * Nat.card (⊥ : Subgroup (Gd p u w)) := by
    rw [Subgroup.card_bot, mul_one, ← card_Gd p u w]
    exact Subgroup.card_subgroup_dvd_card T
  obtain ⟨L, hlen, hgen⟩ := exists_gen_over (Fact.out : p.Prime) 5 ⊥ T bot_le hcard
  rw [bot_sup_eq] at hgen
  exact ⟨L, hlen, hgen⟩

/-- A list of at most `5` generators for the subgroup hidden by `g`, if one exists. -/
noncomputable def smallGenList {p : ℕ} [Fact p.Prime] {m : ℕ} {u w : ZMod p}
    (g : Gd p u w → (Fin m → Bool)) : List (Gd p u w) :=
  if h : ∃ T : Subgroup (Gd p u w), HidG g T then
    Classical.choose (exists_five_gens (Classical.choose h))
  else []

/-- The exact 5-generator solver satisfies `SolverSpec` with bound `uu = 5`. -/
theorem smallGenSolver_spec {p : ℕ} [Fact p.Prime] {m : ℕ} {u w : ZMod p} :
    SolverSpec (fun g : Gd p u w → (Fin m → Bool) => Law.pure (smallGenList g)) 5 := by
  intro g T hT
  have hex : ∃ T' : Subgroup (Gd p u w), HidG g T' := ⟨T, hT⟩
  have hEq : Classical.choose hex = T := by
    have hT' := Classical.choose_spec hex
    ext x
    have h1 := hT' 1 x
    have h2 := hT 1 x
    simp only [inv_one, one_mul] at h1 h2
    exact h1.symm.trans h2
  have hlist : smallGenList g = Classical.choose (exists_five_gens T) := by
    unfold smallGenList
    rw [dite_eq_left hex]
    exact congrArg (fun S => Classical.choose (exists_five_gens S)) hEq
  have hspec := Classical.choose_spec (exists_five_gens T)
  dsimp only
  rw [hlist]
  rw [Law.pr_pure_of (P := fun L : List (Gd p u w) =>
    L.length ≤ 5 ∧ Subgroup.closure {x | x ∈ L} = T) hspec]
  norm_num

/-- The 5-generator solver satisfies `CitedB 1 0 5 0`. -/
theorem nonvac_citedB : CitedB 1 0 5 0 := by
  intro p _ _ m _ u w _
  refine ⟨fun g => ⟨Law.pure (smallGenList g), 0, 0⟩, 5, by omega, ?_, ?_, ?_⟩
  · simp only [Real.rpow_zero, mul_one]; norm_num
  · intro g; exact ⟨by norm_num, by norm_num⟩
  · exact smallGenSolver_spec

/-- Concrete primitive record at `p = 5`, `m = 0` with `uu = 5` and `cap = capOf 1 5`. -/
noncomputable def fivePrims : Prims 5 0 where
  red f := ⟨Law.pure (RedOut.done (tableList f)), 0, 0⟩
  W10 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  W01 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  W11 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  qs := exactSearch
  uu := 5
  cap := capOf 1 5

/-- The concrete primitive record `fivePrims` satisfies `PrimsSpec` with `C = 1`. -/
theorem fivePrims_spec : PrimsSpec fivePrims 1 where
  w10 := smallGenSolver_spec
  w01 := smallGenSolver_spec
  w11 := smallGenSolver_spec
  hC := le_rfl
  qs := (tablePrims_spec (p := 5) (m := 0) le_rfl).qs
  cap := (capOf_bounds 1 le_rfl le_rfl).1

/-- Non-vacuity of `algBox_spec` and `theorem1_hsp_explicit`: all parameter, primitive-cost,
and cited-procedure hypotheses hold simultaneously for explicit values, yielding concrete
success and cost bounds at `p = 5`, `m = 0`, `H = ⊤`. -/
theorem algBox_spec_nonvac :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 5 ∧ (0 : ℝ) ≤ 0 ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
    CitedR 1 0 1 0 ∧ CitedB 1 0 5 0 ∧ CitedQ 1 ∧
    ∃ (c κ : ℝ), 0 ≤ c ∧
      ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
        let f : U4 5 → (Fin 0 → Bool) := fun _ i => i.elim0
        Hides f ⊤ ∧
        PrimsSpec (P 5 0) 1 ∧
        (algBox 1 1 unitPrim (P 5 0) f).law = algLaw (P 5 0) f ∧
        76 / 100 ≤ (algLaw (P 5 0) f).pr (fun L => Subgroup.closure {x | x ∈ L} = ⊤) ∧
        (algBox 1 1 unitPrim (P 5 0) f).q ≤ c * Real.sqrt 5 * lam 5 ^ κ ∧
        (algBox 1 1 unitPrim (P 5 0) f).g ≤ c * Real.sqrt 5 * lam 5 ^ κ := by
  refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl,
    nonvac_citedR, nonvac_citedB, nonvac_citedQ, ?_⟩
  obtain ⟨c, κ, hc0, P, hP⟩ := theorem1_hsp_explicit 1 0 1 0 5 0 1 1 1 1
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    le_rfl le_rfl le_rfl unitPrim nonvac_citedR nonvac_citedB nonvac_citedQ
  refine ⟨c, κ, hc0, P, ?_⟩
  intro f
  have hm : ((0 : ℕ) : ℝ) ≤ 1 * lam 5 ^ (0 : ℝ) := by simp
  obtain ⟨hspec, -, -, hmain⟩ := hP 5 le_rfl 0 hm
  have hf : Hides f ⊤ := by
    intro x y
    simp only [Subgroup.mem_top, iff_true]
    funext i; exact i.elim0
  obtain ⟨hlaw, hpr, hq, hg⟩ := hmain f ⊤ hf
  rw [Nat.cast_ofNat] at hq hg
  exact ⟨hf, hspec, hlaw, hpr, hq, hg⟩

/-- Failing case with explicit numbers at `p = 5`, `m = 0`: replacing `fivePrims.cap` by `100`
preserves `PrimsSpec`, fixes `(algBox 1 1 unitPrim P_bad f).q = 4635`, and violates the
explicit query bound `1 * lam 5 ^ 0 + 9 * (5 * lam 5 ^ 0) * (15 * 1 * √5 + 3) ≤ 2161`. -/
theorem algBox_cap_fail :
    let f : U4 5 → (Fin 0 → Bool) := fun _ i => i.elim0
    let P_bad : Prims 5 0 := { fivePrims with cap := 100 }
    let qBound : ℝ := 1 * lam 5 ^ (0 : ℝ) + 9 * (5 * lam 5 ^ (0 : ℝ)) * (15 * 1 * Real.sqrt 5 + 3)
    PrimsSpec fivePrims 1 ∧
    (algBox 1 1 unitPrim fivePrims f).q ≤ qBound ∧
    PrimsSpec P_bad 1 ∧
    (algBox 1 1 unitPrim P_bad f).q = 4635 ∧
    ¬ ((algBox 1 1 unitPrim P_bad f).q ≤ qBound) := by
  intro f P_bad qBound
  have hgood := algBox_spec_of_prims (p := 5) (m := 0) (cR := 1) (kR := 0) (cB := 5) (kB := 0)
    (C := 1) (cmul := 1) (cdm := 1) (cS := 1)
    (by norm_num) le_rfl le_rfl le_rfl unitPrim fivePrims le_rfl fivePrims_spec
    (fun _ => by simp only [fivePrims, Real.rpow_zero, mul_one]; exact ⟨by norm_num, by norm_num⟩)
    (fun g H hg => table_red hg)
    (by decide) (by simp only [fivePrims, Real.rpow_zero, mul_one]; norm_num) rfl f ⊤
    (fun x y => by simp only [Subgroup.mem_top, iff_true]; funext i; exact i.elim0)
  have hbad_spec : PrimsSpec P_bad 1 :=
    { w10 := fivePrims_spec.w10
      w01 := fivePrims_spec.w01
      w11 := fivePrims_spec.w11
      hC := le_rfl
      qs := fivePrims_spec.qs
      cap := by
        show 10 * (1 * Real.sqrt (27 * ((5 : ℕ) : ℝ) / 13)) ≤ 100
        have hsqrt : Real.sqrt (27 * ((5 : ℕ) : ℝ) / 13) ≤ 10 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        linarith }
  have hbad_q : (algBox 1 1 unitPrim P_bad f).q = 4635 := by
    simp only [algBox, P_bad, fivePrims]
    norm_num
  have hbound_le : qBound ≤ 2161 := by
    have hsqrt5 : Real.sqrt 5 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    simp only [qBound, Real.rpow_zero, mul_one]
    linarith
  have hgood_q : (algBox 1 1 unitPrim fivePrims f).q ≤ qBound := by
    simpa only [qBound, Nat.cast_ofNat] using hgood.2.2.1
  refine ⟨fivePrims_spec, hgood_q, hbad_spec, hbad_q, ?_⟩
  linarith

end U03F
