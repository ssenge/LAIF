import Mathlib

/-!
# White-box realizable learning of intersection-closed classes: combinatorial and arithmetic steps

The closure of a set in a class closed under intersections, the shattering of minimal spanning sets, the bound on
essential points by the VC dimension, the success bound of one randomized Grover trial, the arithmetic of the time
to reach error `s`, the integral bound on the cost before error `ε`, and the closure of the positives of several runs.
-/

open Finset Real

namespace WhiteboxPAC

variable {X : Type*} (C : Set (Set X))

/-- Closure of `T` in `C`: the intersection of all members of `C` that contain `T`. -/
def cl (T : Set X) : Set X := ⋂₀ {h | h ∈ C ∧ T ⊆ h}

theorem subset_cl (T : Set X) : T ⊆ cl C T :=
  Set.subset_sInter fun _ hh => hh.2

theorem cl_mono {T T' : Set X} (hT : T ⊆ T') : cl C T ⊆ cl C T' :=
  Set.sInter_subset_sInter fun _ hh => ⟨hh.1, hT.trans hh.2⟩

theorem cl_le {T h : Set X} (hh : h ∈ C) (hT : T ⊆ h) : cl C T ⊆ h :=
  Set.sInter_subset_of_mem ⟨hh, hT⟩

/-- Closure stays in `C` when `C` is closed under nonempty intersections and some member contains `T`. -/
theorem cl_mem (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) {T : Set X} (hT : ∃ h ∈ C, T ⊆ h) :
    cl C T ∈ C := by
  obtain ⟨h, hh, hTh⟩ := hT
  exact hC _ (fun _ hg => hg.1) ⟨h, hh, hTh⟩

/-- A minimal spanning set is shattered: every subset `T` of `S` is cut out by a member of `C`. -/
theorem shattered_of_minimal (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) {S : Set X}
    (hS : ∃ h ∈ C, S ⊆ h) (hmin : ∀ s ∈ S, cl C (S \ {s}) ≠ cl C S) :
    ∀ T ⊆ S, ∃ h ∈ C, h ∩ S = T := by
  obtain ⟨h₀, hh₀, hSh₀⟩ := hS
  intro T hTS
  refine ⟨cl C T, cl_mem C hC ⟨h₀, hh₀, hTS.trans hSh₀⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨hxT, hxS⟩
    by_contra hx
    have hsub : T ⊆ S \ {x} := fun y hy => ⟨hTS hy, fun hyx => hx (hyx ▸ hy)⟩
    have hx' : x ∈ cl C (S \ {x}) := cl_mono C hsub hxT
    have hmem : cl C (S \ {x}) ∈ C :=
      cl_mem C hC ⟨h₀, hh₀, Set.diff_subset.trans hSh₀⟩
    have hSsub : S ⊆ cl C (S \ {x}) := by
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ hx'
      · exact subset_cl C _ ⟨hy, hyx⟩
    exact hmin x hxS (le_antisymm (cl_mono C Set.diff_subset) (cl_le C hmem hSsub))
  · intro hxT
    exact ⟨subset_cl C T hxT, hTS hxT⟩

/-- An essential point of `S` (its removal changes the closure) lies in every subset with the same closure. -/
theorem essential_mem {S M : Set X} {x : X} (hMS : M ⊆ S) (hM : cl C M = cl C S)
    (hx : cl C (S \ {x}) ≠ cl C S) : x ∈ M := by
  by_contra hxM
  have hsub : M ⊆ S \ {x} := fun y hy => ⟨hMS hy, fun hyx => hxM (hyx ▸ hy)⟩
  exact hx (le_antisymm (cl_mono C Set.diff_subset) (hM ▸ cl_mono C hsub))

/-- Essential points are at most the VC dimension `d`, for a class closed under nonempty intersections. -/
theorem essential_card (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) {d : ℕ}
    (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    (S : Finset X) (hS : ∃ h ∈ C, (S : Set X) ⊆ h) :
    (S.filter (fun x => cl C ((S : Set X) \ {x}) ≠ cl C S)).card ≤ d := by
  classical
  obtain ⟨M, hMmem, hMmin⟩ := ((Finset.powerset S).filter
    (fun M : Finset X => cl C (M : Set X) = cl C (S : Set X))).exists_min_image
    (fun M : Finset X => M.card) ⟨S, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hMmem
  obtain ⟨hMS, hMcl⟩ := hMmem
  have hMS' : (M : Set X) ⊆ S := by exact_mod_cast hMS
  have hmin : ∀ s ∈ (M : Set X), cl C ((M : Set X) \ {s}) ≠ cl C M := by
    intro s hs heq
    have hs' : s ∈ M := hs
    have hlt : (M.erase s).card < M.card := Finset.card_erase_lt_of_mem hs'
    have hmem : M.erase s ∈ (Finset.powerset S).filter
        (fun M : Finset X => cl C (M : Set X) = cl C (S : Set X)) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset s M).trans hMS, ?_⟩
      rw [Finset.coe_erase, heq, hMcl]
    exact absurd (hMmin _ hmem) (not_le.mpr hlt)
  have hshat := shattered_of_minimal C hC
    (let ⟨h, hh, hSh⟩ := hS; ⟨h, hh, hMS'.trans hSh⟩) hmin
  have hMd : M.card ≤ d := hVC M hshat
  refine le_trans (Finset.card_le_card ?_) hMd
  intro x hx
  rw [Finset.mem_filter] at hx
  exact_mod_cast essential_mem C hMS' hMcl hx.2

/-- Content: for the class of all subsets of `Fin 2`, the closure is the identity and both points of the full set
are essential, so the bound `d = 2` is attained. -/
theorem essential_content :
    ((Finset.univ : Finset (Fin 2)).filter
      (fun x => cl (Set.univ : Set (Set (Fin 2))) ((Finset.univ : Finset (Fin 2)) \ {x} : Set (Fin 2)) ≠
        cl Set.univ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)))).card = 2 := by
  classical
  have hcl : ∀ T : Set (Fin 2), cl (Set.univ : Set (Set (Fin 2))) T = T := fun T =>
    le_antisymm (cl_le _ (Set.mem_univ T) le_rfl) (subset_cl _ T)
  have : ∀ x : Fin 2, cl (Set.univ : Set (Set (Fin 2))) ((Finset.univ : Finset (Fin 2)) \ {x} : Set (Fin 2)) ≠
      cl Set.univ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by
    intro x h
    rw [hcl, hcl] at h
    have hx : x ∈ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by simp
    rw [← h] at hx
    exact hx.2 rfl
  rw [Finset.filter_true_of_mem (fun x _ => this x)]
  rfl

/-- One randomized Grover trial with budget `B` succeeds with probability `1/2 − sin(4Bθ)/(4B sin 2θ)`;
this is at least `1/4` once `B sin 2θ ≥ 1`. -/
theorem grover_trial {B θ : ℝ} (hB : 0 < B) (hs : 0 < Real.sin (2 * θ)) (h : 1 ≤ B * Real.sin (2 * θ)) :
    1 / 4 ≤ 1 / 2 - Real.sin (4 * B * θ) / (4 * B * Real.sin (2 * θ)) := by
  have hden : 0 < 4 * B * Real.sin (2 * θ) := by positivity
  have h1 : Real.sin (4 * B * θ) ≤ 1 := Real.sin_le_one _
  have h2 : Real.sin (4 * B * θ) / (4 * B * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- Content: the trial bound can fail without the budget condition (sin(4Bθ) = 1 with a tiny denominator). -/
theorem grover_content : ¬ ((1 : ℝ) / 4 ≤ 1 / 2 - 1 / (4 * 1 * (1 / 8))) := by norm_num

/-- Time to error `s`: `2 ⌈2d/s⌉ ≤ 6d/s` for `0 < s ≤ 1` and `d ≥ 1`. -/
theorem time_bound {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hs1 : s ≤ 1) :
    2 * (⌈2 * d / s⌉ : ℝ) ≤ 6 * d / s := by
  have hc : (⌈2 * d / s⌉ : ℝ) < 2 * d / s + 1 := Int.ceil_lt_add_one _
  have h2 : 2 ≤ 2 * d / s := by
    rw [le_div_iff₀ hs]
    nlinarith
  have : 6 * d / s = 2 * (2 * d / s) + 2 * d / s := by ring
  linarith

/-- Content: the time bound needs `d ≥ 1`: at `d = 1/10`, `s = 1` the left side is `2` and the right side `3/5`. -/
theorem time_content : ¬ (2 * (⌈2 * (1 / 10 : ℝ) / 1⌉ : ℝ) ≤ 6 * (1 / 10) / 1) := by
  have h : ⌈2 * (1 / 10 : ℝ) / 1⌉ = 1 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [h]; norm_num

/-- Cost before error `ε`: `√ε · 6d/ε + ∫_ε^1 3d s^{-3/2} ds ≤ 12 d / √ε` for `0 < ε ≤ 1`, `d ≥ 0`. -/
theorem cost_integral {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.sqrt ε * (6 * d / ε) + ∫ s in ε..1, 3 * d * s ^ (-(3 / 2 : ℝ)) ≤ 12 * d / Real.sqrt ε := by
  have h0 : (0 : ℝ) ∉ Set.uIcc ε 1 := by
    rw [Set.uIcc_of_le hε1]
    exact fun h => absurd h.1 (not_le.mpr hε)
  have hint : ∫ s in ε..1, s ^ (-(3 / 2 : ℝ)) = (1 ^ (-(3 / 2 : ℝ) + 1) - ε ^ (-(3 / 2 : ℝ) + 1)) /
      (-(3 / 2 : ℝ) + 1) :=
    integral_rpow (Or.inr ⟨by norm_num, h0⟩)
  rw [intervalIntegral.integral_const_mul, hint]
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpow : ε ^ (-(3 / 2 : ℝ) + 1) = 1 / Real.sqrt ε := by
    rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2) by norm_num, Real.rpow_neg hε.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  rw [hpow, Real.one_rpow]
  have hε' : Real.sqrt ε * (6 * d / ε) = 6 * d / Real.sqrt ε := by
    have hsqsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    field_simp
    nlinarith [hsqsq]
  rw [hε']
  have hfrac : 3 * d * ((1 - 1 / Real.sqrt ε) / (-(3 / 2 : ℝ) + 1)) = 6 * d / Real.sqrt ε - 6 * d := by
    field_simp
    ring
  rw [hfrac]
  have : 6 * d / Real.sqrt ε + (6 * d / Real.sqrt ε - 6 * d) = 12 * d / Real.sqrt ε - 6 * d := by ring
  rw [this]
  linarith

/-- Content: the left side is not small: at `d = 1`, `ε = 1/4` its first term alone is `12`, against `24` on the right. -/
theorem cost_content : Real.sqrt (1 / 4) * (6 * 1 / (1 / 4)) = 12 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Confidence step: the closure of all positives of several runs contains each run's output and lies in the target,
so its error region `c \ cl S` is inside every run's error region. -/
theorem union_closure {S₁ S c : Set X} (hsub : S₁ ⊆ S) (hc : c ∈ C) (hSc : S ⊆ c) :
    cl C S₁ ⊆ cl C S ∧ cl C S ⊆ c ∧ c \ cl C S ⊆ c \ cl C S₁ :=
  ⟨cl_mono C hsub, cl_le C hc hSc, Set.diff_subset_diff_right (cl_mono C hsub)⟩

/-- Content: the union can be strictly better: for all subsets of `Fin 2`, `cl {0} ≠ cl {0, 1}`. -/
theorem union_content : cl (Set.univ : Set (Set (Fin 2))) {0} ≠ cl Set.univ {0, 1} := by
  have hcl : ∀ T : Set (Fin 2), cl (Set.univ : Set (Set (Fin 2))) T = T := fun T =>
    le_antisymm (cl_le _ (Set.mem_univ T) le_rfl) (subset_cl _ T)
  rw [hcl, hcl]
  intro h
  have : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
  rw [← h] at this
  exact absurd (Set.mem_singleton_iff.mp this) (by decide)

end WhiteboxPAC
