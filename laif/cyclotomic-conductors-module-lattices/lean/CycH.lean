import Mathlib
import CycC
import CycF

/-!
# Probabilistic and reduction statements of Theorems 10, 11 and 21 (conductor `c`)

Model.  Probability is a finite weighted space (`Dist`), events are predicates, and randomized algorithms are
random variables on such a space (an abstract oracle model).  Results of other papers are named hypotheses
`def Name : Prop`; the reductions, rescalings, transfers and arithmetic of the statements are lemmas.
-/

open Finset BigOperators Classical

namespace CycH

/-! ## 0. Finite probability spaces -/

/-- A finite probability space: nonnegative weights with total mass one. -/
structure Dist (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

namespace Dist
variable {Ω : Type*} [Fintype Ω] (D : Dist Ω)

/-- Probability of an event. -/
noncomputable def pr (E : Ω → Prop) : ℝ := ∑ ω, if E ω then D.w ω else 0

lemma pr_nonneg (E : Ω → Prop) : 0 ≤ D.pr E :=
  sum_nonneg fun ω _ => by split_ifs <;> simp [D.nonneg]

lemma pr_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : D.pr E ≤ D.pr F :=
  sum_le_sum fun ω _ => by
    by_cases hE : E ω
    · simp [hE, h ω hE]
    · simp only [hE, if_false]; split_ifs <;> simp [D.nonneg]

lemma pr_true : D.pr (fun _ => True) = 1 := by simp [pr, D.sum_one]

lemma pr_le_one (E : Ω → Prop) : D.pr E ≤ 1 := by
  simpa [D.pr_true] using D.pr_mono (E := E) (F := fun _ => True) (by simp)

lemma pr_add_compl (E : Ω → Prop) : D.pr E + D.pr (fun ω => ¬ E ω) = 1 := by
  unfold pr
  rw [← sum_add_distrib, ← D.sum_one]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

lemma pr_or_le (E F : Ω → Prop) : D.pr (fun ω => E ω ∨ F ω) ≤ D.pr E + D.pr F := by
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases h1 : E ω <;> by_cases h2 : F ω <;> simp [h1, h2, D.nonneg]

lemma pr_or3_le (E F G : Ω → Prop) :
    D.pr (fun ω => E ω ∨ F ω ∨ G ω) ≤ D.pr E + D.pr F + D.pr G := by
  have := D.pr_or_le E (fun ω => F ω ∨ G ω)
  have := D.pr_or_le F G
  linarith

/-- `Pr[E ∧ F] ≥ Pr[E] - Pr[¬F]`. -/
lemma pr_and_ge (E F : Ω → Prop) : D.pr E - D.pr (fun ω => ¬ F ω) ≤ D.pr (fun ω => E ω ∧ F ω) := by
  have h1 : D.pr E ≤ D.pr (fun ω => (E ω ∧ F ω) ∨ ¬ F ω) :=
    D.pr_mono (fun ω h => by by_cases hF : F ω <;> simp [h, hF])
  have := D.pr_or_le (fun ω => E ω ∧ F ω) (fun ω => ¬ F ω)
  linarith

/-- The uniform distribution. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Dist Ω where
  w _ := 1 / (Fintype.card Ω : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    simp [Finset.sum_const, Finset.card_univ]

lemma pr_uniform [Nonempty Ω] (E : Ω → Prop) :
    (uniform Ω).pr E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold pr uniform
  rw [← sum_filter]
  simp [Finset.sum_const, div_eq_mul_inv, mul_comm]

/-- `T` independent copies. -/
noncomputable def pi (T : ℕ) : Dist (Fin T → Ω) where
  w f := ∏ i, D.w (f i)
  nonneg f := prod_nonneg fun i _ => D.nonneg _
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset Ω)) (fun _ ω => D.w ω)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp [D.sum_one]

/-- All `T` independent copies lie in the event `E`: the probability is `Pr[E]^T`. -/
lemma pr_pi_all (T : ℕ) (E : Ω → Prop) :
    (D.pi T).pr (fun f => ∀ i, E (f i)) = (D.pr E) ^ T := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset Ω))
    (fun _ ω => if E ω then D.w ω else 0)
  rw [Fintype.piFinset_univ] at h
  have e : (D.pr E) ^ T = ∏ _i : Fin T, ∑ ω, if E ω then D.w ω else 0 := by
    simp [Finset.prod_const, pr]
  rw [e, h]
  unfold pr
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.prod_ite_zero]
  simp [pi]

/-- An event depending on one coordinate of the product space has its marginal probability. -/
lemma pr_pi_coord (T : ℕ) (i : Fin T) (P : Ω → Prop) :
    (D.pi T).pr (fun f => P (f i)) = D.pr P := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset Ω))
    (fun j ω => if j = i then (if P ω then D.w ω else 0) else D.w ω)
  rw [Fintype.piFinset_univ] at h
  have hl : ∏ j : Fin T, ∑ ω, (if j = i then (if P ω then D.w ω else 0) else D.w ω) = D.pr P := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    have h1 : ∏ j ∈ univ.erase i, ∑ ω, (if j = i then (if P ω then D.w ω else 0) else D.w ω) = 1 :=
      prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj, D.sum_one]
    rw [h1, mul_one]
    simp [pr]
  rw [← hl, h]
  unfold pr
  refine sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have h2 : ∏ j ∈ univ.erase i, (if j = i then (if P (f j) then D.w (f j) else 0) else D.w (f j))
      = ∏ j ∈ univ.erase i, D.w (f j) :=
    prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [h2]
  simp only [pi, if_true]
  by_cases hP : P (f i)
  · simp [hP, ← Finset.mul_prod_erase univ (fun j => D.w (f j)) (mem_univ i)]
  · simp [hP]

end Dist

/-- `(1 - p)^T ≤ exp (-(p T))`. -/
lemma one_sub_pow_le_exp {p : ℝ} (hp : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T ≤ Real.exp (-(p * T)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  calc (1 - p) ^ T ≤ (Real.exp (-p)) ^ T := pow_le_pow_left₀ (by linarith) h1 T
    _ = Real.exp (-(p * T)) := by rw [← Real.exp_nat_mul]; congr 1; ring

namespace Dist
variable {Ω : Type*} [Fintype Ω] (D : Dist Ω)

/-- Union bound over a finite index set. -/
lemma pr_exists_le {ι : Type*} [Fintype ι] (E : ι → Ω → Prop) :
    D.pr (fun ω => ∃ i, E i ω) ≤ ∑ i, D.pr (E i) := by
  unfold pr
  rw [Finset.sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i, E i ω
  · obtain ⟨i, hi⟩ := id h
    simp only [h, ite_true]
    calc D.w ω = (if E i ω then D.w ω else 0) := by simp [hi]
      _ ≤ ∑ j, (if E j ω then D.w ω else 0) :=
        Finset.single_le_sum (f := fun j => if E j ω then D.w ω else 0)
          (fun j _ => by split_ifs <;> simp [D.nonneg]) (mem_univ i)
  · simp only [h, ite_false]
    exact sum_nonneg fun j _ => by split_ifs <;> simp [D.nonneg]

end Dist

/-! ## 1. Theorem 21: probabilistic parts -/

section Thm21
open CycF

/-- Step 4 of the proof of Theorem 21(a): drawing generators.  If a uniform `k`-tuple of the free
`R_q`-module `V = M/qM` generates with probability at least `bound` (Lemma 22(a), from the Lemma 13(b)
hypothesis `Lemma13b`), then `T` independent draws all fail to generate with probability at most
`exp (-(bound * T))`. -/
theorem draw_loop_fail {A V : Type*} [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]
    {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (bound : ℝ) (h13 : Lemma13b A k bound) (T : ℕ) :
    (((Dist.uniform (Fin k → V)).pi T).pr (fun f => ∀ i, ¬ Generates (A := A) (f i)))
      ≤ Real.exp (-(bound * T)) := by
  haveI : Nonempty (Fin k → V) := ⟨fun _ => 0⟩
  set U := Dist.uniform (Fin k → V) with hU
  refine (Dist.pr_pi_all U T (fun g => ¬ Generates (A := A) g)).le.trans ?_
  have hG : U.pr (fun g => Generates (A := A) g) =
      ((univ.filter fun g : Fin k → V => Generates (A := A) g).card : ℝ) / (Fintype.card V : ℝ) ^ k := by
    rw [hU, Dist.pr_uniform]
    simp [Fintype.card_fun]
  have hb : bound ≤ U.pr (fun g => Generates (A := A) g) := by
    rw [hG]; exact lemma22a_prob e bound h13
  have hcomp := U.pr_add_compl (fun g => Generates (A := A) g)
  have hb1 : bound ≤ 1 := hb.trans (U.pr_le_one _)
  have h0 := U.pr_nonneg (fun g => ¬ Generates (A := A) g)
  calc (U.pr fun g => ¬ Generates (A := A) g) ^ T ≤ (1 - bound) ^ T :=
        pow_le_pow_left₀ h0 (by linarith) T
    _ ≤ _ := one_sub_pow_le_exp hb1 T

lemma exp_five_gt : (148:ℝ) < Real.exp 5 := by
  have h1 := Real.exp_one_gt_d9
  have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h2 : (2.7182818283:ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  norm_num at h2 ⊢; linarith

lemma exp_neg_le_of_ge {x : ℝ} (hx : 5 ≤ x) : Real.exp (-x) ≤ 1 / 100 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  have h3 := exp_five_gt
  have h4 : (Real.exp 5)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- The number of draws of Step 4: with `bound = e^{-4w}/(2 ln^{1/2}(2q))` and
`T ≥ 2 C e^{4w} ln^{1/2}(2q) (nd + ln(m/δ))`, `C ≥ 3`, `nd ≥ 2`, `m ≥ 1`, `0 < δ ≤ 1`, no generating tuple is
found with probability at most `1/100` (indeed at most `exp (-C (nd + ln (m/δ)))`). -/
theorem draws_enough {w q C δ T : ℝ} {m nd : ℕ} (hq : 2 ≤ q) (hC : 3 ≤ C) (hnd : 2 ≤ nd) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 2 * C * Real.exp (4 * w) * Real.sqrt (Real.log (2 * q)) * (nd + Real.log (m / δ)) ≤ T) :
    Real.exp (-(Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q))) * T))
      ≤ Real.exp (-(C * (nd + Real.log (m / δ)))) ∧
    Real.exp (-(C * (nd + Real.log (m / δ)))) ≤ 1 / 100 := by
  have hL : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log (2 * q)) := Real.sqrt_pos.mpr hL
  have hlog : 0 ≤ Real.log (m / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hnd' : (2:ℝ) ≤ nd := by exact_mod_cast hnd
  have hE : 0 < Real.exp (4 * w) := Real.exp_pos _
  have hprod : Real.exp (-(4 * w)) * Real.exp (4 * w) = 1 := by rw [← Real.exp_add]; simp
  have key : C * (nd + Real.log (m / δ)) ≤
      Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q))) * T := by
    calc C * (nd + Real.log (m / δ))
        = C * (nd + Real.log (m / δ)) * (Real.exp (-(4 * w)) * Real.exp (4 * w)) := by
          rw [hprod]; ring
      _ = Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q))) *
            (2 * C * Real.exp (4 * w) * Real.sqrt (Real.log (2 * q)) * (nd + Real.log (m / δ))) := by
          field_simp
      _ ≤ _ := by gcongr
  refine ⟨Real.exp_le_exp.mpr (by linarith), exp_neg_le_of_ge ?_⟩
  nlinarith

/-- Theorem 21(b), probabilistic form.  `ans ω` is the oracle's answer on the instance drawn at `ω`,
`Valid ω z` says that `z` solves that instance (nonzero, `Σ zᵢ aᵢ = 0`).  An oracle that, with probability
at least `δ`, answers with coefficient norm at most `β` also answers with norm at most `β'` with
probability at least `δ`. -/
theorem thm21b_prob {Ω R : Type*} [Fintype Ω] (D : Dist Ω) {m : ℕ} (nrm cnrm : (Fin m → R) → ℝ)
    {τ t β β' δ : ℝ} (hτ0 : 0 ≤ τ) (hτ : Lemma12 nrm cnrm τ) (ht : τ ^ 2 ≤ t) (hβ0 : 0 ≤ β) (hβ' : 0 ≤ β')
    (hb : β' ^ 2 = (⌈t * β ^ 2⌉ : ℝ))
    (ans : Ω → Fin m → R) (Valid : Ω → (Fin m → R) → Prop)
    (hsucc : δ ≤ D.pr (fun ω => Valid ω (ans ω) ∧ cnrm (ans ω) ≤ β)) :
    δ ≤ D.pr (fun ω => Valid ω (ans ω) ∧ nrm (ans ω) ≤ β') := by
  have := (thm21b nrm cnrm hτ0 hτ ht hβ0 hβ' hb).2
  exact hsucc.trans (D.pr_mono fun ω h => ⟨h.1, this _ h.2⟩)

/-- Output property of Theorem 21(a) for one outcome (the property `Thm21aOut` of the earlier module,
for the vectors `v` actually returned). -/
def GoodOut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ΛF : Submodule ℤ F)
    (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (v : Fin D → F) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ ΛF) ∧ Monotone (fun i => ‖v i‖) ∧
    CoverProp (ηF ((δ / (D * m)) ^ C)) (C * β * Real.sqrt D) ΛF v

/-- Theorem 21(a) as a cited hypothesis for rank `D`: the algorithm (a random variable `out` on the finite
space `Dm`) returns a good output except with probability at most `2^{-D}` (this is [7, Theorem 10.2] with the
changes 1 to 6 of the proof of Theorem 21(a); it is used here only at rank `4nd`). -/
def Thm21aProb {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (Dm : Dist Ω)
    (ΛF : Submodule ℤ F) (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ)
    (out : Ω → Fin D → F) : Prop :=
  C * β * Real.sqrt D * Real.log D ≤ q →
    Dm.pr (fun ω => ¬ GoodOut ΛF ηF C β δ D m (out ω)) ≤ (1 / 2 : ℝ) ^ D

lemma fail_arith (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (1 / 2 : ℝ) ^ (2 * N + 1) + (1 / 2 : ℝ) ^ (4 * N) ≤ (1 / 2 : ℝ) ^ N := by
  have hx : (0:ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  have hN2 : (N : ℝ) * (1 / 2 : ℝ) ^ N ≤ 1 := by
    have h : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h.le
  have e1 : (1 / 2 : ℝ) ^ (2 * N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N * (1 / 2) := by
    rw [pow_succ, pow_mul']; ring
  have e2 : (1 / 2 : ℝ) ^ (4 * N) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e3 : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2) := by rw [pow_succ]
  rw [e1]
  have : (N : ℝ) * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N * (1 / 2)) ≤ (1 / 2 : ℝ) ^ N * (1 / 2) := by
    calc (N : ℝ) * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N * (1 / 2))
        = ((N : ℝ) * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ N * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ N * (1 / 2) := by gcongr
      _ = _ := by ring
  linarith

/-- The sampler of Lemma 25 (the algorithm of [8] stopped after twice its expected time, so each trial
fails with probability at most `1/2`, repeated `2N+1` times for each of the `N` entries of `D`) fails with
probability at most `N 2^{-(2N+1)}`. -/
theorem sampler_fail {Ω : Type*} [Fintype Ω] (D0 : Dist Ω) (TF : Ω → Prop) (hTF : D0.pr TF ≤ 1 / 2) (N : ℕ) :
    ((D0.pi (2 * N + 1)).pi N).pr (fun ω => ∃ i : Fin N, ∀ t, TF (ω i t))
      ≤ N * (1 / 2 : ℝ) ^ (2 * N + 1) := by
  have h1 := ((D0.pi (2 * N + 1)).pi N).pr_exists_le (fun (i : Fin N) ω => ∀ t, TF (ω i t))
  have h2 : ∀ i : Fin N, ((D0.pi (2 * N + 1)).pi N).pr (fun ω => ∀ t, TF (ω i t))
      ≤ (1 / 2 : ℝ) ^ (2 * N + 1) := by
    intro i
    rw [Dist.pr_pi_coord (D0.pi (2 * N + 1)) N i (fun g : Fin (2 * N + 1) → Ω => ∀ t, TF (g t)),
      Dist.pr_pi_all]
    exact pow_le_pow_left₀ (D0.pr_nonneg _) hTF _
  calc _ ≤ _ := h1
    _ ≤ ∑ _i : Fin N, (1 / 2 : ℝ) ^ (2 * N + 1) := sum_le_sum fun i _ => h2 i
    _ = _ := by simp

/-- **Theorem 21(c), probabilistic form.**  The algorithm for `Λ` runs the sampler of Lemma 25 (failure
probability at most `nd 2^{-(2nd+1)}`, `sampler_fail`) and the algorithm of (a) for the rank `4d` lattice
`ΛF ≅ Λ^4` (hypothesis `Thm21aProb` at `D = 4nd`, failure probability at most `2^{-4nd}`), and projects the
output to the first copy.  Then it succeeds with probability at least `1 - 2^{-nd}`, and on success its output
`vOut ω` consists of linearly independent vectors of `Λ` with the covering property of (a) for the constant
`4C` and the parameter `ε = (δ/(nd m))^C`. -/
theorem thm21c_prob {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηE : ℝ → Submodule ℤ E → ℝ) (ηF : ℝ → Submodule ℤ F → ℝ)
    (hη : ∀ ε, ∀ L' ≤ Λ, ηF ε (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = ηE ε L')
    (hanti : ∀ ε ε', ε ≤ ε' → ∀ L', ηE ε' L' ≤ ηE ε L') (hnn : ∀ ε L', 0 ≤ ηE ε L')
    {C C' β δ q : ℝ} {m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hβ : 1 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m)
    (hnd : 2 ≤ Module.finrank ℝ E) (hF : Module.finrank ℝ F = 4 * Module.finrank ℝ E)
    (hq : C * β * Real.sqrt (Module.finrank ℝ E) * Real.log (Module.finrank ℝ E) ≤ q)
    {Ω : Type*} [Fintype Ω] (Dm : Dist Ω) (out : Ω → Fin (4 * Module.finrank ℝ E) → F)
    (Sfail : Ω → Prop) (hS : Dm.pr Sfail ≤ (Module.finrank ℝ E) * (1 / 2 : ℝ) ^ (2 * Module.finrank ℝ E + 1))
    (hA : Thm21aProb Dm ΛF ηF C' β δ (4 * Module.finrank ℝ E) m q out) :
    ∃ vOut : Ω → Fin (Module.finrank ℝ E) → E,
      (∀ ω, ¬ Sfail ω → GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) →
        LinearIndependent ℝ (vOut ω) ∧ (∀ j, vOut ω j ∈ Λ) ∧
          CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C))
            (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ (vOut ω)) ∧
      1 - (1 / 2 : ℝ) ^ Module.finrank ℝ E ≤
        Dm.pr (fun ω => ¬ Sfail ω ∧ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω)) := by
  have hx : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hnd
  have hq4 : C' * β * Real.sqrt ((4 * Module.finrank ℝ E : ℕ)) * Real.log ((4 * Module.finrank ℝ E : ℕ)) ≤ q := by
    have := q_bound_four hC'.le hCC (by linarith) hx hq
    simpa using this
  have hA' := hA hq4
  refine ⟨fun ω => if h : ¬ Sfail ω ∧ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) then
      Classical.choose (thm21c π ι hπι hπ Λ ΛF hιΛ hπΛ ηE ηF hη hanti hnn hC' hCC hβ hδ0 hδ1 hm hnd hF hq
        (fun _ => ⟨out ω, h.2⟩)) else 0, ?_, ?_⟩
  · intro ω hS' hG
    have h : ¬ Sfail ω ∧ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) := ⟨hS', hG⟩
    simp only [h, not_false_eq_true, and_self, dite_true]
    exact Classical.choose_spec (thm21c π ι hπι hπ Λ ΛF hιΛ hπΛ ηE ηF hη hanti hnn hC' hCC hβ hδ0 hδ1 hm hnd hF hq
        (fun _ => ⟨out ω, h.2⟩))
  · have h1 := Dm.pr_or_le Sfail (fun ω => ¬ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))
    have h2 := Dm.pr_add_compl (fun ω => ¬ Sfail ω ∧ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))
    have h3 : Dm.pr (fun ω => ¬ (¬ Sfail ω ∧ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))) ≤
        Dm.pr (fun ω => Sfail ω ∨ ¬ GoodOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω)) :=
      Dm.pr_mono fun ω h => by tauto
    have h4 := fail_arith (Module.finrank ℝ E) (by omega)
    have h5 : (1 / 2 : ℝ) ^ (4 * Module.finrank ℝ E) ≤ (1 / 2 : ℝ) ^ (4 * Module.finrank ℝ E) := le_rfl
    linarith

end Thm21

/-! ## 2. Theorem 10 (Module-LWE over `Z[ζ_c]`) -/

section Thm10

/-- Output of the filtration-based decoder: failure, a list, or a sublattice (recorded by its normalized
determinant). -/
inductive Out (Sol : Type*) where
  | fail : Out Sol
  | list (L : Finset Sol) : Out Sol
  | sub (nd : ℝ) : Out Sol

variable {Ω Sol : Type*} [Fintype Ω]

/-- Specification of the decoder (Theorem 3(b) or Theorem 1, with [1, Corollary 12.2 and Theorem 11.14]),
outside the event `Bad`: a returned list is the list `cand ω` of all solutions of norm at most `ϱ`, it has at
most `Lmax` elements, and a returned sublattice `W ≠ 0` of `Λ_A^ω` has `ndmin(Λ_A^ω) ≤ nd(W) ≤ γ0 ϱ`. -/
def DecoderSpec (ϱ γ0 Lmax : ℝ) (cand : Ω → Finset Sol) (ndmin : Ω → ℝ) (dec : Ω → Out Sol)
    (Bad : Ω → Prop) : Prop :=
  ∀ ω, ¬ Bad ω →
    (∀ L, dec ω = Out.list L → L = cand ω ∧ (L.card : ℝ) ≤ Lmax) ∧
    (∀ x, dec ω = Out.sub x → ndmin ω ≤ x ∧ x ≤ γ0 * ϱ)

/-- [1, Proposition 12.7] over `R`, in the form used in the proof of Theorem 10(a): with `S = Σ_{a | q} Nm(a)^{-1}`
(the sum of Lemma 13(a)), the probability that `ndmin(Λ_A^ω) ≤ e^{-η/5} ν λ_q` is at most
`(3/2)^k (2 S + 1) e^{-ηn/5}`. -/
def Prop127 {Ω : Type*} [Fintype Ω] (D : Dist Ω) (ndmin : Ω → ℝ) (ν lam η S : ℝ) (n k : ℕ) : Prop :=
  D.pr (fun ω => ndmin ω ≤ Real.exp (-η / 5) * ν * lam) ≤ (3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-(η * n / 5))

/-- Lemma 13(a) (proved arithmetically in `CycC.lemma13a_arith`), as the bound on the ideal sum. -/
def Lemma13aBound (S w q : ℝ) : Prop := S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q)

/-- Hoeffding's inequality, as in the proof of [1, Theorem C(a)]: the sum of squares `cs` of the coefficients of
`(ωs, e)` exceeds `(1 + 2^{-1/2} η) k n σ_e²` with probability at most `exp(-η² k n/B0⁴)`. -/
def Hoeffding {Ω : Type*} [Fintype Ω] (D : Dist Ω) (cs : Ω → ℝ) (η σe B0 : ℝ) (n k : ℕ) : Prop :=
  D.pr (fun ω => (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω) ≤ Real.exp (-(η ^ 2 * k * n / B0 ^ 4))

/-- The small-ratio implication of [1, proof of Theorem C(a)] for the unscaled case: `Rel` is the relation
between `α_e` and `σ_e` of [1, Definition 12.5]. -/
def Ref1Small (Rel : ℝ → ℝ → Prop) (η lam q : ℝ) (n k d : ℕ) : Prop :=
  ∀ γ' αe σe : ℝ, 1 < γ' → Rel αe σe →
    αe ≤ q ^ (-((d : ℝ) / k)) / (2 ^ η * γ' * Real.sqrt (k * n)) →
    Real.sqrt (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * Real.sqrt (k * n) * σe ≤ Real.exp (-η / 3) * lam / γ'

/-- Transfer of the small-ratio condition to the conductor `c`: with `γ' = γ0 τ/ν` the hypothesis
(Small ratio, conductor `c`) is the unscaled one, and the noise norm is at most `ϱ`. -/
theorem rho_bound {Rel : ℝ → ℝ → Prop} {η lam q ν τ γ0 αe σe ϱ : ℝ} {n k d : ℕ}
    (hRef : Ref1Small Rel η lam q n k d) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 1 ≤ τ) (hγ : 1 < γ0)
    (hη : 0 < η) (hkn : 0 < (k : ℝ) * n) (hq : 0 < q)
    (hrel : Rel αe σe) (hσ : 0 ≤ σe)
    (hsmall : αe ≤ ν * q ^ (-((d : ℝ) / k)) / (2 ^ η * γ0 * τ * Real.sqrt (k * n)))
    (hϱ : Real.exp (-η / 3) * ν * lam ≤ γ0 * ϱ) (cs : ℝ)
    (hcs : cs ≤ (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2) :
    τ * Real.sqrt cs ≤ ϱ := by
  have hγ' : 1 < γ0 * τ / ν := by
    have : γ0 ≤ γ0 * τ / ν := by
      rw [le_div_iff₀ hν]; nlinarith
    linarith
  have h2η : (0:ℝ) < 2 ^ η := by positivity
  have hsq : 0 < Real.sqrt ((k : ℝ) * n) := Real.sqrt_pos.mpr hkn
  have hcond : αe ≤ q ^ (-((d : ℝ) / k)) / (2 ^ η * (γ0 * τ / ν) * Real.sqrt (k * n)) := by
    have : ν * q ^ (-((d : ℝ) / k)) / (2 ^ η * γ0 * τ * Real.sqrt (k * n))
        = q ^ (-((d : ℝ) / k)) / (2 ^ η * (γ0 * τ / ν) * Real.sqrt (k * n)) := by
      field_simp
    rwa [this] at hsmall
  have h1 := hRef (γ0 * τ / ν) αe σe hγ' hrel hcond
  have hX : 0 ≤ (1 + 2 ^ (-(1 / 2 : ℝ)) * η) := by positivity
  have hsc : Real.sqrt cs ≤ Real.sqrt (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * Real.sqrt (k * n) * σe := by
    calc Real.sqrt cs ≤ Real.sqrt ((1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2) :=
          Real.sqrt_le_sqrt hcs
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hX, Real.sqrt_sq hσ]
  have hτ0 : 0 < τ := by linarith
  have hγ0 : 0 < γ0 := by linarith
  calc τ * Real.sqrt cs ≤ τ * (Real.exp (-η / 3) * lam / (γ0 * τ / ν)) :=
        mul_le_mul_of_nonneg_left (hsc.trans h1) hτ0.le
    _ = Real.exp (-η / 3) * ν * lam / γ0 := by field_simp
    _ ≤ ϱ := by rw [div_le_iff₀ hγ0]; linarith

lemma one_le_exp_log (w : ℕ) (q : ℝ) (hq : 2 ≤ q) :
    1 ≤ Real.exp (2 * w) * Real.log (2 * q) := by
  have h1 : (1:ℝ) ≤ Real.exp (2 * w) := Real.one_le_exp (by positivity)
  have h2 : (1:ℝ) ≤ Real.log (2 * q) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- Pointwise core of Theorem 10(a): outside the three bad events, a non-failing output is the list of all
solutions, which contains the secret. -/
lemma thm10_core {sol : Ω → Sol} {nse cs ndmin : Ω → ℝ} {cand : Ω → Finset Sol}
    {dec : Ω → Out Sol} {B3 : Ω → Prop} {Rel : ℝ → ℝ → Prop}
    {η lam q ν τ γ0 αe σe ϱ Lmax : ℝ} {n k d : ℕ}
    (hRef : Ref1Small Rel η lam q n k d) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 1 ≤ τ) (hγ : 1 < γ0)
    (hη : 0 < η) (hkn : 0 < (k : ℝ) * n) (hq : 0 < q) (hlam : 0 < lam)
    (hrel : Rel αe σe) (hσ : 0 ≤ σe)
    (hsmall : αe ≤ ν * q ^ (-((d : ℝ) / k)) / (2 ^ η * γ0 * τ * Real.sqrt (k * n)))
    (hϱlo : Real.exp (-η / 3) * ν * lam ≤ γ0 * ϱ) (hϱhi : γ0 * ϱ ≤ Real.exp (-η / 4) * ν * lam)
    (hnorm : ∀ ω, nse ω ≤ τ * Real.sqrt (cs ω))
    (hsol : ∀ ω, nse ω ≤ ϱ → sol ω ∈ cand ω)
    (hdec : DecoderSpec ϱ γ0 Lmax cand ndmin dec B3) (ω : Ω)
    (h1 : ¬ ndmin ω ≤ Real.exp (-η / 5) * ν * lam)
    (h2 : ¬ (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω)
    (h3 : ¬ B3 ω) (hf : dec ω ≠ Out.fail) :
    ∃ L, dec ω = Out.list L ∧ L = cand ω ∧ (L.card : ℝ) ≤ Lmax ∧ sol ω ∈ L ∧ γ0 * ϱ < ndmin ω := by
  have hn : nse ω ≤ ϱ := by
    have := rho_bound hRef hν hν1 hτ hγ hη hkn hq hrel hσ hsmall hϱlo (cs ω) (not_lt.mp h2)
    exact (hnorm ω).trans this
  have hlt : γ0 * ϱ < ndmin ω := by
    have e1 : Real.exp (-η / 4) < Real.exp (-η / 5) := Real.exp_lt_exp.mpr (by linarith)
    have hp : 0 < ν * lam := mul_pos hν hlam
    have : Real.exp (-η / 4) * ν * lam < Real.exp (-η / 5) * ν * lam := by
      rw [mul_assoc, mul_assoc]; exact mul_lt_mul_of_pos_right e1 hp
    linarith [not_le.mp h1]
  obtain ⟨hl, hs⟩ := hdec ω h3
  cases hd : dec ω with
  | fail => exact absurd hd hf
  | list L =>
    obtain ⟨hL, hc⟩ := hl L hd
    exact ⟨L, rfl, hL, hc, hL ▸ hsol ω hn, hlt⟩
  | sub x =>
    obtain ⟨hx1, hx2⟩ := hs x hd
    linarith

/-- **Theorem 10(a)** (probabilistic part).  Outside an event of probability at most
`7 e^{2w} (3/2)^k ln(2q) e^{-ηn/5} + exp(-η²kn/B0⁴) + p0`, every output of the decoder other than `fail` is a
list of at most `Lmax` pairs that contains the secret `(s, e)`. -/
theorem thm10a {D : Dist Ω} {sol : Ω → Sol} {nse cs ndmin : Ω → ℝ} {cand : Ω → Finset Sol}
    {dec : Ω → Out Sol} {B3 : Ω → Prop} {Rel : ℝ → ℝ → Prop}
    {η lam q ν τ γ0 αe σe ϱ Lmax S B0 p0 : ℝ} {n k d w : ℕ}
    (hRef : Ref1Small Rel η lam q n k d) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 1 ≤ τ) (hγ : 1 < γ0)
    (hη : 0 < η) (hkn : 0 < (k : ℝ) * n) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hrel : Rel αe σe) (hσ : 0 ≤ σe)
    (hsmall : αe ≤ ν * q ^ (-((d : ℝ) / k)) / (2 ^ η * γ0 * τ * Real.sqrt (k * n)))
    (hϱlo : Real.exp (-η / 3) * ν * lam ≤ γ0 * ϱ) (hϱhi : γ0 * ϱ ≤ Real.exp (-η / 4) * ν * lam)
    (hnorm : ∀ ω, nse ω ≤ τ * Real.sqrt (cs ω))
    (hsol : ∀ ω, nse ω ≤ ϱ → sol ω ∈ cand ω)
    (hdec : DecoderSpec ϱ γ0 Lmax cand ndmin dec B3) (hB3 : D.pr B3 ≤ p0)
    (hP : Prop127 D ndmin ν lam η S n k) (hS : Lemma13aBound S w q)
    (hH : Hoeffding D cs η σe B0 n k) :
    D.pr (fun ω => dec ω ≠ Out.fail ∧
        ¬ ∃ L, dec ω = Out.list L ∧ sol ω ∈ L ∧ (L.card : ℝ) ≤ Lmax)
      ≤ 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5))
        + Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0 := by
  have hsub : D.pr (fun ω => dec ω ≠ Out.fail ∧
        ¬ ∃ L, dec ω = Out.list L ∧ sol ω ∈ L ∧ (L.card : ℝ) ≤ Lmax) ≤
      D.pr (fun ω => (ndmin ω ≤ Real.exp (-η / 5) * ν * lam) ∨
        ((1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω) ∨ B3 ω) := by
    refine D.pr_mono fun ω hω => ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    obtain ⟨L, hL, -, hc, hm, -⟩ := thm10_core hRef hν hν1 hτ hγ hη hkn (by linarith) hlam hrel hσ hsmall hϱlo
      hϱhi hnorm hsol hdec ω (not_le.mpr c1) (not_lt.mpr c2) c3 hω.1
    exact hω.2 ⟨L, hL, hm, hc⟩
  have hu := D.pr_or3_le (fun ω => ndmin ω ≤ Real.exp (-η / 5) * ν * lam)
    (fun ω => (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω) B3
  have hx := one_le_exp_log w q hq
  have hE : 0 < Real.exp (-(η * n / 5)) := Real.exp_pos _
  have hk : (0:ℝ) < (3 / 2 : ℝ) ^ k := by positivity
  have h7 : (3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-(η * n / 5)) ≤
      7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5)) := by
    have : 2 * S + 1 ≤ 7 * (Real.exp (2 * w) * Real.log (2 * q)) := by
      unfold Lemma13aBound at hS; nlinarith
    have h' : (3 / 2 : ℝ) ^ k * (2 * S + 1) ≤ (3 / 2 : ℝ) ^ k * (7 * (Real.exp (2 * w) * Real.log (2 * q))) :=
      mul_le_mul_of_nonneg_left this hk.le
    have := mul_le_mul_of_nonneg_right h' hE.le
    calc _ ≤ _ := this
      _ = _ := by ring
  unfold Prop127 at hP
  unfold Hoeffding at hH
  linarith

/-- **Theorem 10(a), uniqueness**: for `γ0 ν' > 2` (`ν' ≤ 1`) and when two distinct solutions of norm at most
`ϱ` force `ndmin ≤ 2ϱ` (the shortest vector has norm at least `nd(Rz)`, [1, Lemma 11.5(c)]), the list consists of
`(s, e)` alone, outside the same event. -/
theorem thm10a_unique {D : Dist Ω} {sol : Ω → Sol} {nse cs ndmin : Ω → ℝ} {cand : Ω → Finset Sol}
    {dec : Ω → Out Sol} {B3 : Ω → Prop} {Rel : ℝ → ℝ → Prop}
    {η lam q ν ν' τ γ0 αe σe ϱ Lmax S B0 p0 : ℝ} {n k d w : ℕ}
    (hRef : Ref1Small Rel η lam q n k d) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 1 ≤ τ) (hγ : 1 < γ0)
    (hη : 0 < η) (hkn : 0 < (k : ℝ) * n) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hrel : Rel αe σe) (hσ : 0 ≤ σe)
    (hsmall : αe ≤ ν * q ^ (-((d : ℝ) / k)) / (2 ^ η * γ0 * τ * Real.sqrt (k * n)))
    (hϱlo : Real.exp (-η / 3) * ν * lam ≤ γ0 * ϱ) (hϱhi : γ0 * ϱ ≤ Real.exp (-η / 4) * ν * lam)
    (hnorm : ∀ ω, nse ω ≤ τ * Real.sqrt (cs ω))
    (hsol : ∀ ω, nse ω ≤ ϱ → sol ω ∈ cand ω)
    (hdec : DecoderSpec ϱ γ0 Lmax cand ndmin dec B3) (hB3 : D.pr B3 ≤ p0)
    (hP : Prop127 D ndmin ν lam η S n k) (hS : Lemma13aBound S w q)
    (hH : Hoeffding D cs η σe B0 n k) (hν' : 0 < ν') (hν'1 : ν' ≤ 1) (h2 : 2 < γ0 * ν')
    (sep : ∀ ω, ∀ x ∈ cand ω, ∀ y ∈ cand ω, x ≠ y → ndmin ω ≤ 2 * ϱ) :
    D.pr (fun ω => dec ω ≠ Out.fail ∧
        ¬ ∃ L, dec ω = Out.list L ∧ L = {sol ω} ∧ (L.card : ℝ) ≤ Lmax)
      ≤ 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5))
        + Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0 := by
  have hsub : D.pr (fun ω => dec ω ≠ Out.fail ∧
        ¬ ∃ L, dec ω = Out.list L ∧ L = {sol ω} ∧ (L.card : ℝ) ≤ Lmax) ≤
      D.pr (fun ω => (ndmin ω ≤ Real.exp (-η / 5) * ν * lam) ∨
        ((1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω) ∨ B3 ω) := by
    refine D.pr_mono fun ω hω => ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    obtain ⟨L, hL, hLc, hc, hm, hlt⟩ := thm10_core hRef hν hν1 hτ hγ hη hkn (by linarith) hlam hrel hσ hsmall hϱlo
      hϱhi hnorm hsol hdec ω (not_le.mpr c1) (not_lt.mpr c2) c3 hω.1
    have hϱ0 : 0 < ϱ := by
      have : 0 < Real.exp (-η / 3) * ν * lam := by positivity
      have h0 : 0 < γ0 * ϱ := lt_of_lt_of_le this hϱlo
      exact pos_of_mul_pos_right h0 (by linarith)
    have hγ2 : 2 < γ0 := by nlinarith
    refine hω.2 ⟨L, hL, ?_, hc⟩
    ext y
    simp only [Finset.mem_singleton]
    constructor
    · intro hy
      by_contra hne
      have hy' : y ∈ cand ω := hLc ▸ hy
      have hs' : sol ω ∈ cand ω := hLc ▸ hm
      have := sep ω y hy' (sol ω) hs' hne
      nlinarith
    · rintro rfl; exact hm
  have hu := D.pr_or3_le (fun ω => ndmin ω ≤ Real.exp (-η / 5) * ν * lam)
    (fun ω => (1 + 2 ^ (-(1 / 2 : ℝ)) * η) * (k * n) * σe ^ 2 < cs ω) B3
  have hx := one_le_exp_log w q hq
  have hE : 0 < Real.exp (-(η * n / 5)) := Real.exp_pos _
  have hk : (0:ℝ) < (3 / 2 : ℝ) ^ k := by positivity
  have h7 : (3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-(η * n / 5)) ≤
      7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5)) := by
    have : 2 * S + 1 ≤ 7 * (Real.exp (2 * w) * Real.log (2 * q)) := by
      unfold Lemma13aBound at hS; nlinarith
    have h' : (3 / 2 : ℝ) ^ k * (2 * S + 1) ≤ (3 / 2 : ℝ) ^ k * (7 * (Real.exp (2 * w) * Real.log (2 * q))) :=
      mul_le_mul_of_nonneg_left this hk.le
    have := mul_le_mul_of_nonneg_right h' hE.le
    calc _ ≤ _ := this
      _ = _ := by ring
  unfold Prop127 at hP
  unfold Hoeffding at hH
  linarith

/-- **Theorem 10(b)**: arbitrary secrets.  If `A1` is invertible with probability at least `bound` (Lemma 13(b):
`e^{-4w}/(2 ln^{1/2}(2q))`, and `1/2` for a prime `q` not dividing `c̃`), and the reduction of [1, Theorem C(b)] fails
only on `Fail` (of probability at most `pf`, e.g. the bound of (a)), then it succeeds with `A1` invertible with
probability at least `bound - pf`. -/
theorem thm10b {D : Dist Ω} (inv Fail : Ω → Prop) {bound pf : ℝ} (hinv : bound ≤ D.pr inv)
    (hF : D.pr Fail ≤ pf) : bound - pf ≤ D.pr (fun ω => inv ω ∧ ¬ Fail ω) := by
  have := D.pr_and_ge inv (fun ω => ¬ Fail ω)
  have h2 : D.pr (fun ω => ¬ ¬ Fail ω) = D.pr Fail := by simp
  linarith

/-- **Theorem 10(c)**, the norm step: `nd(a_s) ≤ ‖s_i‖ ≤ τ B0 σ_s n^{1/2} ≤ ν q^{1/2}`, hence
`Nm(a_s) = (nd(a_s)/ν)^n ≤ q^{n/2}`, which is the hypothesis of Lemma 13(d). -/
theorem thm10c_norm {n : ℕ} (hn : 0 < n) {ν τ q b nd : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hq : 0 < q)
    (hnd0 : 0 ≤ nd) (hb : b ≤ ν / τ * Real.sqrt (q / n)) (hnd : nd ≤ τ * b * Real.sqrt n) :
    nd ≤ ν * Real.sqrt q ∧ (nd / ν) ^ n ≤ q ^ ((n : ℝ) / 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : nd ≤ ν * Real.sqrt q := by
    calc nd ≤ τ * b * Real.sqrt n := hnd
      _ ≤ τ * (ν / τ * Real.sqrt (q / n)) * Real.sqrt n := by gcongr
      _ = ν * (Real.sqrt (q / n) * Real.sqrt n) := by field_simp
      _ = ν * Real.sqrt q := by rw [← Real.sqrt_mul (by positivity)]; congr 2; field_simp
  refine ⟨h1, ?_⟩
  have h2 : nd / ν ≤ Real.sqrt q := by rw [div_le_iff₀ hν]; linarith
  calc (nd / ν) ^ n ≤ (Real.sqrt q) ^ n := pow_le_pow_left₀ (by positivity) h2 n
    _ = q ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; ring

/-- **Theorem 10(d)**, arithmetic of the failure probability at `η = 1/2`. -/
theorem thm10d_bound {n k : ℕ} {w : ℕ} {q B B0 η p0 : ℝ} (hq : 2 ≤ q) (hB : 1 ≤ B) (hη : η = 1 / 2)
    (hn : 0 ≤ (n : ℝ))
    (hcite : Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0 ≤ Real.exp (-((n : ℝ) / (10 * B ^ 4)))) :
    7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5))
        + Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0
      ≤ 8 * Real.exp (2 * w) * ((3 / 2 : ℝ) ^ k * Real.log (2 * q)) * Real.exp (-((n : ℝ) / (10 * B ^ 4))) := by
  set E := Real.exp (-((n : ℝ) / (10 * B ^ 4))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB
  have h1 : Real.exp (-(η * n / 5)) ≤ E := by
    apply Real.exp_le_exp.mpr
    rw [hη, neg_le_neg_iff]
    have : (n : ℝ) / (10 * B ^ 4) ≤ n / 10 := by
      apply div_le_div_of_nonneg_left hn (by norm_num) (by nlinarith)
    linarith [show (1 / 2 * (n : ℝ) / 5) = n / 10 by ring]
  have hX := one_le_exp_log w q hq
  have hk1 : (1:ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hX' : 1 ≤ Real.exp (2 * w) * ((3 / 2 : ℝ) ^ k * Real.log (2 * q)) := by
    have hl : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    nlinarith [Real.exp_pos (2 * (w:ℝ))]
  set X := Real.exp (2 * w) * ((3 / 2 : ℝ) ^ k * Real.log (2 * q)) with hXdef
  have hXr : 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-(η * n / 5)) ≤ 7 * X * E := by
    have : 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) = 7 * X := by rw [hXdef]; ring
    rw [this]; gcongr
  have : 8 * Real.exp (2 * w) * ((3 / 2 : ℝ) ^ k * Real.log (2 * q)) * E = 8 * X * E := by rw [hXdef]; ring
  rw [this]
  nlinarith

/-- **Theorem 10(d)**, the failure probability: `(a)` at `η = 1/2` and the cited bound
`exp(-η²kn/B0⁴) + p0 ≤ exp(-n/(10B⁴))` ([1, Definition 12.8 and Theorem 9.1]) give
`8 e^{2w} (3/2)^k ln(2q) exp(-n/(10B⁴))`. -/
theorem thm10d_prob {D : Dist Ω} (Fail : Ω → Prop) {n k w : ℕ} {q B B0 η p0 : ℝ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hη : η = 1 / 2) (ha : D.pr Fail ≤ 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q)
        * Real.exp (-(η * n / 5)) + Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0)
    (hcite : Real.exp (-(η ^ 2 * k * n / B0 ^ 4)) + p0 ≤ Real.exp (-((n : ℝ) / (10 * B ^ 4)))) :
    D.pr Fail ≤ 8 * Real.exp (2 * w) * ((3 / 2 : ℝ) ^ k * Real.log (2 * q))
      * Real.exp (-((n : ℝ) / (10 * B ^ 4))) :=
  ha.trans (thm10d_bound hq hB hη (Nat.cast_nonneg n) hcite)

/-- **Theorem 10(d)**, the conditions on `q` and `γ0` (proved arithmetically in `CycC`): `q ≥ 4·10⁴(ln n+2)⁴`
and `q ≥ 18 (τ/(νν'))² d σ² n` give `(Large modulus)` and the bound `3τσ(kn)^{1/2}/(νν') ≤ q^{m/k}`, and
`2.1/ν' ≤ γ0 ≤ 2.12/ν'` gives `γ0 ν' > 2`. -/
theorem thm10d_conditions (n d m : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : m = d)
    (q σ τ ν ν' γ0 : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hν : 0 < ν) (hν' : 0 < ν')
    (hq1 : 4 * 10 ^ 4 * (Real.log n + 2) ^ 4 ≤ q)
    (hq2 : 18 * (τ / (ν * ν')) ^ 2 * d * σ ^ 2 * n ≤ q)
    (h1 : 2.1 / ν' ≤ γ0) (h2 : γ0 ≤ 2.12 / ν') (w : ℕ) :
    (2 * (10 * (Real.log n + 2)) ^ (d + m) ≤ q ^ (((d:ℝ) * m) / ((d + m : ℕ) : ℝ)) ∧
      3 * τ * σ * Real.sqrt (((d + m : ℕ) : ℝ) * n) / (ν * ν') ≤ q ^ ((m:ℝ) / ((d + m : ℕ) : ℝ))) ∧
    (2 < γ0 * ν' ∧ Real.sqrt 2 * (γ0 * ν') < 3 ∧
      7 * (Real.exp (2 * w) * ((3/2:ℝ) ^ (d + m) * Real.log (2 * q))) + 1 ≤
        8 * (Real.exp (2 * w) * ((3/2:ℝ) ^ (d + m) * Real.log (2 * q)))) :=
  CycC.theorem10d_arith n d m hn hd hm q σ τ ν ν' γ0 hσ hτ hν hν' hq1 hq2 h1 h2 w

end Thm10

/-! ## 3. Theorem 11 (Module-SIS and rank two over `Z[ζ_c]`) -/

section Thm11
open Matrix

variable {Ω : Type*} [Fintype Ω]

/-- A sample passes all four tests of Step 3/4 with probability above `0.055`, given the bounds `3/4`,
`e^{-5}`, `1/8`, `2^{-4}` on the probabilities that the respective test fails (cited: [1, Lemma A.2(b)] and
Step 4 of the proof of [1, Theorem D(a)]). -/
theorem thm11a_pass (D : Dist Ω) (T1 T2 T3 T4 : Ω → Prop) (h1 : D.pr T1 ≤ 3 / 4)
    (h2 : D.pr T2 ≤ Real.exp (-5)) (h3 : D.pr T3 ≤ 1 / 8) (h4 : D.pr T4 ≤ (2⁻¹ : ℝ) ^ 4) :
    (0.055 : ℝ) < D.pr (fun ω => ¬ (T1 ω ∨ T2 ω ∨ T3 ω ∨ T4 ω)) := by
  have hu := D.pr_or3_le T1 T2 (fun ω => T3 ω ∨ T4 ω)
  have hv := D.pr_or_le T3 T4
  have hc := D.pr_add_compl (fun ω => T1 ω ∨ T2 ω ∨ T3 ω ∨ T4 ω)
  have hu' : D.pr (fun ω => T1 ω ∨ T2 ω ∨ T3 ω ∨ T4 ω) ≤ D.pr T1 + D.pr T2 + D.pr (fun ω => T3 ω ∨ T4 ω) := hu
  have := CycC.theorem11_arith.1.1
  linarith

/-- Step 3 of Theorem 11(a): up to `25` independent samples are drawn; all of them fail the tests with
probability less than `1/4`. -/
theorem thm11a_draws (D : Dist Ω) (Pass : Ω → Prop) (hp : (0.055 : ℝ) < D.pr Pass) :
    (D.pi 25).pr (fun f => ∀ i, ¬ Pass (f i)) < 1 / 4 := by
  have hc := D.pr_add_compl Pass
  have h0 := D.pr_nonneg (fun ω => ¬ Pass ω)
  calc (D.pi 25).pr (fun f => ∀ i, ¬ Pass (f i)) = (D.pr fun ω => ¬ Pass ω) ^ 25 :=
        Dist.pr_pi_all D 25 (fun ω => ¬ Pass ω)
    _ ≤ (0.945 : ℝ) ^ 25 := pow_le_pow_left₀ h0 (by linarith) 25
    _ < 1 / 4 := CycC.theorem11_arith.1.2

/-- The dual vectors of the power basis.  For the rows `V` of a basis (`n × N`) with invertible Gram matrix
`G = V Vᵀ`, the `j`-th coefficient of `y = Vᵀ c` is `⟨u_j, y⟩` with `u_j` the `j`-th row of `G⁻¹ V`, and
`‖u_j‖² = (G⁻¹)_{jj}`. -/
theorem dual_coeff {n N : ℕ} (V : Matrix (Fin n) (Fin N) ℝ) (hG : IsUnit (V * Vᵀ).det)
    (c : Fin n → ℝ) (j : Fin n) :
    c j = ((V * Vᵀ)⁻¹ * V) j ⬝ᵥ (Vᵀ *ᵥ c) ∧
    ((V * Vᵀ)⁻¹ * V) j ⬝ᵥ ((V * Vᵀ)⁻¹ * V) j = (V * Vᵀ)⁻¹ j j := by
  set G := V * Vᵀ with hGdef
  have hsymm : Gᵀ = G := by simp [hGdef, Matrix.transpose_mul]
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymm]
  have hmul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  constructor
  · have : (G⁻¹ * V) *ᵥ (Vᵀ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec]
      rw [show G⁻¹ * V * Vᵀ = G⁻¹ * G from by rw [hGdef, Matrix.mul_assoc]]
      rw [hmul, Matrix.one_mulVec]
    have h := congrFun this j
    rw [← h]; rfl
  · have : (G⁻¹ * V) * (G⁻¹ * V)ᵀ = G⁻¹ := by
      rw [Matrix.transpose_mul, hinvT]
      calc G⁻¹ * V * (Vᵀ * G⁻¹) = G⁻¹ * (V * Vᵀ) * G⁻¹ := by simp [Matrix.mul_assoc]
        _ = G⁻¹ * G * G⁻¹ := rfl
        _ = G⁻¹ := by rw [hmul, Matrix.one_mul]
    have h := congrFun (congrFun this j) j
    rw [← h, Matrix.mul_apply]
    rfl

/-- [1, Lemma A.2(b)] in the form used in Step 4: for a random vector `y` and every positive semidefinite `B`,
`Pr[⟨y, B y⟩ > a Tr B] ≤ p`. -/
def LemmaA2b {N : ℕ} (D : Dist Ω) (y : Ω → (Fin N → ℝ)) (a p : ℝ) : Prop :=
  ∀ B : Matrix (Fin N) (Fin N) ℝ, B.PosSemidef → D.pr (fun ω => a * B.trace < y ω ⬝ᵥ (B *ᵥ y ω)) ≤ p

/-- Theorem 11(a), the test for coefficients: the `j`-th coefficient `c_j` of `y = Vᵀ c` satisfies
`c_j² = ⟨y, B y⟩` with `B = u_j u_jᵀ` positive semidefinite of trace `(G⁻¹)_{jj} ≤ μ²`.  Hence the bound of
[1, Lemma A.2(b)] holds for coefficients with `a μ²` in place of `a Tr B`. -/
theorem coeff_test {n N : ℕ} (D : Dist Ω) (V : Matrix (Fin n) (Fin N) ℝ) (hG : IsUnit (V * Vᵀ).det)
    (c : Ω → Fin n → ℝ) {a p μ : ℝ} (ha : 0 ≤ a) (hμ : ∀ j, (V * Vᵀ)⁻¹ j j ≤ μ ^ 2)
    (hA : LemmaA2b D (fun ω => Vᵀ *ᵥ c ω) a p) (j : Fin n) :
    D.pr (fun ω => a * μ ^ 2 < (c ω j) ^ 2) ≤ p := by
  set u : Fin N → ℝ := ((V * Vᵀ)⁻¹ * V) j with hu
  have hB := Matrix.posSemidef_vecMulVec_self_star u
  have hB' : (Matrix.vecMulVec u u).PosSemidef := by simpa using hB
  have hdu : u ⬝ᵥ u = (V * Vᵀ)⁻¹ j j := (dual_coeff V hG (fun _ => 0) j).2
  have htr : (Matrix.vecMulVec u u).trace = (V * Vᵀ)⁻¹ j j := by
    rw [← hdu]; simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
  have hq : ∀ y : Fin N → ℝ, y ⬝ᵥ (Matrix.vecMulVec u u *ᵥ y) = (u ⬝ᵥ y) ^ 2 := by
    intro y
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine le_trans (D.pr_mono fun ω hω => ?_) (hA _ hB')
  have hcj : c ω j = u ⬝ᵥ (Vᵀ *ᵥ c ω) := (dual_coeff V hG (c ω) j).1
  show a * (Matrix.vecMulVec u u).trace < (Vᵀ *ᵥ c ω) ⬝ᵥ (Matrix.vecMulVec u u *ᵥ (Vᵀ *ᵥ c ω))
  rw [hq, ← hcj, htr]
  calc a * (V * Vᵀ)⁻¹ j j ≤ a * μ ^ 2 := mul_le_mul_of_nonneg_left (hμ j) ha
    _ < _ := hω

/-- `nd(M_h) = ν q^{1/2}` for the NTRU lattice: `M_h` has index `q^n` in `R²`, so its determinant is
`ν^{2n} q^n` (rank `2n`), and the normalized determinant is the `2n`-th root. -/
theorem nd_NTRU {n : ℕ} (hn : 0 < n) {ν q : ℝ} (hν : 0 < ν) (hq : 0 < q) :
    (ν ^ (2 * n) * q ^ n) ^ ((1 : ℝ) / (2 * n)) = ν * q ^ ((1 : ℝ) / 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]
    have : ((2 * n : ℕ) : ℝ) * (1 / (2 * n)) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1; field_simp

/-- **Theorem 11(c)**, the reduction to the canonical filtration of `M_h`: if `M_h` contains `z = (f, g) ≠ 0`
with `Nm(u)^{1/n} < q` (`u = f f̄ + g ḡ`), or with `‖z‖ < ν q^{1/2}`, then `nd(Rz) = ν Nm(u)^{1/(2n)} < ν q^{1/2}
= nd(M_h)`, and [1, Corollary 13.6(a), (b)] (`hcor`) gives the filtration `Filt`. -/
theorem thm11c {n : ℕ} (hn : 0 < n) {ν N Z q : ℝ} (hν : 0 < ν) (hN : 0 ≤ N) (hq : 0 < q)
    (hZ : ν * N ^ ((1 : ℝ) / (2 * n)) ≤ Z) {Filt : Prop}
    (hcor : ν * N ^ ((1 : ℝ) / (2 * n)) < ν * q ^ ((1 : ℝ) / 2) → Filt)
    (h : N ^ ((1 : ℝ) / n) < q ∨ Z < ν * q ^ ((1 : ℝ) / 2)) : Filt := by
  apply hcor
  rcases h with h | h
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : N ^ ((1 : ℝ) / (2 * n)) < q ^ ((1 : ℝ) / 2) := by
      have h1 : (N ^ ((1 : ℝ) / n)) ^ ((1 : ℝ) / 2) < q ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hN _) h (by norm_num)
      rwa [← Real.rpow_mul hN, show (1 : ℝ) / n * (1 / 2) = 1 / (2 * n) by field_simp] at h1
    exact mul_lt_mul_of_pos_left this hν
  · exact lt_of_le_of_lt hZ h

end Thm11

/-! ## 4. Non-vacuity -/

section NonVac
open Matrix

lemma pr_fin4_zero : (Dist.uniform (Fin 4)).pr (fun ω => ω = 0) = 1 / 4 := by
  simp [Dist.pr, Dist.uniform, Fin.sum_univ_four]

lemma pr_bool_true : (Dist.uniform Bool).pr (fun b => b = true) = 1 / 2 := by
  simp [Dist.pr, Dist.uniform]

lemma pr_false {Ω : Type*} [Fintype Ω] (D : Dist Ω) : D.pr (fun _ => False) = 0 := by
  simp [Dist.pr]

/-- Theorem 11(a): the hypotheses on the four tests can hold (uniform space on four points). -/
theorem thm11a_nonvacuous :
    ∃ (D : Dist (Fin 4)) (T1 T2 T3 T4 : Fin 4 → Prop), D.pr T1 ≤ 3 / 4 ∧ D.pr T2 ≤ Real.exp (-5) ∧
      D.pr T3 ≤ 1 / 8 ∧ D.pr T4 ≤ (2⁻¹ : ℝ) ^ 4 ∧
      (0.055 : ℝ) < D.pr (fun ω => ¬ (T1 ω ∨ T2 ω ∨ T3 ω ∨ T4 ω)) := by
  refine ⟨Dist.uniform (Fin 4), fun ω => ω = 0, fun _ => False, fun _ => False, fun _ => False, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [pr_fin4_zero]; norm_num
  · rw [pr_false]; exact (Real.exp_pos _).le
  · rw [pr_false]; norm_num
  · rw [pr_false]; norm_num
  · refine thm11a_pass _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [pr_fin4_zero]; norm_num
    · rw [pr_false]; exact (Real.exp_pos _).le
    · rw [pr_false]; norm_num
    · rw [pr_false]; norm_num

/-- Theorem 11(a): without the bounds on the tests the conclusion fails (a test that always fails). -/
theorem thm11a_conclusion_can_fail :
    ∃ (D : Dist (Fin 4)) (T1 T2 T3 T4 : Fin 4 → Prop),
      ¬ ((0.055 : ℝ) < D.pr (fun ω => ¬ (T1 ω ∨ T2 ω ∨ T3 ω ∨ T4 ω))) := by
  refine ⟨Dist.uniform (Fin 4), fun _ => True, fun _ => False, fun _ => False, fun _ => False, ?_⟩
  have : (Dist.uniform (Fin 4)).pr (fun ω => ¬ (True ∨ False ∨ False ∨ False)) = 0 := by
    simp [Dist.pr]
  rw [this]; norm_num

/-- Lemma 13(b) in the form of `CycF.Lemma13b` can hold with a positive bound (the true proportion). -/
theorem lemma13b_nonvacuous : ∃ bound : ℝ, 0 < bound ∧ CycF.Lemma13b (ZMod 2) 1 bound := by
  have hc : (0:ℕ) < (univ.filter fun G : Matrix (Fin 1) (Fin 1) (ZMod 2) => IsUnit G.det).card :=
    Finset.card_pos.mpr ⟨(1 : Matrix (Fin 1) (Fin 1) (ZMod 2)), by simp⟩
  have h2 : (0:ℝ) < Fintype.card (ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hc' : (0:ℝ) < ((univ.filter fun G : Matrix (Fin 1) (Fin 1) (ZMod 2) => IsUnit G.det).card : ℝ) := by
    exact_mod_cast hc
  refine ⟨((univ.filter fun G : Matrix (Fin 1) (Fin 1) (ZMod 2) => IsUnit G.det).card : ℝ)
      / (Fintype.card (ZMod 2) : ℝ) ^ (1 * 1), by positivity, ?_⟩
  unfold CycF.Lemma13b
  exact le_of_eq (by congr!)

/-- Step 4 of Theorem 21(a): the draw loop bound for the free `ZMod 2`-module of rank one, with the
positive bound of `lemma13b_nonvacuous`. -/
theorem draw_loop_nonvacuous : ∃ bound : ℝ, 0 < bound ∧ ∀ T : ℕ,
    (((Dist.uniform (Fin 1 → ZMod 2)).pi T).pr (fun f => ∀ i, ¬ CycF.Generates (A := ZMod 2) (f i)))
      ≤ Real.exp (-(bound * T)) := by
  obtain ⟨b, hb, h13⟩ := lemma13b_nonvacuous
  exact ⟨b, hb, fun T => draw_loop_fail (A := ZMod 2) (V := ZMod 2)
    (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)).symm b h13 T⟩

/-- Theorem 21(a)/(c): the sampler of Lemma 25, with a per-trial failure probability `1/2`. -/
theorem sampler_nonvacuous :
    ∃ (D0 : Dist Bool) (TF : Bool → Prop), D0.pr TF ≤ 1 / 2 ∧
      ((D0.pi (2 * 3 + 1)).pi 3).pr (fun ω => ∃ i : Fin 3, ∀ t, TF (ω i t)) ≤ 3 * (1 / 2 : ℝ) ^ (2 * 3 + 1) := by
  have h : (Dist.uniform Bool).pr (fun b => b = true) ≤ 1 / 2 := by
    rw [pr_bool_true]
  exact ⟨Dist.uniform Bool, fun b => b = true, h, by exact_mod_cast sampler_fail (Dist.uniform Bool) _ h 3⟩

/-- The conclusion of the sampler bound can fail if the per-trial failure probability is `1`. -/
theorem sampler_conclusion_can_fail :
    ∃ (D0 : Dist Bool) (TF : Bool → Prop),
      ¬ (((D0.pi (2 * 3 + 1)).pi 3).pr (fun ω => ∃ i : Fin 3, ∀ t, TF (ω i t)) ≤ 3 * (1 / 2 : ℝ) ^ (2 * 3 + 1)) := by
  refine ⟨Dist.uniform Bool, fun _ => True, ?_⟩
  set P := ((Dist.uniform Bool).pi (2 * 3 + 1)).pi 3 with hP
  have h1 : P.pr (fun _ => True) ≤ P.pr (fun ω => ∃ i : Fin 3, ∀ t, (fun _ : Bool => True) (ω i t)) :=
    P.pr_mono fun ω _ => ⟨0, fun t => trivial⟩
  rw [P.pr_true] at h1
  intro h
  have := h1.trans h
  norm_num at this

/-- Theorem 10(a): the hypotheses are jointly satisfiable (one point space, `n = 50`, `k = 2`, `d = 1`,
`ν = τ = 1`, `γ0 = 3`, `η = 1`, a decoder that returns the single solution), so `thm10a` is not vacuous. The statement is the conclusion of `thm10a` for this instance, all of whose
hypotheses are discharged in the proof. -/
theorem thm10a_hyps_satisfiable :
    (Dist.uniform Unit).pr (fun ω => Out.list ({()} : Finset Unit) ≠ Out.fail ∧
        ¬ ∃ L, Out.list ({()} : Finset Unit) = Out.list L ∧ () ∈ L ∧ (L.card : ℝ) ≤ 1)
      ≤ 7 * Real.exp (2 * ((0:ℕ):ℝ)) * (3 / 2 : ℝ) ^ 2 * Real.log (2 * 2) * Real.exp (-(1 * ((50:ℕ):ℝ) / 5))
        + Real.exp (-((1:ℝ) ^ 2 * ((2:ℕ):ℝ) * ((50:ℕ):ℝ) / 1 ^ 4)) + 0 := by
  have hlog : 0 < Real.log (2 * 2) := Real.log_pos (by norm_num)
  have hex : Real.exp (-1 / 3) ≤ Real.exp (-1 / 4) := Real.exp_le_exp.mpr (by norm_num)
  have hrel : Ref1Small (fun _ σ : ℝ => σ = 0) 1 1 2 50 2 1 := by
    intro γ' a σ h1 h2 h3
    subst h2
    have : 0 < Real.exp (-1 / 3) * 1 / γ' := by positivity
    simpa using this.le
  have h3e : (3:ℝ) * (Real.exp (-1 / 3) / 3) = Real.exp (-1 / 3) := by ring
  have := thm10a (D := Dist.uniform Unit) (sol := fun _ => ()) (nse := fun _ => (0:ℝ)) (cs := fun _ => (0:ℝ))
    (ndmin := fun _ => (10:ℝ)) (cand := fun _ => ({()} : Finset Unit)) (dec := fun _ => Out.list {()})
    (B3 := fun _ => False) (Rel := fun _ σ => σ = 0) (η := 1) (lam := 1) (q := 2) (ν := 1) (τ := 1) (γ0 := 3)
    (αe := 0) (σe := 0) (ϱ := Real.exp (-1 / 3) / 3) (Lmax := 1) (S := 0) (B0 := 1) (p0 := 0)
    (n := 50) (k := 2) (d := 1) (w := 0) (hRef := hrel) (hν := by norm_num) (hν1 := le_rfl) (hτ := le_rfl)
    (hγ := by norm_num) (hη := by norm_num) (hkn := by norm_num) (hq := le_rfl) (hlam := by norm_num)
    (hrel := rfl) (hσ := le_rfl)
    (hsmall := by positivity)
    (hϱlo := by rw [h3e]; simp)
    (hϱhi := by rw [h3e]; simpa using hex)
    (hnorm := fun ω => by simp) (hsol := fun ω _ => by simp)
    (hdec := by
      intro ω _
      refine ⟨fun L hL => ?_, fun x hx => by simp at hx⟩
      simp only [Out.list.injEq] at hL
      subst hL; simp)
    (hB3 := by rw [pr_false])
    (hP := by
      unfold Prop127
      refine le_trans (Dist.pr_mono _ (F := fun _ => False) ?_) ?_
      · intro ω h
        have h1 : Real.exp (-1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        simp at h; linarith
      · rw [pr_false]; positivity)
    (hS := by unfold Lemma13aBound; simp; positivity)
    (hH := by
      unfold Hoeffding
      refine le_trans (Dist.pr_mono _ (F := fun _ => False) ?_) ?_
      · intro ω h; simp at h
      · rw [pr_false]; positivity)
  exact this

/-- Theorem 10(a) needs the decoder specification: in the same instance with a decoder that returns the empty
list, the failure event has probability one, while the bound of `thm10a` is below one. -/
theorem thm10a_spec_needed :
    ∃ (D : Dist Unit) (dec : Unit → Out Unit),
      D.pr (fun ω => dec ω ≠ Out.fail ∧ ¬ ∃ L, dec ω = Out.list L ∧ () ∈ L ∧ (L.card : ℝ) ≤ 1) = 1 ∧
      7 * Real.exp (2 * (0:ℕ)) * (3 / 2 : ℝ) ^ 2 * Real.log (2 * 2) * Real.exp (-(1 * (50:ℕ) / 5))
        + Real.exp (-((1:ℝ) ^ 2 * (2:ℕ) * (50:ℕ) / 1 ^ 4)) + 0 < 1 := by
  refine ⟨Dist.uniform Unit, fun _ => Out.list ∅, ?_, ?_⟩
  · have h1 : (Dist.uniform Unit).pr (fun _ => True) ≤
        (Dist.uniform Unit).pr (fun ω => Out.list (∅ : Finset Unit) ≠ Out.fail ∧
          ¬ ∃ L, Out.list (∅ : Finset Unit) = Out.list L ∧ () ∈ L ∧ (L.card : ℝ) ≤ 1) :=
      Dist.pr_mono _ fun ω _ => by simp
    have h2 := (Dist.uniform Unit).pr_le_one (fun ω => Out.list (∅ : Finset Unit) ≠ Out.fail ∧
          ¬ ∃ L, Out.list (∅ : Finset Unit) = Out.list L ∧ () ∈ L ∧ (L.card : ℝ) ≤ 1)
    rw [(Dist.uniform Unit).pr_true] at h1
    linarith
  · have h1 : Real.exp (-(1 * ((50:ℕ):ℝ) / 5)) ≤ 1 / 100 :=
      exp_neg_le_of_ge (by norm_num)
    have h2 : Real.exp (-((1:ℝ) ^ 2 * ((2:ℕ):ℝ) * ((50:ℕ):ℝ) / 1 ^ 4)) ≤ 1 / 100 :=
      exp_neg_le_of_ge (by norm_num)
    have h3 : Real.log (2 * 2) ≤ 2 := by
      rw [show (2:ℝ) * 2 = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    have h4 : 0 < Real.log (2 * 2) := Real.log_pos (by norm_num)
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, add_zero]
    have h5 : 7 * (3 / 2 : ℝ) ^ 2 * Real.log (2 * 2) * Real.exp (-(1 * ((50:ℕ):ℝ) / 5))
        ≤ 7 * (3 / 2 : ℝ) ^ 2 * 2 * (1 / 100) := by gcongr
    linarith

/-- The output family of the instance of Theorem 21(c): the standard basis vectors of `ℝ⁸`. -/
noncomputable def v21c : Fin (4 * Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 8 → ℝ) :=
  fun i => Pi.single (Fin.cast (by simp) i) 1

set_option maxHeartbeats 2000000 in
/-- Theorem 21(c), probabilistic form: the hypotheses of `thm21c_prob` are jointly satisfiable
(`E = ℝ²`, `F = ℝ⁸` with the sup norm, `Λ = ℤ`-span of everything, `η ≡ 1`, `C = 6`, `C' = β = δ = m = 1`,
`q = 10`, output the standard basis, no sampler failure), so the theorem is not vacuous. -/
theorem thm21c_prob_hyps_satisfiable :
    ∃ vOut : Unit → Fin (Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 2 → ℝ),
      (∀ _ω : Unit, ¬ False →
          GoodOut (⊤ : Submodule ℤ (Fin 8 → ℝ)) (fun _ _ => (1:ℝ)) 1 1 1 (4 * Module.finrank ℝ (Fin 2 → ℝ)) 1
            v21c →
          LinearIndependent ℝ (vOut _ω) ∧ (∀ j, vOut _ω j ∈ (⊤ : Submodule ℤ (Fin 2 → ℝ))) ∧
            CycF.CoverProp ((fun (_ : ℝ) (_ : Submodule ℤ (Fin 2 → ℝ)) => (1:ℝ)) ((1 / ((Module.finrank ℝ (Fin 2 → ℝ) : ℕ) * (1:ℕ) : ℝ)) ^ (6:ℝ))) (4 * 6 * 1 * Real.sqrt (Module.finrank ℝ (Fin 2 → ℝ)))
              (⊤ : Submodule ℤ (Fin 2 → ℝ)) (vOut _ω)) ∧
      1 - (1 / 2 : ℝ) ^ Module.finrank ℝ (Fin 2 → ℝ) ≤ (Dist.uniform Unit).pr (fun _ω =>
        ¬ False ∧ GoodOut (⊤ : Submodule ℤ (Fin 8 → ℝ)) (fun _ _ => (1:ℝ)) 1 1 1
          (4 * Module.finrank ℝ (Fin 2 → ℝ)) 1 v21c) := by
  let π : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun i : Fin 2 => (Fin.castLE (by norm_num) i : Fin 8))
  let ι : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun x j => if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0
      map_add' := fun x y => by
        funext j
        by_cases h : (j : ℕ) < 2
        · simp only [Pi.add_apply, dif_pos h]
        · simp only [Pi.add_apply, dif_neg h, add_zero]
      map_smul' := fun a x => by
        funext j
        by_cases h : (j : ℕ) < 2
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg h, mul_zero] }
  have hπι : ∀ x, π (ι x) = x := by
    intro x; funext i
    have hi : ((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ) < 2 := by simpa using i.2
    show (if h : ((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ) < 2 then
      x ⟨((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ), h⟩ else 0) = x i
    rw [dif_pos hi]
    rfl
  have hπ : ∀ x, ‖π x‖ ≤ ‖x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    exact norm_le_pi_norm x _
  have hE : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hF : Module.finrank ℝ (Fin 8 → ℝ) = 4 * Module.finrank ℝ (Fin 2 → ℝ) := by simp
  have h8 : 4 * Module.finrank ℝ (Fin 2 → ℝ) = 8 := by simp
  let v : Fin (4 * Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 8 → ℝ) := v21c
  have hli : LinearIndependent ℝ v := by
    convert (Pi.basisFun ℝ (Fin 8)).linearIndependent.comp _ (Fin.cast_injective h8) using 1
    funext i; simp [v, v21c, Pi.basisFun_apply]
  have hnorm : ∀ i, ‖v i‖ = 1 := fun i => by simp [v, v21c, Pi.norm_single]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    haveI : Nonempty (Fin (4 * Module.finrank ℝ (Fin 2 → ℝ))) := ⟨⟨0, by omega⟩⟩
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have hgood : GoodOut (⊤ : Submodule ℤ (Fin 8 → ℝ)) (fun _ _ => (1:ℝ)) 1 1 1 (4 * Module.finrank ℝ (Fin 2 → ℝ))
      1 v := by
    refine ⟨hli, fun i => trivial, fun i j _ => by simp [hnorm], ?_⟩
    intro L' _ _ x _
    have h1 : (1:ℝ) ≤ Real.sqrt ((4 * Module.finrank ℝ (Fin 2 → ℝ) : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (by omega : 1 ≤ 4 * Module.finrank ℝ (Fin 2 → ℝ))
    have hx : x ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨i, rfl⟩
    refine ⟨i, rfl, ?_⟩
    rw [hnorm]
    simpa using h1

  have hq : (6:ℝ) * 1 * Real.sqrt (Module.finrank ℝ (Fin 2 → ℝ)) * Real.log (Module.finrank ℝ (Fin 2 → ℝ)) ≤ 10 := by
    rw [hE]
    push_cast
    have h1 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h5 := mul_le_mul h1 h2 h3 (by norm_num)
    linarith
  have := thm21c_prob (E := Fin 2 → ℝ) (F := Fin 8 → ℝ) π ι hπι hπ ⊤ ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => (1:ℝ)) (fun _ _ => (1:ℝ)) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => zero_le_one)
    (C := 6) (C' := 1) (β := 1) (δ := 1) (q := 10) (m := 1) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl (by rw [hE]) hF hq (Dist.uniform Unit) (fun _ => v) (fun _ => False)
    (by rw [pr_false]; positivity)
    (by
      intro _
      refine le_trans (Dist.pr_mono _ (F := fun _ => False) ?_) ?_
      · intro ω h; exact h hgood
      · rw [pr_false]; positivity)
  exact this

/-- Theorem 21(b), probabilistic form: the hypotheses can hold (`R = ℝ`, `τ = 2`, `t = 4`, `β = 1`, `β' = 2`, an
oracle that always answers `1`). -/
theorem thm21b_prob_hyps_satisfiable :
    1 ≤ (Dist.uniform Unit).pr (fun ω => True ∧ 2 * |(1:ℝ)| ≤ 2) := by
  have := thm21b_prob (Dist.uniform Unit) (R := ℝ) (m := 1) (fun z => 2 * |z 0|) (fun z => |z 0|)
    (τ := 2) (t := 4) (β := 1) (β' := 2) (δ := 1) (by norm_num) (fun z => by simp [CycF.Lemma12])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => fun _ => (1:ℝ)) (fun _ _ => True)
    (by
      have h : (Dist.uniform Unit).pr (fun _ => True) ≤
          (Dist.uniform Unit).pr (fun ω => True ∧ |((fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) ω) 0| ≤ 1) :=
        Dist.pr_mono _ fun ω _ => by simp
      rw [(Dist.uniform Unit).pr_true] at h
      exact h)
  exact this

/-- Theorem 21(b) needs the comparison of norms (Lemma 12): with `nrm = 10 |z|` and `cnrm = |z|`, an oracle for
the coefficient norm `β = 1` with success probability `1` is not an oracle for `β' = 2`. -/
theorem thm21b_prob_needs_lemma12 :
    ∃ (D : Dist Unit) (nrm cnrm : (Fin 1 → ℝ) → ℝ) (ans : Unit → Fin 1 → ℝ),
      1 ≤ D.pr (fun ω => True ∧ cnrm (ans ω) ≤ 1) ∧ ¬ 1 ≤ D.pr (fun ω => True ∧ nrm (ans ω) ≤ 2) := by
  refine ⟨Dist.uniform Unit, fun z => 10 * |z 0|, fun z => |z 0|, fun _ _ => 1, ?_, ?_⟩
  · have h : (Dist.uniform Unit).pr (fun _ => True) ≤
        (Dist.uniform Unit).pr (fun ω => True ∧ |((fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) ω) 0| ≤ 1) :=
      Dist.pr_mono _ fun ω _ => by simp
    rw [(Dist.uniform Unit).pr_true] at h
    exact h
  · have h : (Dist.uniform Unit).pr (fun ω => True ∧ 10 * |((fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) ω) 0| ≤ 2)
        = 0 := by
      have : (fun ω : Unit => True ∧ 10 * |((fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) ω) 0| ≤ 2) = fun _ => False := by
        funext ω; simp; norm_num
      rw [this, pr_false]
    simp only [h]; norm_num

/-- Theorem 10(c), norm step: the hypotheses can hold, with the conclusion. -/
theorem thm10c_norm_nonvacuous :
    ∃ (n : ℕ) (ν τ q b nd : ℝ), 0 < n ∧ 0 < ν ∧ 0 < τ ∧ 0 < q ∧ 0 ≤ nd ∧ b ≤ ν / τ * Real.sqrt (q / n) ∧
      nd ≤ τ * b * Real.sqrt n ∧ nd ≤ ν * Real.sqrt q ∧ (nd / ν) ^ n ≤ q ^ ((n : ℝ) / 2) := by
  have hb : (1:ℝ) ≤ 1 / 1 * Real.sqrt (4 / ((1:ℕ):ℝ)) := by
    simp only [Nat.cast_one, div_one, one_mul]
    have : Real.sqrt 1 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    simpa using this
  have hnd : (1:ℝ) ≤ 1 * 1 * Real.sqrt ((1:ℕ):ℝ) := by simp
  have := thm10c_norm (n := 1) (by norm_num) (ν := 1) (τ := 1) (q := 4) (b := 1) (nd := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb hnd
  exact ⟨1, 1, 1, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hb, hnd, this.1, this.2⟩

/-- Theorem 11(c): the hypotheses of `thm11c` can hold (`n = 1`, `ν = 1`, `N = 4`, `Z = 2.1`, `q = 5`, with
the filtration statement `Filt` equal to `ν N^(1/(2n)) < ν q^(1/2)`), and the conclusion `Filt` is then a true
statement obtained from the disjunction hypothesis. -/
theorem thm11c_hyps_satisfiable :
    ∃ (n : ℕ) (ν N Z q : ℝ), 0 < n ∧ 0 < ν ∧ 0 ≤ N ∧ 0 < q ∧ ν * N ^ (1 / (2 * (n:ℝ))) ≤ Z ∧
      (N ^ (1 / (n:ℝ)) < q ∨ Z < ν * q ^ (1 / 2 : ℝ)) ∧ ν * N ^ (1 / (2 * (n:ℝ))) < ν * q ^ (1 / 2 : ℝ) := by
  have h1 : (4:ℝ) ^ ((1:ℝ) / (2 * (1:ℕ))) = 2 := by
    have : (4:ℝ) = 2 ^ (2:ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (21 / 10 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.sqrt_eq_rpow] at h2
  have h3 : (1:ℝ) * (4:ℝ) ^ ((1:ℝ) / (2 * (1:ℕ))) < 1 * (5:ℝ) ^ (1 / 2 : ℝ) := by
    rw [h1]; linarith
  have hd : (4:ℝ) ^ ((1:ℝ) / ((1:ℕ):ℝ)) < 5 ∨ (21 / 10 : ℝ) < 1 * (5:ℝ) ^ (1 / 2 : ℝ) :=
    Or.inr (by simpa using h2)
  have := thm11c (n := 1) (by norm_num) (ν := 1) (N := 4) (Z := 21 / 10) (q := 5) (by norm_num) (by norm_num)
    (by norm_num) (by rw [h1]; norm_num)
    (Filt := (1:ℝ) * (4:ℝ) ^ ((1:ℝ) / (2 * (1:ℕ))) < 1 * (5:ℝ) ^ (1 / 2 : ℝ)) (fun h => h) hd
  exact ⟨1, 1, 4, 21 / 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, by rw [h1]; norm_num,
    hd, this⟩

end NonVac

end CycH

#print axioms CycH.Dist.pr_pi_all
#print axioms CycH.Dist.pr_pi_coord
#print axioms CycH.draw_loop_fail
#print axioms CycH.draws_enough
#print axioms CycH.thm21b_prob
#print axioms CycH.sampler_fail
#print axioms CycH.fail_arith
#print axioms CycH.thm21c_prob
#print axioms CycH.rho_bound
#print axioms CycH.thm10a
#print axioms CycH.thm10a_unique
#print axioms CycH.thm10b
#print axioms CycH.thm10c_norm
#print axioms CycH.thm10d_bound
#print axioms CycH.thm10d_prob
#print axioms CycH.thm10d_conditions
#print axioms CycH.thm11a_pass
#print axioms CycH.thm11a_draws
#print axioms CycH.dual_coeff
#print axioms CycH.coeff_test
#print axioms CycH.nd_NTRU
#print axioms CycH.thm11c
#print axioms CycH.thm11a_nonvacuous
#print axioms CycH.thm11a_conclusion_can_fail
#print axioms CycH.lemma13b_nonvacuous
#print axioms CycH.draw_loop_nonvacuous
#print axioms CycH.sampler_nonvacuous
#print axioms CycH.sampler_conclusion_can_fail
#print axioms CycH.thm10a_hyps_satisfiable
#print axioms CycH.thm10a_spec_needed
#print axioms CycH.thm21c_prob_hyps_satisfiable
#print axioms CycH.thm21b_prob_hyps_satisfiable
#print axioms CycH.thm21b_prob_needs_lemma12
#print axioms CycH.thm10c_norm_nonvacuous
#print axioms CycH.thm11c_hyps_satisfiable
