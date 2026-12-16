import Mathlib
import MlweB
import MlweC
/-! `IterCore` (steps 1 to 7 of the proof of Theorem 5(a)) in an abstract round model.

Model.  `Good c P r` says that linearly independent lattice vectors of norm at most `r` are
available for the module lattice of conductor `c` and the solver parameters `P` (norms measured in
units in which the smoothing scale is `1`).  The round of [1, Proposition 22.2] is the named
hypothesis `MlweB.LWEToGaussian (Good c P)`; the other hypotheses are bookkeeping of the model:
`GoodMono` (vectors of norm `<= r` have norm `<= r'` for `r <= r'`), `GoodInit` (an initial radius
exists), `GoodToRed` (vectors within the factor `F` give `Red c P F`).
Everything else (dimension count `n = N d`, the error width `sw`, the contraction, the radii, the
number of rounds, the last round at `ϱ <= 1`, the factor `√(2n)/s(1)`) is proved here.

Statements.
* `iterCore_of_model`   `IterCore Red C1 Ce` from the four hypotheses (with `0 < C1`, `0 < Ce`).
* `iterCore_content`    non-vacuity: instance of all hypotheses, and failure without `GoodInit`.
-/
open Real

namespace MlweG
open MlweC

/-- Monotonicity of `Good`: vectors of norm at most `r` have norm at most `r'` when `r ≤ r'`. -/
def GoodMono (Good : ℕ → Par → ℝ → Prop) : Prop :=
  ∀ c P r r', Cond c P → r ≤ r' → Good c P r → Good c P r'

/-- The input lattice supplies linearly independent vectors of some finite norm bound `r₀ > 0`. -/
def GoodInit (Good : ℕ → Par → ℝ → Prop) : Prop :=
  ∀ c P, Cond c P → ∃ r0 : ℝ, 0 < r0 ∧ Good c P r0

/-- Linearly independent vectors of norm at most `F` give the reduction within the factor `F`. -/
def GoodToRed (Good : ℕ → Par → ℝ → Prop) (Red : ℕ → Par → ℝ → Prop) : Prop :=
  ∀ c P F, Cond c P → Good c P F → Red c P F

/-- The radii of the rounds for the parameters `P`: `r_{i+1} = 1/s(r_i/q)`. -/
noncomputable def rad (C1 Ce : ℝ) (P : Par) (r0 : ℝ) : ℕ → ℝ :=
  MlweB.radius C1 (P.n : ℝ) (kappa Ce P) P.α (P.q : ℝ) r0

/-- `1/s(r/q) = contr * r`, the width of step 6 against the contraction factor of MlweB. -/
lemma inv_sw_eq_contr {C1 κ : ℝ} {P : Par} (hα : 0 < P.α) (hq : 2 ≤ P.q) (r : ℝ) :
    1 / sw C1 κ P (r / P.q) = MlweB.contr C1 (P.n : ℝ) κ P.α (P.q : ℝ) * r := by
  rw [inv_sw_radius hα hq]; unfold MlweB.contr; ring

lemma rad_succ {C1 Ce : ℝ} {P : Par} (hq : 2 ≤ P.q) (r0 : ℝ) (i : ℕ) :
    rad C1 Ce P r0 (i + 1) = MlweB.contr C1 (P.n : ℝ) (kappa Ce P) P.α (P.q : ℝ) * rad C1 Ce P r0 i :=
  MlweB.radius_succ _ _ _ _ _ _ _ (by positivity)

/-- Steps 1 to 8 for `IterCore`: the rounds, the number of rounds and the last round at `ϱ ≤ 1`. -/
theorem iterCore_of_model {Red : ℕ → Par → ℝ → Prop} {Good : ℕ → Par → ℝ → Prop} {C1 Ce : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hG : ∀ c P, Cond c P → MlweB.LWEToGaussian (Good c P))
    (hmono : GoodMono Good) (hinit : GoodInit Good) (hlink : GoodToRed Good Red) :
    IterCore Red C1 Ce := by
  intro c P hc hR
  have hc' := hc
  obtain ⟨hc3, hN, hb⟩ := hc'
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < kappa Ce P := kappa_pos hb hCe
  obtain ⟨r0, hr0, h0⟩ := hinit c P hc
  set κ := kappa Ce P with hκdef
  set ct := MlweB.contr C1 (P.n : ℝ) κ P.α (P.q : ℝ) with hct
  have hctpos : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
  -- contraction factor at most 1/√2 from `RoundOK`
  have hcle : ct ≤ 1 / sqrt 2 := by
    have := hR 1 one_pos
    rw [inv_sw_eq_contr hα hq2] at this
    simpa using this
  have h2 : (0 : ℝ) < sqrt 2 := by positivity
  have hradpos : ∀ i, 0 < rad C1 Ce P r0 i := fun i => by
    unfold rad; exact MlweB.radii_pos hC1 hn hκ hα hq hr0 i
  -- all rounds are admissible
  have key : ∀ i, Good c P (rad C1 Ce P r0 i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hrp := hradpos i
      have hinv : 1 / (1 / (ct * rad C1 Ce P r0 i)) = ct * rad C1 Ce P r0 i := one_div_one_div _
      have := hG c P hc (rad C1 Ce P r0 i) (1 / (ct * rad C1 Ce P r0 i)) hrp (one_div_pos.mpr (mul_pos hctpos hrp))
        (by
          rw [hinv]
          calc ct * rad C1 Ce P r0 i ≤ 1 / sqrt 2 * rad C1 Ce P r0 i := by gcongr
            _ = _ := by ring) ih
      rw [hinv] at this
      rw [rad_succ hq2]
      exact this
  -- decay of the radii
  have hdec : ∀ i, rad C1 Ce P r0 i ≤ r0 / sqrt 2 ^ i := by
    refine radius_decay (r := rad C1 Ce P r0) (by simp [rad, MlweB.radius]) ?_
      (fun i => (hradpos i).le)
    intro i
    rw [rad_succ hq2]
    calc ct * rad C1 Ce P r0 i ≤ 1 / sqrt 2 * rad C1 Ce P r0 i :=
          mul_le_mul_of_nonneg_right hcle (hradpos i).le
      _ = _ := by ring
  -- a round index with radius at most `q`
  obtain ⟨I, hI⟩ := MlweB.rounds_exists r0 (P.q : ℝ)
  have hIq : rad C1 Ce P r0 I ≤ P.q := by
    refine (hdec I).trans ?_
    have hp : (0 : ℝ) < sqrt 2 ^ I := by positivity
    rw [div_le_iff₀ hp]
    have hsq : (sqrt 2 ^ I) ^ 2 = 2 ^ I := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have h3 : (r0 / P.q) ^ 2 ≤ (sqrt 2 ^ I) ^ 2 := by rw [hsq]; exact hI
    have h4 : r0 / P.q ≤ sqrt 2 ^ I := (sq_le_sq₀ (div_nonneg hr0.le hq.le) hp.le).1 h3
    rw [div_le_iff₀ hq] at h4
    linarith
  -- the last round: radius at most `1/s(1)`
  have hlast : rad C1 Ce P r0 (I + 1) ≤ 1 / sw C1 κ P 1 := by
    rw [rad_succ hq2]
    have h1 : 1 / sw C1 κ P 1 = ct * P.q := by
      have := inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 (P.q : ℝ)
      rwa [div_self hq.ne'] at this
    rw [h1]
    gcongr
  have hs1 : 0 < 1 / sw C1 κ P 1 := lt_of_lt_of_le (hradpos (I + 1)) hlast
  have hsq1 : (1 : ℝ) ≤ sqrt (2 * P.n) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hF : 1 / sw C1 κ P 1 ≤ sqrt (2 * P.n) * (1 / sw C1 κ P 1) := by
    nlinarith
  exact hlink c P _ hc (hmono c P _ _ hc (hlast.trans hF) (key (I + 1)))

/-! ## Non-vacuity -/

/-- The hypotheses hold together for `Good c P r := 0 < r` and `Red c P F := 0 < F`. -/
lemma model_instance :
    (∀ c P, Cond c P → MlweB.LWEToGaussian (fun (r : ℝ) => 0 < r)) ∧
    GoodMono (fun _ _ r => 0 < r) ∧ GoodInit (fun _ _ r => 0 < r) ∧
    GoodToRed (fun _ _ r => 0 < r) (fun _ _ F => 0 < F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c P _ r s hr hs _ _; positivity
  · intro c P r r' _ h hr; exact lt_of_lt_of_le hr h
  · intro c P _; exact ⟨1, one_pos, one_pos⟩
  · intro c P F _ h; exact h

/-- Non-vacuity: for the instance of `model_instance` the conclusion `IterCore` holds (and it is
the theorem's conclusion, with `C1 = Ce = 1`); without `GoodInit` it can fail: for `Good = False`
all other hypotheses hold, but `IterCore` fails for `Red = False` on the parameters `exPar q`. -/
lemma iterCore_content :
    IterCore (fun _ _ F => 0 < F) 1 1 ∧
    (GoodToRed (fun _ _ _ => False) (fun _ _ _ => False) ∧ GoodMono (fun _ _ _ => False) ∧
      (∀ c P, Cond c P → MlweB.LWEToGaussian (fun (_ : ℝ) => False)) ∧
      ¬ GoodInit (fun _ _ _ => False) ∧ ¬ IterCore (fun _ _ _ => False) 1 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := model_instance
  refine ⟨iterCore_of_model one_pos one_pos h1 h2 h3 h4, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P F _ h; exact h
  · intro c P r r' _ _ h; exact h
  · intro c P _ r s _ _ _ h; exact h
  · intro h
    obtain ⟨r0, _, h0⟩ := h 4 (exPar 2) (exPar_basic le_rfl)
    exact h0
  · intro H
    set K := 2 * 1 * sqrt ((exPar 2).n : ℝ) * kappa 1 (exPar 2) with hK
    have hc : Cond 4 (exPar (⌈2 * |K|⌉₊ + 2)) := exPar_basic (by omega)
    have hn : (exPar (⌈2 * |K|⌉₊ + 2)).n = (exPar 2).n := rfl
    have hk : kappa 1 (exPar (⌈2 * |K|⌉₊ + 2)) = kappa 1 (exPar 2) := rfl
    refine H 4 _ hc (roundOK_of_cond (by show (0:ℝ) < 1 / 2; norm_num) ?_ (by norm_num)
      (kappa_nonneg _ _) ?_)
    · show 2 ≤ ⌈2 * |K|⌉₊ + 2; omega
    · rw [hn, hk, ← hK]
      show K ≤ 1 / 2 * ((⌈2 * |K|⌉₊ + 2 : ℕ) : ℝ)
      push_cast
      have := Nat.le_ceil (2 * |K|)
      have := le_abs_self K
      linarith

end MlweG

#print axioms MlweG.iterCore_of_model
#print axioms MlweG.model_instance
#print axioms MlweG.iterCore_content
