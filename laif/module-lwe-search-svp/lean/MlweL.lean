import Mathlib
import MlweLNum
import MlweLDist
import MlweJ
/-!
# Theorem 7 for an explicit parameter tuple, and its lattice form

**Parameters.**  Conductor `c = 3` (so `N = φ(3) = 2`), rank `d = 1`, `k = 1`, a prime `q ≡ 1 mod 3`
with `(10^11 C^6)^4 ≤ q`, number of samples `m = q²`, noise width `α = 1/2`, advantage `δ = 1/4`,
`ℓ = 1`.  `ε` and `κ` are the numbers defined in the theorem.  `MlweLNum.numeric_family` proves the
inequality `C √(N d) κ ((M₁ N)^{1/4}) ≤ α q`.

**World.**  `MlweI.instL`: torus `U → F`, noise with mass `1/2` at `0`.  In it a `1/4`-distinguisher
exists for `m = q²` (`MlweI.instL_dist_hit`), so the premise `Dist` of `theorem7_model` holds for the
tuple.  All cited hypotheses other than `Prop22` hold there (`instO_*`), and `Prop22` holds when
the output predicate is `0 ≤ f` (`instO_prop22_trivial`).

**Lattice form.**  With the output predicate `OutL` of the lattice `ℤ^d` (`MlweJ`), the hypotheses
`OutMonoW` and `InitOut` are proved, and `Prop22` remains cited.  For the tuple above the
conclusion `OutL (ℤ^1) 1 ε F` holds outright, by a lower bound for the smoothing parameter
of `ℤ`.
-/
open Real MlweC MlweE MlweH MlweD

namespace MlweL

/-! ## The smoothing parameter of `ℤ` -/

/-- The first basis vector is a dual vector of the lattice spanned by an orthonormal family. -/
lemma basis_mem_dual {n : ℕ} (i : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ i : MlweJ.E n) ∈
      MlweJ.dualSet (MlweJ.lat (fun j => (EuclideanSpace.basisFun (Fin n) ℝ j : MlweJ.E n))) := by
  intro x hx
  unfold MlweJ.lat at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    by_cases h : j = i
    · subst h; exact ⟨1, by simp⟩
    · have h' : i ≠ j := fun e => h e.symm
      exact ⟨0, by simp [EuclideanSpace.inner_single_left, PiLp.single_apply, h']⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [inner_add_right, ha, hb]; push_cast; ring⟩
  | smul k y _ hy =>
    obtain ⟨a, ha⟩ := hy
    exact ⟨k * a, by
      rw [← Int.cast_smul_eq_zsmul ℝ k y, real_inner_smul_right, ha]; push_cast; ring⟩

/-- For `0 < ε < 1`, the smoothing parameter of a lattice spanned by an orthonormal family of
positive size is at least `√(log(1/ε)/π)`. -/
lemma eta_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (Real.sqrt (Real.log (1 / ε) / π)) ≤
      MlweJ.eta (MlweJ.lat (fun j => (EuclideanSpace.basisFun (Fin n) ℝ j : MlweJ.E n))) ε := by
  set L := MlweJ.lat (fun j => (EuclideanSpace.basisFun (Fin n) ℝ j : MlweJ.E n)) with hL
  have i0 : Fin n := ⟨0, hn⟩
  refine le_sInf ?_
  rintro t ⟨s, hs, rfl, hg⟩
  by_contra hlt
  push_neg at hlt
  have hs1 : s < Real.sqrt (Real.log (1 / ε) / π) := by
    by_contra h'; push_neg at h'
    exact absurd (ENNReal.ofReal_le_ofReal h') (not_le.2 hlt)
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hs2 : s ^ 2 < Real.log (1 / ε) / π := by
    have := Real.sqrt_pos.2 (div_pos hlog Real.pi_pos)
    nlinarith [Real.sq_sqrt (div_pos hlog Real.pi_pos).le]
  have h3 : π * s ^ 2 < Real.log (1 / ε) := by
    rw [lt_div_iff₀ Real.pi_pos] at hs2; linarith
  have hexp : ε < Real.exp (-π * s ^ 2 * 1) := by
    rw [mul_one, ← Real.log_lt_iff_lt_exp hε0]
    have : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
    rw [this]; linarith
  have hy : (⟨(EuclideanSpace.basisFun (Fin n) ℝ i0 : MlweJ.E n), basis_mem_dual i0, by
      intro h
      have := congrArg (fun v : MlweJ.E n => v i0) h
      simp at this⟩ : {y : MlweJ.E n // y ∈ MlweJ.dualSet L ∧ y ≠ 0}).1 ∈ MlweJ.dualSet L :=
    basis_mem_dual i0
  have hge : ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(EuclideanSpace.basisFun (Fin n) ℝ i0 : MlweJ.E n)‖ ^ 2))
      ≤ MlweJ.dualG L s :=
    ENNReal.le_tsum (f := fun y : {y : MlweJ.E n // y ∈ MlweJ.dualSet L ∧ y ≠ 0} =>
      ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y.1‖ ^ 2)))
      ⟨(EuclideanSpace.basisFun (Fin n) ℝ i0 : MlweJ.E n), basis_mem_dual i0, by
        intro h
        have := congrArg (fun v : MlweJ.E n => v i0) h
        simp at this⟩
  have hnorm : ‖(EuclideanSpace.basisFun (Fin n) ℝ i0 : MlweJ.E n)‖ = 1 := by simp
  rw [hnorm] at hge
  have := lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by simpa using hexp, by positivity⟩) hge
  exact absurd hg (not_le.2 (by simpa using this))

/-! ## Sizes in the explicit family -/

lemma card_facts (q : ℕ) (hq : q.Prime) :
    Fintype.card (MlweI.Ufam 3 → ZMod (MlweI.pr q)) = q ^ 2 ∧
    Fintype.card (Fin 1 → MlweI.Ufam 3 → ZMod (MlweI.pr q)) = q ^ 2 := by
  have hpr : MlweI.pr q = q := by unfold MlweI.pr; simp [hq]
  have h3 : Fintype.card (MlweI.Ufam 3) = 2 := by
    rw [MlweI.card_Ufam]
    have : Nat.totient 3 = 2 := by
      rw [Nat.totient_prime Nat.prime_three]
    rw [this]; rfl
  have hz : Fintype.card (ZMod (MlweI.pr q)) = q := by
    rw [ZMod.card, hpr]
  have e1 : Fintype.card (MlweI.Ufam 3 → ZMod (MlweI.pr q)) = q ^ 2 := by
    rw [Fintype.card_fun, h3, hz]
  refine ⟨e1, ?_⟩
  rw [Fintype.card_fun, e1]
  simp

/-- The conclusion of `theorem7_model`, as a predicate on the output predicate. -/
def Concl (Out : ℕ → ℕ → ℝ → ℝ → Prop) (c N d k m q : ℕ) (α δ ε κ C : ℝ) : Prop :=
  Out c d ε (C * (N * d : ℕ) * κ / α * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4)) ∧
    (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
      4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ

/-- The numeric conditions, the premise `Dist` and the shape of `ε`, `κ` for the explicit family. -/
structure Tuple (C : ℝ) (q m : ℕ) (ε κ : ℝ) : Prop where
  hC : 1 ≤ C
  prime : q.Prime
  modEq : Nat.ModEq 3 q 1
  hm : m = q ^ 2
  big : (10 ^ 11 * C ^ 6) ^ 4 ≤ (q : ℝ)
  hε : ε = ((((2 * 1 : ℕ) : ℝ)) * (M8 m 2 1 q (1/4) : ℕ) * log (2 / (1/2))) ^ (-C)
  hκ : κ = sqrt (log (1 / ε) + log 1)
  hcond : C * sqrt ((2 * 1 : ℕ) : ℝ) * κ * ((((M8 m 2 1 q (1/4) : ℕ) : ℝ) + 1) * (2 : ℕ)) ^
      ((1 : ℝ) / 4) ≤ (1 / 2) * q
  hε1 : 0 < ε ∧ ε < 1
  hκ1 : 1 ≤ κ

/-- For every `C ≥ 1` the explicit family has a member. -/
theorem tuple_exists {C : ℝ} (hC : 1 ≤ C) : ∃ (q m : ℕ) (ε κ : ℝ), Tuple C q m ε κ := by
  obtain ⟨q, hq, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 3)
    (⌈(10 ^ 11 * C ^ 6) ^ 4⌉₊) (by norm_num)
  have hbig : (10 ^ 11 * C ^ 6) ^ 4 ≤ (q : ℝ) := by
    have := Nat.le_ceil ((10 ^ 11 * C ^ 6) ^ 4)
    have h2 : (⌈(10 ^ 11 * C ^ 6) ^ 4⌉₊ : ℝ) < q := by exact_mod_cast hgt
    linarith
  set ε : ℝ := ((((2 * 1 : ℕ) : ℝ)) * (M8 (q ^ 2) 2 1 q (1/4) : ℕ) * log (2 / (1/2))) ^ (-C)
    with hε
  set κ : ℝ := sqrt (log (1 / ε) + log 1) with hκ
  obtain ⟨h1, h2, h3, h4⟩ := numeric_family hC q hbig ε κ hε hκ
  exact ⟨q, q ^ 2, ε, κ, ⟨hC, hq, hmod, rfl, hbig, hε, hκ, h4, ⟨h1, h2⟩, h3⟩⟩

lemma tuple_dist {C : ℝ} {q m : ℕ} {ε κ : ℝ} (h : Tuple C q m ε κ) (O : ℕ → ℕ → ℝ → ℝ → Prop) :
    (MlweI.instO O).toW.Dist 3 1 q (1 / 2) m (1 / 4) := by
  obtain ⟨hc1, hc2⟩ := card_facts q h.prime
  have hq4 : (4 : ℕ) ≤ q := by
    have h6 : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ h.hC
    have h2 : (10 : ℝ) ^ 11 ≤ 10 ^ 11 * C ^ 6 := by nlinarith
    have h3 : (4 : ℝ) ≤ (10 ^ 11 * C ^ 6) ^ 4 :=
      calc (4 : ℝ) ≤ ((10 : ℝ) ^ 11) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 4
    exact_mod_cast le_trans h3 h.big
  have hn : 12 ≤ Fintype.card (MlweI.Ufam 3 → ZMod (MlweI.pr q)) := by
    rw [hc1]; nlinarith
  have := MlweI.instO_dist O 3 1 q (1 / 2) hn
  rw [hc2] at this
  rw [h.hm]; exact this

/-- The output predicate `0 ≤ f` of the witness world. -/
def O1 : ℕ → ℕ → ℝ → ℝ → Prop := fun _ _ _ f => 0 ≤ f

/-- **Theorem 7 in the model for the explicit tuple.**  Given Pinsker's inequality on finite spaces
(classical), there is `C₆ ≥ 1` such that for every `C ≥ 2 C₆` there is a prime `q ≡ 1 mod 3` and
a tuple `(c, N, d, k, m, q, α, δ, ε, κ, ℓ) = (3, 2, 1, 1, q², q, 1/2, 1/4, ε, κ, 1)` that meets all
numeric conditions of `MlweI.theorem7_model`, the premise `Dist` holds in the world `instL`, and
the conclusion of `theorem7_model` is the displayed `Concl`. -/
theorem theorem7_concrete (hPins : ∀ (Ω : Type) [Fintype Ω], MlweE.Pinsker Ω) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C → ∃ (q m : ℕ) (ε κ : ℝ), Tuple C q m ε κ ∧
      (MlweI.instO O1).toW.Dist 3 1 q (1 / 2) m (1 / 4) ∧
      Concl (MlweI.instO O1).toW.OutW 3 2 1 1 m q (1 / 2) (1 / 4) ε κ C := by
  obtain ⟨C₆, hC6, h⟩ := MlweI.theorem7_model (X := MlweI.instO O1) one_pos one_pos
    (MlweI.instO_worldOK O1) (fun c k q m => hPins _) (MlweI.instO_gaussKL O1)
    (fun c d ε₁ ε₂ f₁ f₂ _ hf h => le_trans h hf) (fun c d ε => ⟨1, one_pos, zero_le_one⟩)
    (MlweI.instO_prop22_trivial 1) (MlweI.instO_smooth O1)
  refine ⟨C₆, hC6, fun C hC => ?_⟩
  obtain ⟨q, m, ε, κ, ht⟩ := tuple_exists (C := C) (by linarith)
  have hd := tuple_dist ht O1
  refine ⟨q, m, ε, κ, ht, hd, ?_⟩
  have hm1 : 1 ≤ m := by
    rw [ht.hm]; exact Nat.one_le_pow _ _ ht.prime.pos
  have hN : (2 : ℕ) = Nat.totient 3 := by rw [Nat.totient_prime Nat.prime_three]
  exact h C hC 3 2 1 1 m q le_rfl hN le_rfl le_rfl hm1 ht.prime ht.modEq (1 / 2) (1 / 4) ε κ 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl ht.hε ht.hκ ht.hcond hd

/-! ## The lattice form -/

/-- The lattice output predicate for `ℤ^1` holds with factor `F ≥ 2` once `log(1/ε) ≥ 1` and
`ε < 1`: the standard basis vector has norm `1`, and `η_ε(ℤ) ≥ √(log(1/ε)/π) ≥ 1/2`. -/
lemma outL_int {ε F : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hlog : 1 ≤ Real.log (1 / ε))
    (hF : 2 ≤ F) : MlweJ.D0.OutW 3 1 ε F := by
  have hη := eta_ge (n := 1) le_rfl hε0 hε1
  refine ⟨MlweJ.D0.b 3 1, MlweJ.D0.indep 3 1, fun i => ⟨Submodule.subset_span ⟨i, rfl⟩, ?_⟩⟩
  have hnorm : ‖MlweJ.D0.b 3 1 i‖ = 1 := by exact (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 i
  rw [hnorm]
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (1 / ε) / π) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_four]
  calc ENNReal.ofReal 1 ≤ ENNReal.ofReal F * ENNReal.ofReal (Real.sqrt (Real.log (1 / ε) / π)) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        apply ENNReal.ofReal_le_ofReal; nlinarith
    _ ≤ ENNReal.ofReal F * MlweJ.eta (MlweJ.lat (MlweJ.D0.b 3 1)) ε := by gcongr; exact hη

lemma outL_zero_fails (ε : ℝ) : ¬ MlweJ.D0.OutW 3 1 ε 0 :=
  MlweJ.outL_zero_false _ le_rfl ε

/-- With the output predicate `False` the conclusion of Theorem 7 fails: its first conjunct is
substantive. -/
lemma concl_fails_false (c N d k m q : ℕ) (α δ ε κ C : ℝ) :
    ¬ Concl (fun _ _ _ _ => False) c N d k m q α δ ε κ C := fun h => h.1

/-- **The conclusion of Theorem 7 in lattice form, for every member of the explicit family.** -/
theorem concl_lattice_family (hPins : ∀ (Ω : Type) [Fintype Ω], MlweE.Pinsker Ω) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C → ∃ (q m : ℕ) (ε κ : ℝ), Tuple C q m ε κ ∧
      Concl MlweJ.D0.OutW 3 2 1 1 m q (1 / 2) (1 / 4) ε κ C := by
  obtain ⟨C₆, hC6, h⟩ := theorem7_concrete hPins
  refine ⟨C₆, hC6, fun C hC => ?_⟩
  obtain ⟨q, m, ε, κ, ht, _, hc⟩ := h C hC
  refine ⟨q, m, ε, κ, ht, ?_, hc.2⟩
  have hκ2 : κ ^ 2 = Real.log (1 / ε) := by
    rw [ht.hκ, Real.log_one, add_zero, Real.sq_sqrt]
    exact Real.log_nonneg (by rw [le_div_iff₀ ht.hε1.1]; linarith [ht.hε1.2])
  have hlog : 1 ≤ Real.log (1 / ε) := by rw [← hκ2]; nlinarith [ht.hκ1]
  refine outL_int ht.hε1.1 ht.hε1.2 hlog ?_
  have hX : 1 ≤ ((((M8 m 2 1 q (1/4) : ℕ) : ℝ) + 1) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by push_cast; nlinarith [(Nat.cast_nonneg (M8 m 2 1 q (1/4)) : (0:ℝ) ≤ _)])
      (by norm_num)
  have hC1 := ht.hC
  have := ht.hκ1
  push_cast
  have h4 : (2 : ℝ) ≤ C * 2 * κ / (1 / 2) * 1 := by
    have : (1 : ℝ) ≤ C * κ := by nlinarith
    nlinarith
  exact le_trans h4 (mul_le_mul_of_nonneg_left hX (by positivity))

/-- **Theorem 7 in the lattice world**: the output predicate is the lattice one, `OutMonoW` and
`InitOut` are proved, and `Prop22` is the cited hypothesis. -/
theorem theorem7_lattice (hPins : ∀ (Ω : Type) [Fintype Ω], MlweE.Pinsker Ω) {Ce : ℝ} (hCe : 0 < Ce)
    (h22 : (MlweI.instO MlweJ.D0.OutW).toW.Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C → ∃ (q m : ℕ) (ε κ : ℝ), Tuple C q m ε κ ∧
      (MlweI.instO MlweJ.D0.OutW).toW.Dist 3 1 q (1 / 2) m (1 / 4) ∧
      Concl (MlweI.instO MlweJ.D0.OutW).toW.OutW 3 2 1 1 m q (1 / 2) (1 / 4) ε κ C := by
  obtain ⟨C₆, hC6, h⟩ := MlweI.theorem7_model (X := MlweI.instO MlweJ.D0.OutW) one_pos hCe
    (MlweI.instO_worldOK _) (fun c k q m => hPins _) (MlweI.instO_gaussKL _)
    (MlweJ.outMono MlweJ.D0 (MlweI.instO O1).toW) (MlweJ.initOut' MlweJ.D0 (MlweI.instO O1).toW)
    h22 (MlweI.instO_smooth _)
  refine ⟨C₆, hC6, fun C hC => ?_⟩
  obtain ⟨q, m, ε, κ, ht⟩ := tuple_exists (C := C) (by linarith)
  have hd := tuple_dist ht MlweJ.D0.OutW
  refine ⟨q, m, ε, κ, ht, hd, ?_⟩
  have hm1 : 1 ≤ m := by
    rw [ht.hm]; exact Nat.one_le_pow _ _ ht.prime.pos
  have hN : (2 : ℕ) = Nat.totient 3 := by rw [Nat.totient_prime Nat.prime_three]
  exact h C hC 3 2 1 1 m q le_rfl hN le_rfl le_rfl hm1 ht.prime ht.modEq (1 / 2) (1 / 4) ε κ 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl ht.hε ht.hκ ht.hcond hd

end MlweL

#print axioms MlweL.tuple_exists
#print axioms MlweL.theorem7_concrete
#print axioms MlweL.eta_ge
#print axioms MlweL.outL_int
#print axioms MlweL.concl_lattice_family
#print axioms MlweL.theorem7_lattice
