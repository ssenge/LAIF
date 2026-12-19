import Mathlib
import U11N12_NonVac
import U11N15_Concrete

/-!
# Non-vacuity on `ℤ` and failing cases

Instantiates `RoundSpec`, `Dmodel`, `concreteM`, `concreteUOf`, `roundLink_concrete`,
`decoderRoundData_concrete`, and `hRoundLink_of_concrete` on the one-dimensional lattice `ℤ`
(`latZ`), and proves two failing cases:

1. `failing_reversed_dec_succ`: when `dec_succ` holds only in the reversed direction (decoder
   `halfShiftDec` outputting a point outside `G`), both `U11N12.I_FailLe` and
   `U11N13.I_RoundDataLink` fail for the concrete model on `ℤ`.
2. `failing_non_coset_decoder`: the non-coset-invariant Dirac map `v ↦ dirac v` violates
   `U11M2.Decoder.coset` on `dualX latZ = ℤ`, and no coset-invariant decoder
   `D : U11M2.Decoder (dualX latZ)` can satisfy `D.p 0 + D.p e0Z > 1`, refuting any `RoundLink`
   whose model claims success probability `1` on both `0` and `e0Z` in the same `dualX latZ`-coset.
-/

noncomputable section

open MeasureTheory Real Finset Classical
open scoped ENNReal

namespace U11N15

/-! ## The one-dimensional lattice `ℤ` as a `U11M3.ModLat` -/

/-- Minimal parameter tuple with `N = 1`, `d = 1`, `q = 2`, hence ambient dimension `n = 1`. -/
def Pz : MlweC.Par := ⟨1, 1, 1, 1, 2, 1, 1 / 2, 1 / 2⟩

instance : NeZero Pz.N := ⟨by decide⟩

instance : NeZero Pz.n := ⟨by decide⟩

/-- The unit basis vector `1` in `ℝ^1`. -/
def e0Z : U11N7.En Pz.n := EuclideanSpace.single (0 : Fin Pz.n) (1 : ℝ)

lemma norm_e0Z : ‖e0Z‖ = 1 := by
  simp [e0Z]

lemma e0Z_ne_zero : e0Z ≠ 0 := by
  intro h
  have := norm_e0Z
  rw [h, norm_zero] at this
  norm_num at this

lemma sg_intZ (c : Fin Pz.N) : ∃ s : ℤ, MlweM.sg c = s := by
  unfold MlweM.sg
  split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩

/-- The standard one-dimensional integer lattice `ℤ` as a `U11M3.ModLat Pz`. -/
def latZ : U11M3.ModLat Pz where
  r := Pz.n
  b := fun i => EuclideanSpace.single i (1 : ℝ)
  indep := by
    have h := (EuclideanSpace.basisFun (Fin Pz.n) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin Pz.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En Pz.n)) =
        ⇑(EuclideanSpace.basisFun (Fin Pz.n) ℝ).toBasis := by
      ext i : 1
      simp [EuclideanSpace.basisFun_apply]
    rw [e]
    exact h
  ratl := fun i j => ⟨if i = j then 1 else 0, by
    by_cases h : i = j <;> simp [h, eq_comm]⟩
  inv := by
    intro v hv
    have hneg : U11M3.xmulBlock Pz v = -v := by
      ext i
      simp only [U11M3.xmulBlock, PiLp.neg_apply]
      have hsub : Subsingleton (Fin Pz.N) := (inferInstance : Subsingleton (Fin 1))
      have h1 : ∀ c : Fin Pz.N, c = 0 := fun c => @Subsingleton.elim _ hsub _ _
      have h0 :
          ((finProdFinEquiv : Fin Pz.N × Fin Pz.d ≃ Fin (Pz.N * Pz.d)).symm i).1 = 0 := h1 _
      simp only [h0, MlweM.sg, ite_true]
      have h2 : ((0 : Fin Pz.N) - 1) = 0 := h1 _
      rw [h2]
      have h3 : (finProdFinEquiv : Fin Pz.N × Fin Pz.d ≃ Fin (Pz.N * Pz.d))
          ((0 : Fin Pz.N),
            ((finProdFinEquiv : Fin Pz.N × Fin Pz.d ≃ Fin (Pz.N * Pz.d)).symm i).2) = i := by
        rw [← h0]
        exact finProdFinEquiv.apply_symm_apply i
      rw [h3]
      ring
    rw [hneg]
    exact Submodule.neg_mem _ hv

lemma mem_dualX_latZ (w : U11M2.Eu Pz.n) (hw : w ∈ U11M7.dualX latZ) :
    w ∈ MlweJ.lat latZ.b := by
  change w ∈ MlweJ.lat (fun i : Fin Pz.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En Pz.n))
  rw [U11M3.mem_lat_single]
  intro i
  have hmem : (EuclideanSpace.single i (1 : ℝ) : U11M3.En Pz.n) ∈ latZ.L :=
    Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨z, hz⟩ := (U11M7.mem_dualSub.mp hw).2 _ hmem
  refine ⟨z, ?_⟩
  have hinner : inner ℝ w (EuclideanSpace.single i (1 : ℝ)) = w i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  linarith

lemma e0Z_mem_dualX : e0Z ∈ U11M7.dualX latZ := by
  rw [U11M7.dualX, U11M7.mem_dualSub]
  have he0L : e0Z ∈ latZ.L := Submodule.subset_span ⟨(0 : Fin Pz.n), rfl⟩
  refine ⟨Submodule.subset_span he0L, fun x hx => ?_⟩
  have hx' : x ∈ MlweJ.lat (fun i : Fin Pz.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En Pz.n)) :=
    hx
  obtain ⟨z, hz⟩ := (U11M3.mem_lat_single x).1 hx' (0 : Fin Pz.n)
  refine ⟨z, ?_⟩
  rw [real_inner_comm]
  change inner ℝ x (EuclideanSpace.single (0 : Fin Pz.n) (1 : ℝ)) = (z : ℝ)
  rw [EuclideanSpace.inner_single_right]
  simpa using hz

lemma e0Z_mem_groupG : e0Z ∈ U11M7.groupG latZ 1 :=
  U11M7.dualSub_le_scaledDual latZ.L 1 e0Z_mem_dualX

lemma groupG_latZ_le_L (y : U11M2.Eu Pz.n) (hy : y ∈ U11M7.groupG latZ 1) :
    y ∈ MlweJ.lat latZ.b := by
  have hy' : (((1 : ℕ) : ℝ) • y) ∈ U11M7.dualX latZ := hy
  simp only [Nat.cast_one, one_smul] at hy'
  exact mem_dualX_latZ y hy'

/-! ## Concrete `RoundSpec` and non-vacuity instance on `ℤ` -/

/-- Additive embedding of `ℝ^1` into one slot `Fin 1 → ℝ^1`. -/
def embZ : U11M2.Eu Pz.n →+ (Fin 1 → U11N7.En Pz.n) where
  toFun v _ := v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Concrete round specification on `latZ` with truncation radius `ρ`, one choice, one run
outcome, zero stage updates, and nearest-plane rounding on `ℤ`. -/
def specZ (ρ : ℝ) : RoundSpec Pz latZ 1 1 Pz.n Pz.n where
  W := Unit
  T := Unit
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  b := latZ.b
  hb := latZ.indep
  hd := by simp [Pz, MlweC.Par.n]
  ρ := ρ
  emb := embZ
  emb_dual := fun w hw _ => mem_dualX_latZ w hw
  emb_inj := fun _ _ _ _ h => congrFun h 0
  lamC := fun _ _ _ => 1
  lamC_nonneg := fun _ _ _ => zero_le_one
  lamC_sum := fun _ _ => by simp
  thC := fun _ _ _ _ _ => 0
  AC := fun _ _ _ _ _ => 0

/-- Concrete round family on `latZ` backed by `specZ 1` and `U11N12.qIdeal latZ 1`. -/
def familyZ : ConcreteRoundFamily Pz latZ 1 (U11N12.qIdeal latZ 1) 1 Pz.n Pz.n where
  hR := one_pos
  step := id
  sOf := fun _ => 1
  rMin := 1
  hi := 10
  N := 1
  I := 1
  N1 := 1
  θ0 := 1
  d0 := 1
  B := 1
  q0 := 0
  f0 := 1 / 4
  ε0 := 1 / 4
  spec := fun _ _ => specZ 1
  hAlg := fun _ _ _ => trivial
  Θs := fun _ _ _ _ _ => 0
  As := fun _ _ _ _ _ => 0
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Non-vacuity on the one-dimensional lattice `ℤ` (`latZ`): the truncation ball of radius `1`
contains distinct points `0` and `e0Z` in the same `dualX latZ`-coset, `roundLink_concrete`
produces a `U11N13.I_RoundDataLink` witness, `hRoundLink_of_concrete` discharges `hRoundLink`
for `decoderRoundData_concrete familyZ`, and `failLe_concrete` establishes `U11N12.I_FailLe`. -/
theorem nonvac_concrete_Z :
    (0 : U11M2.Eu Pz.n) ∈ keptBall latZ 1 one_pos 1 ∧
    e0Z ∈ keptBall latZ 1 one_pos 1 ∧
    U11N13.I_RoundDataLink (d := Pz.n) (U11N12.qIdeal latZ 1)
      (concreteM one_pos (specZ 1) 1 1 1)
      (concreteUOf (U11N12.qIdeal latZ 1) (specZ 1) one_pos 1 1 (fun _ => trivial)) 1 1 1 ∧
    (∀ r, (decoderRoundData_concrete familyZ).rMin ≤ r →
      ∀ S, U11M3.Accurate latZ S (r / (Pz.q : ℝ))
          (decoderRoundData_concrete familyZ).hi (decoderRoundData_concrete familyZ).N →
        U11N13.I_RoundDataLink (d := Pz.n) (U11N12.qIdeal latZ 1)
          ((decoderRoundData_concrete familyZ).M r S)
          ((decoderRoundData_concrete familyZ).UOf r S)
          ((decoderRoundData_concrete familyZ).sOf r)
          (decoderRoundData_concrete familyZ).d0
          (decoderRoundData_concrete familyZ).I) ∧
    U11N12.I_FailLe (concreteM one_pos (specZ 1) 1 1 1)
      (fun a => (U11N12.qIdeal latZ 1).law
        (concreteUOf (U11N12.qIdeal latZ 1) (specZ 1) one_pos 1 1 (fun _ => trivial) a))
      (U11M7.groupG latZ 1) 1 1 1 := by
  refine ⟨zero_mem_keptBall latZ 1 one_pos zero_le_one, ?_, ?_, ?_, ?_⟩
  · rw [mem_keptBall]
    exact ⟨e0Z_mem_groupG, norm_e0Z.le⟩
  · exact roundLink_concrete (U11N12.qIdeal latZ 1) one_pos (specZ 1) one_pos 1 1
      (fun _ => trivial)
  · exact hRoundLink_of_concrete familyZ (fun _ _ => one_pos)
  · exact failLe_concrete (U11N12.qIdeal latZ 1) one_pos (specZ 1) one_pos 1 1
      (fun _ => trivial)

/-! ## Failing case 1: reversed `dec_succ` direction -/

/-- Half-integer shift vector `(1/2) e0Z ∉ ℤ`. -/
def vHalfZ : U11M2.Eu Pz.n := (1 / 2 : ℝ) • e0Z

lemma vHalfZ_not_mem_groupG : vHalfZ ∉ U11M7.groupG latZ 1 := by
  intro hy
  have hL : vHalfZ ∈ MlweJ.lat (fun i : Fin Pz.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En Pz.n)) :=
    groupG_latZ_le_L vHalfZ hy
  obtain ⟨z, hz⟩ := (U11M3.mem_lat_single vHalfZ).1 hL (0 : Fin Pz.n)
  have hhalf : vHalfZ (0 : Fin Pz.n) = 1 / 2 := by
    simp [vHalfZ, e0Z]
  rw [hhalf] at hz
  have h2z : (2 : ℤ) * z = 1 := by
    have : ((2 * z : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Coset-invariant decoder on `dualX latZ` that always outputs `vHalfZ ∉ groupG latZ 1`. -/
def halfShiftDec : U11M2.Decoder (U11M7.dualX latZ) where
  out _ := Measure.dirac vHalfZ
  prob _ := inferInstance
  coset _ _ _ := rfl

lemma halfShiftDec_p_of_mem_groupG {e : U11M2.Eu Pz.n} (he : e ∈ U11M7.groupG latZ 1) :
    halfShiftDec.p e = 0 := by
  have hne : vHalfZ ≠ e := fun h => vHalfZ_not_mem_groupG (h ▸ he)
  unfold U11M2.Decoder.p halfShiftDec
  dsimp only
  rw [measureReal_def, Measure.dirac_apply' vHalfZ (measurableSet_singleton e)]
  simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hne)]

lemma halfShiftDec_f_eq_one : halfShiftDec.f (U11M7.groupG latZ 1) 1 = 1 := by
  unfold U11M2.Decoder.f U11M2.Decoder.S U11M2.Decoder.SE U11M2.successProb
  have h0 : ∀ e : U11M7.groupG latZ 1, halfShiftDec.pE e.1 = 0 := fun e => by
    rw [← halfShiftDec.pE_eq_ofReal_p e.1, halfShiftDec_p_of_mem_groupG e.2]
    simp
  simp [h0]

lemma dGauss_latZ_zero_pos :
    0 < (U11M2.dGauss 1 (U11M7.groupG latZ 1) 0).toReal := by
  let : DiscreteTopology (U11M7.groupG latZ 1) :=
    U11M7.scaledDual_discrete latZ.isLat_L 1 one_pos
  have hne_top : U11M2.rhoMass 1 (U11M7.groupG latZ 1) ≠ ⊤ :=
    U11M2.rhoMass_ne_top (U11M7.groupG latZ 1) one_pos
  have hposE : 0 < U11M2.dGauss 1 (U11M7.groupG latZ 1) 0 := by
    unfold U11M2.dGauss
    rw [U11M2.rhoE_zero, one_div]
    exact ENNReal.inv_pos.2 hne_top
  have htopE : U11M2.dGauss 1 (U11M7.groupG latZ 1) 0 ≠ ⊤ :=
    U11N7.dGauss_ne_top one_pos ⟨0, (U11M7.groupG latZ 1).zero_mem⟩
  exact ENNReal.toReal_pos hposE.ne' htopE

local instance : DiscreteTopology (U11M7.groupG latZ 1) :=
  U11M7.scaledDual_discrete latZ.isLat_L 1 one_pos

local instance : Fintype (concreteM one_pos (specZ 0) 1 1 1).T :=
  (concreteM one_pos (specZ 0) 1 1 1).fT

local instance : Fintype (concreteM one_pos (specZ 0) 1 1 1).Err :=
  (concreteM one_pos (specZ 0) 1 1 1).fE

/-- Failing case 1: on the concrete model `M0 = concreteM one_pos (specZ 0) 1 1 1` over `ℤ`,
the decoder `halfShiftDec` satisfies the reversed `dec_succ` inequality (`0 ≤ 1` on the kept
error `0`), yet its failure probability `1` strictly exceeds `M0.fail 1 1 ()`, so neither
`U11N12.I_FailLe` nor `U11N13.I_RoundDataLink` can hold. -/
theorem failing_reversed_dec_succ :
    let M0 := concreteM one_pos (specZ 0) 1 1 1
    let e0 : M0.Err := some ⟨0, zero_mem_keptBall latZ 1 one_pos le_rfl⟩
    ((U11N12.qIdeal latZ 1).law halfShiftDec).p 0 ≤
      ∑ τ : M0.T, M0.lam () e0 τ * U11Q.ind (M0.dec e0 (M0.xi 1 () (e0, τ) 1) = M0.ev e0) ∧
    M0.fail 1 1 () < ((U11N12.qIdeal latZ 1).law halfShiftDec).f (U11M7.groupG latZ 1) 1 ∧
    ¬ U11N12.I_FailLe M0 (fun _ => (U11N12.qIdeal latZ 1).law halfShiftDec)
        (U11M7.groupG latZ 1) 1 1 1 ∧
    ∀ d : ℕ, ¬ U11N13.I_RoundDataLink (d := d) (U11N12.qIdeal latZ 1) M0
        (fun _ => halfShiftDec) 1 1 1 := by
  intro M0 e0
  have hdec0 : M0.dec e0 (M0.xi 1 () (e0, ()) 1) = M0.ev e0 := by
    have hxi : M0.xi 1 () (e0, ()) 1 = 0 :=
      U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hxi]
    funext j
    have hcos_mem : cosRep (QuotientAddGroup.mk (0 : U11M2.Eu Pz.n) : Coset latZ) ∈
        MlweJ.lat latZ.b := by
      have hsub := sub_cosRep_mem_dualX (X := latZ) 0
      rw [zero_sub] at hsub
      exact mem_dualX_latZ _ ((U11M7.dualX latZ).neg_mem_iff.1 hsub)
    have hnp : U11N1.np latZ.b (cosRep (QuotientAddGroup.mk (0 : U11M2.Eu Pz.n) : Coset latZ)) =
        cosRep (QuotientAddGroup.mk (0 : U11M2.Eu Pz.n) : Coset latZ) := by
      have hspec := U11N1.np_spec latZ.b latZ.indep
      have htr := hspec.2.1 0 _ hcos_mem
      rw [zero_add, np_zero_of_linIndep latZ.b latZ.indep, zero_add] at htr
      exact htr
    change cosRep (QuotientAddGroup.mk (0 : U11M2.Eu Pz.n) : Coset latZ) -
        U11N1.np latZ.b (cosRep (QuotientAddGroup.mk (0 : U11M2.Eu Pz.n) : Coset latZ) - 0) = 0
    rw [sub_zero, hnp, sub_self]
  have hrev :
      ((U11N12.qIdeal latZ 1).law halfShiftDec).p 0 ≤
        ∑ τ : M0.T, M0.lam () e0 τ * U11Q.ind (M0.dec e0 (M0.xi 1 () (e0, τ) 1) = M0.ev e0) := by
    change halfShiftDec.p 0 ≤ _
    rw [halfShiftDec_p_of_mem_groupG (U11M7.groupG latZ 1).zero_mem]
    exact Finset.sum_nonneg fun τ _ => mul_nonneg (M0.lam_nonneg () e0 τ) (U11Q.ind_nonneg _)
  have hfail_lt : M0.fail 1 1 () <
      ((U11N12.qIdeal latZ 1).law halfShiftDec).f (U11M7.groupG latZ 1) 1 := by
    change M0.fail 1 1 () < halfShiftDec.f (U11M7.groupG latZ 1) 1
    rw [halfShiftDec_f_eq_one]
    have hnotFl : ¬ M0.Fl 1 1 () (e0, ()) := by
      unfold U11Q.DecoderModel.Fl
      exact not_not.2 hdec0
    have hkap_pos : 0 < M0.kap () (e0, ()) := by
      unfold U11Q.DecoderModel.kap
      have hν : M0.ν e0 = (U11M2.dGauss 1 (U11M7.groupG latZ 1) 0).toReal := by
        let v0 : Option {v // v ∈ keptBall latZ 1 one_pos 0} :=
          some ⟨0, zero_mem_keptBall latZ 1 one_pos le_rfl⟩
        calc M0.ν e0
            = U11N7.push (truncWeights (U11M7.groupG latZ 1) (sPos 1)
                (keptBall latZ 1 one_pos 0)) id v0 := rfl
          _ = truncWeights (U11M7.groupG latZ 1) (sPos 1)
                (keptBall latZ 1 one_pos 0) v0 := U11N13.push_id _ v0
          _ = (U11M2.dGauss (sPos 1) (U11M7.groupG latZ 1) 0).toReal := rfl
          _ = (U11M2.dGauss 1 (U11M7.groupG latZ 1) 0).toReal := by
                rw [sPos_eq_of_pos one_pos]
      have hlam : M0.lam () e0 () = 1 := by
        change U11N7.push (fun _ : Unit => (1 : ℝ)) id () = 1
        exact U11N13.push_id _ ()
      rw [hν, hlam, mul_one]
      exact dGauss_latZ_zero_pos
    have hlt_term :
        M0.kap () (e0, ()) * U11Q.ind (M0.Fl 1 1 () (e0, ())) < M0.kap () (e0, ()) := by
      unfold U11Q.ind
      rw [ite_eq_right hnotFl, mul_zero]
      exact hkap_pos
    have hsum_lt :
        M0.fail 1 1 () < ∑ z : M0.Err × M0.T, M0.kap () z := by
      unfold U11Q.DecoderModel.fail
      refine Finset.sum_lt_sum (fun z _ => ?_) ⟨(e0, (() : M0.T)), Finset.mem_univ _, hlt_term⟩
      have h1 := U11Q.ind_le_one (M0.Fl 1 1 () z)
      have h2 := M0.kap_nonneg () z
      nlinarith
    exact hsum_lt.trans_eq (M0.kap_sum ())
  have hnotI : ¬ U11N12.I_FailLe M0 (fun _ => (U11N12.qIdeal latZ 1).law halfShiftDec)
      (U11M7.groupG latZ 1) 1 1 1 := by
    intro hI
    linarith [hI ()]
  exact ⟨hrev, hfail_lt, hnotI, fun d hL =>
    hnotI (U11N13.failLe_of_roundLink M0 _ one_pos hL)⟩

/-! ## Failing case 2: non-coset-invariant decoder fails `Decoder.coset` and `dec_succ` -/

/-- Every coset-invariant decoder for `dualX latZ = ℤ` satisfies `D.p 0 + D.p e0Z ≤ 1`, because
`0` and `e0Z` lie in the same `dualX latZ`-coset. -/
lemma decoder_p_zero_add_e0Z_le_one (D : U11M2.Decoder (U11M7.dualX latZ)) :
    D.p 0 + D.p e0Z ≤ 1 := by
  let : DiscreteTopology (U11M7.dualX latZ) := U11M7.dualSub_discrete latZ.isLat_L
  let w0 : U11M7.dualX latZ := ⟨0, (U11M7.dualX latZ).zero_mem⟩
  let w1 : U11M7.dualX latZ := ⟨e0Z, e0Z_mem_dualX⟩
  have hne : w0 ≠ w1 := fun h =>
    e0Z_ne_zero (congrArg (fun x : U11M7.dualX latZ => (x : U11M2.Eu Pz.n)) h).symm
  have hsum : D.pE (0 + w0.1) + D.pE (0 + w1.1) ≤ 1 := by
    calc D.pE (0 + w0.1) + D.pE (0 + w1.1)
        = ∑ w ∈ ({w0, w1} : Finset (U11M7.dualX latZ)), D.pE (0 + w.1) := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑' w : U11M7.dualX latZ, D.pE (0 + w.1) :=
          ENNReal.sum_le_tsum _
      _ ≤ 1 := D.sum_pE_le 0
  have htr : (D.pE 0 + D.pE e0Z).toReal ≤ 1 := by
    have hsum' : D.pE 0 + D.pE e0Z ≤ 1 := by simpa [w0, w1] using hsum
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hsum'
  rw [ENNReal.toReal_add (D.pE_ne_top 0) (D.pE_ne_top e0Z)] at htr
  have hp0 : (D.pE 0).toReal = D.p 0 := by
    rw [← D.pE_eq_ofReal_p 0, ENNReal.toReal_ofReal (D.p_nonneg 0)]
  have hp1 : (D.pE e0Z).toReal = D.p e0Z := by
    rw [← D.pE_eq_ofReal_p e0Z, ENNReal.toReal_ofReal (D.p_nonneg e0Z)]
  linarith

/-- Failing case 2:
(a) the non-coset-invariant Dirac map `v ↦ Measure.dirac v` fails `U11M2.Decoder.coset` on
    `dualX latZ = ℤ`;
(b) no coset-invariant decoder `D : U11M2.Decoder (dualX latZ)` can achieve `D.p 0 = 1` and
    `D.p e0Z = 1` simultaneously;
(c) consequently, no `U11N13.RoundLink` on `latZ` can have two non-bucket errors mapping via `gv`
    to `0` and `e0Z` that both decode with model success probability `1`. -/
theorem failing_non_coset_decoder :
    (Measure.dirac (0 + e0Z) ≠ Measure.dirac (0 : U11M2.Eu Pz.n)) ∧
    (∀ D : U11M2.Decoder (U11M7.dualX latZ), ¬ (1 ≤ D.p 0 ∧ 1 ≤ D.p e0Z)) ∧
    (∀ {S_cnt n d : ℕ} [NeZero S_cnt]
      (Q : U11M7.QInterface latZ 1)
      (M : U11Q.DecoderModel S_cnt (U11N7.En n))
      (UOf : M.W → Q.UDec) (s d0 : ℝ) (I : ℕ)
      (L : U11N13.RoundLink (d := d) Q M UOf s d0 I)
      (a : M.W) (e₁ e₂ : M.Err),
      ¬ L.bucket e₁ → ¬ L.bucket e₂ →
      L.gv e₁ = 0 → L.gv e₂ = e0Z →
      ¬ (1 ≤ ∑ τ, M.lam a e₁ τ * U11Q.ind (M.dec e₁ (M.xi d0 a (e₁, τ) I) = M.ev e₁) ∧
         1 ≤ ∑ τ, M.lam a e₂ τ * U11Q.ind (M.dec e₂ (M.xi d0 a (e₂, τ) I) = M.ev e₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun μ : Measure (U11M2.Eu Pz.n) => μ {0}) h
    rw [zero_add, Measure.dirac_apply' e0Z (measurableSet_singleton 0),
      Measure.dirac_apply' 0 (measurableSet_singleton 0)] at h0
    simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 e0Z_ne_zero)] at h0
  · intro D ⟨h0, h1⟩
    linarith [decoder_p_zero_add_e0Z_le_one D]
  · intro S_cnt n d _ Q M UOf s d0 I L a e₁ e₂ hnb₁ hnb₂ hgv₁ hgv₂ ⟨hs₁, hs₂⟩
    have hp₁ : 1 ≤ (Q.law (UOf a)).p 0 := by
      have := L.dec_succ a e₁ hnb₁
      rw [hgv₁] at this
      linarith
    have hp₂ : 1 ≤ (Q.law (UOf a)).p e0Z := by
      have := L.dec_succ a e₂ hnb₂
      rw [hgv₂] at this
      linarith
    linarith [decoder_p_zero_add_e0Z_le_one (Q.law (UOf a))]

end U11N15

end
