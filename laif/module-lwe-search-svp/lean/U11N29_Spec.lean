import Mathlib
import U11N29_Lat
import U11N16_MoM
import U11N16_Slot
import U11N15_Concrete
import U11E_Main
import U11N24_Params
import U11N24_Main

/-!
# The round specification on `ℤ^16`, its slots and the round family

For `par16` (`c = 32`, `n = 16`) and `X = ℤ^16`:

* `emb1`: the additive slot embedding `v ↦ (c_i v_i)_i` with `c_0 = 4`, `c_i = 1` otherwise;
* `bvec`: the orthogonal basis `c_i e_i`, so that `X* = ℤ^16` embeds into the lattice it generates;
* `specOf`: the one-choice, one-outcome round specification with the stage estimates read off
  from the segment invariants `Θ`, `A` along the recursion `xs`;
* `slotConcSpecOf`: the slot concentration data with `N_err = 64`, `d_err = 1`, `C1 = 2`, `κ = 4`;
* `F0Of`: the concrete round family with the explicit parameter choices.
-/

noncomputable section

open MeasureTheory U11NV

namespace U11N29

lemma par16_n_pos : 0 < par16.n := by
  rw [par16_n]
  norm_num

/-- The first coordinate index of `ℝ^{par16.n}`. -/
def i0 : Fin par16.n := ⟨0, par16_n_pos⟩

/-- The coordinate scaling: `4` at the first coordinate and `1` elsewhere. -/
def cf (i : Fin par16.n) : ℝ := if i = i0 then 4 else 1

lemma one_le_cf (i : Fin par16.n) : 1 ≤ cf i := by
  unfold cf
  split_ifs <;> norm_num

lemma cf_i0 : cf i0 = 4 := by
  unfold cf
  simp

lemma sum_cf_sq : ∑ i : Fin par16.n, cf i ^ 2 = 31 := by
  have h : ∀ i : Fin par16.n, cf i ^ 2 = 1 + (if i = i0 then (15 : ℝ) else 0) := by
    intro i
    unfold cf
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [par16_n]
  norm_num

/-- The additive slot embedding `v ↦ (c_i v_i)_i` into one slot. -/
def emb1 : U11M2.Eu par16.n →+ (Fin 1 → U11N7.En par16.n) where
  toFun v := fun _ => WithLp.toLp 2 (fun i => cf i * v i)
  map_zero' := by
    funext _
    ext i
    simp
  map_add' x y := by
    funext _
    ext i
    simp [mul_add]

/-- The orthogonal basis `c_i e_i` of the rounding lattice. -/
def bvec (i : Fin par16.n) : U11N7.En par16.n := cf i • EuclideanSpace.single i (1 : ℝ)

lemma norm_bvec (i : Fin par16.n) : ‖bvec i‖ = cf i := by
  unfold bvec
  rw [norm_smul, Real.norm_of_nonneg (by linarith [one_le_cf i])]
  simp

/-- The coordinates of the unit vector `e_i`. -/
lemma single_coord (i j : Fin par16.n) (a : ℝ) :
    (EuclideanSpace.single i a : U11N7.En par16.n) j = if j = i then a else 0 := by
  first
    | exact Pi.single_apply i a j
    | (simp [Pi.single_apply]; done)
    | (simp; done)

lemma single_self (i : Fin par16.n) :
    (EuclideanSpace.single i (1 : ℝ) : U11N7.En par16.n) i = 1 := by
  rw [single_coord]
  simp

lemma single_ne (i j : Fin par16.n) (h : j ≠ i) :
    (EuclideanSpace.single i (1 : ℝ) : U11N7.En par16.n) j = 0 := by
  rw [single_coord]
  simp [h]

/-- A vector is the sum of its coordinates times the unit vectors. -/
lemma eq_sum_single (v : U11N7.En par16.n) :
    v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : U11N7.En par16.n) := by
  have := (EuclideanSpace.basisFun (Fin par16.n) ℝ).sum_repr v
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm

lemma bvec_orth : Pairwise fun i j : Fin par16.n => inner ℝ (bvec i) (bvec j) = 0 := by
  intro i j hij
  have h : (EuclideanSpace.single j (1 : ℝ) : U11N7.En par16.n) i = 0 := single_ne j i hij
  first
    | (rw [bvec, bvec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, h]
       simp; done)
    | (simp [bvec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, h,
        single_coord, hij, hij.symm]; done)

lemma bvec_li : LinearIndependent ℝ (bvec : Fin par16.n → U11N7.En par16.n) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (fun i h0 => by
    have := norm_bvec i
    rw [h0, norm_zero] at this
    linarith [one_le_cf i]) bvec_orth

lemma gs_bvec (j : Fin par16.n) : InnerProductSpace.gramSchmidt ℝ bvec j = bvec j := by
  rw [InnerProductSpace.gramSchmidt_of_orthogonal ℝ bvec_orth]

lemma emb1_inj {v₁ v₂ : U11M2.Eu par16.n} (h : emb1 v₁ = emb1 v₂) : v₁ = v₂ := by
  have h0 := congrFun h 0
  ext i
  have hi : cf i * v₁ i = cf i * v₂ i := congrArg (fun u : U11N7.En par16.n => u i) h0
  exact mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le one_pos (one_le_cf i))) hi

lemma emb1_dual (w : U11M2.Eu par16.n) (hw : w ∈ U11M7.dualX lat16) (j : Fin 1) :
    emb1 w j ∈ MlweJ.lat bvec := by
  obtain ⟨z, hz⟩ : ∃ z : Fin par16.n → ℤ, ∀ i, w i = z i := by
    have := (mem_dualX_std (P := par16) w).1 hw
    choose z hz using this
    exact ⟨z, hz⟩
  have hsum : emb1 w j = ∑ i, z i • bvec i := by
    refine (eq_sum_single (emb1 w j)).trans (Finset.sum_congr rfl fun i _ => ?_)
    have h1 : (emb1 w j) i = cf i * (z i : ℝ) := by
      first
        | (simp [emb1, hz]; done)
        | (show cf i * w i = cf i * (z i : ℝ); rw [hz])
    rw [h1, bvec]
    first
      | (rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]; congr 1; ring)
      | (rw [zsmul_eq_smul_cast ℝ, smul_smul]; congr 1; ring)
      | (simp [smul_smul, mul_comm]; done)
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ## Stage estimates along the recursion -/

open Classical in
/-- A kept vector of the coset `c` (or `0` if the coset has none). -/
def vrep (ρ : ℝ) (c : U11N15.Coset lat16) : U11M2.Eu par16.n :=
  if h : ∃ v ∈ U11N15.keptBall lat16 R_val R_val_pos ρ,
      (QuotientAddGroup.mk v : U11N15.Coset lat16) = c then Classical.choose h else 0

/-- The decoder states `ξ_i` of the run on the coset `c` when the stage estimates are the segment
invariants `Θ`, `A` at the rescaled offset. -/
def xs (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n)
    (c : U11N15.Coset lat16) : ℕ → (Fin 1 → U11N7.En par16.n)
  | 0 => 0
  | i + 1 => fun j =>
      if 0 < Θ i j (U11Q.ubar d0 (emb1 (vrep ρ c)) (xs d0 ρ Θ Av c i) i) then
        xs d0 ρ Θ Av c i j + U11Q.dd d0 i •
          ((2 / Θ i j (U11Q.ubar d0 (emb1 (vrep ρ c)) (xs d0 ρ Θ Av c i) i)) •
            Av i j (U11Q.ubar d0 (emb1 (vrep ρ c)) (xs d0 ρ Θ Av c i) i))
      else xs d0 ρ Θ Av c i j

/-- The rescaled offset `(e - ξ_i) / d_i` of the kept vector `vrep c`. -/
def uC (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n)
    (c : U11N15.Coset lat16) (i : ℕ) : Fin 1 → U11N7.En par16.n :=
  U11Q.ubar d0 (emb1 (vrep ρ c)) (xs d0 ρ Θ Av c i) i

lemma xiSeq_xs (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n)
    (c : U11N15.Coset lat16) (i : ℕ) :
    U11Q.xiSeq d0 (fun i j => Θ i j (uC d0 ρ Θ Av c i))
      (fun i j => Av i j (uC d0 ρ Θ Av c i)) i = xs d0 ρ Θ Av c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [uC] at ih
    funext j
    simp only [U11Q.xiSeq, xs, uC, ih]

/-- The round specification: one choice, one outcome, nearest-plane basis `bvec`, truncation radius
`ρ`, embedding `emb1`, and stage estimates equal to the segment invariants. -/
def specOf (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n) :
    U11N15.RoundSpec par16 lat16 R_val 1 par16.n par16.n where
  W := Unit
  T := Unit
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  b := bvec
  hb := bvec_li
  hd := par16_n_pos
  ρ := ρ
  emb := emb1
  emb_dual := fun w hw j => emb1_dual w hw j
  emb_inj := fun v₁ _ v₂ _ h => emb1_inj h
  lamC := fun _ _ _ => 1
  lamC_nonneg := fun _ _ _ => zero_le_one
  lamC_sum := fun _ _ => by simp
  thC := fun i j _ c _ => Θ i j (uC d0 ρ Θ Av c i)
  AC := fun i j _ c _ => Av i j (uC d0 ρ Θ Av c i)

lemma xiC_specOf (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n) (i : ℕ)
    (a : (specOf d0 ρ Θ Av).W) (c : U11N15.Coset lat16) (τ : (specOf d0 ρ Θ Av).T) :
    U11N15.xiC (specOf d0 ρ Θ Av) d0 i a c τ = xs d0 ρ Θ Av c i :=
  xiSeq_xs d0 ρ Θ Av c i

/-! ## Slots and slot concentration -/

/-- The one-dimensional slot spanned by the coordinate vector `e_i`. -/
def slotC (i : Fin par16.n) : U11E.Slot (U11M2.Eu par16.n) 1 where
  r := 1
  hr := by norm_num
  b := fun _ => EuclideanSpace.single i (1 : ℝ)
  orth := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    first
      | (rw [EuclideanSpace.inner_single_left, single_self]; simp; done)
      | (simp [EuclideanSpace.inner_single_left, single_self]; done)
      | (simp [EuclideanSpace.inner_single_left, single_coord]; done)

/-- The `32` slots: two copies of each coordinate slot. -/
def Sl : Fin (64 / 2) → U11E.Slot (U11M2.Eu par16.n) 1 := fun j =>
  slotC ⟨j.val % par16.n, Nat.mod_lt _ par16_n_pos⟩

lemma tripleNorm_ge (v : U11M2.Eu par16.n) (i : Fin par16.n) :
    Real.sqrt 32 * |v i| ≤ U11E.tripleNorm 64 Sl v := by
  have hi32 : i.val < 64 / 2 := by
    have h1 := i.2
    have h2 : par16.n = 16 := par16_n
    omega
  let j : Fin (64 / 2) := ⟨i.val, hi32⟩
  have hSl : Sl j = slotC i := by
    unfold Sl
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsq : U11E.slotSq 64 (Sl j) v = 32 * (v i) ^ 2 := by
    rw [hSl]
    unfold U11E.slotSq
    rw [U11E.Slot.norm_proj_sq]
    have hin : inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
      rw [EuclideanSpace.inner_single_left]
      simp
    have h1 : ∀ k : Fin (slotC i).r, inner ℝ ((slotC i).b k) v ^ 2 = (v i) ^ 2 := fun k => by
      show inner ℝ (EuclideanSpace.single i (1 : ℝ) : U11M2.Eu par16.n) v ^ 2 = _
      rw [hin]
    have hsum : ∑ k : Fin (slotC i).r, inner ℝ ((slotC i).b k) v ^ 2 = (v i) ^ 2 := by
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      try exact one_smul ℕ _
    rw [hsum]
    norm_num
  have hle : Real.sqrt (U11E.slotSq 64 (Sl j) v) ≤ U11E.tripleNorm 64 Sl v := by
    unfold U11E.tripleNorm
    exact le_ciSup (f := fun j => Real.sqrt (U11E.slotSq 64 (Sl j) v))
      (Set.finite_range _).bddAbove j
  have heq : Real.sqrt (U11E.slotSq 64 (Sl j) v) = Real.sqrt 32 * |v i| := by
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  linarith

lemma emb1_norm_le (v : U11M2.Eu par16.n) :
    ‖(WithLp.toLp 2 (fun k => cf k * v k) : U11N7.En par16.n)‖ ≤ U11E.tripleNorm 64 Sl v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin par16.n))
    (fun k => |v k|) ⟨i0, Finset.mem_univ _⟩
  refine le_trans ?_ (tripleNorm_ge v i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ k : Fin par16.n,
      ‖(WithLp.toLp 2 (fun k => cf k * v k) : U11N7.En par16.n) k‖ ^ 2 = (cf k * v k) ^ 2 := by
    intro k
    rw [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl (fun k _ => hcoord k)]
  have hk : ∀ k : Fin par16.n, (cf k * v k) ^ 2 ≤ cf k ^ 2 * (v i) ^ 2 := by
    intro k
    have h1 : v k ^ 2 ≤ v i ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (hi k (Finset.mem_univ k))
      simpa [sq_abs] using this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  calc ∑ k, (cf k * v k) ^ 2 ≤ ∑ k : Fin par16.n, cf k ^ 2 * (v i) ^ 2 :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 31 * (v i) ^ 2 := by rw [← Finset.sum_mul, sum_cf_sq]
    _ ≤ (Real.sqrt 32 * |v i|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
        nlinarith [sq_nonneg (v i)]

/-- At `par16` and `r0 = 2 q` the round count is `2`, so `ε0 = (1/2) / 8 = 1/16`. -/
theorem eps0_par16 :
    (1 / 2 : ℝ) / (4 * ((U11N9.roundCount
      (MlweB.contr 1 (par16.n : ℝ) (MlweC.kappa 1 par16) par16.α (par16.q : ℝ))
        (par16.q : ℝ) (2 * (par16.q : ℝ)) : ℕ) : ℝ)) = 1 / 16 := by
  rw [roundCount_two_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl]
  norm_num

/-- One sample satisfies `N 2^{-16} ≤ 1/32`. -/
theorem nsmp_one : ((1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ par16.n ≤ 1 / 32 := by
  rw [par16_n]
  norm_num

lemma f0Of_one : U11N24.f0Of 1 = 0.003 := by
  unfold U11N24.f0Of
  have h : (0.003 : ℝ) ≤ 1 / (96 * Real.sqrt ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one, Real.sqrt_one]
    norm_num
  exact min_eq_left h

lemma exp_sixteen : (5 / 2 : ℝ) ^ 16 ≤ Real.exp 16 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (5 / 2 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he.le 16
  have h3 : Real.exp 1 ^ 16 = Real.exp 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

/-- Slot concentration data for the round specification, at width `s ≤ 7/128`, `f0 = f0Of 1`,
`d0 = 7/2`: `N_err = 64`, `d_err = 1`, `C1 = 2`, `κ = 4`, and `32` coordinate slots. -/
def slotConcSpecOf (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n) {s : ℝ}
    (hs : s ≤ 7 / 128) (hd0 : d0 = 7 / 2) :
    U11N16.SlotConcSpec R_val_pos (specOf d0 ρ Θ Av) s (U11N24.f0Of 1) d0 where
  N_err := 64
  d_err := 1
  hN_err := by norm_num
  hd_err := le_rfl
  C1_err := 2
  κ_err := 4
  s_err := d0 / (2 * Real.sqrt (((64 * 1 : ℕ)) : ℝ) * 4)
  hC1_err := le_rfl
  hκ_err := by norm_num
  hk_err := by
    rw [f0Of_one]
    have hpos : (0 : ℝ) < 40 * ((64 : ℕ) : ℝ) / 0.003 := by norm_num
    have h1 : (40 * ((64 : ℕ) : ℝ) / 0.003) ≤ (5 / 2 : ℝ) ^ 16 := by norm_num
    have h2 : Real.exp ((4 : ℝ) ^ 2) = Real.exp 16 := by norm_num
    rw [Real.log_le_iff_le_exp hpos, h2]
    exact h1.trans exp_sixteen
  hs_err := rfl
  hs_le := by
    have hsq : Real.sqrt (((64 * 1 : ℕ)) : ℝ) = 8 := by
      rw [show (((64 * 1 : ℕ)) : ℝ) = 8 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsq, hd0]
    have h : (7 / 2 : ℝ) / (2 * 8 * 4) = 7 / 128 := by norm_num
    rw [h]
    exact hs
  Sl := Sl
  hev_kept := fun v _ => by
    rw [U11Q.tn_le_iff]
    intro j
    exact emb1_norm_le v

/-! ## The round family -/

/-- Every finite-run coset decoder of the round specifications is an algorithm output law
([1, Lemma 19.4]). -/
def Lemma194All (Q : U11M7.QInterface lat16 R_val) : Prop :=
  ∀ sp : U11N15.RoundSpec par16 lat16 R_val 1 par16.n par16.n,
    U11N15.Lemma194Alg Q sp R_val_pos (7 / 2) (U11N24.IOf 1 (7 / 2))

/-- The concrete round family on `ℤ^16` with the explicit parameter choices `f0 = f0Of 1`,
`q0 = f0 / 2`, `ε0 = 1/16`, `N1 = ⌈2 ln(5/ε0)/f0⌉`, `I` with `2.1 B d0 ≤ 4^I`, `B = 1`,
`d0 = 7/2`, `hi = 4`, `rMin = q`. The stage invariants `Θs`, `As` are inputs; `nearP` is the zero
function. -/
def F0Of {Q : U11M7.QInterface lat16 R_val} (hAll : Lemma194All Q)
    (Θs : ℝ → U11M3.Sampler lat16 → ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (As : ℝ → U11M3.Sampler lat16 → ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) →
      U11N7.En par16.n) :
    U11N15.ConcreteRoundFamily par16 lat16 R_val Q 1 par16.n par16.n where
  hR := R_val_pos
  step := stepOf 1 1 par16
  sOf := sOfConst 1 1 par16
  rMin := (par16.q : ℝ)
  hi := 4
  N := 1
  I := U11N24.IOf 1 (7 / 2)
  N1 := U11N24.N1Of (1 / 16) (U11N24.f0Of 1)
  θ0 := U11G.theta0 2 1
  d0 := 7 / 2
  B := 1
  q0 := U11N24.f0Of 1 / 2
  f0 := U11N24.f0Of 1
  ε0 := 1 / 16
  spec := fun r S => specOf (7 / 2) rho0 (Θs r S) (As r S)
  hAlg := fun _ _ => hAll _
  Θs := Θs
  As := As
  nearP := fun _ => 0
  nearP_nonneg := fun _ => le_rfl
  nearP_le_one := fun _ => zero_le_one

end U11N29

end
