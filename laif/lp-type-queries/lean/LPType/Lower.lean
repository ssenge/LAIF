import LPType.Geometry
import LPType.Laws
import Mathlib

/-!
# Lower bounds of Corollaries 2 and 3

The `n = d m` positions form `d` groups of `m`, and `x (j, i)` is a bit. The smallest enclosing ball
of the points `0` or `e_j`, and the solution of the linear program with rows `0 ≥ -0` or `y_j ≥ 1`,
determine the parity of the number of groups with a marked position. The quantum and randomized
query bounds for this function are hypotheses.
-/

open Finset QueryModel
open scoped ENNReal

namespace LPType

variable {d m : ℕ}

/-- The number of groups with a marked position. -/
def markedGroups (x : Fin d × Fin m → Fin 2) : Finset (Fin d) :=
  univ.filter fun j => ∃ i, x (j, i) = 1

/-- Parity of the OR of each group. -/
def parityOr (x : Fin d × Fin m → Fin 2) : Bool := decide (Odd #(markedGroups x))

/-- **Quantum lower bound for parity of ORs** (adversary composition): every `T`-query algorithm
computing it with success probability `2/3` has `c d √m ≤ T`. -/
def QuantumParityOrBound (c : ℝ) : Prop :=
  ∀ (d m w T : ℕ) (A : QAlg (Fin d × Fin m) 2 w T Bool), 1 ≤ d → 1 ≤ m →
    (∀ x, 2 / 3 ≤ A.outProb x (parityOr x)) → c * ((d : ℝ) * √(m : ℝ)) ≤ T

/-- **Randomized lower bound for parity of ORs**: every distribution over decision trees of depth
`T` computing it with success probability `2/3` has `c d m ≤ T`. -/
def RandomizedParityOrBound (c : ℝ) : Prop :=
  ∀ (d m T : ℕ) (μ : PMF (Prog (Fin d × Fin m) (fun _ => Fin 2) Bool)), 1 ≤ d → 1 ≤ m →
    (∀ p ∈ μ.support, Prog.CostLE (fun _ => 1) p T) →
    (∀ x, ENNReal.ofReal (2 / 3) ≤ (μ.bind fun p =>
      (Prog.eval (fun q => PMF.pure (x q)) (fun _ => 1) p).map Prod.fst) (parityOr x)) →
    c * ((d : ℝ) * m) ≤ T

/-! ## Simulating a query for the encoded input by two queries for the bits -/

section Simulate

variable {J : Type} [Fintype J] [DecidableEq J] {K w T : ℕ} {E : Type}

/-- The permutation matrix of `e`. -/
def permMat {ι : Type*} [DecidableEq ι] (e : ι ≃ ι) : Matrix ι ι ℂ :=
  Matrix.of fun s' s => if s' = e s then 1 else 0

theorem permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) (v : ι → ℂ) (s : ι) :
    (permMat e).mulVec v s = v (e.symm s) := by
  rw [Matrix.mulVec, dotProduct, sum_eq_single (e.symm s)]
  · simp [permMat]
  · intro s' _ hs'
    have : s ≠ e s' := fun h => hs' (by rw [h, e.symm_apply_apply])
    simp [permMat, this]
  · simp

theorem permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) :
    permMat e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, sum_eq_single (e a)]
  · by_cases h : a = b
    · subst h; simp [permMat, Matrix.star_apply]
    · have : e a ≠ e b := fun h' => h (e.injective h')
      simp [permMat, Matrix.star_apply, this, h]
  · intro c _ hc
    simp [permMat, Matrix.star_apply, hc]
  · simp

/-- The basis of the simulating algorithm: the workspace holds the answer register of the simulated
one. -/
def packEquiv (J : Type) (K w : ℕ) : QBasis J K w × Fin 2 ≃ QBasis J 2 (K * w) where
  toFun p := (p.1.1, p.2, finProdFinEquiv (p.1.2.1, p.1.2.2))
  invFun s := ((s.1, (finProdFinEquiv.symm s.2.2).1, (finProdFinEquiv.symm s.2.2).2), s.2.1)
  left_inv p := by
    obtain ⟨⟨j, a, z⟩, b⟩ := p
    simp only [Equiv.symm_apply_apply]
  right_inv s := by
    obtain ⟨j, b, y⟩ := s
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- A unitary of the simulated algorithm, acting beside the bit register. -/
noncomputable def liftU (U : Matrix.unitaryGroup (QBasis J K w) ℂ) :
    Matrix.unitaryGroup (QBasis J 2 (K * w)) ℂ :=
  ⟨Matrix.reindex (packEquiv J K w) (packEquiv J K w)
      (Matrix.kronecker (U : Matrix (QBasis J K w) (QBasis J K w) ℂ) 1), by
    have hU := Matrix.mem_unitaryGroup_iff'.1 U.2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, hU, Matrix.conjTranspose_one, one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]⟩

/-- The state of the simulated algorithm, with the bit register at `0`. -/
def embed (ψ : QBasis J K w → ℂ) : QBasis J 2 (K * w) → ℂ := fun s =>
  if s.2.1 = 0 then ψ ((packEquiv J K w).symm s).1 else 0

theorem liftU_embed (U : Matrix.unitaryGroup (QBasis J K w) ℂ) (ψ : QBasis J K w → ℂ) :
    (liftU U : Matrix _ _ ℂ).mulVec (embed ψ)
      = embed ((U : Matrix (QBasis J K w) (QBasis J K w) ℂ).mulVec ψ) := by
  funext s
  obtain ⟨⟨t, b⟩, rfl⟩ := (packEquiv J K w).surjective s
  have he : ∀ (φ : QBasis J K w → ℂ) (t' : QBasis J K w) (b' : Fin 2),
      embed φ (packEquiv J K w (t', b')) = if b' = 0 then φ t' else 0 := fun φ t' b' => by
    unfold embed
    rw [Equiv.symm_apply_apply]
    rfl
  rw [he, Matrix.mulVec, dotProduct, ← (packEquiv J K w).sum_comp, Fintype.sum_prod_type]
  have hentry : ∀ t' b', (liftU U : Matrix _ _ ℂ) (packEquiv J K w (t, b)) (packEquiv J K w (t', b'))
      = (U : Matrix (QBasis J K w) (QBasis J K w) ℂ) t t' * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b' := by
    intro t' b'
    simp [liftU, Matrix.kronecker_apply]
  simp only [hentry, he]
  have : ∀ t', ∑ b', (U : Matrix (QBasis J K w) (QBasis J K w) ℂ) t t'
        * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b' * (if b' = 0 then ψ t' else 0)
      = if b = 0 then (U : Matrix (QBasis J K w) (QBasis J K w) ℂ) t t' * ψ t' else 0 := by
    intro t'
    rw [sum_eq_single 0]
    · by_cases hb : b = 0 <;> simp [hb, Matrix.one_apply]
    · intro b' _ hb'; simp [hb']
    · simp
  simp only [this]
  split_ifs
  · rfl
  · simp

variable [NeZero K] (g : J → Fin 2 → Fin K)

/-- Add the encoded value of the bit register to the answer register. -/
def addEquiv (w : ℕ) : QBasis J 2 (K * w) ≃ QBasis J 2 (K * w) :=
  (packEquiv J K w).symm.trans <| (Equiv.trans
    { toFun := fun p => ((p.1.1, p.1.2.1 + g p.1.1 p.2, p.1.2.2), p.2)
      invFun := fun p => ((p.1.1, p.1.2.1 - g p.1.1 p.2, p.1.2.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
    (packEquiv J K w))

/-- The simulating algorithm with `2 T` queries. -/
noncomputable def simulate (A : QAlg J K w T E) : QAlg J 2 (K * w) (2 * T) E where
  U t := if (t : ℕ) % 2 = 0 then liftU (A.U ⟨(t : ℕ) / 2, by omega⟩)
    else ⟨permMat (addEquiv g w), permMat_unitary _⟩
  init := packEquiv J K w (A.init, 0)
  out s := A.out ((packEquiv J K w).symm s).1

theorem queryMatrix_eq_perm (x : J → Fin 2) (w' : ℕ) :
    queryMatrix (w := w') x = permMat
      { toFun := fun s : QBasis J 2 w' => (s.1, s.2.1 + x s.1, s.2.2)
        invFun := fun s => (s.1, s.2.1 - x s.1, s.2.2)
        left_inv := fun s => by simp
        right_inv := fun s => by simp } := rfl

/-- One query of the simulated algorithm is query, add, query. -/
theorem sim_query (x : J → Fin 2) (ψ : QBasis J K w → ℂ) :
    (queryMatrix x).mulVec ((permMat (addEquiv g w)).mulVec ((queryMatrix x).mulVec (embed ψ)))
      = embed ((queryMatrix fun j => g j (x j)).mulVec ψ) := by
  funext s
  obtain ⟨⟨⟨j, a, z⟩, b⟩, rfl⟩ := (packEquiv J K w).surjective s
  have he : ∀ (φ : QBasis J K w → ℂ) (t' : QBasis J K w) (b' : Fin 2),
      embed φ (packEquiv J K w (t', b')) = if b' = 0 then φ t' else 0 := fun φ t' b' => by
    unfold embed
    rw [Equiv.symm_apply_apply]
    rfl
  have hq : ∀ (v : QBasis J 2 (K * w) → ℂ) (t' : QBasis J K w) (b' : Fin 2),
      (queryMatrix x).mulVec v (packEquiv J K w (t', b'))
        = v (packEquiv J K w (t', b' - x t'.1)) := fun v t' b' => by
    rw [queryMatrix_eq_perm, permMat_mulVec]
    rfl
  have ha : ∀ (v : QBasis J 2 (K * w) → ℂ) (j : J) (a : Fin K) (z : Fin w) (b' : Fin 2),
      (permMat (addEquiv g w)).mulVec v (packEquiv J K w ((j, a, z), b'))
        = v (packEquiv J K w ((j, a - g j b', z), b')) := fun v j a z b' => by
    rw [permMat_mulVec]
    congr 1
    apply (addEquiv g w).injective
    rw [Equiv.apply_symm_apply]
    simp [addEquiv]
  have hr : ∀ (j : J) (a : Fin K) (z : Fin w),
      (queryMatrix fun j => g j (x j)).mulVec ψ (j, a, z) = ψ (j, a - g j (x j), z) := by
    intro j a z
    have e : queryMatrix (w := w) (fun j => g j (x j)) = permMat
        { toFun := fun s : QBasis J K w => (s.1, s.2.1 + g s.1 (x s.1), s.2.2)
          invFun := fun s => (s.1, s.2.1 - g s.1 (x s.1), s.2.2)
          left_inv := fun s => by simp
          right_inv := fun s => by simp } := rfl
    rw [e, permMat_mulVec]
    rfl
  rw [hq, ha, hq, he, he, hr]
  dsimp only
  have h2 : ∀ u v : Fin 2, (u - v - v = 0 ↔ u = 0) ∧ (u = 0 → u - v = v) := by decide
  by_cases hb : b = 0
  · rw [if_pos ((h2 b (x j)).1.2 hb), if_pos hb, (h2 b (x j)).2 hb]
  · rw [if_neg (mt (h2 b (x j)).1.1 hb), if_neg hb]

theorem simulate_state (A : QAlg J K w T E) (x : J → Fin 2) (t : ℕ) (ht : t ≤ T) :
    (simulate g A).state x (2 * t) (by omega) = embed (A.state (fun j => g j (x j)) t ht) := by
  have hU : ∀ (s : ℕ) (hs : s ≤ T) (h : 2 * s < 2 * T + 1),
      (simulate g A).U ⟨2 * s, h⟩ = liftU (A.U ⟨s, by omega⟩) := fun s hs h => by
    simp only [simulate]
    rw [if_pos (show (2 * s) % 2 = 0 by omega)]
    congr 2
    exact Fin.ext (by simp)
  induction t with
  | zero =>
    change (_ : Matrix _ _ ℂ).mulVec (Pi.single (simulate g A).init 1) = _
    have h0 : (Pi.single (simulate g A).init 1 : QBasis J 2 (K * w) → ℂ)
        = embed (Pi.single A.init 1) := by
      funext s
      obtain ⟨⟨t, b⟩, rfl⟩ := (packEquiv J K w).surjective s
      unfold embed
      rw [Equiv.symm_apply_apply]
      change (Pi.single (packEquiv J K w (A.init, 0)) 1 : _ → ℂ) (packEquiv J K w (t, b))
        = if b = 0 then (Pi.single A.init 1 : _ → ℂ) t else 0
      simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hb : b = 0 <;> simp [hb]
    rw [h0]
    change ((simulate g A).U ⟨2 * 0, by omega⟩).1.mulVec _ = _
    rw [hU 0 (Nat.zero_le _), liftU_embed]
    rfl
  | succ t ih =>
    have hV : (simulate g A).U ⟨2 * t + 1, by omega⟩
        = ⟨permMat (addEquiv g w), permMat_unitary _⟩ := by
      simp only [simulate]
      rw [if_neg (show ¬ (2 * t + 1) % 2 = 0 by omega)]
    change ((simulate g A).U ⟨2 * (t + 1), by omega⟩).1.mulVec
      ((queryMatrix x).mulVec (((simulate g A).U ⟨2 * t + 1, by omega⟩).1.mulVec
        ((queryMatrix x).mulVec ((simulate g A).state x (2 * t) (by omega))))) = _
    rw [ih (by omega) hU, hV, sim_query, hU (t + 1) ht, liftU_embed]
    rfl

theorem simulate_outProb [DecidableEq E] (A : QAlg J K w T E) (x : J → Fin 2) (e : E) :
    (simulate g A).outProb x e = A.outProb (fun j => g j (x j)) e := by
  unfold QAlg.outProb
  rw [simulate_state g A x T le_rfl, ← (packEquiv J K w).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  have hout : ∀ b, (simulate g A).out (packEquiv J K w (t, b)) = A.out t := fun b => by
    change A.out ((packEquiv J K w).symm (packEquiv J K w (t, b))).1 = _
    rw [Equiv.symm_apply_apply]
  have he : ∀ b, embed (A.state (fun j => g j (x j)) T le_rfl) (packEquiv J K w (t, b))
      = if b = 0 then A.state (fun j => g j (x j)) T le_rfl t else 0 := fun b => by
    unfold embed
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [hout, he]
  rw [sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end Simulate

/-! ## From an answer that determines the number of marked groups -/

/-- If the value on the encoded input determines the number of marked groups, a quantum algorithm
for the value needs at least `c d √m / 2` queries. -/
theorem quantum_bound_of_value {c : ℝ} (hc : QuantumParityOrBound c) (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K w T : ℕ} [NeZero K] {V : Type} [DecidableEq V] (g : Fin d × Fin m → Fin 2 → Fin K)
    (val : ℕ → V) (hval : Function.Injective val) (A : QAlg (Fin d × Fin m) K w T V)
    (h : ∀ x : Fin d × Fin m → Fin 2,
      2 / 3 ≤ A.outProb (fun q => g q (x q)) (val #(markedGroups x))) :
    c / 2 * ((d : ℝ) * √(m : ℝ)) ≤ T := by
  classical
  set B := simulate g A with hB
  set B' : QAlg (Fin d × Fin m) 2 (K * w) (2 * T) Bool :=
    ⟨B.U, B.init, fun s => decide (∃ k, Odd k ∧ B.out s = val k)⟩ with hB'
  have hstate : ∀ x t ht, B'.state x t ht = B.state x t ht := by
    intro x t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [QAlg.state, ih]
      rfl
  have := hc d m (K * w) (2 * T) B' hd hm fun x => by
    refine (h x).trans ?_
    rw [← simulate_outProb g A, ← hB]
    unfold QAlg.outProb
    rw [hstate]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : B.out s = val #(markedGroups x)
    · have : B'.out s = parityOr x := by
        change decide _ = decide _
        refine decide_eq_decide.2 ⟨?_, fun ho => ⟨_, ho, hs⟩⟩
        rintro ⟨k, hk, hk'⟩
        rwa [hval (hk'.symm.trans hs)] at hk
      rw [if_pos hs, if_pos this]
    · rw [if_neg hs]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  push_cast at this
  linarith

/-- Replace each query answer by its encoding, and decode the output. -/
def recode {J V : Type} {K : ℕ} (g : J → Fin 2 → Fin K) (dec : V → Bool) :
    Prog J (fun _ => Fin K) V → Prog J (fun _ => Fin 2) Bool
  | .pure v => .pure (dec v)
  | .query q f => .query q fun b => recode g dec (f (g q b))

theorem recode_costLE {J V : Type} {K : ℕ} (g : J → Fin 2 → Fin K) (dec : V → Bool)
    {p : Prog J (fun _ => Fin K) V} {T : ℕ} (h : Prog.CostLE (fun _ => 1) p T) :
    Prog.CostLE (fun _ => 1) (recode g dec p) T := by
  induction h with
  | pure a n => exact .pure _ _
  | query q f n hq _ ih => exact .query _ _ _ hq fun b => ih _

theorem recode_eval {J V : Type} {K : ℕ} (g : J → Fin 2 → Fin K) (dec : V → Bool)
    (x : J → Fin 2) (p : Prog J (fun _ => Fin K) V) :
    Prog.eval (fun q => PMF.pure (x q)) (fun _ => 1) (recode g dec p)
      = (Prog.eval (fun q => PMF.pure (g q (x q))) (fun _ => 1) p).map
          fun o => (dec o.1, o.2) := by
  induction p with
  | pure a => simp [recode, Prog.eval, PMF.pure_map]
  | query q f ih =>
    simp only [recode, Prog.eval, PMF.pure_bind, ih, PMF.map_comp]
    rfl

/-- The randomized counterpart of `quantum_bound_of_value`. -/
theorem randomized_bound_of_value {c : ℝ} (hc : RandomizedParityOrBound c) (hd : 1 ≤ d)
    (hm : 1 ≤ m) {K T : ℕ} {V : Type} (g : Fin d × Fin m → Fin 2 → Fin K)
    (val : ℕ → V) (hval : Function.Injective val)
    (μ : PMF (Prog (Fin d × Fin m) (fun _ => Fin K) V))
    (hT : ∀ p ∈ μ.support, Prog.CostLE (fun _ => 1) p T)
    (h : ∀ x : Fin d × Fin m → Fin 2, ENNReal.ofReal (2 / 3) ≤ (μ.bind fun p =>
      (Prog.eval (fun q => PMF.pure (g q (x q))) (fun _ => 1) p).map Prod.fst)
        (val #(markedGroups x))) :
    c * ((d : ℝ) * m) ≤ T := by
  classical
  set dec : V → Bool := fun v => decide (∃ k, Odd k ∧ v = val k)
  refine hc d m T (μ.map (recode g dec)) hd hm (fun p hp => ?_) fun x => ?_
  · obtain ⟨p', hp', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    exact recode_costLE _ _ (hT p' hp')
  · have hdec : dec (val #(markedGroups x)) = parityOr x := by
      refine decide_eq_decide.2 ⟨?_, fun ho => ⟨_, ho, rfl⟩⟩
      rintro ⟨k, hk, hk'⟩
      rwa [hval hk']
    have e : ((μ.map (recode g dec)).bind fun p =>
          (Prog.eval (fun q => PMF.pure (x q)) (fun _ => 1) p).map Prod.fst)
        = (μ.bind fun p =>
          (Prog.eval (fun q => PMF.pure (g q (x q))) (fun _ => 1) p).map Prod.fst).map dec := by
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun p => ?_)
      simp only [Function.comp, recode_eval, PMF.map_comp]
      rfl
    rw [e, ← hdec]
    refine (h x).trans ?_
    rw [PMF.map_apply]
    exact le_trans (by rw [if_pos rfl]) (ENNReal.le_tsum (val #(markedGroups x)))

/-! ## Smallest enclosing ball -/

/-- The origin and the unit vectors. -/
noncomputable def ballPoint (c : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun j => EuclideanSpace.single j 1) c

@[simp] theorem ballPoint_zero : ballPoint (0 : Fin (d + 1)) = 0 := rfl

@[simp] theorem ballPoint_succ (j : Fin d) : ballPoint j.succ = EuclideanSpace.single j 1 := rfl

/-- The point at position `(j, i)`: `e_j` if marked and the origin otherwise. -/
def ballCode (q : Fin d × Fin m) (b : Fin 2) : Fin (d + 1) := if b = 1 then q.1.succ else 0

/-- The radius with `k` marked groups. -/
noncomputable def radiusOf (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 / 2 else √(1 - 1 / (k : ℝ))

theorem radiusOf_injective : Function.Injective fun k => (radiusOf k : WithBot ℝ) := by
  have hmono : StrictMono radiusOf := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    unfold radiusOf
    rcases k with _ | _ | k
    · simp
    · simp only [zero_add, one_ne_zero, if_false, if_true, Nat.reduceAdd,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.cast_ofNat]
      exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    · have h1 : k + 1 + 1 ≠ 0 := by omega
      have h2 : k + 1 + 1 ≠ 1 := by omega
      have h3 : k + 1 + 1 + 1 ≠ 0 := by omega
      have h4 : k + 1 + 1 + 1 ≠ 1 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      have hk : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
      apply Real.sqrt_lt_sqrt
      · rw [sub_nonneg, div_le_one hk]
        exact_mod_cast (show 1 ≤ k + 1 + 1 by omega)
      · have := one_div_lt_one_div_of_lt hk
          (show ((k + 1 + 1 : ℕ) : ℝ) < ((k + 1 + 1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self _)
        linarith
  intro a b h
  exact hmono.injective (WithBot.coe_inj.1 h)

theorem mem_ballImage (x : Fin d × Fin m → Fin 2) (c : Fin (d + 1)) :
    c ∈ univ.image (fun q => ballCode q (x q))
      ↔ (c = 0 ∧ ∃ q, x q ≠ 1) ∨ ∃ j ∈ markedGroups x, c = j.succ := by
  simp only [mem_image, mem_univ, true_and, markedGroups, mem_filter, ballCode]
  constructor
  · rintro ⟨q, rfl⟩
    by_cases h : x q = 1
    · exact Or.inr ⟨q.1, ⟨q.2, h⟩, by rw [if_pos h]⟩
    · exact Or.inl ⟨by rw [if_neg h], q, h⟩
  · rintro (⟨rfl, q, hq⟩ | ⟨j, ⟨i, hi⟩, rfl⟩)
    · exact ⟨q, by rw [if_neg hq]⟩
    · exact ⟨(j, i), by rw [if_pos hi]⟩

/-- Every ball enclosing `k ≥ 1` unit vectors has squared radius at least `1 - 1/k`. -/
theorem le_sq_of_units {K : Finset (Fin d)} (hK : K.Nonempty) (c : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (h : ∀ j ∈ K, dist (EuclideanSpace.single j (1 : ℝ)) c ≤ r) :
    1 - 1 / (#K : ℝ) ≤ r ^ 2 := by
  have hk : (0 : ℝ) < #K := by exact_mod_cast hK.card_pos
  have hd : ∀ j, dist (EuclideanSpace.single j (1 : ℝ)) c ^ 2 = 1 - 2 * c j + ∑ i, c i ^ 2 := by
    intro j
    rw [EuclideanSpace.dist_sq_eq]
    have e : ∀ i, dist ((EuclideanSpace.single j (1 : ℝ)) i) (c i) ^ 2
        = c i ^ 2 + (if i = j then 1 - 2 * c i else 0) := by
      intro i
      rw [Real.dist_eq, sq_abs, PiLp.single_apply]
      split_ifs <;> ring
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_ite_eq' univ j, if_pos (mem_univ _)]
    ring
  have hsum : ∑ j ∈ K, (1 - 2 * c j + ∑ i, c i ^ 2) ≤ ∑ _j ∈ K, r ^ 2 :=
    sum_le_sum fun j hj => by
      rw [← hd]
      exact pow_le_pow_left₀ dist_nonneg (h j hj) 2
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  have hsub : ∑ i ∈ K, c i ^ 2 ≤ ∑ i, c i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have hcs : (∑ i ∈ K, c i) ^ 2 ≤ #K * ∑ i ∈ K, c i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h1 := mul_le_mul_of_nonneg_left hsub hk.le
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hk]
  have h2 := mul_le_mul_of_nonneg_left hsum hk.le
  nlinarith [sq_nonneg (∑ i ∈ K, c i - 1)]

/-- **The radius determines the number of marked groups**, for `d ≥ 2`. -/
theorem ball_value (hd : 2 ≤ d) (hm : 1 ≤ m) (x : Fin d × Fin m → Fin 2) :
    radius ballPoint (univ.image fun q => ballCode q (x q))
      = (radiusOf #(markedGroups x) : WithBot ℝ) := by
  set F := univ.image (fun q => ballCode q (x q)) with hF
  set K := markedGroups x with hK
  have hFne : F.Nonempty := by
    have : Nonempty (Fin d × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    exact univ_nonempty.image _
  obtain ⟨r, e, ⟨c, hc⟩, hmin⟩ := radius_spec ballPoint hFne
  rw [e, WithBot.coe_inj]
  have hmemK : ∀ j ∈ K, j.succ ∈ F := fun j hj =>
    (mem_ballImage x _).2 (Or.inr ⟨j, hj, rfl⟩)
  have hzero : ∀ j : Fin d, j ∉ K → (0 : Fin (d + 1)) ∈ F := by
    intro j hj
    refine (mem_ballImage x _).2 (Or.inl ⟨rfl, (j, ⟨0, by omega⟩), fun h => hj ?_⟩)
    exact mem_filter.2 ⟨mem_univ _, _, h⟩
  have hr0 : 0 ≤ r := by
    obtain ⟨i, hi⟩ := hFne
    exact dist_nonneg.trans (hc i hi)
  unfold radiusOf
  split_ifs with h0 h1
  · refine le_antisymm (hmin 0 0 fun i hi => ?_) hr0
    rcases (mem_ballImage x i).1 hi with ⟨rfl, -⟩ | ⟨j, hj, -⟩
    · simp
    · rw [← hK, card_eq_zero.1 h0] at hj
      exact absurd hj (notMem_empty _)
  · obtain ⟨j, hj⟩ := card_eq_one.1 h1
    have hother : ∃ j' : Fin d, j' ∉ K := by
      by_contra hno
      push Not at hno
      have : #(univ : Finset (Fin d)) ≤ #K := card_le_card fun a _ => hno a
      rw [card_univ, Fintype.card_fin, h1] at this
      omega
    obtain ⟨j', hj'⟩ := hother
    have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    refine le_antisymm (hmin ((2 : ℝ)⁻¹ • EuclideanSpace.single j 1) (1 / 2) fun i hi => ?_) ?_
    · rcases (mem_ballImage x i).1 hi with ⟨rfl, -⟩ | ⟨a, ha, rfl⟩
      · rw [ballPoint_zero, dist_zero_left, norm_smul, hnorm]; norm_num
      · rw [← hK, hj, mem_singleton] at ha
        subst ha
        rw [ballPoint_succ, dist_eq_norm,
          show EuclideanSpace.single a (1 : ℝ) - (2 : ℝ)⁻¹ • EuclideanSpace.single a (1 : ℝ)
            = (2 : ℝ)⁻¹ • EuclideanSpace.single a (1 : ℝ) by module, norm_smul, hnorm]
        norm_num
    · have a1 := hc _ (hzero j' hj')
      have a2 := hc _ (hmemK j (by rw [hj]; exact mem_singleton_self _))
      rw [ballPoint_zero] at a1
      rw [ballPoint_succ] at a2
      have := (dist_triangle_right (EuclideanSpace.single j (1 : ℝ)) 0 c)
      rw [dist_zero_right, hnorm] at this
      linarith
  · have hk2 : 2 ≤ #K := by omega
    have hKne : K.Nonempty := card_pos.1 (by omega)
    have hk : (0 : ℝ) < #K := by exact_mod_cast (show 0 < #K by omega)
    have hk2' : (2 : ℝ) ≤ #K := by exact_mod_cast hk2
    have hq : (0 : ℝ) ≤ 1 - 1 / (#K : ℝ) := by
      rw [sub_nonneg, div_le_one hk]; linarith
    refine le_antisymm ?_ ?_
    swap
    · rw [Real.sqrt_le_left hr0]
      exact le_sq_of_units hKne c r fun j hj => by
        have := hc _ (hmemK j hj)
        rwa [ballPoint_succ] at this
    · set z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => if i ∈ K then 1 / (#K : ℝ) else 0
        with hz
      have hzi : ∀ i, z i = if i ∈ K then 1 / (#K : ℝ) else 0 := fun i => rfl
      have hz2 : ∑ i, z i ^ 2 = 1 / (#K : ℝ) := by
        have : ∀ i, z i ^ 2 = if i ∈ K then (1 / (#K : ℝ)) ^ 2 else 0 := fun i => by
          rw [hzi]; split_ifs <;> simp
        rw [sum_congr rfl fun i _ => this i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        field_simp
      refine hmin z _ fun i hi => ?_
      apply Real.le_sqrt_of_sq_le
      rcases (mem_ballImage x i).1 hi with ⟨rfl, -⟩ | ⟨j, hj, rfl⟩
      · rw [ballPoint_zero, dist_zero_left, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, hz2]
        have : 1 / (#K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2'
        linarith
      · rw [← hK] at hj
        rw [ballPoint_succ, EuclideanSpace.dist_sq_eq]
        have e : ∀ i, dist ((EuclideanSpace.single j (1 : ℝ)) i) (z i) ^ 2
            = z i ^ 2 + (if i = j then 1 - 2 * z i else 0) := by
          intro i
          rw [Real.dist_eq, sq_abs, PiLp.single_apply]
          split_ifs <;> ring
        rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_ite_eq' univ j, if_pos (mem_univ _),
          hz2, hzi, if_pos hj]
        refine le_of_eq ?_
        ring

/-- **Corollary 2, quantum lower bound** `Ω(√(n d))` with `n = d m`, for `d ≥ 2`: an algorithm that
reads points and outputs the exact radius of the smallest enclosing ball with probability `2/3`. -/
theorem cor2_quantum_lower {c : ℝ} (hc : QuantumParityOrBound c) (hd : 2 ≤ d) (hm : 1 ≤ m)
    {w T : ℕ} (A : QAlg (Fin d × Fin m) (d + 1) w T (WithBot ℝ)) [DecidableEq (WithBot ℝ)]
    (h : ∀ z : Fin d × Fin m → Fin (d + 1),
      2 / 3 ≤ A.outProb z (radius ballPoint (univ.image z))) :
    c / 2 * √(((d * m : ℕ) : ℝ) * d) ≤ T := by
  have e : √(((d * m : ℕ) : ℝ) * d) = d * √(m : ℝ) := by
    rw [Nat.cast_mul, show (d : ℝ) * m * d = (d : ℝ) ^ 2 * m by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [e]
  refine quantum_bound_of_value hc (by omega) hm ballCode _ radiusOf_injective A fun x => ?_
  rw [← ball_value hd hm x]
  exact h _

/-- **Corollary 2, randomized lower bound** `Ω(n)`, for `d ≥ 2`. -/
theorem cor2_randomized_lower {c : ℝ} (hc : RandomizedParityOrBound c) (hd : 2 ≤ d) (hm : 1 ≤ m)
    {T : ℕ} (μ : PMF (Prog (Fin d × Fin m) (fun _ => Fin (d + 1)) (WithBot ℝ)))
    (hT : ∀ p ∈ μ.support, Prog.CostLE (fun _ => 1) p T)
    (h : ∀ z : Fin d × Fin m → Fin (d + 1), ENNReal.ofReal (2 / 3) ≤ (μ.bind fun p =>
      (Prog.eval (fun q => PMF.pure (z q)) (fun _ => 1) p).map Prod.fst)
        (radius ballPoint (univ.image z))) :
    c * ((d * m : ℕ) : ℝ) ≤ T := by
  rw [Nat.cast_mul]
  refine randomized_bound_of_value hc (by omega) hm ballCode _ radiusOf_injective μ hT fun x => ?_
  rw [← ball_value hd hm x]
  exact h _

/-- For `d = 1` the ball instance does not determine the parity: with all positions marked the
radius is the same as with none. -/
theorem ball_value_one (hm : 1 ≤ m) :
    radius ballPoint (univ.image fun q : Fin 1 × Fin m => ballCode q 1)
      = radius ballPoint (univ.image fun q : Fin 1 × Fin m => ballCode q 0) := by
  have : Nonempty (Fin 1 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  have h : ∀ (b : Fin 2) (v : Fin 2), (∀ q : Fin 1 × Fin m, ballCode q b = v) →
      radius ballPoint (univ.image fun q : Fin 1 × Fin m => ballCode q b) = ((0 : ℝ) : WithBot ℝ) := by
    intro b v hv
    have himg : univ.image (fun q : Fin 1 × Fin m => ballCode q b) = {v} := by
      rw [funext hv]; exact image_const univ_nonempty v
    rw [himg]
    obtain ⟨r, e, ⟨c, hc⟩, hmin⟩ := radius_spec ballPoint (singleton_nonempty (α := Fin 2) v)
    rw [e, WithBot.coe_inj]
    refine le_antisymm (hmin (ballPoint v) 0 fun i hi => ?_) ?_
    · rw [mem_singleton.1 hi, dist_self]
    · exact dist_nonneg.trans (hc v (mem_singleton_self _))
  rw [h 1 1 fun q => ?_, h 0 0 fun q => ?_]
  · simp [ballCode]
  · simp only [ballCode, if_true]
    rw [Subsingleton.elim q.1 0]
    rfl

/-! ## Linear programming -/

/-- Row `0` is trivial, and row `j + 1` says `y_j ≥ 1`. -/
def lpA (c : Fin (d + 1)) : Fin d → ℝ := Fin.cases (fun _ => 0) (fun j => Pi.single j (-1)) c

/-- The right sides. -/
def lpB (c : Fin (d + 1)) : ℝ := Fin.cases 0 (fun _ => -1) c

/-- The solution for the marked groups `K`. -/
def lpPoint (K : Finset (Fin d)) : Fin d → ℝ := fun j => if j ∈ K then 1 else -1

theorem row_zero (y : Fin d → ℝ) : y ∈ row lpA lpB (0 : Fin (d + 1)) := by
  change ∑ j, lpA (0 : Fin (d + 1)) j * y j ≤ lpB (0 : Fin (d + 1))
  simp [lpA, lpB]

theorem row_succ (j : Fin d) (y : Fin d → ℝ) : y ∈ row lpA lpB j.succ ↔ 1 ≤ y j := by
  have h : ∑ i, lpA j.succ i * y i = -(y j) := by
    simp only [lpA, Fin.cases_succ]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  change ∑ i, lpA j.succ i * y i ≤ lpB j.succ ↔ _
  rw [h]
  simp [lpB]

/-- The value of the program is the indicator of the marked groups. -/
theorem lp_value (x : Fin d × Fin m → Fin 2) :
    lpValue lpA lpB 1 (univ.image fun q => ballCode q (x q))
      = (toLex (lpPoint (markedGroups x)) : Lex (Fin d → ℝ)) := by
  set F := univ.image (fun q => ballCode q (x q)) with hF
  set K := markedGroups x with hK
  have hfeas : lpPoint K ∈ feas lpA lpB 1 F := by
    rw [mem_feas]
    refine ⟨fun j _ => ?_, fun c hc => ?_⟩
    · unfold lpPoint; split_ifs <;> norm_num
    · rcases (mem_ballImage x c).1 hc with ⟨rfl, -⟩ | ⟨j, hj, rfl⟩
      · exact row_zero _
      · rw [row_succ]
        rw [← hK] at hj
        simp [lpPoint, hj]
  refine lpValue_eq _ _ _ hfeas fun z hz => ?_
  rw [mem_feas] at hz
  have hle : ∀ j, lpPoint K j ≤ z j := by
    intro j
    unfold lpPoint
    split_ifs with hj
    · exact (row_succ j z).1 (hz.2 _ ((mem_ballImage x _).2 (Or.inr ⟨j, hj, rfl⟩)))
    · exact (hz.1 j (Set.mem_univ _)).1
  exact Pi.toLex_monotone hle

/-- The value with `k` marked groups determines `k`. -/
noncomputable def lpCount (v : WithTop (Lex (Fin d → ℝ))) : ℕ :=
  v.recTopCoe 0 fun y => #(univ.filter fun j => ofLex y j = 1)

theorem lpCount_value (x : Fin d × Fin m → Fin 2) :
    lpCount (lpValue lpA lpB 1 (univ.image fun q => ballCode q (x q))) = #(markedGroups x) := by
  rw [lp_value]
  change #(univ.filter fun j => lpPoint (markedGroups x) j = 1) = _
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, lpPoint]
  by_cases h : j ∈ markedGroups x
  · simp [h]
  · norm_num [h]

/-- Post-processing the outcome of a circuit does not lower the success probability. -/
theorem outProb_post {J : Type} [Fintype J] [DecidableEq J] {k w T : ℕ} {E F : Type}
    [DecidableEq E] [DecidableEq F] (A : QAlg J k w T E) (f : E → F) (x : J → Fin k) (e : E) :
    A.outProb x e ≤ (⟨A.U, A.init, fun s => f (A.out s)⟩ : QAlg J k w T F).outProb x (f e) := by
  have hstate : ∀ t ht, (⟨A.U, A.init, fun s => f (A.out s)⟩ : QAlg J k w T F).state x t ht
      = A.state x t ht := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [QAlg.state, ih]
  unfold QAlg.outProb
  rw [hstate]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : A.out s = e
  · rw [if_pos hs, if_pos (congrArg f hs)]
  · rw [if_neg hs]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- **Corollary 3, quantum lower bound** `Ω(√(n d))` with `n = d m`: an algorithm that reads rows
and outputs the exact solution of the linear program with probability `2/3`. -/
theorem cor3_quantum_lower {c : ℝ} (hc : QuantumParityOrBound c) (hd : 1 ≤ d) (hm : 1 ≤ m)
    {w T : ℕ} [DecidableEq (WithTop (Lex (Fin d → ℝ)))]
    (A : QAlg (Fin d × Fin m) (d + 1) w T (WithTop (Lex (Fin d → ℝ))))
    (h : ∀ z : Fin d × Fin m → Fin (d + 1),
      2 / 3 ≤ A.outProb z (lpValue lpA lpB 1 (univ.image z))) :
    c / 2 * √(((d * m : ℕ) : ℝ) * d) ≤ T := by
  have e : √(((d * m : ℕ) : ℝ) * d) = d * √(m : ℝ) := by
    rw [Nat.cast_mul, show (d : ℝ) * m * d = (d : ℝ) ^ 2 * m by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [e]
  refine quantum_bound_of_value hc hd hm ballCode id Function.injective_id
    ⟨A.U, A.init, fun s => lpCount (A.out s)⟩ fun x => ?_
  rw [id, ← lpCount_value x]
  exact (h _).trans (outProb_post A lpCount _ _)

/-- **Corollary 3, randomized lower bound** `Ω(n)`. -/
theorem cor3_randomized_lower {c : ℝ} (hc : RandomizedParityOrBound c) (hd : 1 ≤ d) (hm : 1 ≤ m)
    {T : ℕ} (μ : PMF (Prog (Fin d × Fin m) (fun _ => Fin (d + 1)) (WithTop (Lex (Fin d → ℝ)))))
    (hT : ∀ p ∈ μ.support, Prog.CostLE (fun _ => 1) p T)
    (h : ∀ z : Fin d × Fin m → Fin (d + 1), ENNReal.ofReal (2 / 3) ≤ (μ.bind fun p =>
      (Prog.eval (fun q => PMF.pure (z q)) (fun _ => 1) p).map Prod.fst)
        (lpValue lpA lpB 1 (univ.image z))) :
    c * ((d * m : ℕ) : ℝ) ≤ T := by
  classical
  rw [Nat.cast_mul]
  set dec : WithTop (Lex (Fin d → ℝ)) → Bool := fun v => decide (Odd (lpCount v))
  refine hc d m T (μ.map (recode ballCode dec)) hd hm (fun p hp => ?_) fun x => ?_
  · obtain ⟨p', hp', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    exact recode_costLE _ _ (hT p' hp')
  · have hdec : dec (lpValue lpA lpB 1 (univ.image fun q => ballCode q (x q))) = parityOr x := by
      simp only [dec, lpCount_value, parityOr]
    have e : ((μ.map (recode ballCode dec)).bind fun p =>
          (Prog.eval (fun q => PMF.pure (x q)) (fun _ => 1) p).map Prod.fst)
        = (μ.bind fun p =>
          (Prog.eval (fun q => PMF.pure (ballCode q (x q))) (fun _ => 1) p).map Prod.fst).map
            dec := by
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun p => ?_)
      simp only [Function.comp, recode_eval, PMF.map_comp]
      rfl
    rw [e, ← hdec]
    refine (h fun q => ballCode q (x q)).trans ?_
    rw [PMF.map_apply]
    exact le_trans (by rw [if_pos rfl])
      (ENNReal.le_tsum (lpValue lpA lpB 1 (univ.image fun q => ballCode q (x q))))

end LPType
