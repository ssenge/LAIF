import DictMatch.UnitaryModel
open scoped Matrix Matrix.Norms.L2Operator
namespace DictMatch

theorem l2_submatrix_le {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (A : Matrix Y Y ℝ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x => ?_)
  let x' : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun y => x.ofLp (e.symm y))
  have h := Matrix.l2_opNorm_mulVec A x'
  have h1 : ‖x'‖ = ‖x‖ := by
    simp only [EuclideanSpace.norm_eq, x']
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun y => rfl)
  have h2 : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A.submatrix e e) x‖
      = ‖(EuclideanSpace.equiv Y ℝ).symm (A *ᵥ x'.ofLp)‖ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    have : (A.submatrix e e *ᵥ x.ofLp) i = (A *ᵥ x'.ofLp) (e i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x']
      exact Fintype.sum_equiv e _ _ (fun j => by simp)
    show ‖(A.submatrix e e *ᵥ x.ofLp) i‖^2 = ‖(A *ᵥ x'.ofLp) (e i)‖^2
    rw [this]
  rw [h2, ← h1]; exact h

theorem l2_submatrix_eq {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (A : Matrix Y Y ℝ) : ‖A.submatrix e e‖ = ‖A‖ := by
  apply le_antisymm (l2_submatrix_le e A)
  have := l2_submatrix_le e.symm (A.submatrix e e)
  simpa [Matrix.submatrix_submatrix] using this

section Adv
variable {ι Γ : Type*} [Fintype ι] [DecidableEq Γ]

/-- The matrix `D_i[x,y] = 1` if `x_i ≠ y_i`, else `0`, on the input set `S`. -/
def diffMat (S : Finset (ι → Γ)) (i : ι) : Matrix S S ℝ :=
  Matrix.of fun x y => if x.1 i ≠ y.1 i then 1 else 0

/-- `AdvGe f S v` says `ADV(f, S) ≥ v`: there is a nonzero real symmetric matrix `Γ_adv` on `S`
with `Γ_adv[x,y] = 0` whenever `f x = f y`, and a bound `c > 0` on all `‖Γ_adv ∘ D_i‖`, with
`v · c ≤ ‖Γ_adv‖` (spectral norm). -/
def AdvGe (f : (ι → Γ) → Bool) (S : Finset (ι → Γ)) (v : ℝ) : Prop :=
  ∃ (G : Matrix S S ℝ) (c : ℝ), G.IsSymm ∧ (∀ x y, f x.1 = f y.1 → G x y = 0) ∧ G ≠ 0 ∧ 0 < c ∧
    (∀ i, ‖G ⊙ diffMat S i‖ ≤ c) ∧ v * c ≤ ‖G‖

/-- The general adversary bound: the supremum of the values `v` with `AdvGe f S v`. -/
noncomputable def ADV (f : (ι → Γ) → Bool) (S : Finset (ι → Γ)) : ℝ := sSup {v | AdvGe f S v}

theorem le_ADV {f : (ι → Γ) → Bool} {S : Finset (ι → Γ)} {v : ℝ}
    (hb : BddAbove {v | AdvGe f S v}) (h : AdvGe f S v) : v ≤ ADV f S := le_csSup hb h

theorem advGe_recode {J Δ : Type*} [Fintype J] [DecidableEq J] [Fintype Δ] [DecidableEq Δ]
    [DecidableEq ι] (φ : (J → Δ) → (ι → Γ)) (hinj : Function.Injective φ)
    (hcoord : ∀ p, (∀ z z', φ z p = φ z' p) ∨ ∃ q, ∀ z z', (φ z p ≠ φ z' p ↔ z q ≠ z' q))
    (F : (J → Δ) → Bool) (f : (ι → Γ) → Bool) (hF : ∀ z, f (φ z) = F z) {v : ℝ}
    (h : AdvGe F (Finset.univ : Finset (J → Δ)) v) :
    AdvGe f (Finset.univ.image φ) v := by
  obtain ⟨G, c, hsym, hsupp, hne, hc, hD, hv⟩ := h
  let e : (Finset.univ : Finset (J → Δ)) ≃ (Finset.univ.image φ : Finset (ι → Γ)) :=
    Equiv.ofBijective (fun z => ⟨φ z.1, Finset.mem_image.2 ⟨z.1, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun y => by
        obtain ⟨y, hy⟩ := y
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨⟨z, Finset.mem_univ _⟩, rfl⟩⟩
  have he : ∀ z, (e z).1 = φ z.1 := fun z => rfl
  refine ⟨G.submatrix e.symm e.symm, c, ?_, ?_, ?_, hc, ?_, ?_⟩
  · ext x y; exact congrFun (congrFun hsym _) _
  · intro x y hxy
    obtain ⟨z, rfl⟩ := e.surjective x
    obtain ⟨z', rfl⟩ := e.surjective y
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hsupp z z' (by rw [he, he, hF, hF] at hxy; exact hxy)
  · intro h0
    apply hne
    ext z z'
    have := congrFun (congrFun h0 (e z)) (e z')
    simpa using this
  · intro p
    by_cases h1 : ∀ z z', φ z p = φ z' p
    · have : G.submatrix e.symm e.symm ⊙ diffMat _ p = 0 := by
        ext x y
        obtain ⟨z, rfl⟩ := e.surjective x
        obtain ⟨z', rfl⟩ := e.surjective y
        simp [Matrix.hadamard, diffMat, he, h1 z.1 z'.1]
      rw [this]; simpa using hc.le
    · have hq : ∃ q, ∀ z z', (φ z p ≠ φ z' p ↔ z q ≠ z' q) :=
        (hcoord p).resolve_left h1
      have : G.submatrix e.symm e.symm ⊙ diffMat _ p
          = (G ⊙ diffMat _ hq.choose).submatrix e.symm e.symm := by
        ext x y
        obtain ⟨z, rfl⟩ := e.surjective x
        obtain ⟨z', rfl⟩ := e.surjective y
        simp only [Matrix.hadamard_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, diffMat, Matrix.of_apply, he]
        have := hq.choose_spec z.1 z'.1
        by_cases hd : φ z.1 p ≠ φ z'.1 p
        · have hd' := this.1 hd
          simp [hd, hd']
        · have hd' : ¬ z.1 hq.choose ≠ z'.1 hq.choose := fun h => hd (this.2 h)
          simp [hd, hd']
      rw [this, l2_submatrix_eq]; exact hD _
  · rw [l2_submatrix_eq]; exact hv

end Adv

/-! ### Cited results -/

/-- `OR_a` on `a` bits. -/
def orA (a : ℕ) (b : Fin a → Bool) : Bool := decide (∃ j, b j = true)

/-- `EXACT_k` on `N` bits: true iff exactly `k` bits are set. -/
def exactK (N k : ℕ) (b : Fin N → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => b i = true).card = k)

/-- The composition `f ∘ g^a`: `a` copies of `g` on disjoint blocks of coordinates, fed to `f`. -/
def compBlocks {a N : ℕ} (f : (Fin a → Bool) → Bool) (g : (Fin N → Bool) → Bool)
    (z : Fin a × Fin N → Bool) : Bool :=
  f (fun j => g (fun i => z (j, i)))

/-- Cited theorem [7] (adversary lower bound, general adversary bound): a `T`-query algorithm
computing `f` on `S` with error `ε < 1/2` satisfies `T ≥ (1 - 2√(ε(1-ε)))/2 · ADV(f, S)`.
Stated through `AdvGe f S v` (that is, `ADV(f,S) ≥ v`). -/
def AdversaryLowerBound : Prop :=
  ∀ (n T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (alg : QAlg n W)
    (S : Finset (Fin n → ZMod 3)) (f : (Fin n → ZMod 3) → Bool) (ε v : ℝ),
    0 ≤ ε → ε < 1 / 2 → Computes alg T S f ε → AdvGe f S v →
      (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * v ≤ T

/-- Cited result [6] (relational adversary, relation between inputs of weight `k` and `k+1`):
`ADV(EXACT_k on N bits) ≥ √((k+1)(N-k))` for `k < N`. Weakest form needed: only the lower bound,
for the total function on all of `{0,1}^N`. -/
def ExactAdversary : Prop :=
  ∀ N k : ℕ, k < N →
    AdvGe (exactK N k) (Finset.univ : Finset (Fin N → Bool)) (Real.sqrt ((k + 1) * ((N : ℝ) - k)))

/-- Cited result [7]: `ADV(OR_a) = √a`; only `≥` is used. -/
def OrAdversary : Prop :=
  ∀ a : ℕ, 1 ≤ a → AdvGe (orA a) (Finset.univ : Finset (Fin a → Bool)) (Real.sqrt a)

/-- Cited theorem [7] (composition): `ADV(f ∘ g^a) ≥ ADV(f) · ADV(g)` for total Boolean `g`
on all of `{0,1}^N` and `f` on all of `{0,1}^a`; the lower bounds `v, w` are nonnegative. -/
def Composition : Prop :=
  ∀ (a N : ℕ) (f : (Fin a → Bool) → Bool) (g : (Fin N → Bool) → Bool) (v w : ℝ),
    0 ≤ v → 0 ≤ w →
    AdvGe f (Finset.univ : Finset (Fin a → Bool)) v →
    AdvGe g (Finset.univ : Finset (Fin N → Bool)) w →
    AdvGe (compBlocks f g) (Finset.univ : Finset (Fin a × Fin N → Bool)) (v * w)

/-! ### The instance: dictionary `D_k` and the hard family -/

/-- The dictionary `D_k`: strings `1u` of length `m`, `u ∈ {0,2}^(m-1)`, with exactly `k` letters `2`. -/
def dict (m k : ℕ) : Finset (Fin m → ZMod 3) :=
  Finset.univ.filter fun y =>
    (∀ i : Fin m, i.val = 0 → y i = 1) ∧ (∀ i : Fin m, i.val ≠ 0 → y i = 0 ∨ y i = 2) ∧
      (Finset.univ.filter fun i : Fin m => y i = 2).card = k

/-- The pattern `y` occurs in the text `x` (at some start `t` with `t + m ≤ n`). -/
def Occurs {m n : ℕ} (y : Fin m → ZMod 3) (x : Fin n → ZMod 3) : Prop :=
  ∃ t : Fin (n + 1), ∃ h : t.val + m ≤ n,
    ∀ i : Fin m, x ⟨t.val + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) h⟩ = y i

instance {m n : ℕ} (y : Fin m → ZMod 3) (x : Fin n → ZMod 3) : Decidable (Occurs y x) := by
  unfold Occurs; infer_instance

/-- Some pattern of the dictionary `D` occurs in the text `x` of length `n`. -/
def occFnD {m : ℕ} (D : Finset (Fin m → ZMod 3)) (n : ℕ) (x : Fin n → ZMod 3) : Bool :=
  decide (∃ y ∈ D, Occurs y x)

/-- Occurrence of a pattern of `D_k`. -/
def occFn (m k n : ℕ) : (Fin n → ZMod 3) → Bool := occFnD (dict m k) n

/-- Entry `(j, r)` of the bit array (`r` counted from `1`), `false` outside the range. -/
def zget (m : ℕ) {a : ℕ} (z : Fin a × Fin (m - 1) → Bool) (j r : ℕ) : Bool :=
  if h : j < a ∧ 1 ≤ r ∧ r - 1 < m - 1 then z (⟨j, h.1⟩, ⟨r - 1, h.2.2⟩) else false

/-- The text with blocks `1 u_j` at positions `j·m` (`a = n / m` blocks, `u_j` read from the bits
`z (j, ·)` with bit `true` for letter `2`), and `0` elsewhere. -/
def embed (m n : ℕ) (z : Fin (n / m) × Fin (m - 1) → Bool) : Fin n → ZMod 3 := fun p =>
  if p.val % m = 0 ∧ p.val / m < n / m then 1
  else if zget m z (p.val / m) (p.val % m) then 2 else 0

/-- The hard input family `S ⊆ (Fin n → ZMod 3)`. -/
def hardFamily (m n : ℕ) : Finset (Fin n → ZMod 3) := Finset.univ.image (embed m n)

/-- The function `OR_a ∘ EXACT_k^a` on bit arrays, `a = n / m`, blocks of `m - 1` bits. -/
def orExact (m k n : ℕ) : (Fin (n / m) × Fin (m - 1) → Bool) → Bool :=
  compBlocks (orA (n / m)) (exactK (m - 1) k)

section Reduction
variable {m n : ℕ}

theorem embed_pos (hm : 0 < m) (z : Fin (n / m) × Fin (m - 1) → Bool) (j i : ℕ)
    (hj : j < n / m) (hi : i < m) (hp : j * m + i < n) :
    embed m n z ⟨j * m + i, hp⟩ = if i = 0 then 1 else if zget m z j i then 2 else 0 := by
  have hd : (j * m + i) / m = j ∧ (j * m + i) % m = i :=
    (Nat.div_mod_unique hm).2 ⟨by ring, hi⟩
  simp only [embed, hd.1, hd.2, hj, and_true]

theorem blockPos_lt {j i : ℕ} (hj : j < n / m) (hi : i < m) :
    j * m + i < n := by
  have h1 : (j + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m hj
  have h2 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
  nlinarith

/-- The block word `1 u_j` read from the bits. -/
def bw (m : ℕ) {a : ℕ} (z : Fin a × Fin (m - 1) → Bool) (j : ℕ) : Fin m → ZMod 3 :=
  fun i => if i.val = 0 then 1 else if zget m z j i.val then 2 else 0

theorem embed_bw (hm : 0 < m) (z : Fin (n / m) × Fin (m - 1) → Bool) (j : ℕ) (hj : j < n / m)
    (i : Fin m) :
    embed m n z ⟨j * m + i.val, blockPos_lt hj i.2⟩ = bw m z j i := by
  rw [embed_pos hm z j i.val hj i.2]; rfl

theorem zget_eq {a : ℕ} (z : Fin a × Fin (m - 1) → Bool) (j : Fin a) (i : Fin (m - 1)) :
    zget m z j.val (i.val + 1) = z (j, i) := by
  have h : j.val < a ∧ 1 ≤ i.val + 1 ∧ i.val + 1 - 1 < m - 1 := ⟨j.2, by omega, by have := i.2; omega⟩
  simp only [zget, dif_pos h]
  rfl

theorem bw_mem_iff (hm : 0 < m) {a k : ℕ} (z : Fin a × Fin (m - 1) → Bool) (j : Fin a) :
    bw m z j.val ∈ dict m k ↔ (Finset.univ.filter fun i => z (j, i) = true).card = k := by
  have hcard : (Finset.univ.filter fun i : Fin m => bw m z j.val i = 2).card
      = (Finset.univ.filter fun i : Fin (m - 1) => z (j, i) = true).card := by
    symm
    refine Finset.card_bij (fun i _ => (⟨i.val + 1, by have := i.2; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simp [bw, zget_eq, hi]
    · intro i _ i' _ h
      simpa [Fin.ext_iff] using h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy0 : y.val ≠ 0 := by
        intro h0; simp [bw, h0] at hy; exact absurd hy (by decide)
      have hy1 : y.val - 1 < m - 1 := by have := y.2; omega
      refine ⟨⟨y.val - 1, hy1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : zget m z j.val (y.val - 1 + 1) = true := by
          by_contra hf
          have e : y.val - 1 + 1 = y.val := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hy0)
          rw [e] at hf
          have hf' : zget m z j.val y.val = false := by simpa using hf
          simp [bw, hy0, hf'] at hy
          exact absurd hy (by decide)
        rw [zget_eq z j ⟨y.val - 1, hy1⟩] at h2
        exact h2
      · ext; simp; omega
  unfold dict
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard]
  constructor
  · intro h; exact h.2.2
  · intro h
    refine ⟨fun i hi => by simp [bw, hi], fun i hi => ?_, h⟩
    simp only [bw, hi, ite_false]
    split_ifs <;> simp

theorem embed_congr (z : Fin (n / m) × Fin (m - 1) → Bool) {p q : Fin n} (h : p.val = q.val) :
    embed m n z p = embed m n z q := by rw [Fin.ext h]

theorem embed_eq_one {z : Fin (n / m) × Fin (m - 1) → Bool} {p : Fin n}
    (h : embed m n z p = 1) : p.val % m = 0 ∧ p.val / m < n / m := by
  unfold embed at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem embed_injective (hm : 0 < m) : Function.Injective (embed m n) := by
  intro z z' h
  funext ⟨j, i⟩
  have hp : j.val * m + (i.val + 1) < n :=
    blockPos_lt j.2 (by have := i.2; omega)
  have h1 := congrFun h ⟨j.val * m + (i.val + 1), hp⟩
  rw [embed_pos hm z j.val (i.val + 1) j.2 (by have := i.2; omega) hp,
    embed_pos hm z' j.val (i.val + 1) j.2 (by have := i.2; omega) hp,
    zget_eq, zget_eq] at h1
  simp only [Nat.add_one_ne_zero, ite_false] at h1
  cases h2 : z (j, i) <;> cases h3 : z' (j, i) <;> simp [h2, h3] at h1 ⊢ <;>
    exact absurd h1 (by decide)

theorem embed_coord (n m : ℕ) (p : Fin n) :
    (∀ z z' : Fin (n / m) × Fin (m - 1) → Bool, embed m n z p = embed m n z' p) ∨
    ∃ q, ∀ z z' : Fin (n / m) × Fin (m - 1) → Bool,
      (embed m n z p ≠ embed m n z' p ↔ z q ≠ z' q) := by
  by_cases h1 : p.val % m = 0 ∧ p.val / m < n / m
  · left; intro z z'; simp [embed, h1]
  · by_cases h2 : p.val / m < n / m ∧ 1 ≤ p.val % m ∧ p.val % m - 1 < m - 1
    · right
      refine ⟨(⟨p.val / m, h2.1⟩, ⟨p.val % m - 1, h2.2.2⟩), fun z z' => ?_⟩
      have e : ∀ w : Fin (n / m) × Fin (m - 1) → Bool, embed m n w p =
          if w (⟨p.val / m, h2.1⟩, ⟨p.val % m - 1, h2.2.2⟩) = true then 2 else 0 := by
        intro w
        simp only [embed, h1, ite_false, zget, dif_pos h2]
      rw [e z, e z']
      cases z (⟨p.val / m, h2.1⟩, ⟨p.val % m - 1, h2.2.2⟩) <;>
        cases z' (⟨p.val / m, h2.1⟩, ⟨p.val % m - 1, h2.2.2⟩) <;> simp <;> decide
    · left
      intro z z'
      simp [embed, h1, zget, h2]

theorem occ_embed (hm : 0 < m) {k : ℕ} (z : Fin (n / m) × Fin (m - 1) → Bool) :
    occFn m k n (embed m n z) = orExact m k n z := by
  unfold occFn occFnD orExact compBlocks orA exactK
  rw [decide_eq_decide]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, t, h, hocc⟩
    have hy' := hy
    unfold dict at hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    obtain ⟨hy1, -, hy3⟩ := hy'
    have h0 := hocc ⟨0, hm⟩
    rw [hy1 ⟨0, hm⟩ rfl] at h0
    obtain ⟨hmod, hlt⟩ := embed_eq_one h0
    simp only [add_zero] at hmod hlt
    have ht : t.val = (t.val / m) * m := by
      have := Nat.div_add_mod t.val m
      rw [hmod] at this; linarith
    set j := t.val / m with hjdef
    have hyb : y = bw m z j := by
      funext i
      have h2 := hocc i
      rw [embed_congr z (q := ⟨j * m + i.val, blockPos_lt hlt i.2⟩) (by simp [ht])] at h2
      rw [← h2]; exact embed_bw hm z j hlt i
    refine ⟨⟨j, hlt⟩, ?_⟩
    have := (bw_mem_iff (k := k) hm z ⟨j, hlt⟩).1 (by rw [← hyb]; exact hy)
    exact this
  · rintro ⟨j, hj⟩
    refine ⟨bw m z j.val, (bw_mem_iff hm z j).2 hj, ⟨j.val * m, ?_⟩, ?_, fun i => ?_⟩
    · have := blockPos_lt (m := m) (n := n) j.2 hm
      simp at this ⊢; omega
    · have h1 : (j.val + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m j.2
      have h2 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
      show j.val * m + m ≤ n
      nlinarith
    · exact embed_bw hm z j.val j.2 i

/-- Bit array of one block with the letters `2` at the positions of `s`. -/
def zs (m : ℕ) (s : Finset (Fin (m - 1))) : Fin 1 × Fin (m - 1) → Bool :=
  fun q => decide (q.2 ∈ s)

theorem bw_zs_succ (s : Finset (Fin (m - 1))) (i : Fin (m - 1)) (hi : i.val + 1 < m) :
    bw m (zs m s) 0 ⟨i.val + 1, hi⟩ = if i ∈ s then 2 else 0 := by
  have := zget_eq (zs m s) (0 : Fin 1) i
  simp only [bw, Nat.add_one_ne_zero, ite_false]
  have h0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  rw [h0] at this
  rw [this]; simp [zs]

/-- The dictionary `D_k` has `C(m-1, k)` patterns. -/
theorem dict_card (hm : 0 < m) (k : ℕ) : (dict m k).card = Nat.choose (m - 1) k := by
  have hc : Nat.choose (m - 1) k =
      (Finset.powersetCard k (Finset.univ : Finset (Fin (m - 1)))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  symm
  refine Finset.card_bij (fun s _ => bw m (zs m s) 0) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have := (bw_mem_iff (k := k) hm (zs m s) 0).2
    refine this ?_
    have hf : (Finset.univ.filter fun i : Fin (m - 1) => zs m s ((0 : Fin 1), i) = true) = s := by
      ext i; simp [zs]
    rw [hf]; exact hs.2
  · intro s _ s' _ h
    ext i
    have hi : i.val + 1 < m := by have := i.2; omega
    have := congrFun h ⟨i.val + 1, hi⟩
    rw [bw_zs_succ, bw_zs_succ] at this
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ s' <;> simp [h1, h2] at this ⊢ <;>
      exact absurd this (by decide)
  · intro y hy
    unfold dict at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    let s : Finset (Fin (m - 1)) :=
      Finset.univ.filter fun i => ∃ hi : i.val + 1 < m, y ⟨i.val + 1, hi⟩ = 2
    have hyb : bw m (zs m s) 0 = y := by
      funext i
      by_cases h0 : i.val = 0
      · rw [hy1 i h0]; simp [bw, h0]
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin (m - 1), i.val = i'.val + 1 :=
          ⟨⟨i.val - 1, by have := i.2; omega⟩, by simp; omega⟩
        have hi'' : ∃ hlt : i'.val + 1 < m, i = ⟨i'.val + 1, hlt⟩ :=
          ⟨by have := i.2; omega, Fin.ext hi'⟩
        obtain ⟨hlt, rfl⟩ := hi''
        rw [bw_zs_succ]
        rcases hy2 _ h0 with h | h
        · have : i' ∉ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hh2 hh; rw [h] at hh; exact absurd hh (by decide)
          simp [this, h]
        · have : i' ∈ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hlt, h⟩
          simp [this, h]
    refine ⟨s, ?_, hyb⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hmem : bw m (zs m s) 0 ∈ dict m k := by
      rw [hyb]; unfold dict
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy1, hy2, hy3⟩
    have := (bw_mem_iff (k := k) hm (zs m s) 0).1 hmem
    have hf : (Finset.univ.filter fun i : Fin (m - 1) => zs m s ((0 : Fin 1), i) = true) = s := by
      ext i; simp [zs]
    rw [hf] at this; exact this

end Reduction

/-! ### Arithmetic and the main theorems -/

/-- `a (k+1)(m-1-k) ≥ n k / 6` for `a = ⌊n/m⌋`, `1 ≤ k`, `2k+1 ≤ m ≤ n`. -/
theorem arith_bound {m n k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) (hmn : m ≤ n) :
    (n : ℝ) * k / 6 ≤ ((n / m : ℕ) : ℝ) * ((k + 1) * (((m - 1 : ℕ) : ℝ) - k)) := by
  have hm : 0 < m := by omega
  have hdm := Nat.div_add_mod n m
  have hr : n % m < m := Nat.mod_lt n hm
  have ha : 1 ≤ n / m := Nat.div_pos hmn hm
  set a := n / m with hadef
  set r := n % m with hrdef
  have hnr : (n : ℝ) = m * a + r := by exact_mod_cast hdm.symm
  have hrr : (r : ℝ) < m := by exact_mod_cast hr
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (2 : ℝ) * k + 1 ≤ m := by exact_mod_cast hkm
  have hN : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hN]
  have hn2 : (n : ℝ) ≤ 2 * m * a := by nlinarith
  have hb : (m : ℝ) / 3 ≤ (m : ℝ) - 1 - k := by linarith
  have hb2 : (k : ℝ) * (m / 3) ≤ (k + 1) * ((m : ℝ) - 1 - k) := by
    have h0 : (0 : ℝ) ≤ (m : ℝ) / 3 := by positivity
    nlinarith
  have hb3 : (n : ℝ) * k / 6 ≤ a * (k * (m / 3)) := by
    have : (n : ℝ) * k ≤ 2 * m * a * k := by nlinarith
    nlinarith
  calc (n : ℝ) * k / 6 ≤ a * (k * (m / 3)) := hb3
    _ ≤ a * ((k + 1) * ((m : ℝ) - 1 - k)) := by
        apply mul_le_mul_of_nonneg_left hb2; linarith

/-- Main theorem (Proposition 2): any `T`-query algorithm deciding occurrence of a pattern of `D_k`
in texts of length `n` (on the hard family) with error `1/3` has `T ≥ √(n k / 6) / 36`. The
hypotheses are the four cited results. -/
theorem prop2_lower_bound (hA : AdversaryLowerBound) (hE : ExactAdversary) (hC : Composition)
    (hO : OrAdversary) {m n k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) (hmn : m ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (alg : QAlg n W) (T : ℕ)
    (hcomp : Computes alg T (hardFamily m n) (occFn m k n) (1 / 3)) :
    Real.sqrt ((n : ℝ) * k / 6) / 36 ≤ T := by
  have hm : 0 < m := by omega
  have ha : 1 ≤ n / m := Nat.div_pos hmn hm
  have hkN : k < m - 1 := by omega
  have h1 := hO (n / m) ha
  have h2 := hE (m - 1) k hkN
  have hb : (0 : ℝ) ≤ (k + 1) * (((m - 1 : ℕ) : ℝ) - k) := by
    have : (k : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkN
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h3 := hC (n / m) (m - 1) (orA (n / m)) (exactK (m - 1) k) _ _ (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) h1 h2
  have h4 : AdvGe (occFn m k n) (hardFamily m n) (Real.sqrt ((n / m : ℕ) : ℝ) *
      Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k))) :=
    advGe_recode (embed m n) (embed_injective hm) (embed_coord n m) (orExact m k n) (occFn m k n)
      (fun z => occ_embed hm z) h3
  have h5 := hA n T W alg (hardFamily m n) (occFn m k n) (1 / 3) _ (by norm_num) (by norm_num)
    hcomp h4
  have hv0 : 0 ≤ Real.sqrt ((n / m : ℕ) : ℝ) * Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc : (1 : ℝ) / 36 ≤ (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 2 := by
    have : Real.sqrt (1 / 3 * (1 - 1 / 3)) ≤ 17 / 36 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hq : Real.sqrt ((n : ℝ) * k / 6) ≤ Real.sqrt ((n / m : ℕ) : ℝ) *
      Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (arith_bound hk hkm hmn)
  calc Real.sqrt ((n : ℝ) * k / 6) / 36
      ≤ (Real.sqrt ((n / m : ℕ) : ℝ) * Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k))) / 36 := by
        linarith
    _ = 1 / 36 * (Real.sqrt ((n / m : ℕ) : ℝ) *
          Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k))) := by ring
    _ ≤ (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 2 * (Real.sqrt ((n / m : ℕ) : ℝ) *
          Real.sqrt ((k + 1) * (((m - 1 : ℕ) : ℝ) - k))) := mul_le_mul_of_nonneg_right hc hv0
    _ ≤ T := h5

/-- The same bound for an algorithm that decides occurrence on all texts of length `n`. -/
theorem prop2_lower_bound_all (hA : AdversaryLowerBound) (hE : ExactAdversary)
    (hC : Composition) (hO : OrAdversary) {m n k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k + 1 ≤ m)
    (hmn : m ≤ n) {W : Type} [Fintype W] [DecidableEq W] (alg : QAlg n W) (T : ℕ)
    (hcomp : Computes alg T Finset.univ (occFn m k n) (1 / 3)) :
    Real.sqrt ((n : ℝ) * k / 6) / 36 ≤ T :=
  prop2_lower_bound hA hE hC hO hk hkm hmn alg T (hcomp.mono (Finset.subset_univ _))

/-- Size of the dictionary and `k ≥ log₂ d / log₂ (e (m-1) / k)` with `d = C(m-1, k)`. -/
theorem prop2_dictionary_size {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) :
    (dict m k).card = Nat.choose (m - 1) k ∧
    Real.logb 2 ((dict m k).card : ℝ) / Real.logb 2 (Real.exp 1 * ((m - 1 : ℕ) : ℝ) / k)
      ≤ k := by
  have hm : 0 < m := by omega
  refine ⟨dict_card hm k, ?_⟩
  rw [dict_card hm k]
  set N := m - 1 with hN
  have hkN : k ≤ N := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkNr : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  set R : ℝ := Real.exp 1 * N / k with hR
  have hR1 : 1 < R := by
    rw [hR, lt_div_iff₀ hkpos]; nlinarith
  have hch : ((Nat.choose N k : ℕ) : ℝ) ≤ R ^ k := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) k N
    have h2 := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
    have h3 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul]; simp
    rw [h3] at h2
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc ((Nat.choose N k : ℕ) : ℝ) ≤ (N : ℝ) ^ k / k.factorial := h1
      _ = ((N : ℝ) / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ ((N : ℝ) / k) ^ k * Real.exp 1 ^ k := by
          apply mul_le_mul_of_nonneg_left h2; positivity
      _ = R ^ k := by rw [hR, ← mul_pow]; ring_nf
  have hpos : (0 : ℝ) < (Nat.choose N k : ℕ) := by exact_mod_cast Nat.choose_pos hkN
  have hlog : Real.logb 2 ((Nat.choose N k : ℕ) : ℝ) ≤ k * Real.logb 2 R := by
    calc Real.logb 2 ((Nat.choose N k : ℕ) : ℝ) ≤ Real.logb 2 (R ^ k) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hch
      _ = k * Real.logb 2 R := Real.logb_pow _ _ _
  have hlp : 0 < Real.logb 2 R := Real.logb_pos (by norm_num) hR1
  rw [div_le_iff₀ hlp]
  linarith

end DictMatch
