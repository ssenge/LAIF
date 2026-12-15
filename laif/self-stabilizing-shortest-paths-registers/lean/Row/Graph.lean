import Mathlib
import Row.Core

/-!
# The instance `G(M)`

Nodes: the source `s`, the nodes `v i` (rows), `a j` (columns), the path nodes `c j k` (`k < 2 ^ h`), the
complete binary tree `t d r` (depth `d ≤ h`, position `r < 2 ^ d`, leaf `t h k` joined to every `c j k`) and `m`
padding nodes `pd q` pendant at `s` with weight one.

Weights: `s v_i` of weight `H = 2 W + 2 ^ h + 1` (weight `1` for the updated row `o = some i`), `v_i a_j` of weight
`W + M i j`, `a_j c_{j,0}` and path edges of weight `1`, tree and leaf edges of weight `H`.
-/

namespace Row

inductive V (N p h m : ℕ) : Type
  | s : V N p h m
  | v (i : Fin N) : V N p h m
  | a (j : Fin p) : V N p h m
  | c (j : Fin p) (k : Fin (2 ^ h)) : V N p h m
  | t (d : Fin (h + 1)) (r : Fin (2 ^ (d : ℕ))) : V N p h m
  | pd (q : Fin m) : V N p h m

namespace V
variable {N p h m : ℕ}

/-- The tree and leaf weight. -/
def Hw (L h : ℕ) : ℕ := 2 * 2 ^ L + 2 ^ h + 1

/-- Edge weights of `G(M)`; `o = some i` is the state after the update of row `i`. -/
def wV (L : ℕ) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) :
    V N p h m → V N p h m → Option ℕ
  | .s, .v i => some (if o = some i then 1 else Hw L h)
  | .v i, .s => some (if o = some i then 1 else Hw L h)
  | .s, .pd _ => some 1
  | .pd _, .s => some 1
  | .v i, .a j => some (2 ^ L + (M i j : ℕ))
  | .a j, .v i => some (2 ^ L + (M i j : ℕ))
  | .a j, .c j' k => if j = j' ∧ k.val = 0 then some 1 else none
  | .c j' k, .a j => if j = j' ∧ k.val = 0 then some 1 else none
  | .c j k, .c j' k' => if j = j' ∧ (k.val + 1 = k'.val ∨ k'.val + 1 = k.val) then some 1 else none
  | .c _ k, .t d r => if d.val = h ∧ r.val = k.val then some (Hw L h) else none
  | .t d r, .c _ k => if d.val = h ∧ r.val = k.val then some (Hw L h) else none
  | .t d r, .t d' r' =>
      if (d'.val = d.val + 1 ∧ r'.val / 2 = r.val) ∨ (d.val = d'.val + 1 ∧ r.val / 2 = r'.val)
      then some (Hw L h) else none
  | _, _ => none

theorem wV_symm (L : ℕ) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) (x y : V N p h m) :
    wV L M o x y = wV L M o y x := by
  rcases x with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases y with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV] <;> split_ifs <;> first | rfl | (exfalso; omega)


/-- Equivalence with an iterated sum, used for the cardinality. -/
def toS : V N p h m → Unit ⊕ Fin N ⊕ Fin p ⊕ (Fin p × Fin (2 ^ h)) ⊕ (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) ⊕ Fin m
  | .s => .inl ()
  | .v i => .inr (.inl i)
  | .a j => .inr (.inr (.inl j))
  | .c j k => .inr (.inr (.inr (.inl (j, k))))
  | .t d r => .inr (.inr (.inr (.inr (.inl ⟨d, r⟩))))
  | .pd q => .inr (.inr (.inr (.inr (.inr q))))

def ofS : Unit ⊕ Fin N ⊕ Fin p ⊕ (Fin p × Fin (2 ^ h)) ⊕ (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) ⊕ Fin m →
    V N p h m
  | .inl _ => .s
  | .inr (.inl i) => .v i
  | .inr (.inr (.inl j)) => .a j
  | .inr (.inr (.inr (.inl (j, k)))) => .c j k
  | .inr (.inr (.inr (.inr (.inl ⟨d, r⟩)))) => .t d r
  | .inr (.inr (.inr (.inr (.inr q)))) => .pd q

def vEquiv : V N p h m ≃
    Unit ⊕ Fin N ⊕ Fin p ⊕ (Fin p × Fin (2 ^ h)) ⊕ (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) ⊕ Fin m where
  toFun := toS
  invFun := ofS
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl

instance : Fintype (V N p h m) := Fintype.ofEquiv _ vEquiv.symm

theorem sum_two_pow (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem card_V : Fintype.card (V N p h m) = 1 + N + p + p * 2 ^ h + (2 ^ (h + 1) - 1) + m := by
  rw [Fintype.card_congr vEquiv]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2 ^ d) (h + 1), sum_two_pow]
  ring

end V
end Row
