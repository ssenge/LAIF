import Mathlib
import Row.Cut

/-!
# The instance of the shortest-path-tree theorem

Same node type `V` as `G(M)`, with entries `M i j ∈ {0, 1}`. Weights (`Y = 2 ^ h`, `ℓ = Y - 1`): `v_i a_j` has weight `2`
if `M i j = 1` and `4` otherwise, the path edges, `a_j c_{j,0}`, `s pd_q` and the leaf edges `t_ℓ c_{j,ℓ}` have weight `1`,
the extra edge `s t_ℓ` has weight `ℓ + 4 = Y + 3`, and the other tree and leaf edges and the edges `s v_i` (before the update)
have weight `Y + 6`.
-/

namespace Row
namespace V
variable {N p h m : ℕ}

/-- The large weight. -/
def Hw3 (h : ℕ) : ℕ := 2 ^ h + 6

def wV2 (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N)) :
    V N p h m → V N p h m → Option ℕ
  | .s, .v i => some (if o = some i then 1 else Hw3 h)
  | .v i, .s => some (if o = some i then 1 else Hw3 h)
  | .s, .pd _ => some 1
  | .pd _, .s => some 1
  | .s, .t d r => if d.val = h ∧ r.val = 2 ^ h - 1 then some (2 ^ h + 3) else none
  | .t d r, .s => if d.val = h ∧ r.val = 2 ^ h - 1 then some (2 ^ h + 3) else none
  | .v i, .a j => some (4 - 2 * (M i j : ℕ))
  | .a j, .v i => some (4 - 2 * (M i j : ℕ))
  | .a j, .c j' k => if j = j' ∧ k.val = 0 then some 1 else none
  | .c j' k, .a j => if j = j' ∧ k.val = 0 then some 1 else none
  | .c j k, .c j' k' => if j = j' ∧ (k.val + 1 = k'.val ∨ k'.val + 1 = k.val) then some 1 else none
  | .c _ k, .t d r =>
      if d.val = h ∧ r.val = k.val then some (if k.val = 2 ^ h - 1 then 1 else Hw3 h) else none
  | .t d r, .c _ k =>
      if d.val = h ∧ r.val = k.val then some (if k.val = 2 ^ h - 1 then 1 else Hw3 h) else none
  | .t d r, .t d' r' =>
      if (d'.val = d.val + 1 ∧ r'.val / 2 = r.val) ∨ (d.val = d'.val + 1 ∧ r.val / 2 = r'.val)
      then some (Hw3 h) else none
  | _, _ => none

theorem wV2_symm (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N)) (x y : V N p h m) :
    wV2 M o x y = wV2 M o y x := by
  rcases x with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases y with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV2] <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- Every edge of `G(M)` is an edge of the new instance. -/
theorem wV2_of_wV (M0 : Fin N → Fin p → Fin (2 ^ 1)) (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N))
    {a b : V N p h m} (hw : (wV 1 M0 none a b).isSome) : (wV2 M o a b).isSome := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV, wV2] at hw ⊢ <;> first | exact hw | skip

/-- The new edges are those of `G(M)` and the edge `s t_ℓ`. -/
theorem wV_of_wV2 (M0 : Fin N → Fin p → Fin (2 ^ 1)) (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N))
    {a b : V N p h m} (hw : (wV2 M o a b).isSome) :
    (wV 1 M0 none a b).isSome ∨ b = .s ∨ a = .s := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV, wV2] at hw ⊢ <;> first | exact hw | skip

theorem inp_V2 (M M' : Fin N → Fin p → Fin (2 ^ 1)) (o o' : Option (Fin N)) {a : V N p h m}
    (ha : inB 0 a) (b : V N p h m) : wV2 M o a b = wV2 M' o' a b := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> simp [inB] at ha <;>
    rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;> simp [wV2]

end V
end Row
