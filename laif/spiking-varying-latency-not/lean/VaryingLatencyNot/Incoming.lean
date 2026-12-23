import VaryingLatencyNot.LowerBound
import VaryingLatencyNot.UpperBound

/-!
# An input that is a neuron with incoming edges

Here the input `x` follows the rule of the model like every other neuron. It fires in round `0` if and only if the input is on, and all
other neurons have the same state in round `0` in both cases. The bound `L (L - 18) / 256` holds for the number of all neurons.
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

variable {V : Type*} [Fintype V]

/-- `FiresG w b S l τ v`: neuron `v` fires in round `τ`, if every neuron follows the threshold rule and the neurons of `S` fire in
round `0`. -/
def FiresG (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ → ℕ) : ℕ → V → Prop
  | 0, v => v ∈ S
  | τ + 1, v => b v ≤ ∑ u, ∑ s : Fin (τ + 1), if s.1 + lat l u v s.1 = τ + 1 ∧ FiresG w b S l s.1 u then w u v else 0
termination_by τ => τ
decreasing_by exact s.2

/-- The network computes NOT of the state that `x` has in round `0`: if only the neurons of `S` fire in round `0`, then `z` fires in some
round, and if `x` fires too in round `0`, then `z` never fires. -/
def ComputesNotG (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V) (L : ℕ) : Prop :=
  ∀ l : V → V → ℕ → ℕ, (∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) →
    (∃ τ, FiresG w b S l τ z) ∧ ∀ τ, ¬ FiresG w b (insert x S) l τ z

variable {w : V → V → ℝ} {b : V → ℝ} {S : Finset V} {l : V → V → ℕ → ℕ}

theorem firesG_succ (τ : ℕ) (v : V) : FiresG w b S l (τ + 1) v ↔ b v ≤ ∑ u, arr w l (FiresG w b S l) τ u v := by
  rw [FiresG]
  have : ∀ u, (∑ s : Fin (τ + 1), if s.1 + lat l u v s.1 = τ + 1 ∧ FiresG w b S l s.1 u then w u v else 0) =
      arr w l (FiresG w b S l) τ u v := fun u =>
    Fin.sum_univ_eq_sum_range (fun s => if s + lat l u v s = τ + 1 ∧ FiresG w b S l s u then w u v else 0) (τ + 1)
  rw [Finset.sum_congr rfl (fun u _ => this u)]

/-- The weights with one more neuron that has no edges. -/
def padW (w : V → V → ℝ) : Option V → Option V → ℝ
  | some u, some v => w u v
  | _, _ => 0

theorem padW_signed (hw : Signed w) : Signed (padW w) := by
  intro u
  cases u with
  | none => left; intro v; cases v <;> exact le_refl _
  | some u =>
    refine (hw u).imp (fun h v => ?_) (fun h v => ?_) <;> cases v
    · exact le_refl _
    · exact h _
    · exact le_refl _
    · exact h _

/-- The added neuron can take the place of the external input. -/
theorem fires_pad (X : ℕ → Prop) (l : Option V → Option V → ℕ → ℕ) (τ : ℕ) (v : V) :
    Fires (padW w) (fun o => o.elim 1 b) (S.map Function.Embedding.some) none X l τ (some v) ↔
      FiresG w b S (fun u v s => l (some u) (some v) s) τ v := by
  induction τ using Nat.strong_induction_on generalizing v with
  | _ τ ih =>
  cases τ with
  | zero => rw [fires_zero (by simp), FiresG]; simp
  | succ τ =>
    rw [fires_succ (by simp), firesG_succ, Fintype.sum_option]
    have h0 : arr (padW w) l (Fires (padW w) (fun o => o.elim 1 b) (S.map Function.Embedding.some) none X l) τ none (some v) = 0 :=
      arr_of_zero rfl
    rw [h0, zero_add]
    have h1 : ∀ u, arr (padW w) l (Fires (padW w) (fun o => o.elim 1 b) (S.map Function.Embedding.some) none X l) τ (some u) (some v) =
        arr w (fun u v s => l (some u) (some v) s) (FiresG w b S (fun u v s => l (some u) (some v) s)) τ u v := by
      intro u
      refine sum_congr rfl fun s hs => ?_
      have hs' : s < τ + 1 := mem_range.1 hs
      refine if_congr (and_congr ?_ (ih s hs' u)) rfl rfl
      simp [lat]
    rw [sum_congr rfl fun u _ => h1 u]
    rfl

/-- A network that computes NOT of the round-`0` state of one of its neurons `x` when latencies up to `L` may change in every round has
more than `L (L - 18) / 256` neurons, `x` included. The neuron `x` may have incoming edges and a self-loop. -/
theorem not_needs_quadratic_incoming (hw : Signed w) {x z : V} {L : ℕ} (h : ComputesNotG w b S x z L) :
    L * (L - 18) < 256 * Fintype.card V := by
  have h1 := two_runs (w := padW w) (b := fun o => o.elim 1 b) (S := S.map Function.Embedding.some)
    (S' := (insert x S).map Function.Embedding.some) (x := none) (z := some z) (X₁ := fun _ => False) (L := L)
    (padW_signed hw) (by simp) (map_subset_map.2 (subset_insert x S)) (fun l hl => by
      have h2 := h (fun u v s => l (some u) (some v) s) (fun u v s => hl _ _ _)
      exact ⟨h2.1.imp fun τ hτ => (fires_pad _ l τ z).2 hτ, fun τ hτ => h2.2 τ ((fires_pad _ l τ z).1 hτ)⟩)
  rwa [Fintype.card_option, Nat.add_sub_cancel] at h1

/-- Edges into the external input play no role, and a neuron can be seen as an external input that fires when the neuron does. -/
theorem firesG_eq_fires {w' : V → V → ℝ} {x : V} {S' : Finset V} (hw : ∀ u v, v ≠ x → w' u v = w u v)
    (hS : ∀ v, v ≠ x → (v ∈ S' ↔ v ∈ S)) (τ : ℕ) (v : V) :
    FiresG w' b S' l τ v ↔ Fires w b S x (fun s => FiresG w' b S' l s x) l τ v := by
  induction τ using Nat.strong_induction_on generalizing v with
  | _ τ ih =>
  by_cases hv : v = x
  · rw [hv, fires_input]
  cases τ with
  | zero => rw [fires_zero hv, FiresG]; exact hS v hv
  | succ τ =>
    rw [fires_succ hv, firesG_succ]
    have h1 : ∀ u, arr w' l (FiresG w' b S' l) τ u v = arr w l (Fires w b S x (fun s => FiresG w' b S' l s x) l) τ u v := by
      intro u
      refine sum_congr rfl fun s hs => ?_
      exact if_congr (and_congr_right fun _ => ih s (mem_range.1 hs) u) (hw u v hv) rfl
    rw [sum_congr rfl fun u _ => h1 u]

/-- The weights of the network `N` with a self-loop at the input, which then holds its state. -/
def loopW {L : ℕ} (u v : N L) : ℝ := if u = N.x ∧ v = N.x then 1 else N.W u v

theorem loopW_signed {L : ℕ} : Signed (loopW (L := L)) := by
  intro u
  by_cases hu : u = N.x
  · subst hu
    left; intro v
    rcases v with j | j | _ | _ | _ | _ <;> simp [loopW, N.W]
  · have : ∀ v, loopW u v = N.W u v := fun v => if_neg fun h => hu h.1
    simpa only [this] using N.signed u

/-- An input neuron that is off stays off, since only its self-loop leads to it. -/
theorem input_off {L : ℕ} (l : N L → N L → ℕ → ℕ) (τ : ℕ) : ¬ FiresG loopW N.B N.start l τ N.x := by
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
  cases τ with
  | zero => rw [FiresG]; simp [N.start]
  | succ τ =>
    rw [firesG_succ, sum_eq_zero fun u _ => ?_]
    · simp [N.B]
    · by_cases hu : u = N.x
      · subst hu
        exact arr_eq_zero fun s hs _ => ih s (by omega)
      · refine arr_of_zero ?_
        rw [loopW, if_neg fun h => hu h.1]
        rcases u with i | i | _ | _ | _ | _ <;> rfl

/-- For every `L ≥ 1` some network with `5 L² + L + 6` neurons, whose input holds its state with a self-loop, computes NOT, and every network
that computes NOT of the round-`0` state of one of its neurons has more than `L (L - 18) / 256` neurons. -/
theorem not_quadratic_incoming {L : ℕ} (hL : 1 ≤ L) :
    (∃ (V : Type) (_ : Fintype V) (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V), z ≠ x ∧ x ∉ S ∧ w x x = 1 ∧ Signed w ∧
      ComputesNotG w b S x z L ∧ Fintype.card V = 5 * L * L + L + 6) ∧
    ∀ (V : Type) (_ : Fintype V) (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V), Signed w →
      ComputesNotG w b S x z L → L * (L - 18) < 256 * Fintype.card V := by
  refine ⟨⟨N L, inferInstance, loopW, N.B, N.start, N.x, N.z, by simp, by simp [N.start], by simp [loopW], loopW_signed,
    fun l hl => ⟨?_, fun τ hτ => ?_⟩, N.card⟩, fun _ _ _ _ _ _ _ hw h => not_needs_quadratic_incoming hw h⟩
  · have hw : ∀ u v : N L, v ≠ N.x → loopW u v = N.W u v := fun u v hv => if_neg fun h => hv h.2
    obtain ⟨τ, hτ⟩ := (network_computes_not hL (fun _ => True) trivial l hl).1
    refine ⟨τ, (firesG_eq_fires (S := N.start) hw (fun _ _ => Iff.rfl) τ N.z).2 ?_⟩
    have h0 : (fun s => FiresG loopW N.B N.start l s N.x) = fun _ => False :=
      funext fun s => propext (iff_false_intro (input_off l s))
    rwa [h0]
  · have hw : ∀ u v : N L, v ≠ N.x → loopW u v = N.W u v := fun u v hv => if_neg fun h => hv h.2
    have h1 := (firesG_eq_fires (S := N.start) (S' := insert N.x N.start) hw
      (fun v hv => by rw [mem_insert]; exact or_iff_right hv) τ N.z).1 hτ
    refine (network_computes_not hL _ ?_ l hl).2 τ h1
    rw [FiresG]; exact mem_insert_self _ _

end VaryingLatencyNot
