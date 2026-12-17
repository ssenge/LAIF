import Mathlib
import U10C4_Circuit

/-!
# Composition of two circuits

`compose D M out` feeds the output gates `out b` of a circuit `D` into the `B`-inputs of a circuit
`M` whose inputs are `A ⊕ B`.  The result has inputs `A ⊕ ιD` and gates `GD ⊕ GM`, its size is the
sum of the sizes, node values are those of `D` and `M`, and fan-in and fan-out stay at most two
when `D` and `M` satisfy this and the output gates of `D` have fan-out zero in `D`.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Circuit

variable {A B ιD GD GM : Type}

/-- Embedding of the nodes of `D` into the composed circuit. -/
def psi : ιD ⊕ GD → (A ⊕ ιD) ⊕ (GD ⊕ GM)
  | Sum.inl i => Sum.inl (Sum.inr i)
  | Sum.inr g => Sum.inr (Sum.inl g)

/-- Embedding of the nodes of `M` into the composed circuit. -/
def phi (out : B → GD) : (A ⊕ B) ⊕ GM → (A ⊕ ιD) ⊕ (GD ⊕ GM)
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
  | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl (out b))
  | Sum.inr g => Sum.inr (Sum.inr g)

lemma psi_injective : Function.Injective (psi : ιD ⊕ GD → (A ⊕ ιD) ⊕ (GD ⊕ GM)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [psi]

lemma phi_injective (out : B → GD) (hout : Function.Injective out) :
    Function.Injective (phi out : (A ⊕ B) ⊕ GM → (A ⊕ ιD) ⊕ (GD ⊕ GM)) := by
  intro a b h
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [phi] <;> exact hout h

/-- The composed circuit. -/
def compose [Fintype GD] (D : Circuit ιD GD) (M : Circuit (A ⊕ B) GM) (out : B → GD) :
    Circuit (A ⊕ ιD) (GD ⊕ GM) where
  pred
    | Sum.inl g => (D.pred g).map psi
    | Sum.inr g => (M.pred g).map (phi out)
  fn
    | Sum.inl g => D.fn g
    | Sum.inr g => M.fn g
  rank
    | Sum.inl g => D.rank g
    | Sum.inr g => Finset.univ.sup D.rank + 1 + M.rank g
  rank_lt := by
    intro g u hu
    cases g with
    | inl g =>
      simp only [List.mem_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have := D.nrank_lt hw
      cases w <;> simpa [psi, nrank] using this
    | inr g =>
      simp only [List.mem_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have := M.nrank_lt hw
      rcases w with (a | b) | g'
      · simp [phi]
      · simp only [phi, Sum.elim_inr]
        have := Finset.le_sup (f := D.rank) (Finset.mem_univ (out b))
        omega
      · simp only [phi, Sum.elim_inr]
        simp only [nrank, Sum.elim_inr] at this
        omega

section Values
variable [Fintype GD] (D : Circuit ιD GD) (M : Circuit (A ⊕ B) GM) (out : B → GD)

/-- The input of `M` obtained from the values of the outputs of `D`. -/
noncomputable def feed (a : A → Bool) (e : ιD → Bool) : A ⊕ B → Bool :=
  Sum.elim a fun b => D.val e (Sum.inr (out b))

/-- The candidate node values of the composed circuit. -/
noncomputable def fcand (x : A ⊕ ιD → Bool) : (A ⊕ ιD) ⊕ (GD ⊕ GM) → Bool
  | Sum.inl p => x p
  | Sum.inr (Sum.inl g) => D.val (fun i => x (Sum.inr i)) (Sum.inr g)
  | Sum.inr (Sum.inr g) =>
      M.val (feed D out (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))) (Sum.inr g)

lemma fcand_psi (x : A ⊕ ιD → Bool) (w : ιD ⊕ GD) :
    fcand D M out x (psi w) = D.val (fun i => x (Sum.inr i)) w := by
  cases w <;> simp [fcand, psi]

lemma fcand_phi (x : A ⊕ ιD → Bool) (w : (A ⊕ B) ⊕ GM) :
    fcand D M out x (phi out w) =
      M.val (feed D out (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))) w := by
  rcases w with (a | b) | g
  · simp [fcand, phi, feed]
  · simp [fcand, phi, feed]
  · simp [fcand, phi]

theorem eval_fcand (x : A ⊕ ιD → Bool) : (compose D M out).Eval x (fcand D M out x) := by
  refine ⟨fun i => rfl, ?_⟩
  intro g
  cases g with
  | inl g =>
    show D.val _ (Sum.inr g) = D.fn g (((D.pred g).map psi).map (fcand D M out x))
    rw [D.val_inr, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => (fcand_psi D M out x w).symm
  | inr g =>
    show M.val _ (Sum.inr g) = M.fn g (((M.pred g).map (phi out)).map (fcand D M out x))
    rw [M.val_inr, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => (fcand_phi D M out x w).symm

/-- Values of nodes of `D` inside the composed circuit. -/
theorem val_psi (x : A ⊕ ιD → Bool) (w : ιD ⊕ GD) :
    (compose D M out).val x (psi w) = D.val (fun i => x (Sum.inr i)) w := by
  rw [← (compose D M out).eval_eq_val (eval_fcand D M out x), fcand_psi]

/-- Values of nodes of `M` inside the composed circuit, with the outputs of `D` as the `B`-inputs. -/
theorem val_phi (x : A ⊕ ιD → Bool) (w : (A ⊕ B) ⊕ GM) :
    (compose D M out).val x (phi out w) =
      M.val (feed D out (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))) w := by
  rw [← (compose D M out).eval_eq_val (eval_fcand D M out x), fcand_phi]

end Values

/-! ### Size and degrees -/

section Degrees
variable [Fintype GD] [Fintype GM] [DecidableEq A] [DecidableEq B] [DecidableEq ιD]
  [DecidableEq GD] [DecidableEq GM] (D : Circuit ιD GD) (M : Circuit (A ⊕ B) GM) (out : B → GD)

theorem size_compose : (compose D M out).size = D.size + M.size := by
  simp [size, Fintype.card_sum]

theorem fanin_compose {a : ℕ} (hD : ∀ g, D.fanin g ≤ a) (hM : ∀ g, M.fanin g ≤ a) :
    ∀ g, (compose D M out).fanin g ≤ a := by
  intro g
  cases g with
  | inl g => simpa [fanin, compose] using hD g
  | inr g => simpa [fanin, compose] using hM g

lemma fanout_compose_eq (u : (A ⊕ ιD) ⊕ (GD ⊕ GM)) :
    (compose D M out).fanout u =
      ∑ g : GD, cnt u ((D.pred g).map psi) + ∑ g : GM, cnt u ((M.pred g).map (phi out)) := by
  simp only [fanout, Fintype.sum_sum_type]
  rfl

theorem fanout_compose_le (hout : Function.Injective out) (hD : ∀ w, D.fanout w ≤ 2)
    (hDo : ∀ b, D.fanout (Sum.inr (out b)) = 0) (hM : ∀ w, M.fanout w ≤ 2) :
    ∀ u, (compose D M out).fanout u ≤ 2 := by
  intro u
  rw [fanout_compose_eq]
  have hpsi := psi_injective (A := A) (GM := GM) (ιD := ιD) (GD := GD)
  have hphi := phi_injective (A := A) (ιD := ιD) (GM := GM) out hout
  have cpsi : ∀ (w : ιD ⊕ GD) (l : List (ιD ⊕ GD)), cnt (psi w) (l.map psi) = cnt w l :=
    fun w l => cnt_map_of_injective hpsi w l
  have cphi : ∀ (w : (A ⊕ B) ⊕ GM) (l : List ((A ⊕ B) ⊕ GM)),
      cnt (phi out w) (l.map (phi out)) = cnt w l :=
    fun w l => cnt_map_of_injective hphi w l
  have z : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) (u : β),
      (∀ w, f w ≠ u) → cnt u (l.map f) = 0 := by
    intro α β _ _ f l u h
    exact cnt_eq_zero.2 fun hm => by
      obtain ⟨w, _, hw⟩ := List.mem_map.1 hm
      exact h w hw
  have zpsi : ∀ (l : List (ιD ⊕ GD)) (u : (A ⊕ ιD) ⊕ (GD ⊕ GM)),
      (∀ w, psi w ≠ u) → cnt u (l.map psi) = 0 := fun l u h => z psi l u h
  have zphi : ∀ (l : List ((A ⊕ B) ⊕ GM)) (u : (A ⊕ ιD) ⊕ (GD ⊕ GM)),
      (∀ w, phi out w ≠ u) → cnt u (l.map (phi out)) = 0 := fun l u h => z (phi out) l u h
  rcases u with (a | i) | (g | g)
  · have h1 : ∀ g : GD, cnt (Sum.inl (Sum.inl a)) ((D.pred g).map psi) = 0 :=
      fun g => zpsi _ _ fun w => by cases w <;> simp [psi]
    have h2 : ∀ g : GM, cnt (Sum.inl (Sum.inl a)) ((M.pred g).map (phi out)) =
        cnt (Sum.inl (Sum.inl a)) (M.pred g) := fun g => cphi (Sum.inl (Sum.inl a)) _
    simp only [h1, h2, Finset.sum_const_zero, zero_add]
    exact hM (Sum.inl (Sum.inl a))
  · have h1 : ∀ g : GD, cnt (Sum.inl (Sum.inr i)) ((D.pred g).map psi) =
        cnt (Sum.inl i) (D.pred g) := fun g => cpsi (Sum.inl i) _
    have h2 : ∀ g : GM, cnt (Sum.inl (Sum.inr i)) ((M.pred g).map (phi out)) = 0 :=
      fun g => zphi _ _ fun w => by rcases w with (a | b) | g <;> simp [phi]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
    exact hD (Sum.inl i)
  · have h1 : ∀ g' : GD, cnt (Sum.inr (Sum.inl g)) ((D.pred g').map psi) =
        cnt (Sum.inr g) (D.pred g') := fun g' => cpsi (Sum.inr g) _
    simp only [h1]
    by_cases hg : ∃ b, out b = g
    · obtain ⟨b, rfl⟩ := hg
      have h2 : ∀ g' : GM, cnt (Sum.inr (Sum.inl (out b))) ((M.pred g').map (phi out)) =
          cnt (Sum.inl (Sum.inr b)) (M.pred g') := fun g' => cphi (Sum.inl (Sum.inr b)) _
      simp only [h2]
      have := hDo b
      have h3 := hM (Sum.inl (Sum.inr b))
      unfold fanout at this h3
      omega
    · have h2 : ∀ g' : GM, cnt (Sum.inr (Sum.inl g)) ((M.pred g').map (phi out)) = 0 :=
        fun g' => zphi _ _ fun w => by
          rcases w with (a | b) | g'' <;> simp [phi]
          intro h; exact hg ⟨b, h⟩
      simp only [h2, Finset.sum_const_zero, add_zero]
      exact hD (Sum.inr g)
  · have h1 : ∀ g' : GD, cnt (Sum.inr (Sum.inr g)) ((D.pred g').map psi) = 0 :=
      fun g' => zpsi _ _ fun w => by cases w <;> simp [psi]
    have h2 : ∀ g' : GM, cnt (Sum.inr (Sum.inr g)) ((M.pred g').map (phi out)) =
        cnt (Sum.inr g) (M.pred g') := fun g' => cphi (Sum.inr g) _
    simp only [h1, h2, Finset.sum_const_zero, zero_add]
    exact hM (Sum.inr g)

end Degrees
end Circuit
end U10C4
