import U02C2_Prob

/-!
# Counting functions under equality constraints

For a finite set `D` of positions and a map `par` sending each position of `D` to a position outside `D`,
the functions `f` with `f d = f (par d)` for all `d` in `D` number `|β|^(|α| - |D|)`.
Consequences for the uniform law on `α → β`: events given by such constraints have probability `|β|^(-|D|)`.
-/

namespace U02C2

open Finset

section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem card_constraint (D : Finset α) (par : α → α) (hpar : ∀ d ∈ D, par d ∉ D) :
    (Finset.univ.filter (fun f : α → β => ∀ d ∈ D, f d = f (par d))).card =
      Fintype.card β ^ (Fintype.card α - D.card) := by
  classical
  have ht : (Finset.univ : Finset ({i // i ∉ D} → β)).card = Fintype.card β ^ (Fintype.card α - D.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← ht]
  refine Finset.card_nbij' (fun f i => f i.1)
    (fun g x => if h : x ∈ D then g ⟨par x, hpar x h⟩ else g ⟨x, h⟩) ?_ ?_ ?_ ?_
  · intros; simp
  · intro g _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    intro d hd
    simp [hd, hpar d hd]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf
    funext x
    by_cases h : x ∈ D
    · simp [h, (hf x h).symm]
    · simp [h]
  · intro g _
    funext i
    simp [i.2]

end

section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]

instance : Nonempty (α → β) := ⟨fun _ => Classical.arbitrary β⟩

theorem card_fun_pos : (0:ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos

/-- Probability that `f d = f (par d)` for all `d` in `D`. -/
theorem Pr_constraint (D : Finset α) (par : α → α) (hpar : ∀ d ∈ D, par d ∉ D) :
    Pr (fun f : α → β => ∀ d ∈ D, f d = f (par d)) = 1 / (Fintype.card β : ℝ) ^ D.card := by
  classical
  unfold Pr E
  have hcard : D.card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ D
  have hc := card_constraint (β := β) D par hpar
  have hnum : (∑ f : α → β, (if ∀ d ∈ D, f d = f (par d) then (1:ℝ) else 0)) =
      ((Fintype.card β ^ (Fintype.card α - D.card) : ℕ) : ℝ) := by
    rw [← hc, Finset.sum_boole]
  have hb : (0:ℝ) < (Fintype.card β : ℝ) := card_fun_pos
  have hfin : (∑ f : α → β, (if ∀ d ∈ D, f d = f (par d) then (1:ℝ) else 0)) /
      (Fintype.card (α → β) : ℝ) = 1 / (Fintype.card β : ℝ) ^ D.card := by
    rw [hnum, Fintype.card_fun]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
      ← pow_add, Nat.sub_add_cancel hcard]
  convert hfin

end

end U02C2

namespace U02C2

section
variable {α : Type*}

theorem Pr_congr {Ω : Type*} [Fintype Ω] [Nonempty Ω] {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) :
    Pr A = Pr B := by
  have : A = B := funext fun ω => propext (h ω)
  subst this; rfl

end

section
variable {N M : ℕ} [NeZero M]

theorem card_fin_pos : (0:ℝ) < (M:ℝ) := by
  have := NeZero.pos M; exact_mod_cast this

theorem Pr_constraint' (D : Finset (Fin N)) (par : Fin N → Fin N) (hpar : ∀ d ∈ D, par d ∉ D) :
    Pr (fun f : Fin N → Fin M => ∀ d ∈ D, f d = f (par d)) = 1 / (M:ℝ) ^ D.card := by
  simpa using Pr_constraint (α := Fin N) (β := Fin M) D par hpar

/-- Probability that one point is sent to the same value as another. -/
theorem Pr_pair (a b : Fin N) (hab : a ≠ b) :
    Pr (fun f : Fin N → Fin M => f a = f b) = 1 / (M:ℝ) := by
  have h := Pr_constraint' (N := N) (M := M) {a} (fun _ => b) (by simpa using hab.symm)
  simpa using h

/-- Three distinct points all sent to the value of the first. -/
theorem Pr_star (x y z : Fin N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Pr (fun f : Fin N → Fin M => f y = f x ∧ f z = f x) = 1 / (M:ℝ)^2 := by
  have h := Pr_constraint' (N := N) (M := M) {y, z} (fun _ => x)
    (by simp [hxy, hxz])
  rw [Finset.card_pair hyz] at h
  exact (Pr_congr (A := fun f : Fin N → Fin M => f y = f x ∧ f z = f x)
    (B := fun f => ∀ d ∈ ({y, z} : Finset (Fin N)), f d = f x) (by intro f; simp)).trans h

/-- Two disjoint pairs. -/
theorem Pr_disj (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    Pr (fun f : Fin N → Fin M => f a = f b ∧ f c = f d) = 1 / (M:ℝ)^2 := by
  have h := Pr_constraint' (N := N) (M := M) {a, c} (fun x => if x = a then b else d)
    (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl <;> simp_all [Ne.symm])
  rw [Finset.card_pair hac] at h
  refine (Pr_congr (B := fun f : Fin N → Fin M => ∀ e ∈ ({a, c} : Finset (Fin N)),
    f e = f (if e = a then b else d)) ?_).trans h
  intro f
  simp [hac.symm]

/-- Three pairwise disjoint pairs. -/
theorem Pr_disj3 (a b c d e g : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hag : a ≠ g) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g) (hcd : c ≠ d)
    (hce : c ≠ e) (hcg : c ≠ g) (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    Pr (fun f : Fin N → Fin M => f a = f b ∧ f c = f d ∧ f e = f g) = 1 / (M:ℝ)^3 := by
  have h := Pr_constraint' (N := N) (M := M) {a, c, e}
    (fun x => if x = a then b else if x = c then d else g)
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp_all [Ne.symm])
  rw [Finset.card_insert_of_notMem (by simp [hac, hae]), Finset.card_pair hce] at h
  refine (Pr_congr (B := fun f : Fin N → Fin M => ∀ x ∈ ({a, c, e} : Finset (Fin N)),
    f x = f (if x = a then b else if x = c then d else g)) ?_).trans h
  intro f
  simp [hac.symm, hae.symm, hce.symm]
end

end U02C2
