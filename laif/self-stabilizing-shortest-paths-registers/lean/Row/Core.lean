import Mathlib
import Row.Model

/-!
# The information argument

`Gadget` records, for the matrix family `M ↦ G(M)` of the paper, the structure that Lemmas 1 and 2 of the paper
establish: the instances `net M i` (after update `i`) and `net0 M` (before the update, one weight lowered),
outputs at `x j` that reveal the entry `M i j`, and a nested family `B t` of nodes whose boundary
towards the rest of the network has at most `h` outer endpoints per round.

`core` proves, for every algorithm with `S`-bit registers: if the outputs at the nodes `x j` are good after
`ℓ` rounds from the stabilized configuration of `net0 M`, for every `M` and `i`, then
`N p L ≤ (S + 1) Q + N ℓ h (S + 1)`.
-/

namespace Row

abbrev Mat (N p L : ℕ) := Fin N → Fin p → Fin (2 ^ L)

/-- `N1` is `N0` with one edge weight lowered. -/
def DecOne {n : ℕ} (N0 N1 : Net n) : Prop :=
  ∃ u v a b, b < a ∧ N0.w u v = some a ∧ N1.w u v = some b ∧
    ∀ x y, ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → N1.w x y = N0.w x y

/-- Hop distance at most `D` between any two nodes (walks may stay put). -/
def HopLe {n : ℕ} (N : Net n) (D : ℕ) : Prop :=
  ∀ u v, ∃ f : ℕ → Fin n, f 0 = u ∧ f D = v ∧ ∀ k, k < D → f k = f (k + 1) ∨ (N.w (f k) (f (k + 1))).isSome

structure Gadget (n N p L ℓ h Q D : ℕ) (Adm : Net n → Prop) (Good : Net n → Fin n → ℕ → Prop) where
  net0 : Mat N p L → Net n
  net : Mat N p L → Fin N → Net n
  s : Fin n
  B : ℕ → Finset (Fin n)
  wP : Fin n → Fin n → Option ℕ
  bnd : ℕ → Fin h → Option (Fin n)
  x : Fin p → Fin n
  dec : Fin p → ℕ → Fin (2 ^ L)
  adm0 : ∀ M, Adm (net0 M)
  adm : ∀ M i, Adm (net M i)
  hop : ∀ M i, HopLe (net M i) D
  decOne : ∀ M i, DecOne (net0 M) (net M i)
  src1 : ∀ M i, (net M i).src = s
  s_not : s ∉ B 0
  mono : ∀ t, B (t + 1) ⊆ B t
  card_le : (B 0).card ≤ Q
  inp1 : ∀ M i, ∀ v ∈ B 0, (net M i).w v = wP v
  nbr : ∀ t, t < ℓ → ∀ v ∈ B (t + 1), ∀ u, (wP v u).isSome → u ∈ B t ∨ ∃ r, bnd t r = some u
  x_mem : ∀ j, x j ∈ B ℓ
  reveal : ∀ M i j d, Good (net M i) (x j) d → dec j d = M i j

variable {n N p L ℓ h Q D S : ℕ} {Adm : Net n → Prop} {Good : Net n → Fin n → ℕ → Prop}

theorem core (A : Alg n S) (hA : A.SelfStab Adm Good) (G : Gadget n N p L ℓ h Q D Adm Good) :
    ∃ C : Mat N p L → Cfg n S, (∀ M, A.Stab Good (G.net0 M) (C M)) ∧
      ((∀ M i j, Good (G.net M i) (G.x j) (A.outs (G.net M i) (A.run (G.net M i) (C M) ℓ) (G.x j))) →
        N * p * L ≤ (S + 1) * Q + N * (ℓ * h * (S + 1))) := by
  classical
  have hex : ∀ M, ∃ c, A.Stab Good (G.net0 M) c := fun M =>
    A.exists_stab hA _ (G.adm0 M) (fun _ => ⟨0, List.Vector.nil⟩)
  choose C hC using hex
  refine ⟨C, hC, fun hcorrect => ?_⟩
  have hanti : Antitone G.B := antitone_nat_of_succ_le G.mono
  have hAdv : Fintype.card (↥(G.B 0) → BitStr S) ≤ 2 ^ ((S + 1) * Q) := by
    rw [Fintype.card_fun, Fintype.card_coe, pow_mul]
    exact (Nat.pow_le_pow_left (card_bitStr_lt S).le _).trans
      (Nat.pow_le_pow_right (by positivity) G.card_le)
  have hMsg : Fintype.card (Fin ℓ → Fin h → Option (BitStr S)) ≤ 2 ^ (ℓ * h * (S + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, card_option_bitStr, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← pow_mul]
    apply le_of_eq; congr 1; ring
  let f : Mat N p L → (↥(G.B 0) → BitStr S) × (Fin N → Fin ℓ → Fin h → Option (BitStr S)) :=
    fun M => (fun v => C M v, fun i t r => (G.bnd t r).map (A.run (G.net M i) (C M) t))
  have hf : Function.Injective f := by
    intro M M' hMM
    obtain ⟨ha, hm⟩ := Prod.mk.inj hMM
    funext i j
    have hsim := A.sim (G.net M i) (G.net M' i) (C M) (C M') G.B G.bnd G.wP ℓ G.mono
      (fun v hv => ⟨G.inp1 M i v hv, G.inp1 M' i v hv⟩)
      (fun v hv => ⟨by rw [G.src1]; rintro rfl; exact G.s_not hv,
        by rw [G.src1]; rintro rfl; exact G.s_not hv⟩)
      G.nbr
      (fun v hv => congrFun ha ⟨v, hv⟩)
      (fun t ht r u hr => by
        have := congrFun (congrFun (congrFun hm i) ⟨t, ht⟩) r
        simp only [hr, Option.map_some, Option.some.injEq] at this
        exact this)
    have hx := G.x_mem j
    have hx0 : G.x j ∈ G.B 0 := hanti (Nat.zero_le _) hx
    have hreg := hsim ℓ le_rfl _ hx
    have hout : A.outs (G.net M i) (A.run (G.net M i) (C M) ℓ) (G.x j) =
        A.outs (G.net M' i) (A.run (G.net M' i) (C M') ℓ) (G.x j) := by
      unfold Alg.outs
      rw [hreg, G.inp1 M i _ hx0, G.inp1 M' i _ hx0, G.src1, G.src1]
    have e1 := G.reveal M i j _ (hcorrect M i j)
    have e2 := G.reveal M' i j _ (hcorrect M' i j)
    rw [hout] at e1
    rw [← e1, e2]
  exact count_inj N p L (ℓ * h * (S + 1)) ((S + 1) * Q) hAdv hMsg f hf

end Row
