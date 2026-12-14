import WeightMatching.Biclique

/-!
# Weight matching of two hidden layers: the reduction from the balanced biclique problem

Instances of the weight-matching decision problem are two multilayer perceptrons with two hidden layers
of width `n`, with natural-number weights, and a threshold `t`. The objective `F` is the inner product of the
weight vectors after permuting the hidden units of the second network, and `sqDist` is the squared Euclidean distance.
The reduction maps a balanced biclique instance to such an instance and is correct for every `k`, with an explicit
polynomial bound on the instance size. Hardness for an abstract problem class transfers along the reduction.
-/

open Finset

namespace WeightMatching

/-- Two MLPs `x ↦ W₃ σ(W₂ σ(W₁ x))` and the primed one, hidden widths `n`, input dimension `d`, output dimension `o`. -/
structure WMInstance where
  n : ℕ
  d : ℕ
  o : ℕ
  W1 : Fin n → Fin d → ℕ
  W1' : Fin n → Fin d → ℕ
  W2 : Fin n → Fin n → ℕ
  W2' : Fin n → Fin n → ℕ
  W3 : Fin o → Fin n → ℕ
  W3' : Fin o → Fin n → ℕ
  t : ℕ

namespace WMInstance

/-- Inner product of the weights of the first network with those of the second network after the hidden units of
layer one are permuted by `σ₁` and those of layer two by `σ₂`. -/
def F (I : WMInstance) (σ₁ σ₂ : Equiv.Perm (Fin I.n)) : ℕ :=
  (∑ a, ∑ c, I.W1 a c * I.W1' (σ₁.symm a) c) +
  (∑ a, ∑ b, I.W2 a b * I.W2' (σ₂.symm a) (σ₁.symm b)) +
  (∑ r, ∑ a, I.W3 r a * I.W3' r (σ₂.symm a))

/-- Squared distance of the weights of the first network and the permuted second network. -/
def sqDist (I : WMInstance) (σ₁ σ₂ : Equiv.Perm (Fin I.n)) : ℤ :=
  (∑ a, ∑ c, ((I.W1 a c : ℤ) - I.W1' (σ₁.symm a) c) ^ 2) +
  (∑ a, ∑ b, ((I.W2 a b : ℤ) - I.W2' (σ₂.symm a) (σ₁.symm b)) ^ 2) +
  (∑ r, ∑ a, ((I.W3 r a : ℤ) - I.W3' r (σ₂.symm a)) ^ 2)

/-- Sum of the squares of all weights of both networks. -/
def normSq (I : WMInstance) : ℤ :=
  (∑ a, ∑ c, (I.W1 a c : ℤ) ^ 2) + (∑ a, ∑ c, (I.W1' a c : ℤ) ^ 2) +
  (∑ a, ∑ b, (I.W2 a b : ℤ) ^ 2) + (∑ a, ∑ b, (I.W2' a b : ℤ) ^ 2) +
  (∑ r, ∑ a, (I.W3 r a : ℤ) ^ 2) + (∑ r, ∑ a, (I.W3' r a : ℤ) ^ 2)

/-- The decision problem: some permutations of the hidden units reach the inner product `t`. -/
def Holds (I : WMInstance) : Prop := ∃ σ₁ σ₂ : Equiv.Perm (Fin I.n), I.t ≤ I.F σ₁ σ₂

/-- Size of an instance: number of weights plus the threshold. -/
def size (I : WMInstance) : ℕ := 2 * (I.n * I.d) + 2 * (I.n * I.n) + 2 * (I.o * I.n) + I.t + 1

end WMInstance

theorem sum_sq_perm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (M : Fin n → Fin m → ℕ) :
    ∑ a, ∑ b, ((M (σ.symm a) (τ.symm b) : ℕ) : ℤ) ^ 2 = ∑ a, ∑ b, ((M a b : ℕ) : ℤ) ^ 2 := by
  have h1 : ∀ a, ∑ b, ((M (σ.symm a) (τ.symm b) : ℕ) : ℤ) ^ 2 = ∑ b, ((M (σ.symm a) b : ℕ) : ℤ) ^ 2 := fun a =>
    Equiv.sum_comp τ.symm (fun b => ((M (σ.symm a) b : ℕ) : ℤ) ^ 2)
  simp only [h1]
  exact Equiv.sum_comp σ.symm (fun a => ∑ b, ((M a b : ℕ) : ℤ) ^ 2)

theorem sq_sub_sum {n m : ℕ} (X Y : Fin n → Fin m → ℕ) :
    ∑ a, ∑ b, (((X a b : ℕ) : ℤ) - (Y a b : ℕ)) ^ 2 =
      (∑ a, ∑ b, ((X a b : ℕ) : ℤ) ^ 2) + (∑ a, ∑ b, ((Y a b : ℕ) : ℤ) ^ 2) -
        2 * ∑ a, ∑ b, (((X a b * Y a b : ℕ)) : ℤ) := by
  have h : ∀ a b, (((X a b : ℕ) : ℤ) - (Y a b : ℕ)) ^ 2 =
      ((X a b : ℕ) : ℤ) ^ 2 + ((Y a b : ℕ) : ℤ) ^ 2 - 2 * (((X a b * Y a b : ℕ)) : ℤ) := by
    intro a b; push_cast; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Minimising the squared distance is maximising the inner product: `sqDist + 2 F = normSq`. -/
theorem WMInstance.sqDist_add_two_F (I : WMInstance) (σ₁ σ₂ : Equiv.Perm (Fin I.n)) :
    I.sqDist σ₁ σ₂ + 2 * (I.F σ₁ σ₂ : ℤ) = I.normSq := by
  unfold WMInstance.sqDist WMInstance.F WMInstance.normSq
  rw [sq_sub_sum I.W1 (fun a c => I.W1' (σ₁.symm a) c), sq_sub_sum I.W2 (fun a b => I.W2' (σ₂.symm a) (σ₁.symm b)),
    sq_sub_sum I.W3 (fun r a => I.W3' r (σ₂.symm a))]
  have e1 := sum_sq_perm σ₁ (1 : Equiv.Perm (Fin I.d)) I.W1'
  have e2 := sum_sq_perm σ₂ σ₁ I.W2'
  have e3 := sum_sq_perm (1 : Equiv.Perm (Fin I.o)) σ₂ I.W3'
  simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, id_eq] at e1 e3
  push_cast
  simp only [e1, e2, e3]
  ring

/-! ### Balanced biclique and the reduction -/

/-- Balanced complete bipartite subgraph: a bipartite graph with `0/1` biadjacency matrix `A` and a size `k`. -/
structure BBCInstance where
  n : ℕ
  A : Fin n → Fin n → ℕ
  h01 : ∀ a b, A a b ≤ 1
  k : ℕ

/-- The graph contains a complete bipartite subgraph with `k` vertices on each side. -/
def BBCInstance.Holds (J : BBCInstance) : Prop :=
  ∃ S T : Finset (Fin J.n), S.card = J.k ∧ T.card = J.k ∧ ∀ a ∈ S, ∀ b ∈ T, J.A a b = 1

/-- Size of a biclique instance. -/
def BBCInstance.size (J : BBCInstance) : ℕ := J.n * J.n + J.k

/-- The reduction: all-ones outer layers, `A` in the middle layer of the first network and the `k × k` block in the
second network, threshold `2 n + k²`. -/
def toWM (J : BBCInstance) : WMInstance where
  n := J.n
  d := 1
  o := 1
  W1 := fun _ _ => 1
  W1' := fun _ _ => 1
  W2 := J.A
  W2' := block J.n J.k
  W3 := fun _ _ => 1
  W3' := fun _ _ => 1
  t := J.n + J.n + J.k * J.k

theorem toWM_F (J : BBCInstance) (σ₁ σ₂ : Equiv.Perm (Fin J.n)) :
    (toWM J).F σ₁ σ₂ = J.n + overlap J.k J.A σ₂ σ₁ + J.n := by
  unfold WMInstance.F overlap inner permuted
  have h1 : (Finset.univ : Finset (Fin (toWM J).n)).card = J.n := Finset.card_fin _
  have h2 : (Finset.univ : Finset (Fin (toWM J).d)).card = 1 := Finset.card_fin _
  have h3 : (Finset.univ : Finset (Fin (toWM J).o)).card = 1 := Finset.card_fin _
  simp only [toWM, Finset.sum_const, smul_eq_mul, mul_one, one_mul] at h1 h2 h3 ⊢
  simp only [h1, h2, h3, mul_one, one_mul]
  rfl

theorem overlap_le_nn {n k : ℕ} (A : Fin n → Fin n → ℕ) (hA : ∀ a b, A a b ≤ 1) (σ τ : Equiv.Perm (Fin n)) :
    overlap k A σ τ ≤ n * n := by
  rw [overlap_eq']
  calc (∑ p : Fin n × Fin n, if p.1.val < k ∧ p.2.val < k then A (σ p.1) (τ p.2) else 0)
      ≤ ∑ _p : Fin n × Fin n, 1 := Finset.sum_le_sum fun p _ => by split_ifs <;> simp [hA]
    _ = n * n := by simp

/-- **Correctness of the reduction**, for every `k`. -/
theorem toWM_iff (J : BBCInstance) : (toWM J).Holds ↔ J.Holds := by
  by_cases hk : J.k ≤ J.n
  · have hA := J.h01
    unfold WMInstance.Holds BBCInstance.Holds
    constructor
    · rintro ⟨σ₁, σ₂, h⟩
      have e := toWM_F J σ₁ σ₂
      have ht : (toWM J).t = J.n + J.n + J.k * J.k := rfl
      have hle := overlap_le hk J.A hA σ₂ σ₁
      have heq : overlap J.k J.A σ₂ σ₁ = J.k * J.k := by omega
      exact (exists_overlap_iff_biclique hk J.A hA).1 ⟨σ₂, σ₁, heq⟩
    · intro h
      obtain ⟨σ, τ, heq⟩ := (exists_overlap_iff_biclique hk J.A hA).2 h
      exact ⟨τ, σ, by have e := toWM_F J τ σ; have ht : (toWM J).t = J.n + J.n + J.k * J.k := rfl; omega⟩
  · push_neg at hk
    have hnk : J.n * J.n < J.k * J.k := Nat.mul_self_lt_mul_self hk
    constructor
    · rintro ⟨σ₁, σ₂, h⟩
      have e := toWM_F J σ₁ σ₂
      have ht : (toWM J).t = J.n + J.n + J.k * J.k := rfl
      have := overlap_le_nn (k := J.k) J.A J.h01 σ₂ σ₁
      omega
    · rintro ⟨S, T, hS, hT, -⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this; omega

/-- The reduction produces an instance of polynomial size: `size (toWM J) ≤ 10 (size J + 1)²`. -/
theorem size_toWM (J : BBCInstance) : (toWM J).size ≤ 10 * (J.size + 1) ^ 2 := by
  unfold WMInstance.size BBCInstance.size toWM
  simp only
  set s := J.n * J.n + J.k with hs
  have h1 : J.n ≤ s := le_trans (Nat.le_mul_self J.n) (Nat.le_add_right _ _)
  have h2 : J.n * J.n ≤ s := Nat.le_add_right _ _
  have h3 : J.k ≤ s := Nat.le_add_left _ _
  have h4 : J.k * J.k ≤ s * s := Nat.mul_le_mul h3 h3
  nlinarith [Nat.zero_le s]

/-! ### Polynomial reductions with a size bound, and transfer of hardness -/

/-- A many-one reduction `f` between decision problems with a polynomial bound on the size of the image. The
Turing-machine running time of `f` is not modelled; `f` is an explicit closed formula. -/
structure PolyReduction {α β : Type} (P : α → Prop) (Q : β → Prop) (sa : α → ℕ) (sb : β → ℕ) where
  f : α → β
  correct : ∀ a, P a ↔ Q (f a)
  size_poly : ∃ c e : ℕ, ∀ a, sb (f a) ≤ c * (sa a + 1) ^ e

/-- The reduction of this file. -/
def bbcToWM : PolyReduction BBCInstance.Holds WMInstance.Holds BBCInstance.size WMInstance.size where
  f := toWM
  correct J := (toWM_iff J).symm
  size_poly := ⟨10, 2, size_toWM⟩

/-- Polynomial reductions compose. -/
def PolyReduction.comp {α β γ : Type} {P : α → Prop} {Q : β → Prop} {R : γ → Prop} {sa : α → ℕ} {sb : β → ℕ}
    {sc : γ → ℕ} (r₁ : PolyReduction P Q sa sb) (r₂ : PolyReduction Q R sb sc) : PolyReduction P R sa sc where
  f := r₂.f ∘ r₁.f
  correct a := (r₁.correct a).trans (r₂.correct (r₁.f a))
  size_poly := by
    obtain ⟨c₁, e₁, h₁⟩ := r₁.size_poly
    obtain ⟨c₂, e₂, h₂⟩ := r₂.size_poly
    refine ⟨c₂ * (c₁ + 1) ^ e₂, e₁ * e₂, fun a => ?_⟩
    have hx : 1 ≤ (sa a + 1) ^ e₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc sc (r₂.f (r₁.f a)) ≤ c₂ * (sb (r₁.f a) + 1) ^ e₂ := h₂ _
      _ ≤ c₂ * ((c₁ + 1) * (sa a + 1) ^ e₁) ^ e₂ := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_left
          have := h₁ a
          nlinarith
      _ = c₂ * (c₁ + 1) ^ e₂ * (sa a + 1) ^ (e₁ * e₂) := by rw [mul_pow, ← pow_mul]; ring

/-- Hardness for a problem class `C` (a predicate on decision problems, for instance NP): every problem of the class
reduces to `Q` by a polynomial reduction with a size bound. -/
def Hard (C : ∀ {α : Type}, (α → Prop) → Prop) {β : Type} (Q : β → Prop) (sb : β → ℕ) : Prop :=
  ∀ (α : Type) (L : α → Prop) (sa : α → ℕ), C L → Nonempty (PolyReduction L Q sa sb)

/-- **Hardness transfer.** If every problem of the class `C` reduces to the balanced biclique problem (the classical
result for NP, taken as a hypothesis), then every problem of `C` reduces to weight matching with two hidden layers. -/
theorem weightMatching_hard (C : ∀ {α : Type}, (α → Prop) → Prop)
    (hBBC : Hard C BBCInstance.Holds BBCInstance.size) : Hard C WMInstance.Holds WMInstance.size :=
  fun α L sa hL => by
    obtain ⟨r⟩ := hBBC α L sa hL
    exact ⟨r.comp bbcToWM⟩

/-! ### Non-vacuity -/

/-- A yes-instance: the complete bipartite graph on `2 + 2` vertices with `k = 2`. -/
def yesInst : BBCInstance := ⟨2, fun _ _ => 1, fun _ _ => le_rfl, 2⟩

/-- A no-instance: the empty graph with `k = 1`. -/
def noInst : BBCInstance := ⟨1, fun _ _ => 0, fun _ _ => Nat.zero_le _, 1⟩

example : (toWM yesInst).Holds := by
  rw [toWM_iff]
  exact ⟨Finset.univ, Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; rfl, by rw [Finset.card_univ, Fintype.card_fin]; rfl, fun _ _ _ _ => rfl⟩

example : ¬ (toWM noInst).Holds := by
  rw [toWM_iff]
  rintro ⟨S, T, hS, hT, h⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by simp [noInst] at hS ⊢; omega : 0 < S.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by simp [noInst] at hT ⊢; omega : 0 < T.card)
  have := h a ha b hb
  simp [noInst] at this

/-- The threshold of the reduced instance is attained: the bound `F ≤ 2 n + k²` of the proof is sharp on a yes-instance. -/
example : ∃ σ₁ σ₂ : Equiv.Perm (Fin (toWM yesInst).n), (toWM yesInst).F σ₁ σ₂ = (toWM yesInst).t := by
  obtain ⟨σ₁, σ₂, h⟩ := (show (toWM yesInst).Holds from (toWM_iff _).2
    ⟨Finset.univ, Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; rfl, by rw [Finset.card_univ, Fintype.card_fin]; rfl, fun _ _ _ _ => rfl⟩)
  refine ⟨σ₁, σ₂, le_antisymm ?_ h⟩
  have e := toWM_F yesInst σ₁ σ₂
  have ht : (toWM yesInst).t = yesInst.n + yesInst.n + yesInst.k * yesInst.k := rfl
  have := overlap_le (k := yesInst.k) (by simp [yesInst]) yesInst.A yesInst.h01 σ₂ σ₁
  omega

end WeightMatching
