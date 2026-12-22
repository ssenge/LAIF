import NeuralSynchronizer.LowerBound

/-!
# A synchronizer with `4 n + 16 L + 2` neurons

`synchronizer_inputs`: for every network with `n` neurons, some of which may be inputs, and every `L ≥ 1` there is a network with `4 n + 16 L + 2` neurons that
simulates it for all latencies in `{1, ..., L}`. Its execution splits into phases of at most `16 L ^ 2` rounds, and a neuron fires in
phase `p` if and only if it fires in round `p` of the given network when all latencies are `1`. `synchronizer` is the case without inputs.

One spike travels around a ring of `16 L` gates. Four taps on the ring make every neuron compute (`0`), clear its old value (`4 L`),
copy the new value from the store (`8 L`), and clear the store (`12 L`).
-/

noncomputable section

namespace NeuralSynchronizer

open Finset Classical

/-- `FiresE w b S I e l τ v`: neuron `v` fires in round `τ`, in a network with inputs. An input `v` (`I v`) fires in the rounds given by
`e`, and every other neuron follows the rule of `Fires`. -/
def FiresE {V : Type*} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (I : V → Prop) (e : ℕ → V → Prop)
    (l : V → V → ℕ) : ℕ → V → Prop
  | 0, v => if I v then e 0 v else v ∈ S
  | τ + 1, v => if I v then e (τ + 1) v else b v ≤ ∑ u, if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
      (if FiresE w b S I e l (τ + 1 - lat l u v) u then w u v else 0) else 0
termination_by τ => τ
decreasing_by omega

section FiresE

variable {W : Type*} [Fintype W] (w : W → W → ℝ) (b : W → ℝ) (S : Finset W) (I : W → Prop) (e : ℕ → W → Prop)
  (l : W → W → ℕ)

theorem firesE_input {v : W} (hv : I v) (τ : ℕ) : FiresE w b S I e l τ v ↔ e τ v := by
  cases τ <;> rw [FiresE, if_pos hv]

theorem firesE_zero {v : W} (hv : ¬ I v) : FiresE w b S I e l 0 v ↔ v ∈ S := by
  rw [FiresE, if_neg hv]

theorem firesE_succ {v : W} (hv : ¬ I v) (τ : ℕ) : FiresE w b S I e l (τ + 1) v ↔
    b v ≤ ∑ u, if 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ FiresE w b S I e l (τ + 1 - lat l u v) u then w u v else 0 := by
  rw [FiresE, if_neg hv]
  have : ∀ u, (if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
      (if FiresE w b S I e l (τ + 1 - lat l u v) u then w u v else 0) else 0) =
      if 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ FiresE w b S I e l (τ + 1 - lat l u v) u then w u v else 0 := by
    intro u
    by_cases h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1
    · by_cases h' : FiresE w b S I e l (τ + 1 - lat l u v) u <;> simp [h, h']
    · rw [dif_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  rw [Finset.sum_congr rfl (fun u _ => this u)]

/-- Without inputs `FiresE` is `Fires`. -/
theorem firesE_none (hI : ∀ v, ¬ I v) : ∀ τ v, FiresE w b S I e l τ v ↔ Fires w b S l τ v := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v
    cases τ with
    | zero => rw [firesE_zero _ _ _ _ _ _ (hI v), fires_zero]
    | succ τ =>
      rw [firesE_succ _ _ _ _ _ _ (hI v), fires_succ, pot]
      have : ∀ u, (1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ FiresE w b S I e l (τ + 1 - lat l u v) u) ↔
          (1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ Fires w b S l (τ + 1 - lat l u v) u) := fun u =>
        ⟨fun h => ⟨h.1, h.2.1, (ih _ (by omega) u).1 h.2.2⟩, fun h => ⟨h.1, h.2.1, (ih _ (by omega) u).2 h.2.2⟩⟩
      rw [Finset.sum_congr rfl (fun u _ => if_congr (this u) rfl rfl)]

end FiresE

/-- How an input with value `x p` in round `p` may fire in phase `p` of the synchronizer, which begins in round `A p`. If `x p` holds, it
fires in one or more of the first `L + 1` rounds of the phase. It may also fire later in the phase if `x (p + 1)` holds as well. If
`x p` does not hold, it is silent in the whole phase. -/
def Follows (A : ℕ → ℕ) (L : ℕ) (x e : ℕ → Prop) (p : ℕ) : Prop :=
  (x p → ∃ σ, A p ≤ σ ∧ σ ≤ A p + L ∧ e σ) ∧
    ∀ σ, A p ≤ σ → σ < A (p + 1) → e σ → x p ∧ (σ ≤ A p + L ∨ x (p + 1))

/-- An input that is constantly on may fire in every round. -/
theorem follows_always (A : ℕ → ℕ) (L p : ℕ) : Follows A L (fun _ => True) (fun _ => True) p :=
  ⟨fun _ => ⟨A p, le_rfl, Nat.le_add_right _ _, trivial⟩, fun _ _ _ _ => ⟨trivial, Or.inr trivial⟩⟩

/-- An input may fire once, in the first round of each phase in which its value is on. -/
theorem follows_start {A : ℕ → ℕ} (hA : ∀ p, A p < A (p + 1)) (L : ℕ) (x : ℕ → Prop) (p : ℕ) :
    Follows A L x (fun σ => ∃ q, σ = A q ∧ x q) p := by
  have hm : StrictMono A := strictMono_nat_of_lt_succ hA
  refine ⟨fun h => ⟨A p, le_rfl, Nat.le_add_right _ _, p, rfl, h⟩, ?_⟩
  rintro σ h1 h2 ⟨q, rfl, hq⟩
  have h3 := hm.le_iff_le.1 h1
  have h4 := hm.lt_iff_lt.1 h2
  have h5 : q = p := by omega
  subst h5
  exact ⟨hq, Or.inl (Nat.le_add_right _ _)⟩

/-- Neurons of the synchronizer: four for each neuron, a ring, and two inhibitors. -/
inductive Node (V : Type*) (L : ℕ)
  | gate (v : V)
  | store (v : V)
  | val (v : V)
  | neg (v : V)
  | ring (i : Fin (16 * L))
  | clrA
  | clrC

/-- A network: weights, thresholds, neurons that fire in round `0`, the inhibitory neurons, and the inputs. -/
structure Net (V : Type*) where
  w : V → V → ℝ
  b : V → ℝ
  S : Finset V
  inh : V → Prop
  /-- The input neurons. -/
  I : V → Prop
  /-- The rounds in which an input fires in the network with all latencies `1`. -/
  x : ℕ → V → Prop
  /-- The rounds in which an input fires in the synchronizer. -/
  e : ℕ → V → Prop

universe u

variable {V : Type*} [Fintype V] {L : ℕ}

def nodeEquiv : Node V L ≃ (V ⊕ V ⊕ V ⊕ V ⊕ Fin (16 * L) ⊕ Bool) where
  toFun
    | .gate v => .inl v
    | .store v => .inr (.inl v)
    | .val v => .inr (.inr (.inl v))
    | .neg v => .inr (.inr (.inr (.inl v)))
    | .ring i => .inr (.inr (.inr (.inr (.inl i))))
    | .clrA => .inr (.inr (.inr (.inr (.inr true))))
    | .clrC => .inr (.inr (.inr (.inr (.inr false))))
  invFun
    | .inl v => .gate v
    | .inr (.inl v) => .store v
    | .inr (.inr (.inl v)) => .val v
    | .inr (.inr (.inr (.inl v))) => .neg v
    | .inr (.inr (.inr (.inr (.inl i)))) => .ring i
    | .inr (.inr (.inr (.inr (.inr true)))) => .clrA
    | .inr (.inr (.inr (.inr (.inr false)))) => .clrC
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | v | v | v | i | (_ | _) <;> rfl

instance : Fintype (Node V L) := Fintype.ofEquiv _ nodeEquiv.symm

theorem card_node : Fintype.card (Node V L) = 4 * Fintype.card V + 16 * L + 2 := by
  rw [Fintype.card_congr (nodeEquiv (V := V) (L := L))]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

theorem sum_node (f : Node V L → ℝ) :
    ∑ x, f x = ∑ v, f (.gate v) + (∑ v, f (.store v) + (∑ v, f (.val v) + (∑ v, f (.neg v) +
      (∑ i, f (.ring i) + (f .clrA + f .clrC))))) := by
  rw [← Equiv.sum_comp (nodeEquiv (V := V) (L := L)).symm f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

/-- Weight of the edge from tap `0` to `v`. -/
def big (N : Net V) (v : V) : ℝ := 1 + ∑ u, |N.w u v|

/-- Weights of the synchronizer. -/
def wt (N : Net V) (x y : Node V L) : ℝ :=
  match y with
  | .gate v => (match x with
    | .val u => if N.inh u then 0 else N.w u v
    | .neg u => if N.inh u then N.w u v else 0
    | .ring i => if i.1 = 0 then big N v else 0
    | _ => 0)
  | .store v => (match x with
    | .gate u => if u = v then 1 else 0
    | .store u => if u = v then 1 else 0
    | .clrC => -2
    | _ => 0)
  | .val v => (match x with
    | .store u => if u = v then 1 else 0
    | .val u => if u = v then 2 else 0
    | .ring i => if i.1 = 8 * L then 1 else 0
    | .clrA => -4
    | _ => 0)
  | .neg v => (match x with
    | .val u => if u = v then 1 else 0
    | _ => 0)
  | .ring j => (match x with
    | .ring i => if i.1 = (j.1 + 16 * L - 1) % (16 * L) then 1 else 0
    | _ => 0)
  | .clrA => (match x with
    | .ring i => if i.1 = 4 * L then 1 else 0
    | _ => 0)
  | .clrC => (match x with
    | .ring i => if i.1 = 12 * L then 1 else 0
    | _ => 0)

/-- Thresholds of the synchronizer. -/
def thr (N : Net V) : Node V L → ℝ
  | .gate v => N.b v + big N v
  | .val _ => 2
  | _ => 1

/-- Neurons of the synchronizer that fire in round `0`: ring gate `1` and the neurons that fire in round `0` of the network. -/
def startP (N : Net V) : Node V L → Prop
  | .gate v => v ∈ N.S
  | .ring i => i.1 = 1
  | _ => False

/-- Inhibitory neurons of the synchronizer. -/
def inhP : Node V L → Prop
  | .neg _ => True
  | .clrA => True
  | .clrC => True
  | _ => False

/-- Inputs of the synchronizer: the inputs of the network. -/
def inP (N : Net V) (y : Node V L) : Prop := ∃ v, N.I v ∧ Node.gate v = y

/-- Rounds in which the inputs of the synchronizer fire. -/
def inE (N : Net V) (τ : ℕ) (y : Node V L) : Prop := ∃ v, N.e τ v ∧ Node.gate v = y

/-- Firing in the synchronizer. -/
def F (N : Net V) (l : Node V L → Node V L → ℕ) (τ : ℕ) (x : Node V L) : Prop :=
  FiresE (wt N) (thr N) (univ.filter (startP N)) (inP N) (inE N) l τ x

theorem inP_gate (N : Net V) (v : V) : inP N (Node.gate v : Node V L) ↔ N.I v := by
  constructor
  · rintro ⟨u, hu, h⟩
    injection h with h
    exact h ▸ hu
  · exact fun h => ⟨v, h, rfl⟩

theorem F_input {N : Net V} (l : Node V L → Node V L → ℕ) {v : V} (hv : N.I v) (τ : ℕ) :
    F N l τ (.gate v) ↔ N.e τ v := by
  rw [F, firesE_input _ _ _ _ _ _ ((inP_gate N v).2 hv)]
  constructor
  · rintro ⟨u, hu, h⟩
    injection h with h
    exact h ▸ hu
  · exact fun h => ⟨v, h, rfl⟩

/-- A spike of `x` reaches `y` in round `τ`. -/
def Arr (N : Net V) (l : Node V L → Node V L → ℕ) (τ : ℕ) (x y : Node V L) : Prop :=
  lat l x y ≤ τ ∧ F N l (τ - lat l x y) x

variable {N : Net V} {l : Node V L → Node V L → ℕ}

theorem lat_pos {W : Type*} {l : W → W → ℕ} (h1 : ∀ x y, 1 ≤ l x y) (x y : W) : 1 ≤ lat l x y := by
  unfold lat
  split_ifs
  · exact le_rfl
  · exact h1 x y

theorem lat_le {W : Type*} {l : W → W → ℕ} (hL : 0 < L) (h2 : ∀ x y, l x y ≤ L) (x y : W) : lat l x y ≤ L := by
  unfold lat
  split_ifs
  · exact hL
  · exact h2 x y

theorem F_zero (x : Node V L) (hx : ¬ inP N x) : F N l 0 x ↔ startP N x := by
  rw [F, firesE_zero _ _ _ _ _ _ hx, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem F_succ (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) (y : Node V L) (hy : ¬ inP N y) :
    F N l (τ + 1) y ↔ thr N y ≤ ∑ x, if Arr N l (τ + 1) x y then wt N x y else 0 := by
  rw [F, firesE_succ _ _ _ _ _ _ hy]
  have e : (∑ u, if 1 ≤ lat l u y ∧ lat l u y ≤ τ + 1 ∧ FiresE (wt N) (thr N) (univ.filter (startP N)) (inP N) (inE N) l
      (τ + 1 - lat l u y) u then wt N u y else 0) = ∑ x, if Arr N l (τ + 1) x y then wt N x y else 0 :=
    Finset.sum_congr rfl (fun x _ => if_congr
      ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨lat_pos h1 x y, h.1, h.2⟩⟩ rfl rfl)
  rw [e]

theorem sum_one (P : V → Prop) (v : V) (c : ℝ) :
    (∑ a, if P a then (if a = v then c else 0) else 0) = if P v then c else 0 := by
  rw [Finset.sum_eq_single v]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (mem_univ v) h

theorem sum_fin {m : ℕ} (P : Fin m → Prop) (k : ℕ) (hk : k < m) (c : ℝ) :
    (∑ i, if P i then (if i.1 = k then c else 0) else 0) = if P ⟨k, hk⟩ then c else 0 := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro a _ ha
    have : a.1 ≠ k := fun h => ha (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (mem_univ _) h

theorem one_le_ite (P : Prop) : (1 : ℝ) ≤ (if P then 1 else 0) ↔ P := by
  by_cases h : P <;> simp [h]

theorem arr_self (τ : ℕ) (x : Node V L) : Arr N l (τ + 1) x x ↔ F N l τ x := by
  simp [Arr, lat]

/-! ### The rule of each gate -/

/-- Ring gate `k`, counted modulo `16 L`. -/
def rg (hL : 0 < L) (k : ℕ) : Node V L := .ring ⟨k % (16 * L), Nat.mod_lt _ (by omega)⟩

theorem rg_lt (hL : 0 < L) {k : ℕ} (h : k < 16 * L) : (rg hL k : Node V L) = .ring ⟨k, h⟩ := by
  simp only [rg, Nat.mod_eq_of_lt h]

theorem rg_congr (hL : 0 < L) {j k : ℕ} (h : j % (16 * L) = k % (16 * L)) : (rg hL j : Node V L) = rg hL k := by
  simp only [rg, h]

theorem pred_mod {M : ℕ} (hM : 0 < M) (a : ℕ) : ((a + 1) % M + M - 1) % M = a % M := by
  rw [Nat.add_sub_assoc hM, Nat.mod_add_mod, show a + 1 + (M - 1) = a + M by omega, Nat.add_mod_right]

theorem ring_rule (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (τ k : ℕ) :
    F N l (τ + 1) (rg hL (k + 1)) ↔ Arr N l (τ + 1) (rg hL k) (rg hL (k + 1)) := by
  have e : (((k + 1) % (16 * L) + 16 * L - 1) % (16 * L)) = k % (16 * L) := pred_mod (by omega) k
  have hk : k % (16 * L) < 16 * L := Nat.mod_lt _ (by omega)
  have hk' : (k + 1) % (16 * L) < 16 * L := Nat.mod_lt _ (by omega)
  change F N l (τ + 1) (.ring ⟨(k + 1) % (16 * L), hk'⟩) ↔
    Arr N l (τ + 1) (.ring ⟨k % (16 * L), hk⟩) (.ring ⟨(k + 1) % (16 * L), hk'⟩)
  rw [F_succ h1 _ _ (by simp [inP]), sum_node]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero, e]
  rw [sum_fin (fun i => Arr N l (τ + 1) (.ring i) _) _ hk, one_le_ite]

theorem clrA_rule (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) :
    F N l (τ + 1) .clrA ↔ Arr N l (τ + 1) (rg hL (4 * L)) .clrA := by
  rw [F_succ h1 _ _ (by simp [inP]), sum_node, rg_lt hL (by omega : 4 * L < 16 * L)]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_fin (fun i => Arr N l (τ + 1) (.ring i) _) _ (by omega), one_le_ite]

theorem clrC_rule (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) :
    F N l (τ + 1) .clrC ↔ Arr N l (τ + 1) (rg hL (12 * L)) .clrC := by
  rw [F_succ h1 _ _ (by simp [inP]), sum_node, rg_lt hL (by omega : 12 * L < 16 * L)]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_fin (fun i => Arr N l (τ + 1) (.ring i) _) _ (by omega), one_le_ite]

theorem neg_rule (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) (v : V) :
    F N l (τ + 1) (.neg v) ↔ Arr N l (τ + 1) (.val v) (.neg v) := by
  rw [F_succ h1 _ _ (by simp [inP]), sum_node]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_one (fun a => Arr N l (τ + 1) (.val a) _), one_le_ite]

theorem store_rule (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) (v : V) :
    F N l (τ + 1) (.store v) ↔ (1 : ℝ) ≤ (if Arr N l (τ + 1) (.gate v) (.store v) then 1 else 0) +
      ((if F N l τ (.store v) then 1 else 0) + (if Arr N l (τ + 1) .clrC (.store v) then -2 else 0)) := by
  rw [F_succ h1 _ _ (by simp [inP]), sum_node]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_one (fun a => Arr N l (τ + 1) (.gate a) _), sum_one (fun a => Arr N l (τ + 1) (.store a) _)]
  simp only [arr_self]

theorem val_rule (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) (v : V) :
    F N l (τ + 1) (.val v) ↔ (2 : ℝ) ≤ (if Arr N l (τ + 1) (.store v) (.val v) then 1 else 0) +
      ((if F N l τ (.val v) then 2 else 0) + ((if Arr N l (τ + 1) (rg hL (8 * L)) (.val v) then 1 else 0) +
        (if Arr N l (τ + 1) .clrA (.val v) then -4 else 0))) := by
  rw [F_succ h1 _ _ (by simp [inP]), sum_node, rg_lt hL (by omega : 8 * L < 16 * L)]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_one (fun a => Arr N l (τ + 1) (.store a) _), sum_one (fun a => Arr N l (τ + 1) (.val a) _),
    sum_fin (fun i => Arr N l (τ + 1) (.ring i) _) _ (by omega)]
  simp only [arr_self]

/-- The gate that represents `u`: `neg u` if `u` is inhibitory, `val u` otherwise. -/
def rp (N : Net V) (u : V) : Node V L := if N.inh u then .neg u else .val u

theorem gate_rule (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (τ : ℕ) (v : V) (hi : ¬ N.I v) :
    F N l (τ + 1) (.gate v) ↔ N.b v + big N v ≤
      (∑ u, if Arr N l (τ + 1) (rp N u) (.gate v) then N.w u v else 0) +
        (if Arr N l (τ + 1) (rg hL 0) (.gate v) then big N v else 0) := by
  rw [F_succ h1 _ _ (fun h => hi ((inP_gate N v).1 h)), sum_node, rg_lt hL (by omega : 0 < 16 * L)]
  simp only [wt, thr, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [sum_fin (fun i => Arr N l (τ + 1) (.ring i) _) _ (by omega), ← add_assoc, ← Finset.sum_add_distrib]
  have e : ∀ u, ((if Arr N l (τ + 1) (.val u) (.gate v) then (if N.inh u then 0 else N.w u v) else 0) +
      (if Arr N l (τ + 1) (.neg u) (.gate v) then (if N.inh u then N.w u v else 0) else 0)) =
      if Arr N l (τ + 1) (rp N u) (.gate v) then N.w u v else 0 := by
    intro u
    by_cases h : N.inh u <;> simp [rp, h]
  rw [Finset.sum_congr rfl (fun u _ => e u)]

theorem store_on (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V} (hc : ¬ Arr N l (τ + 1) .clrC (.store v))
    (h : F N l τ (.store v)) : F N l (τ + 1) (.store v) := by
  rw [store_rule h1, if_pos h, if_neg hc]
  split_ifs <;> norm_num

theorem store_sub (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V} (hg : ¬ Arr N l (τ + 1) (.gate v) (.store v))
    (h : F N l (τ + 1) (.store v)) : F N l τ (.store v) := by
  by_contra hn
  rw [store_rule h1, if_neg hg, if_neg hn] at h
  split_ifs at h <;> norm_num at h

theorem store_set (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V} (hg : Arr N l (τ + 1) (.gate v) (.store v))
    (hc : ¬ Arr N l (τ + 1) .clrC (.store v)) : F N l (τ + 1) (.store v) := by
  rw [store_rule h1, if_pos hg, if_neg hc]
  split_ifs <;> norm_num

theorem store_clear (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V} (hg : ¬ Arr N l (τ + 1) (.gate v) (.store v))
    (hc : Arr N l (τ + 1) .clrC (.store v)) : ¬ F N l (τ + 1) (.store v) := by
  rw [store_rule h1, if_neg hg, if_pos hc]
  split_ifs <;> norm_num

theorem val_keep (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V}
    (hp : ¬ Arr N l (τ + 1) (rg hL (8 * L)) (.val v)) (ha : ¬ Arr N l (τ + 1) .clrA (.val v)) :
    F N l (τ + 1) (.val v) ↔ F N l τ (.val v) := by
  rw [val_rule hL h1, if_neg hp, if_neg ha]
  by_cases h : F N l τ (.val v)
  · simp only [h, if_true, iff_true]
    split_ifs <;> norm_num
  · simp only [h, if_false, iff_false]
    split_ifs <;> norm_num

theorem val_clear (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V}
    (hp : ¬ Arr N l (τ + 1) (rg hL (8 * L)) (.val v)) (ha : Arr N l (τ + 1) .clrA (.val v)) :
    ¬ F N l (τ + 1) (.val v) := by
  rw [val_rule hL h1, if_neg hp, if_pos ha]
  split_ifs <;> norm_num

theorem val_copy (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V}
    (hp : Arr N l (τ + 1) (rg hL (8 * L)) (.val v)) (ha : ¬ Arr N l (τ + 1) .clrA (.val v))
    (hv : ¬ F N l τ (.val v)) : F N l (τ + 1) (.val v) ↔ Arr N l (τ + 1) (.store v) (.val v) := by
  rw [val_rule hL h1, if_pos hp, if_neg ha, if_neg hv]
  by_cases h : Arr N l (τ + 1) (.store v) (.val v)
  · simp only [h, if_true, iff_true]
    norm_num
  · simp only [h, if_false, iff_false]
    norm_num

theorem sum_lt_big (P : V → Prop) (v : V) : (∑ u, if P u then N.w u v else 0) < big N v := by
  have : (∑ u, if P u then N.w u v else 0) ≤ ∑ u, |N.w u v| := by
    apply Finset.sum_le_sum
    intro u _
    split_ifs
    · exact le_abs_self _
    · exact abs_nonneg _
  unfold big
  linarith

theorem gate_needs (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (hb : ∀ v, 0 ≤ N.b v) {τ : ℕ} {v : V}
    (hi : ¬ N.I v) (h : F N l (τ + 1) (.gate v)) : Arr N l (τ + 1) (rg hL 0) (.gate v) := by
  by_contra hn
  rw [gate_rule hL h1 _ _ hi, if_neg hn, add_zero] at h
  have h3 := sum_lt_big (N := N) (fun u => Arr N l (τ + 1) (rp N u) (.gate v)) v
  have h4 := hb v
  linarith

theorem gate_comp (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) {τ : ℕ} {v : V} (hi : ¬ N.I v)
    (h : Arr N l (τ + 1) (rg hL 0) (.gate v)) :
    F N l (τ + 1) (.gate v) ↔ N.b v ≤ ∑ u, if Arr N l (τ + 1) (rp N u) (.gate v) then N.w u v else 0 := by
  rw [gate_rule hL h1 _ _ hi, if_pos h, add_le_add_iff_right]

/-! ### The spike on the ring -/

/-- Round in which the spike on the ring makes its `k`-th step. -/
def tm (hL : 0 < L) (l : Node V L → Node V L → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => tm hL l k + lat l (rg hL (k + 1)) (rg hL (k + 2))

theorem tm_add (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (a d : ℕ) :
    tm hL l a + d ≤ tm hL l (a + d) ∧ tm hL l (a + d) ≤ tm hL l a + L * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : tm hL l (a + (d + 1)) = tm hL l (a + d) + lat l (rg hL (a + d + 1)) (rg hL (a + d + 2)) := rfl
    have h3 := lat_pos h1 (rg hL (a + d + 1)) (rg hL (a + d + 2))
    have h4 := lat_le hL h2 (rg hL (a + d + 1)) (rg hL (a + d + 2))
    have h5 : L * (d + 1) = L * d + L := Nat.mul_succ L d
    omega

theorem tm_le (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) {a c : ℕ} (h : a ≤ c) :
    tm hL l a + (c - a) ≤ tm hL l c ∧ tm hL l c ≤ tm hL l a + L * (c - a) := by
  have := tm_add hL h1 h2 a (c - a)
  rwa [Nat.add_sub_cancel' h] at this

theorem ring_fires (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) :
    ∀ τ j, F N l τ (rg hL j) ↔ ∃ k, tm hL l k = τ ∧ (k + 1) % (16 * L) = j % (16 * L) := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro j
    cases τ with
    | zero =>
      rw [F_zero _ (by simp [inP, rg])]
      have e1 : 1 % (16 * L) = 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · intro h
        exact ⟨0, rfl, by rw [zero_add, e1]; exact h.symm⟩
      · rintro ⟨k, hk, hj⟩
        have h3 := (tm_add hL h1 h2 0 k).1
        rw [zero_add, hk] at h3
        have h4 : k = 0 := by omega
        subst h4
        rw [zero_add, e1] at hj
        exact hj.symm
    | succ τ =>
      have e : (rg hL j : Node V L) = rg hL (j + 16 * L - 1 + 1) :=
        rg_congr hL (by rw [show j + 16 * L - 1 + 1 = j + 16 * L by omega, Nat.add_mod_right])
      have e' : j % (16 * L) = (j + 16 * L - 1 + 1) % (16 * L) := by
        rw [show j + 16 * L - 1 + 1 = j + 16 * L by omega, Nat.add_mod_right]
      rw [e, e']
      generalize j + 16 * L - 1 = i
      rw [ring_rule hL h1]
      have h3 := lat_pos h1 (rg hL i) (rg hL (i + 1))
      constructor
      · rintro ⟨h4, h5⟩
        obtain ⟨k, hk, hki⟩ := (ih _ (by omega) i).1 h5
        have hki' : (k + 1 + 1) % (16 * L) = (i + 1) % (16 * L) := Nat.ModEq.add_right 1 hki
        refine ⟨k + 1, ?_, hki'⟩
        have e2 : tm hL l (k + 1) = tm hL l k + lat l (rg hL (k + 1)) (rg hL (k + 1 + 1)) := rfl
        rw [e2, rg_congr hL hki, rg_congr hL hki']
        omega
      · rintro ⟨k, hk, hki⟩
        cases k with
        | zero => simp [tm] at hk
        | succ k =>
          have hki' : (k + 1) % (16 * L) = i % (16 * L) := Nat.ModEq.add_right_cancel' 1 hki
          have e2 : tm hL l (k + 1) = tm hL l k + lat l (rg hL (k + 1)) (rg hL (k + 1 + 1)) := rfl
          rw [e2, rg_congr hL hki, rg_congr hL hki'] at hk
          exact ⟨by omega, (ih _ (by omega) i).2 ⟨k, by omega, hki'⟩⟩

/-- Round in which the spike reaches ring gate `c` in phase `p`; phase `0` begins in round `0`. -/
def tap (hL : 0 < L) (l : Node V L → Node V L → ℕ) (c p : ℕ) : ℕ := tm hL l (16 * L * p + c - 1)

theorem tap_fires (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) {c : ℕ} (hc : c < 16 * L) (τ : ℕ) :
    F N l τ (rg hL c) ↔ ∃ q, 1 ≤ 16 * L * q + c ∧ τ = tap hL l c q := by
  rw [ring_fires hL h1 h2]
  constructor
  · rintro ⟨k, hk, hkc⟩
    rw [Nat.mod_eq_of_lt hc] at hkc
    have h3 := Nat.div_add_mod (k + 1) (16 * L)
    rw [hkc] at h3
    refine ⟨(k + 1) / (16 * L), by omega, ?_⟩
    rw [tap, h3, Nat.add_sub_cancel, hk]
  · rintro ⟨q, hq, hτ⟩
    refine ⟨16 * L * q + c - 1, hτ.symm, ?_⟩
    rw [Nat.sub_add_cancel hq, Nat.mul_add_mod]

/-- The schedule of one phase. -/
theorem sched (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (p : ℕ) :
    tap hL l 0 p + 4 * L ≤ tap hL l (4 * L) p + 1 ∧ tap hL l (4 * L) p + 4 * L ≤ tap hL l (8 * L) p ∧
    tap hL l (8 * L) p + 4 * L ≤ tap hL l (12 * L) p ∧ tap hL l (12 * L) p + 4 * L ≤ tap hL l 0 (p + 1) ∧
    tap hL l 0 (p + 1) ≤ tap hL l 0 p + 16 * L ^ 2 := by
  have e : 16 * L * (p + 1) = 16 * L * p + 16 * L := Nat.mul_succ _ _
  unfold tap
  rw [e]
  generalize 16 * L * p = a
  have k1 := (tm_le hL h1 h2 (show a + 0 - 1 ≤ a + 4 * L - 1 by omega)).1
  have k2 := (tm_le hL h1 h2 (show a + 4 * L - 1 ≤ a + 8 * L - 1 by omega)).1
  have k3 := (tm_le hL h1 h2 (show a + 8 * L - 1 ≤ a + 12 * L - 1 by omega)).1
  have k4 := (tm_le hL h1 h2 (show a + 12 * L - 1 ≤ a + 16 * L + 0 - 1 by omega)).1
  have k5 := (tm_le hL h1 h2 (show a + 0 - 1 ≤ a + 16 * L + 0 - 1 by omega)).2
  have k6 : L * (a + 16 * L + 0 - 1 - (a + 0 - 1)) ≤ L * (16 * L) := Nat.mul_le_mul_left L (by omega)
  have k7 : L * (16 * L) = 16 * L ^ 2 := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem tap_mono (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) {p q : ℕ} (h : p ≤ q) :
    tap hL l 0 p ≤ tap hL l 0 q := by
  have h3 : 16 * L * p ≤ 16 * L * q := Nat.mul_le_mul_left _ h
  have := (tm_le hL h1 h2 (show 16 * L * p + 0 - 1 ≤ 16 * L * q + 0 - 1 by omega)).1
  unfold tap
  omega

/-! ### Arrivals -/

theorem arr_tap (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) {c : ℕ} (hc : c < 16 * L) (hc0 : 0 < c)
    (τ : ℕ) (y : Node V L) :
    Arr N l τ (rg hL c) y ↔ ∃ q, τ = tap hL l c q + lat l (rg hL c) y := by
  rw [Arr, tap_fires hL h1 h2 hc]
  constructor
  · rintro ⟨h3, q, _, h4⟩
    exact ⟨q, by omega⟩
  · rintro ⟨q, h3⟩
    exact ⟨by omega, q, by omega, by omega⟩

theorem arr_clrA (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (τ : ℕ) (y : Node V L) :
    Arr N l τ .clrA y ↔ ∃ q, τ = tap hL l (4 * L) q + (lat l (rg hL (4 * L)) .clrA + lat l .clrA y) := by
  have h3 := lat_pos h1 (rg hL (4 * L)) .clrA
  have key : ∀ σ, F N l σ .clrA ↔ ∃ q, σ = tap hL l (4 * L) q + lat l (rg hL (4 * L)) .clrA := by
    intro σ
    cases σ with
    | zero =>
      rw [F_zero _ (by simp [inP])]
      exact ⟨fun h => h.elim, fun ⟨q, h⟩ => by omega⟩
    | succ σ => rw [clrA_rule hL h1, arr_tap hL h1 h2 (by omega) (by omega)]
  rw [Arr, key]
  constructor
  · rintro ⟨h4, q, h5⟩
    exact ⟨q, by omega⟩
  · rintro ⟨q, h4⟩
    exact ⟨by omega, q, by omega⟩

theorem arr_clrC (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (τ : ℕ) (y : Node V L) :
    Arr N l τ .clrC y ↔ ∃ q, τ = tap hL l (12 * L) q + (lat l (rg hL (12 * L)) .clrC + lat l .clrC y) := by
  have h3 := lat_pos h1 (rg hL (12 * L)) .clrC
  have key : ∀ σ, F N l σ .clrC ↔ ∃ q, σ = tap hL l (12 * L) q + lat l (rg hL (12 * L)) .clrC := by
    intro σ
    cases σ with
    | zero =>
      rw [F_zero _ (by simp [inP])]
      exact ⟨fun h => h.elim, fun ⟨q, h⟩ => by omega⟩
    | succ σ => rw [clrC_rule hL h1, arr_tap hL h1 h2 (by omega) (by omega)]
  rw [Arr, key]
  constructor
  · rintro ⟨h4, q, h5⟩
    exact ⟨q, by omega⟩
  · rintro ⟨q, h4⟩
    exact ⟨by omega, q, by omega⟩

/-- Offset in phase `p` of the only round in which `v` can fire. -/
def off (hL : 0 < L) (l : Node V L → Node V L → ℕ) (p : ℕ) (v : V) : ℕ :=
  if p = 0 then 0 else lat l (rg hL 0) (.gate v)

theorem off_le (hL : 0 < L) (h2 : ∀ x y, l x y ≤ L) (p : ℕ) (v : V) : off hL l p v ≤ L := by
  unfold off
  split_ifs
  · exact Nat.zero_le _
  · exact lat_le hL h2 _ _

theorem gate_times (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (hb : ∀ v, 0 ≤ N.b v) {τ : ℕ} {v : V}
    (hi : ¬ N.I v) (h : F N l τ (.gate v)) : ∃ q, τ = tap hL l 0 q + off hL l q v := by
  cases τ with
  | zero => exact ⟨0, by simp [tap, off, tm]⟩
  | succ τ =>
    obtain ⟨h3, h4⟩ := gate_needs hL h1 hb hi h
    obtain ⟨q, hq, h5⟩ := (tap_fires hL h1 h2 (by omega) _).1 h4
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
    refine ⟨q, ?_⟩
    rw [off, if_neg hq0]
    omega

theorem const_on {f : ℕ → Prop} {a c : ℕ} (h : a ≤ c) (hf : ∀ τ, a ≤ τ → τ < c → (f (τ + 1) ↔ f τ)) :
    f c ↔ f a := by
  induction c, h using Nat.le_induction with
  | base => exact Iff.rfl
  | succ c hc ih =>
    exact (hf c hc (Nat.lt_succ_self c)).trans (ih (fun τ h3 h4 => hf τ h3 (by omega)))

/-! ### One phase -/

/-- The given network, with all latencies `1`. -/
def X (N : Net V) (p : ℕ) (v : V) : Prop := FiresE N.w N.b N.S N.I N.x (fun _ _ => 1) p v

theorem X_succ (p : ℕ) {v : V} (hi : ¬ N.I v) : X N (p + 1) v ↔ N.b v ≤ ∑ u, if X N p u then N.w u v else 0 := by
  rw [X, firesE_succ _ _ _ _ _ _ hi]
  have e : (∑ u, if 1 ≤ lat (fun _ _ => 1) u v ∧ lat (fun _ _ => 1) u v ≤ p + 1 ∧
      FiresE N.w N.b N.S N.I N.x (fun _ _ => 1) (p + 1 - lat (fun _ _ => 1) u v) u then N.w u v else 0) =
      ∑ u, if X N p u then N.w u v else 0 := by
    refine Finset.sum_congr rfl (fun u _ => if_congr ?_ rfl rfl)
    simp [lat, X]
  rw [e]

/-- In phase `p` the neuron `v` shows its state in the given network. -/
def Good (N : Net V) (hL : 0 < L) (l : Node V L → Node V L → ℕ) (p : ℕ) (v : V) : Prop :=
  Follows (tap hL l 0) L (fun q => X N q v) (fun σ => F N l σ (.gate v)) p

section Phase

variable (hL : 0 < L) (h1 : ∀ x y, 1 ≤ l x y) (h2 : ∀ x y, l x y ≤ L) (hb : ∀ v, 0 ≤ N.b v)

include h1 h2 hb

/-- A spike of `v` that reaches its store in phase `p` comes from phase `p` or from the end of the phase before. -/
theorem arr_gate {p τ : ℕ} {v : V} (hG : Good N hL l p v) (hG' : ∀ q, q + 1 = p → Good N hL l q v)
    (h3 : tap hL l 0 p < τ) (h4 : τ ≤ tap hL l 0 (p + 1)) (h : Arr N l τ (.gate v) (.store v)) :
    X N p v ∧ (τ ≤ tap hL l 0 p + 2 * L ∨ X N (p + 1) v) := by
  obtain ⟨h5, h6⟩ := h
  have a2 := lat_le hL h2 (.gate v) (.store v)
  have a3 := lat_pos h1 (.gate v) (.store v)
  rcases Nat.lt_or_ge (τ - lat l (.gate v) (.store v)) (tap hL l 0 p) with h7 | h7
  · cases p with
    | zero =>
      have e : tap hL l 0 0 = 0 := by simp [tap, tm]
      omega
    | succ q =>
      have a4 := sched hL h1 h2 q
      obtain ⟨_, h8⟩ := (hG' q rfl).2 _ (by omega) h7 h6
      rcases h8 with h8 | h8
      · omega
      · exact ⟨h8, Or.inl (by omega)⟩
  · obtain ⟨h8, h9⟩ := hG.2 _ h7 (by omega) h6
    refine ⟨h8, ?_⟩
    rcases h9 with h9 | h9
    · exact Or.inl (by omega)
    · exact Or.inr h9

omit hb in
theorem arr_clrC_unique {p τ : ℕ} {v : V} (h3 : tap hL l 0 p < τ) (h4 : τ ≤ tap hL l 0 (p + 1))
    (h : Arr N l τ .clrC (.store v)) :
    τ = tap hL l (12 * L) p + (lat l (rg hL (12 * L)) .clrC + lat l .clrC (.store v)) := by
  obtain ⟨q, hq⟩ := (arr_clrC hL h1 h2 _ _).1 h
  have a1 := lat_le hL h2 (rg hL (12 * L)) .clrC
  have a2 := lat_le hL h2 .clrC (.store v)
  have a3 := lat_pos h1 .clrC (.store v)
  have a5 := sched hL h1 h2 q
  rcases lt_trichotomy q p with h7 | h7 | h7
  · have a4 := tap_mono hL h1 h2 (show q + 1 ≤ p from h7)
    omega
  · subst h7
    exact hq
  · have a4 := tap_mono hL h1 h2 (show p + 1 ≤ q from h7)
    omega

/-- The store holds the new value in the middle of the phase. If it is on when the next phase begins, the next value is on. -/
theorem store_phase {p : ℕ} {v : V} (hG : Good N hL l p v) (hG' : ∀ q, q + 1 = p → Good N hL l q v)
    (hm : F N l (tap hL l 0 p) (.store v) → X N p v) :
    (∀ τ, tap hL l 0 p + 2 * L ≤ τ → τ ≤ tap hL l (12 * L) p → (F N l τ (.store v) ↔ X N p v)) ∧
      (F N l (tap hL l 0 (p + 1)) (.store v) → X N (p + 1) v) := by
  have a2 := lat_le hL h2 (.gate v) (.store v)
  have a3 := lat_pos h1 (.gate v) (.store v)
  have a4 := lat_le hL h2 (rg hL (12 * L)) .clrC
  have a5 := lat_le hL h2 .clrC (.store v)
  have a6 := lat_pos h1 .clrC (.store v)
  have a7 := sched hL h1 h2 p
  have a8 := lat_pos h1 (rg hL (12 * L)) .clrC
  have ug := fun τ => arr_gate (N := N) hL h1 h2 hb (τ := τ) hG hG'
  have uc := fun τ => arr_clrC_unique (N := N) hL h1 h2 (p := p) (τ := τ) (v := v)
  have hr : Arr N l (tap hL l (12 * L) p + (lat l (rg hL (12 * L)) .clrC + lat l .clrC (.store v))) .clrC (.store v) :=
    (arr_clrC hL h1 h2 _ _).2 ⟨p, rfl⟩
  constructor
  · intro τ h3 h4
    by_cases hx : X N p v
    · obtain ⟨σ, h5, h6, h7⟩ := hG.1 hx
      have h8 : Arr N l (σ + lat l (.gate v) (.store v)) (.gate v) (.store v) :=
        ⟨Nat.le_add_left _ _, by rw [Nat.add_sub_cancel]; exact h7⟩
      obtain ⟨a, ha⟩ : ∃ a, a + 1 = σ + lat l (.gate v) (.store v) := ⟨σ + lat l (.gate v) (.store v) - 1, by omega⟩
      rw [← ha] at h8
      have key : ∀ ρ, a + 1 ≤ ρ → ρ ≤ tap hL l (12 * L) p → F N l ρ (.store v) := by
        intro ρ h9
        induction ρ, h9 using Nat.le_induction with
        | base => exact fun h10 => store_set h1 h8 (fun h => by have := uc _ (by omega) (by omega) h; omega)
        | succ ρ h9 ih =>
          exact fun h10 => store_on h1 (fun h => by have := uc _ (by omega) (by omega) h; omega) (ih (by omega))
      exact ⟨fun _ => hx, fun _ => key τ (by omega) h4⟩
    · have key : ∀ ρ, tap hL l 0 p ≤ ρ → ρ ≤ tap hL l (12 * L) p → ¬ F N l ρ (.store v) := by
        intro ρ h9
        induction ρ, h9 using Nat.le_induction with
        | base => exact fun _ h => hx (hm h)
        | succ ρ h9 ih =>
          exact fun h10 h => ih (by omega) (store_sub h1 (fun h' => hx (ug _ (by omega) (by omega) h').1) h)
      exact ⟨fun h => absurd h (key τ (by omega) h4), fun h => absurd h hx⟩
  · intro hend
    by_contra hx
    obtain ⟨r, hrdef⟩ : ∃ r, r + 1 = tap hL l (12 * L) p + (lat l (rg hL (12 * L)) .clrC + lat l .clrC (.store v)) :=
      ⟨tap hL l (12 * L) p + (lat l (rg hL (12 * L)) .clrC + lat l .clrC (.store v)) - 1, by omega⟩
    rw [← hrdef] at hr
    have ng : ∀ ρ, r ≤ ρ → ρ + 1 ≤ tap hL l 0 (p + 1) → ¬ Arr N l (ρ + 1) (.gate v) (.store v) := by
      intro ρ h3 h4 h
      rcases (ug _ (by omega) h4 h).2 with h5 | h5
      · omega
      · exact hx h5
    have key : ∀ ρ, r + 1 ≤ ρ → ρ ≤ tap hL l 0 (p + 1) → ¬ F N l ρ (.store v) := by
      intro ρ h9
      induction ρ, h9 using Nat.le_induction with
      | base => exact fun h10 => store_clear h1 (ng r le_rfl h10) hr
      | succ ρ h9 ih => exact fun h10 h => ih (by omega) (store_sub h1 (ng ρ (by omega) h10) h)
    exact key _ (by omega) le_rfl hend

omit hb in
/-- The value gate takes the new value after tap `8 L` and holds it until tap `4 L` of the next phase. -/
theorem val_phase {p : ℕ} {v : V}
    (hs : ∀ τ, tap hL l 0 p + 2 * L ≤ τ → τ ≤ tap hL l (12 * L) p → (F N l τ (.store v) ↔ X N p v)) :
    ∀ τ, tap hL l (8 * L) p + L ≤ τ → τ ≤ tap hL l (4 * L) (p + 1) + 1 → (F N l τ (.val v) ↔ X N p v) := by
  have a1 := lat_le hL h2 (rg hL (4 * L)) .clrA
  have a2 := lat_le hL h2 .clrA (.val v)
  have a3 := lat_pos h1 .clrA (.val v)
  have a4 := lat_pos h1 (rg hL (4 * L)) .clrA
  have a5 := lat_le hL h2 (rg hL (8 * L)) (.val v)
  have a6 := lat_pos h1 (rg hL (8 * L)) (.val v)
  have a7 := sched hL h1 h2 p
  have a8 := sched hL h1 h2 (p + 1)
  have a9 := lat_le hL h2 (.store v) (.val v)
  have a10 := lat_pos h1 (.store v) (.val v)
  have ua : ∀ τ, tap hL l 0 p < τ → τ ≤ tap hL l (4 * L) (p + 1) + 1 → Arr N l τ .clrA (.val v) →
      τ = tap hL l (4 * L) p + (lat l (rg hL (4 * L)) .clrA + lat l .clrA (.val v)) := by
    intro τ h3 h4 h
    obtain ⟨q, hq⟩ := (arr_clrA hL h1 h2 _ _).1 h
    have b1 := sched hL h1 h2 q
    rcases lt_trichotomy q p with h7 | h7 | h7
    · have b2 := tap_mono hL h1 h2 (show q + 1 ≤ p from h7)
      omega
    · subst h7
      exact hq
    · rcases Nat.lt_or_ge (p + 1) q with h8 | h8
      · have b2 := tap_mono hL h1 h2 (show p + 1 + 1 ≤ q from h8)
        omega
      · have : q = p + 1 := by omega
        subst this
        omega
  have up : ∀ τ, tap hL l 0 p < τ → τ ≤ tap hL l (4 * L) (p + 1) + 1 → Arr N l τ (rg hL (8 * L)) (.val v) →
      τ = tap hL l (8 * L) p + lat l (rg hL (8 * L)) (.val v) := by
    intro τ h3 h4 h
    obtain ⟨q, hq⟩ := (arr_tap hL h1 h2 (by omega) (by omega) _ _).1 h
    have b1 := sched hL h1 h2 q
    rcases lt_trichotomy q p with h7 | h7 | h7
    · have b2 := tap_mono hL h1 h2 (show q + 1 ≤ p from h7)
      omega
    · subst h7
      exact hq
    · rcases Nat.lt_or_ge (p + 1) q with h8 | h8
      · have b2 := tap_mono hL h1 h2 (show p + 1 + 1 ≤ q from h8)
        omega
      · have : q = p + 1 := by omega
        subst this
        omega
  have ha : Arr N l (tap hL l (4 * L) p + (lat l (rg hL (4 * L)) .clrA + lat l .clrA (.val v))) .clrA (.val v) :=
    (arr_clrA hL h1 h2 _ _).2 ⟨p, rfl⟩
  have hp : Arr N l (tap hL l (8 * L) p + lat l (rg hL (8 * L)) (.val v)) (rg hL (8 * L)) (.val v) :=
    (arr_tap hL h1 h2 (by omega) (by omega) _ _).2 ⟨p, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x + 1 = tap hL l (4 * L) p + (lat l (rg hL (4 * L)) .clrA + lat l .clrA (.val v)) :=
    ⟨tap hL l (4 * L) p + (lat l (rg hL (4 * L)) .clrA + lat l .clrA (.val v)) - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = tap hL l (8 * L) p + lat l (rg hL (8 * L)) (.val v) :=
    ⟨tap hL l (8 * L) p + lat l (rg hL (8 * L)) (.val v) - 1, by omega⟩
  rw [← hx] at ha
  rw [← hy] at hp
  have s1 : ¬ F N l (x + 1) (.val v) :=
    val_clear hL h1 (fun h => by have := up _ (by omega) (by omega) h; omega) ha
  have s2 : ¬ F N l y (.val v) := by
    rw [const_on (f := fun τ => F N l τ (.val v)) (show x + 1 ≤ y by omega)]
    · exact s1
    · intro σ h5 h6
      exact val_keep hL h1 (fun h => by have := up _ (by omega) (by omega) h; omega)
        (fun h => by have := ua _ (by omega) (by omega) h; omega)
  have s3 : F N l (y + 1) (.val v) ↔ X N p v := by
    rw [val_copy hL h1 hp (fun h => by have := ua _ (by omega) (by omega) h; omega) s2, Arr,
      hs _ (by omega) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  intro τ h3 h4
  rw [const_on (f := fun τ => F N l τ (.val v)) (show y + 1 ≤ τ by omega)]
  · exact s3
  · intro σ h5 h6
    exact val_keep hL h1 (fun h => by have := up _ (by omega) (by omega) h; omega)
      (fun h => by have := ua _ (by omega) (by omega) h; omega)

/-- A neuron that is not an input fires at most once in each phase. -/
theorem good_of_state {p : ℕ} {v : V} (hi : ¬ N.I v)
    (h : F N l (tap hL l 0 p + off hL l p v) (.gate v) ↔ X N p v) : Good N hL l p v := by
  have a1 := off_le hL h2 p v
  refine ⟨fun hx => ⟨_, by omega, by omega, h.2 hx⟩, ?_⟩
  intro σ h3 h4 h5
  obtain ⟨q, hq⟩ := gate_times (N := N) hL h1 h2 hb hi h5
  have a2 := off_le hL h2 q v
  have a3 := sched hL h1 h2 q
  have hqp : q = p := by
    rcases lt_trichotomy q p with h7 | h7 | h7
    · have := tap_mono hL h1 h2 (show q + 1 ≤ p from h7)
      omega
    · exact h7
    · have := tap_mono hL h1 h2 (show p + 1 ≤ q from h7)
      omega
  subst hqp
  subst hq
  exact ⟨h.1 h5, Or.inl (by omega)⟩

omit hb in
/-- One phase: the state of all neurons is computed from the state in the phase before. -/
theorem gate_step {p : ℕ} (hval : ∀ v τ, tap hL l (8 * L) p + L ≤ τ → τ ≤ tap hL l (4 * L) (p + 1) + 1 →
    (F N l τ (.val v) ↔ X N p v)) {v : V} (hi : ¬ N.I v) :
    F N l (tap hL l 0 (p + 1) + off hL l (p + 1) v) (.gate v) ↔ X N (p + 1) v := by
  have a1 := lat_pos h1 (rg hL 0) (.gate v)
  have a2 := lat_le hL h2 (rg hL 0) (.gate v)
  have a7 := sched hL h1 h2 p
  have a8 := sched hL h1 h2 (p + 1)
  rw [off, if_neg (Nat.succ_ne_zero p)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ + 1 = tap hL l 0 (p + 1) + lat l (rg hL 0) (.gate v) :=
    ⟨tap hL l 0 (p + 1) + lat l (rg hL 0) (.gate v) - 1, by omega⟩
  have hq : 1 ≤ 16 * L * (p + 1) + 0 := by
    have : 16 * L * (p + 1) = 16 * L * p + 16 * L := Nat.mul_succ _ _
    omega
  have h0 : Arr N l (τ + 1) (rg hL 0) (.gate v) :=
    ⟨by omega, (tap_fires hL h1 h2 (by omega) _).2 ⟨p + 1, hq, by omega⟩⟩
  rw [← hτ, gate_comp hL h1 hi h0, X_succ _ hi]
  have e : ∀ u, Arr N l (τ + 1) (rp N u) (.gate v) ↔ X N p u := by
    intro u
    have b1 := lat_pos h1 (rp N u) (.gate v)
    have b2 := lat_le hL h2 (rp N u) (.gate v)
    have key : ∀ σ, tap hL l (8 * L) p + 2 * L ≤ σ → σ ≤ tap hL l (4 * L) (p + 1) + 1 →
        (F N l σ (rp N u) ↔ X N p u) := by
      intro σ h3 h4
      by_cases hn : N.inh u
      · rw [rp, if_pos hn]
        have c1 := lat_pos h1 (.val u) (.neg u)
        have c2 := lat_le hL h2 (.val u) (.neg u)
        cases σ with
        | zero => omega
        | succ σ =>
          rw [neg_rule h1, Arr, hval u _ (by omega) (by omega)]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [rp, if_neg hn]
        exact hval u σ (by omega) h4
    rw [Arr, key _ (by omega) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [Finset.sum_congr rfl (fun u _ => if_congr (e u) rfl rfl)]

/-- In every phase each neuron shows its state in the given network, if the inputs do. -/
theorem phase_inv (hin : ∀ v, N.I v → ∀ p, Follows (tap hL l 0) L (fun q => N.x q v) (fun σ => N.e σ v) p) (p : ℕ) :
    (∀ q ≤ p, ∀ v, Good N hL l q v) ∧ ∀ v, F N l (tap hL l 0 p) (.store v) → X N p v := by
  have hinp : ∀ v, N.I v → ∀ q, Good N hL l q v := by
    intro v hv q
    have e1 : (fun q => X N q v) = fun q => N.x q v := funext fun q => propext (firesE_input _ _ _ _ _ _ hv q)
    have e2 : (fun σ => F N l σ (.gate v)) = fun σ => N.e σ v := funext fun σ => propext (F_input l hv σ)
    unfold Good
    rw [e1, e2]
    exact hin v hv q
  induction p with
  | zero =>
    have e : tap hL l 0 0 = 0 := by simp [tap, tm]
    constructor
    · intro q hq v
      obtain rfl : q = 0 := by omega
      by_cases hi : N.I v
      · exact hinp v hi 0
      · apply good_of_state hL h1 h2 hb hi
        rw [e, off, if_pos rfl, F_zero _ (fun h => hi ((inP_gate N v).1 h)), X, firesE_zero _ _ _ _ _ _ hi]
        exact Iff.rfl
    · intro v
      rw [e, F_zero _ (by simp [inP])]
      exact fun h => h.elim
  | succ p ih =>
    have hst := fun v => store_phase hL h1 h2 hb (ih.1 p le_rfl v) (fun q hq => ih.1 q (by omega) v) (ih.2 v)
    have hval := fun v => val_phase hL h1 h2 (hst v).1
    refine ⟨?_, fun v => (hst v).2⟩
    intro q hq v
    rcases Nat.lt_or_ge q (p + 1) with h3 | h3
    · exact ih.1 q (by omega) v
    · obtain rfl : q = p + 1 := by omega
      by_cases hi : N.I v
      · exact hinp v hi _
      · exact good_of_state hL h1 h2 hb hi (gate_step hL h1 h2 hval hi)

end Phase

/-- Every neuron is excitatory (outgoing weights `≥ 0`) or inhibitory (outgoing weights `≤ 0`). -/
def Signed {W : Type*} (w : W → W → ℝ) (inh : W → Prop) : Prop :=
  ∀ x y, (inh x → w x y ≤ 0) ∧ (¬ inh x → 0 ≤ w x y)

theorem signed_wt (h : Signed N.w N.inh) : Signed (wt N : Node V L → Node V L → ℝ) inhP := by
  have hbig : ∀ v, 0 ≤ big N v := fun v => by
    have : 0 ≤ ∑ u, |N.w u v| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    unfold big
    linarith
  intro x y
  constructor
  · intro hx
    cases x <;> first | exact hx.elim | skip
    all_goals cases y <;> simp only [wt] <;> try norm_num
    split_ifs with hi
    · exact (h _ _).1 hi
    · exact le_rfl
  · intro hx
    cases x <;> first | exact absurd trivial hx | skip
    all_goals cases y <;> simp only [wt] <;> try exact le_rfl
    all_goals split_ifs with hi <;> first | exact le_rfl | exact zero_le_one | exact zero_le_two | exact hbig _ | exact (h _ _).2 hi

theorem card_start (hL : 1 ≤ L) (N : Net V) : (univ.filter (startP N : Node V L → Prop)).card = N.S.card + 1 := by
  have e : univ.filter (startP N : Node V L → Prop) =
      insert (.ring ⟨1, by omega⟩) (N.S.map ⟨Node.gate, fun a c h => by injection h⟩) := by
    ext y
    rw [mem_filter, mem_insert, mem_map]
    cases y with
    | gate v =>
      constructor
      · exact fun h => Or.inr ⟨v, h.2, rfl⟩
      · rintro (h | ⟨u, hu, h⟩)
        · cases h
        · have h' : (Node.gate u : Node V L) = Node.gate v := h
          injection h' with h'
          exact ⟨mem_univ _, h' ▸ hu⟩
    | ring i =>
      constructor
      · exact fun h => Or.inl (congrArg Node.ring (Fin.ext h.2))
      · rintro (h | ⟨u, _, h⟩)
        · injection h with h
          exact ⟨mem_univ _, congrArg Fin.val h⟩
        · cases h
    | _ =>
      constructor
      · exact fun h => h.2.elim
      · rintro (h | ⟨u, _, h⟩) <;> cases h
  rw [e, card_insert_of_notMem (by simp), card_map]

/-- **Synchronizer.** For every network with nonnegative thresholds and every `L ≥ 1` there is a network with `4 n + 16 L + 2`
neurons that contains the given neurons. For all latencies in `{1, ..., L}` there are phases, beginning in the rounds
`A 0 = 0 < A 1 < ...`, at least `16 L - 1` and at most `16 L ^ 2` rounds long, such that the following holds for all values `x` of the inputs and
all rounds `e` in which the inputs fire according to `Follows`. A neuron `v` fires in phase `p` if and only if it fires in round `p` of the given
network with all latencies `1`, and if `v` is not an input, it fires only in the first `L + 1` rounds of a phase. If every given neuron is excitatory
or inhibitory, so is every neuron of the new network. -/
theorem synchronizer_inputs {V : Type u} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v)
    (inh I : V → Prop) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (V' : Type u) (_ : Fintype V') (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (inh' : V' → Prop) (g : V ↪ V'),
      Fintype.card V' = 4 * Fintype.card V + 16 * L + 2 ∧ S'.card = S.card + 1 ∧ (∀ x, 0 ≤ b' x) ∧
      (Signed w inh → Signed w' inh') ∧
      ∀ l : V' → V' → ℕ, (∀ x y, 1 ≤ l x y ∧ l x y ≤ L) →
        ∃ A : ℕ → ℕ, A 0 = 0 ∧ (∀ p, A p + 16 * L ≤ A (p + 1) + 1 ∧ A (p + 1) ≤ A p + 16 * L ^ 2) ∧
          ∀ x e : ℕ → V → Prop, (∀ v, I v → ∀ p, Follows A L (fun q => x q v) (fun σ => e σ v) p) →
            (∀ τ v, ¬ I v → FiresE w' b' S' (fun y => ∃ v, I v ∧ g v = y) (fun τ y => ∃ v, e τ v ∧ g v = y) l τ (g v) →
              ∃ p, A p ≤ τ ∧ τ ≤ A p + L) ∧
            ∀ p v, (∃ τ, A p ≤ τ ∧ τ < A (p + 1) ∧
              FiresE w' b' S' (fun y => ∃ v, I v ∧ g v = y) (fun τ y => ∃ v, e τ v ∧ g v = y) l τ (g v)) ↔
                FiresE w b S I x (fun _ _ => 1) p v := by
  let N₀ : Net V := ⟨w, b, S, inh, I, fun _ _ => False, fun _ _ => False⟩
  refine ⟨Node V L, inferInstance, wt N₀, thr N₀, univ.filter (startP N₀), inhP,
    ⟨Node.gate, fun a c h => by injection h⟩, card_node, card_start hL N₀, ?_, fun h => signed_wt (N := N₀) h, ?_⟩
  · intro x
    cases x <;> simp only [thr] <;> try norm_num
    rename_i v
    have h3 : 0 ≤ ∑ u, |N₀.w u v| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h4 : 0 ≤ N₀.b v := hb v
    unfold big
    linarith
  · intro l hl
    have h1 := fun x y => (hl x y).1
    have h2 := fun x y => (hl x y).2
    refine ⟨tap hL l 0, by simp [tap, tm], fun p => ?_, fun x e hin => ?_⟩
    · have := sched hL h1 h2 p
      exact ⟨by omega, this.2.2.2.2⟩
    · let N : Net V := ⟨w, b, S, inh, I, x, e⟩
      have hb' : ∀ v, 0 ≤ N.b v := hb
      constructor
      · intro τ v hi h
        obtain ⟨q, hq⟩ := gate_times (N := N) hL h1 h2 hb' hi h
        have := off_le hL h2 q v
        exact ⟨q, by omega, by omega⟩
      · intro p v
        have hG : Good N hL l p v := (phase_inv (N := N) hL h1 h2 hb' hin p).1 p le_rfl v
        have a2 := sched hL h1 h2 p
        constructor
        · rintro ⟨τ, h3, h4, h⟩
          exact (hG.2 τ h3 h4 h).1
        · intro h
          obtain ⟨σ, h3, h4, h5⟩ := hG.1 h
          exact ⟨σ, h3, by omega, h5⟩

/-- **Synchronizer, without inputs.** -/
theorem synchronizer {V : Type u} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v)
    (inh : V → Prop) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (V' : Type u) (_ : Fintype V') (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (inh' : V' → Prop) (g : V ↪ V'),
      Fintype.card V' = 4 * Fintype.card V + 16 * L + 2 ∧ S'.card = S.card + 1 ∧ (∀ x, 0 ≤ b' x) ∧
      (Signed w inh → Signed w' inh') ∧
      ∀ l : V' → V' → ℕ, (∀ x y, 1 ≤ l x y ∧ l x y ≤ L) →
        ∃ A : ℕ → ℕ, A 0 = 0 ∧ (∀ p, A p + 16 * L ≤ A (p + 1) + 1 ∧ A (p + 1) ≤ A p + 16 * L ^ 2) ∧
          (∀ τ v, Fires w' b' S' l τ (g v) → ∃ p, A p ≤ τ ∧ τ ≤ A p + L) ∧
          ∀ p v, (∃ τ, A p ≤ τ ∧ τ < A (p + 1) ∧ Fires w' b' S' l τ (g v)) ↔ Fires w b S (fun _ _ => 1) p v := by
  obtain ⟨V', i, w', b', S', inh', g, hc, hs, hb', hsg, h⟩ := synchronizer_inputs w b S hb inh (fun _ => False) hL
  refine ⟨V', i, w', b', S', inh', g, hc, hs, hb', hsg, fun l hl => ?_⟩
  obtain ⟨A, h0, hA, hx⟩ := h l hl
  obtain ⟨h3, h4⟩ := hx (fun _ _ => False) (fun _ _ => False) (fun _ hv => hv.elim)
  have e : ∀ τ y, FiresE w' b' S' (fun y => ∃ v, False ∧ g v = y) (fun _ y => ∃ v, False ∧ g v = y) l τ y ↔
      Fires w' b' S' l τ y := firesE_none _ _ _ _ _ _ (fun _ ⟨_, hv, _⟩ => hv)
  have e' : ∀ p v, FiresE w b S (fun _ => False) (fun _ _ => False) (fun _ _ => 1) p v ↔
      Fires w b S (fun _ _ => 1) p v := firesE_none _ _ _ _ _ _ (fun _ hv => hv)
  refine ⟨A, h0, hA, fun τ v hf => h3 τ v (fun hv => hv) ((e τ (g v)).2 hf), fun p v => ?_⟩
  rw [← e', ← h4]
  exact exists_congr fun τ => and_congr_right fun _ => and_congr_right fun _ => (e τ (g v)).symm

/-! ### An instance: two neurons that fire in turn -/

/-- Two neurons, each excited by the other one. -/
def blinkW (u v : Bool) : ℝ := if u = v then 0 else 1

theorem blink (p : ℕ) (v : Bool) :
    Fires blinkW (fun _ => 1) {true} (fun _ _ => 1) p v ↔ (v = true ↔ Even p) := by
  induction p generalizing v with
  | zero => rw [fires_zero]; simp
  | succ p ih =>
    have e : ∀ u v : Bool, lat (fun _ _ => 1) u v = 1 := by intro u v; simp [lat]
    rw [fires_succ, pot, Fintype.sum_bool]
    simp only [e, Nat.add_sub_cancel, ih, blinkW]
    by_cases h : Even p <;> cases v <;> simp [h, Nat.even_add_one]

/-- For all latencies in `{1, ..., L}` a network with `16 L + 10` neurons has a neuron that fires in the even phases only. -/
theorem blink_synchronized {L : ℕ} (hL : 1 ≤ L) :
    ∃ (V' : Type) (_ : Fintype V') (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (y : V'),
      Fintype.card V' = 16 * L + 10 ∧ ∀ l : V' → V' → ℕ, (∀ x y, 1 ≤ l x y ∧ l x y ≤ L) →
        ∃ A : ℕ → ℕ, A 0 = 0 ∧ (∀ p, A p + 16 * L ≤ A (p + 1) + 1 ∧ A (p + 1) ≤ A p + 16 * L ^ 2) ∧
          ∀ p, (∃ τ, A p ≤ τ ∧ τ < A (p + 1) ∧ Fires w' b' S' l τ y) ↔ Even p := by
  obtain ⟨V', i, w', b', S', _, g, hc, _, _, _, h⟩ :=
    synchronizer blinkW (fun _ => 1) {true} (fun _ => zero_le_one) (fun _ => False) hL
  refine ⟨V', i, w', b', S', g true, by rw [hc, Fintype.card_bool]; omega, fun l hl => ?_⟩
  obtain ⟨A, h0, hA, _, hp⟩ := h l hl
  exact ⟨A, h0, hA, fun p => by rw [hp p true, blink]; simp⟩

end NeuralSynchronizer
