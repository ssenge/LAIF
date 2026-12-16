import Mathlib
import ShorE
/-! The circuit part of Corollary 4: degrees, the shift with `2n` outputs and a semantics of network codes.

* Degrees: `Circuit.maxInOutDeg` is the maximum of in- and out-degree (at most `c`); the
  undirected degree is `graph.maxDegree ≤ 2c` (`undirected_degree_le`).
* Shift with `2n` outputs: `shiftPair2` is the non-cyclic shift `j ↦ j + l`, `l < n`,
  with values in `Fin (2n)`; it is injective in `l` and reduces mod `n` to the cyclic shift.
* Network codes: `IsRate1Code` is a bit-level circuit semantics (every vertex with incoming wires
  computes a function of its in-neighbours' bits; each sink recovers its source bit); a
  rate-`1` code for the pairs. `CircuitIsNetworkCodeSem` is the hypothesis built from it, and
  `cor4_reduction_sem` derives `CodingGapReduction` for the achieved rate.
-/
namespace ShorE

open Finset

section Deg
variable {c : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Maximum of the in-degree and the out-degree of a circuit (not the undirected degree). -/
abbrev Circuit.maxInOutDeg (C : Circuit c V) : ℕ := C.maxDeg

theorem circuit_maxInOutDeg_le (C : Circuit c V) : C.maxInOutDeg ≤ c := circuit_maxDeg_le C

/-- The undirected degree of the underlying graph is at most `2c`. -/
theorem undirected_degree_le (C : Circuit c V) : C.graph.maxDegree ≤ 2 * c :=
  circuit_degree_le C

end Deg

section Shift2

/-- Non-cyclic shift with `2n` outputs: `j ↦ j + l` in `Fin (2n)` (`l` read as given; exact for `l < n`). -/
def shiftPair2 (n : ℕ) (l : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨(j.val + l) % (2 * n), Nat.mod_lt _ (by have := j.pos; omega)⟩

lemma shiftPair2_val (n l : ℕ) (hl : l < n) (j : Fin n) : (shiftPair2 n l j).val = j.val + l := by
  have := j.isLt
  simp only [shiftPair2]
  exact Nat.mod_eq_of_lt (by omega)

lemma shiftPair2_injective_shift (n : ℕ) (j : Fin n) :
    Function.Injective fun l : Fin n => shiftPair2 n l.val j := by
  intro l l' h
  have := congrArg Fin.val h
  simp only at this
  rw [shiftPair2_val n _ l.isLt, shiftPair2_val n _ l'.isLt] at this
  exact Fin.ext (by omega)

lemma shiftPair2_injective_pair (n l : ℕ) (hl : l < n) :
    Function.Injective (shiftPair2 n l) := by
  intro j j' h
  have := congrArg Fin.val h
  rw [shiftPair2_val n l hl, shiftPair2_val n l hl] at this
  exact Fin.ext (by omega)

/-- Reducing the `2n`-output shift mod `n` gives the cyclic shift of `ShorE.shiftPair`. -/
lemma shiftPair2_mod (n l : ℕ) (hl : l < n) (j : Fin n) :
    (shiftPair2 n l j).val % n = (shiftPair n l j).val := by
  rw [shiftPair2_val n l hl]; rfl

end Shift2

section Code
variable {c : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Bit-level network code of rate `1` on the circuit graph for the pairs `(x j, t j)`: every
vertex with incoming wires computes one bit from the bits of its in-neighbours (unit capacity),
and for every assignment of the source bits, every consistent vertex labelling delivers the
source bit `a j` at the sink `t j`. -/
def IsRate1Code {n : ℕ} (C : Circuit c V) (x t : Fin n → V) : Prop :=
  ∃ g : ∀ v, (↥(C.fanin v) → Bool) → Bool,
    ∀ (a : Fin n → Bool) (val : V → Bool), (∀ j, val (x j) = a j) →
      (∀ v, (C.fanin v).Nonempty → val v = g v fun u => val u) → ∀ j, val (t j) = a j

/-- Hypothesis: for the chosen shift hard-wired, the circuit is a network code of rate `1`
([7, Section 4], [9, 10]); now with content. -/
def CircuitIsNetworkCodeSem {c : ℕ} (cf : CircuitFamily c) : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsRate1Code (cf.circ n) (cf.x n) (cf.sink n)

/-- Rate achieved: `1` if a rate-`1` code exists, else `0`. -/
noncomputable def CircuitFamily.achievedRate {c : ℕ} (cf : CircuitFamily c) (n : ℕ) : ℝ :=
  open Classical in if IsRate1Code (cf.circ n) (cf.x n) (cf.sink n) then 1 else 0

/-- The network family with the achieved coding rate (derived, not a free field). -/
noncomputable def CircuitFamily.netFamilySem {c : ℕ} (cf : CircuitFamily c) : ShorD.NetFamily :=
  { cf.netFamily with codingRate := cf.achievedRate }

theorem cor4_reduction_sem {c : ℕ} (hc : 2 ≤ c) (cf : CircuitFamily c)
    (hnc : CircuitIsNetworkCodeSem cf) : ShorD.CodingGapReduction c cf.netFamilySem := by
  intro n hn
  refine ⟨circuit_maxDeg_le _, ?_, cf.flowRate_le hc n hn⟩
  show cf.achievedRate n = 1
  simp [CircuitFamily.achievedRate, hnc n hn]

/-- The gate-free family is degenerate: it is NOT a network code (sinks are unconstrained). -/
theorem emptyFamily_not_code : ¬ CircuitIsNetworkCodeSem emptyFamily := by
  intro h
  obtain ⟨g, hg⟩ := h 2 le_rfl
  let j : Fin 2 := ⟨0, by omega⟩
  have := hg (fun _ => true) (fun v => match v with | Sum.inl _ => true | Sum.inr _ => false)
    (fun _ => rfl) (fun v hv => by exact absurd hv (by simp [emptyFamily])) j
  simp [emptyFamily, CircuitFamily.sink, shiftPair] at this

/-- A nondegenerate circuit: the output `j` is wired to the input `j` (fan-in and fan-out 1). -/
def matchCircuit (n : ℕ) : Circuit 1 (Fin n ⊕ Fin n) where
  fanin v := match v with | Sum.inl _ => ∅ | Sum.inr j => {Sum.inl j}
  fanin_le v := by cases v <;> simp
  fanout_le u := by
    cases u with
    | inl i =>
      refine (card_le_one.2 ?_)
      intro a ha b hb
      simp at ha hb
      cases a <;> cases b <;> simp_all
    | inr i =>
      refine card_le_one.2 ?_
      intro a ha
      cases a <;> simp at ha

/-- The matching circuit with shift `0` is a rate-`1` code. -/
theorem matchCircuit_code (n : ℕ) :
    IsRate1Code (matchCircuit n) (Sum.inl : Fin n → _) (fun j => Sum.inr (shiftPair n 0 j)) := by
  refine ⟨fun v f => match v with
    | Sum.inl _ => false
    | Sum.inr j => f ⟨Sum.inl j, by simp [matchCircuit]⟩, ?_⟩
  intro a val hx hv j
  have hne : ((matchCircuit n).fanin (Sum.inr j)).Nonempty := ⟨Sum.inl j, by simp [matchCircuit]⟩
  have h1 := hv _ hne
  have hs : shiftPair n 0 j = j := by simp [shiftPair, Nat.mod_eq_of_lt j.isLt]
  show val (Sum.inr (shiftPair n 0 j)) = a j
  rw [hs, h1]
  exact hx j

/-- The same circuit with a nonzero shift `1` (`n ≥ 2`) is not a code. -/
theorem matchCircuit_not_code (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsRate1Code (matchCircuit n) (Sum.inl : Fin n → _) (fun j => Sum.inr (shiftPair n 1 j)) := by
  rintro ⟨g, hg⟩
  let j : Fin n := ⟨0, by omega⟩
  have hsj : shiftPair n 1 j = ⟨1, by omega⟩ := by
    simp [shiftPair, j, Nat.mod_eq_of_lt (by omega : 1 < n)]
  let V' : (Fin n → Bool) → Fin n ⊕ Fin n → Bool := fun a v =>
    match v with
    | Sum.inl i => a i
    | Sum.inr i => g (Sum.inr i) fun u => Sum.elim a (fun _ => false) u.1
  have cons : ∀ a, ∀ v, ((matchCircuit n).fanin v).Nonempty →
      V' a v = g v fun u => V' a u.1 := by
    intro a v hv
    cases v with
    | inl i => simp [matchCircuit] at hv
    | inr i =>
      show g (Sum.inr i) _ = g (Sum.inr i) _
      congr 1
      funext u
      obtain ⟨u, hu⟩ := u
      cases u with
      | inl k => rfl
      | inr k => simp [matchCircuit] at hu
  let a1 : Fin n → Bool := fun i => decide (i = j)
  let a2 : Fin n → Bool := fun _ => false
  have e1 := hg a1 (V' a1) (fun _ => rfl) (cons a1) j
  have e2 := hg a2 (V' a2) (fun _ => rfl) (cons a2) j
  have same : V' a1 (Sum.inr (shiftPair n 1 j)) = V' a2 (Sum.inr (shiftPair n 1 j)) := by
    show g _ _ = g _ _
    congr 1
    funext u
    obtain ⟨u, hu⟩ := u
    cases u with
    | inl k =>
      have : k = shiftPair n 1 j := by simpa [matchCircuit] using hu
      subst this
      show a1 (shiftPair n 1 j) = a2 (shiftPair n 1 j)
      rw [hsj]
      simp [a1, a2, j]
    | inr k => simp [matchCircuit] at hu
  have : a1 j = a2 j := by rw [← e1, ← e2]; exact same
  simp [a1, a2] at this

end Code

#print axioms cor4_reduction_sem
#print axioms emptyFamily_not_code
#print axioms matchCircuit_code
#print axioms matchCircuit_not_code
#print axioms undirected_degree_le
#print axioms circuit_maxInOutDeg_le
#print axioms shiftPair2_injective_shift
#print axioms shiftPair2_injective_pair
#print axioms shiftPair2_mod
end ShorE
