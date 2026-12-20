import Mathlib
import U07M2_Main

/-!
# Independent runs of an oracle circuit

The joint state of `n` registers is a function on `n` input vectors and `n` output vectors. A gate
acts on one copy by slicing the joint state in that copy. Starting from a product state, running the
circuit on each copy in turn gives the product of the single-run states, and the joint probability
of the outcomes is the product of the single-run probabilities.
-/

open Finset SimonHCTR SimonHCTR.Simon Targets Targets.Circuit U07Y

namespace U07W1

variable {D m : ℕ}

/-- The joint state of `n` copies of a register of `D` input and `m` output qubits. -/
abbrev StK (n D m : ℕ) := (Fin n → Vec D) × (Fin n → Vec m) → ℂ

/-- The product state of `n` single states. -/
def tensor {n : ℕ} (psi : Fin n → St D m) : StK n D m :=
  fun p => ∏ j, psi j (p.1 j, p.2 j)

/-- The action of a gate on copy `j`: the gate acts on the slice of the joint state in copy `j`. -/
noncomputable def applyAt {n : ℕ} (j : Fin n) (g : Gate D m) (Psi : StK n D m) : StK n D m :=
  fun p => g.apply (fun q => Psi (Function.update p.1 j q.1, Function.update p.2 j q.2))
    (p.1 j, p.2 j)

/-- A circuit acting on copy `j`. -/
noncomputable def runAt {n : ℕ} (j : Fin n) (c : Circ D m) (Psi : StK n D m) : StK n D m :=
  c.foldl (fun s g => applyAt j g s) Psi

/-- The `n` runs one after the other, each on its own register. -/
noncomputable def allRuns (n : ℕ) (c : Circ D m) (Psi : StK n D m) : StK n D m :=
  (List.finRange n).foldl (fun s j => runAt j c s) Psi

/-- The number of oracle gates of `n` runs. -/
def oracleCountK (n : ℕ) (c : Circ D m) : ℕ := n * oracleCount c

/-- The probability of the outcome `y` on the `n` input registers. -/
noncomputable def jointProb {n : ℕ} (Psi : StK n D m) (y : Fin n → Vec D) : ℝ :=
  ∑ z : Fin n → Vec m, ‖Psi (y, z)‖ ^ 2

/-! ## Gates are linear -/

theorem Gate.apply_smul (g : Gate D m) (a : ℂ) (ψ : St D m) :
    g.apply (fun q => a * ψ q) = fun q => a * g.apply ψ q := by
  cases g with
  | had i =>
    funext p
    simp only [Gate.apply, hadOp]
    ring
  | cnot i j => rfl
  | oracle f => rfl

theorem Gate.apply_add (g : Gate D m) (ψ φ : St D m) :
    g.apply (fun q => ψ q + φ q) = fun q => g.apply ψ q + g.apply φ q := by
  cases g with
  | had i =>
    funext p
    simp only [Gate.apply, hadOp]
    ring
  | cnot i j => rfl
  | oracle f => rfl

/-! ## Product states -/

theorem slice_tensor {n : ℕ} (psi : Fin n → St D m) (j : Fin n) (p : (Fin n → Vec D) × (Fin n → Vec m))
    (q : Vec D × Vec m) :
    tensor psi (Function.update p.1 j q.1, Function.update p.2 j q.2) =
      (∏ i ∈ Finset.univ.erase j, psi i (p.1 i, p.2 i)) * psi j q := by
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem applyAt_tensor {n : ℕ} (j : Fin n) (g : Gate D m) (psi : Fin n → St D m) :
    applyAt j g (tensor psi) = tensor (Function.update psi j (g.apply (psi j))) := by
  funext p
  unfold applyAt
  have h : (fun q : Vec D × Vec m =>
      tensor psi (Function.update p.1 j q.1, Function.update p.2 j q.2)) =
      fun q => (∏ i ∈ Finset.univ.erase j, psi i (p.1 i, p.2 i)) * psi j q :=
    funext (slice_tensor psi j p)
  rw [h, Gate.apply_smul]
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem runAt_tensor {n : ℕ} (j : Fin n) (c : Circ D m) (psi : Fin n → St D m) :
    runAt j c (tensor psi) = tensor (Function.update psi j (run c (psi j))) := by
  induction c generalizing psi with
  | nil => simp [runAt, run]
  | cons g c ih =>
    have h := ih (Function.update psi j (g.apply (psi j)))
    simp only [runAt, run, List.foldl_cons] at h ⊢
    rw [applyAt_tensor, h]
    simp [Function.update_idem]

theorem allRuns_tensor_aux {n : ℕ} (c : Circ D m) (l : List (Fin n)) (hl : l.Nodup)
    (psi : Fin n → St D m) :
    l.foldl (fun s j => runAt j c s) (tensor psi) =
      tensor (fun i => if i ∈ l then run c (psi i) else psi i) := by
  induction l generalizing psi with
  | nil => simp
  | cons a l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.foldl_cons]
    rw [runAt_tensor, ih hnd.2]
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi
      simp [hnd.1]
    · by_cases hil : i ∈ l <;> simp [hi, hil, Function.update_of_ne hi]

theorem allRuns_tensor (n : ℕ) (c : Circ D m) (psi : Fin n → St D m) :
    allRuns n c (tensor psi) = tensor (fun j => run c (psi j)) := by
  unfold allRuns
  rw [allRuns_tensor_aux c _ (List.nodup_finRange n)]
  simp

/-! ## Joint law of independent runs -/

theorem jointProb_tensor {n : ℕ} (psi : Fin n → St D m) (y : Fin n → Vec D) :
    jointProb (tensor psi) y = ∏ j, ∑ z : Vec m, ‖psi j (y j, z)‖ ^ 2 := by
  unfold jointProb tensor
  simp only [norm_prod, ← Finset.prod_pow]
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Vec m)))
    (fun j z => ‖psi j (y j, z)‖ ^ 2)]
  rw [Fintype.piFinset_univ]

/-- **Independence of repeated runs.** The joint outcome law of `n` runs of `c` from the state
`psi0`, each on its own register, is the product of the single-run laws. -/
theorem joint_runs_prob (c : Circ D m) (psi0 : St D m) (n : ℕ) (y : Fin n → Vec D) :
    jointProb (allRuns n c (tensor fun _ => psi0)) y = ∏ j, gateProb psi0 c (y j) := by
  rw [allRuns_tensor, jointProb_tensor]
  rfl

end U07W1
