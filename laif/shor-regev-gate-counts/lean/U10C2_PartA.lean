import Mathlib
import ShorB
import U10C2_Rev
import U10C2_Compute
import U10C2_Blocks
import U10C2_Red

/-!
# Part (a): reversible multiplication

Registers `X` (`n` bits), `Y` (`n` bits), `Z` (`2n` bits) and ancillas `W`, in this order of addresses.
-/

namespace U10C2
open ShorB

/-- The basis state with `X = x`, `Y = y`, `Z = z` and all other bits zero. -/
def regsA (n x y z : ℕ) : St := fun i =>
  if i < n then x.testBit i else if i < 2 * n then y.testBit (i - n)
  else if i < 4 * n then z.testBit (i - 2 * n) else false

lemma range_map_add (f : ℕ → Bool) (a b : ℕ) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

lemma regsA_input (n x y z : ℕ) : (lst id (2 * n)).map (regsA n x y z) = bits n x ++ bits n y := by
  rw [show lst id (2 * n) = List.range (n + n) by simp [lst, two_mul], range_map_add]
  congr 1
  · simp only [bits]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    simp [regsA, this]
  · simp only [bits]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    simp [regsA, show ¬ n + i < n by omega, show n + i < 2 * n by omega]

lemma regsA_zero (n x y z : ℕ) : ZeroFrom (4 * n) (regsA n x y z) := by
  intro t ht
  simp [regsA, show ¬ t < n by omega, show ¬ t < 2 * n by omega, show ¬ t < 4 * n by omega]

/-- Part (a) for a given multiplier circuit `c` of `n`-bit numbers. -/
theorem partA_core (n : ℕ) (hn : 1 ≤ n) (c : List Ins) (hv : ValidC c (2 * n))
    (hm : ComputesMul n c) :
    ∃ (C : List RG) (w : ℕ), (∀ g ∈ C, g.Wf (4 * n + w)) ∧ C.length ≤ 8 * sizeC c + 2 * n ∧
      w ≤ sizeC c ∧ ∀ x y z, x < 2 ^ n → y < 2 ^ n → z < 2 ^ (2 * n) →
        runR C (regsA n x y z) = regsA n x y (z ^^^ (x * y)) := by
  set U : ℕ → Prop := fun i => i < 2 * n with hU
  set st := lst id (2 * n) with hst
  have hlt : ∀ a ∈ st, a < 4 * n := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := mem_lst ha; simp only [id]; omega
  have hcl : ∀ a ∈ st, Cl U (4 * n) (4 * n) a := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := mem_lst ha; exact Or.inl (by simp only [id, hU]; omega)
  have hv' : ValidC c st.length := by rw [hst, lst_length]; exact hv
  obtain ⟨F, hl, ha, hcl', -⟩ := blk (U := U) (n0 := 4 * n) c st (4 * n) hv' hlt hcl le_rfl
    (regsA n 0 0 0) (regsA_zero n 0 0 0)
  -- the output stack has at least `2n` entries
  have hlen : 2 * n ≤ (compileC c st (4 * n)).2.1.length := by
    have hmap := (blk (U := U) (n0 := 4 * n) c st (4 * n) hv' hlt hcl le_rfl
      (regsA n 0 0 0) (regsA_zero n 0 0 0)).2.2.2.2
    rw [hst, regsA_input] at hmap
    have := hm 0 0 (by positivity) (by positivity)
    have h2 : ((runC c (bits n 0 ++ bits n 0)).take (2 * n)).length = 2 * n := by
      rw [this]; simp [bits]
    rw [List.length_take] at h2
    have h3 : (compileC c st (4 * n)).2.1.length = (runC c (bits n 0 ++ bits n 0)).length := by
      rw [← hmap]; simp; rfl
    omega
  set nx' := (compileC c st (4 * n)).2.2 with hnx'
  set P := (compileC c st (4 * n)).1 with hP
  set st' := (compileC c st (4 * n)).2.1 with hst'
  have hmem : ∀ j < 2 * n, st'.getD j 0 ∈ st' := fun j hj => getD_mem_stack _ (by omega)
  have hnx : 4 * n ≤ nx' := F.mono
  refine ⟨compileP P ++ copyG (2 * n) (fun j => 2 * n + j) (fun j => st'.getD j 0) ++
      (compileP P).reverse, nx' - 4 * n, ?_, ?_, by omega, ?_⟩
  · have := lemma2_copy (A := Cl U (4 * n) nx') (m := nx') P F.valid F.inA (2 * n)
      (fun j => 2 * n + j) (fun j => st'.getD j 0)
      (fun j hj => ⟨fun h => by simp only [hU, Cl] at h; omega, by omega⟩)
      (fun j hj => ⟨(hcl' _ (hmem j hj)).2, (hcl' _ (hmem j hj)).1⟩)
      (fun j hj k hk h => by simp at h; omega) (regsA n 0 0 0)
    rw [show 4 * n + (nx' - 4 * n) = nx' by omega]
    exact this.1
  · have := lemma2_copy (A := Cl U (4 * n) nx') (m := nx') P F.valid F.inA (2 * n)
      (fun j => 2 * n + j) (fun j => st'.getD j 0)
      (fun j hj => ⟨fun h => by simp only [hU, Cl] at h; omega, by omega⟩)
      (fun j hj => ⟨(hcl' _ (hmem j hj)).2, (hcl' _ (hmem j hj)).1⟩)
      (fun j hj k hk h => by simp at h; omega) (regsA n 0 0 0)
    have h1 := this.2.1
    have h2 : P.length ≤ sizeC c := hl
    omega
  · intro x y z hx hy hz
    set s := regsA n x y z with hs
    have hzs : ZeroFrom (4 * n) s := regsA_zero n x y z
    have hvals := (blk (U := U) (n0 := 4 * n) c st (4 * n) hv' hlt hcl le_rfl s hzs).2.2.2.2
    rw [hst, regsA_input] at hvals
    have hm' := hm x y hx hy
    have hval : ∀ j < 2 * n, runP P s (st'.getD j 0) = (x * y).testBit j := fun j hj =>
      (val_at st' (runP P s) _ (2 * n) (x * y) hvals hm' hj).2
    obtain ⟨_, _, k3, k4, k5⟩ := lemma2_copy (A := Cl U (4 * n) nx') (m := nx') P F.valid F.inA
      (2 * n) (fun j => 2 * n + j) (fun j => st'.getD j 0)
      (fun j hj => ⟨fun h => by simp only [hU, Cl] at h; omega, by omega⟩)
      (fun j hj => ⟨(hcl' _ (hmem j hj)).2, (hcl' _ (hmem j hj)).1⟩)
      (fun j hj k hk h => by simp at h; omega) s
    funext i
    by_cases hA : Cl U (4 * n) nx' i
    · rw [k3 i hA]
      have hi : i < 2 * n ∨ 4 * n ≤ i := by
        rcases hA with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases hi with hi | hi
      · simp only [hs, regsA]
        split_ifs <;> simp_all
        all_goals omega
      · simp [hs, regsA, show ¬ i < n by omega, show ¬ i < 2 * n by omega, show ¬ i < 4 * n by omega]
    · by_cases hz2 : 2 * n ≤ i ∧ i < 4 * n
      · obtain ⟨hz1, hz2⟩ := hz2
        have := k4 (i - 2 * n) (by omega)
        simp only [show 2 * n + (i - 2 * n) = i by omega] at this
        rw [this, hval _ (by omega)]
        simp [hs, regsA, show ¬ i < n by omega, show ¬ i < 2 * n by omega, hz2, Nat.testBit_xor]
      · rw [k5 i hA (fun j hj h => hz2 ⟨by omega, by omega⟩)]
        have : ¬ i < 2 * n := fun h => hA (Or.inl h)
        simp [hs, regsA, show ¬ i < n by omega, this, show ¬ i < 4 * n by omega, show ¬ (2 * n ≤ i ∧ i < 4 * n) from hz2]

end U10C2
