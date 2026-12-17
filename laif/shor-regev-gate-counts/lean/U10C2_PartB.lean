import Mathlib
import ShorB
import U10C2_Rev
import U10C2_Compute
import U10C2_Blocks
import U10C2_Red

/-!
# Part (b): controlled modular multiplication

Registers: the control bit `c` (address 0), `Y` (addresses `1, ..., n`), `R` (addresses `n+1, ..., 2n`),
ancillas `W` from address `2n+1`.
-/

namespace U10C2
open ShorB

/-- The basis state with control `c`, `Y = y`, `R = r` and all other bits zero. -/
def regsB (n : ℕ) (c : Bool) (y r : ℕ) : St := fun i =>
  if i = 0 then c else if i ≤ n then y.testBit (i - 1)
  else if i ≤ 2 * n then r.testBit (i - n - 1) else false

lemma regsB_zero (n : ℕ) (c : Bool) (y r : ℕ) : ZeroFrom (2 * n + 1) (regsB n c y r) := by
  intro t ht
  simp [regsB, show t ≠ 0 by omega, show ¬ t ≤ n by omega, show ¬ t ≤ 2 * n by omega]

/-- If a circuit leaves the support `A` unchanged and xors `v` into `R`, the result is `regsB n c y (r ^^^ v)`. -/
lemma stage_state (n : ℕ) (c : Bool) (y r v : ℕ) (A : ℕ → Prop) (C : List RG)
    (hAy : ∀ i, 1 ≤ i → i ≤ n → A i) (hA0 : ¬ A 0)
    (h1 : ∀ i, A i → runR C (regsB n c y r) i = regsB n c y r i)
    (h2 : ∀ j < n, runR C (regsB n c y r) (n + 1 + j)
      = xor (regsB n c y r (n + 1 + j)) (v.testBit j))
    (h3 : ∀ i, ¬ A i → (∀ j < n, i ≠ n + 1 + j) → runR C (regsB n c y r) i = regsB n c y r i) :
    runR C (regsB n c y r) = regsB n c y (r ^^^ v) := by
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    rw [h3 0 hA0 (fun j hj => by omega)]
    simp [regsB]
  by_cases hi1 : i ≤ n
  · rw [h1 i (hAy i (by omega) hi1)]
    simp [regsB, hi0, hi1]
  by_cases hi2 : i ≤ 2 * n
  · have := h2 (i - n - 1) (by omega)
    rw [show n + 1 + (i - n - 1) = i by omega] at this
    rw [this]
    simp [regsB, hi0, hi1, hi2, Nat.testBit_xor]
  · by_cases hA : A i
    · rw [h1 i hA]; simp [regsB, hi0, hi1, hi2]
    · rw [h3 i hA (fun j hj => by omega)]; simp [regsB, hi0, hi1, hi2]

/-- Controlled swap gates for the `k` pairs `(Y_i, R_i)`, controlled by bit `0`. -/
def cswapG (n k : ℕ) : List RG :=
  (List.range k).flatMap (fun i =>
    [RG.cnot (1 + i) (n + 1 + i), RG.tof 0 (n + 1 + i) (1 + i), RG.cnot (1 + i) (n + 1 + i)])

lemma cswapG_succ (n k : ℕ) : cswapG n (k + 1) = cswapG n k ++
    [RG.cnot (1 + k) (n + 1 + k), RG.tof 0 (n + 1 + k) (1 + k), RG.cnot (1 + k) (n + 1 + k)] := by
  simp [cswapG, List.range_succ]

lemma cswapG_length (n k : ℕ) : (cswapG n k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cswapG_succ, List.length_append, ih]; simp; ring

lemma cswapG_wf (n k : ℕ) (hk : k ≤ n) (m : ℕ) (hm : 2 * n + 1 ≤ m) : ∀ g ∈ cswapG n k, g.Wf m := by
  intro g hg
  simp only [cswapG, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨i, hi, hg⟩ := hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [RG.Wf] <;> omega


lemma triple_run (n k : ℕ) (hn : 1 ≤ n) (u : St) :
    runR [RG.cnot (1 + k) (n + 1 + k), RG.tof 0 (n + 1 + k) (1 + k), RG.cnot (1 + k) (n + 1 + k)] u
      = fun t => if t = 1 + k then (bif u 0 then u (n + 1 + k) else u (1 + k))
        else if t = n + 1 + k then (bif u 0 then u (1 + k) else u (n + 1 + k)) else u t := by
  have h1 : (1 + k) ≠ n + 1 + k := by omega
  have h2 : (0 : ℕ) ≠ 1 + k := by omega
  have h3 : (0 : ℕ) ≠ n + 1 + k := by omega
  have hn0 : n ≠ 0 := by omega
  funext t
  by_cases ht1 : t = 1 + k
  · subst ht1
    cases ha : u 0 <;> cases hb : u (1 + k) <;> cases hc : u (n + 1 + k) <;>
      simp [runR, RG.run, Function.update_apply, h1, h1.symm, h2, h3, h2.symm, h3.symm, hn0, ha, hb, hc]
  by_cases ht2 : t = n + 1 + k
  · subst ht2
    cases ha : u 0 <;> cases hb : u (1 + k) <;> cases hc : u (n + 1 + k) <;>
      simp [runR, RG.run, Function.update_apply, h1, h1.symm, h2, h3, h2.symm, h3.symm, hn0, ha, hb, hc]
  · simp [runR, RG.run, Function.update_apply, ht1, ht2, hn0]

lemma cswapG_spec (n : ℕ) (hn : 1 ≤ n) (s : St) : ∀ k ≤ n,
    (∀ i < k, runR (cswapG n k) s (1 + i) = bif s 0 then s (n + 1 + i) else s (1 + i)) ∧
    (∀ i < k, runR (cswapG n k) s (n + 1 + i) = bif s 0 then s (1 + i) else s (n + 1 + i)) ∧
    (∀ t, (∀ i < k, t ≠ 1 + i ∧ t ≠ n + 1 + i) → runR (cswapG n k) s t = s t)
  | 0, _ => ⟨fun i hi => by omega, fun i hi => by omega, fun t _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2, ih3⟩ := cswapG_spec n hn s k (by omega)
    have e0 : runR (cswapG n k) s 0 = s 0 := ih3 0 (fun i hi => ⟨by omega, by omega⟩)
    have e1 : runR (cswapG n k) s (1 + k) = s (1 + k) := ih3 _ (fun i hi => ⟨by omega, by omega⟩)
    have e2 : runR (cswapG n k) s (n + 1 + k) = s (n + 1 + k) :=
      ih3 _ (fun i hi => ⟨by omega, by omega⟩)
    rw [cswapG_succ, runR_append, triple_run n k hn]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun t ht => ?_⟩
    · dsimp only
      by_cases hik : i = k
      · subst hik
        simp [e0, e1, e2]
      · rw [if_neg (by omega), if_neg (by omega)]
        exact ih1 i (by omega)
    · dsimp only
      by_cases hik : i = k
      · subst hik
        simp [e0, e1, e2, show n + 1 + i ≠ 1 + i by omega, show n ≠ 0 by omega]
      · rw [if_neg (by omega), if_neg (by omega)]
        exact ih2 i (by omega)
    · dsimp only
      have ht' := ht k (by omega)
      rw [if_neg ht'.1, if_neg ht'.2]
      exact ih3 t (fun i hi => ht i (by omega))

/-- The controlled swap acts as the swap of `Y` and `R` when the control is set. -/
lemma cswap_state (n : ℕ) (hn : 1 ≤ n) (c : Bool) (y r : ℕ) :
    runR (cswapG n n) (regsB n c y r) = regsB n c (bif c then r else y) (bif c then y else r) := by
  obtain ⟨h1, h2, h3⟩ := cswapG_spec n hn (regsB n c y r) n le_rfl
  have h0 : regsB n c y r 0 = c := by simp [regsB]
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    rw [h3 0 (fun j hj => ⟨by omega, by omega⟩)]; simp [regsB]
  by_cases hi1 : i ≤ n
  · have := h1 (i - 1) (by omega)
    rw [show 1 + (i - 1) = i by omega, h0] at this
    rw [this]
    cases c <;> simp [regsB, hi0, hi1, show ¬ n + 1 + (i - 1) = 0 by omega,
      show ¬ n + 1 + (i - 1) ≤ n by omega, show n + 1 + (i - 1) ≤ 2 * n by omega,
      show n + 1 + (i - 1) - n - 1 = i - 1 by omega]
  by_cases hi2 : i ≤ 2 * n
  · have := h2 (i - n - 1) (by omega)
    rw [show n + 1 + (i - n - 1) = i by omega, h0] at this
    rw [this]
    cases c <;> simp [regsB, hi0, hi1, hi2, show ¬ 1 + (i - n - 1) = 0 by omega,
      show 1 + (i - n - 1) ≤ n by omega, show 1 + (i - n - 1) - 1 = i - n - 1 by omega]
  · rw [h3 i (fun j hj => ⟨by omega, by omega⟩)]; simp [regsB, hi0, hi1, hi2]


/-- The input bits of `Y`. -/
def UB (n : ℕ) : ℕ → Prop := fun i => 1 ≤ i ∧ i ≤ n

/-- The reduction circuit with multiplier `a` for the layout of part (b). -/
def redB (n N a : ℕ) (c1 c2 : List Ins) : RedP := ⟨n, N, a, c1, c2, fun j => 1 + j, 2 * n + 1⟩

/-- Hypotheses on the modulus and the two multiplier circuits. -/
structure BHyp (n N : ℕ) (c1 c2 : List Ins) : Prop where
  hn : 2 ≤ n
  hN1 : 2 ^ (n - 1) ≤ N
  hN2 : N < 2 ^ n
  hc1v : ValidC c1 (2 * n)
  hc1m : ComputesMul n c1
  hc2v : ValidC c2 (2 * (2 * n))
  hc2m : ComputesMul (2 * n) c2

/-- Size bound of the reduction circuit. -/
def sizeB (n : ℕ) (c1 c2 : List Ins) : ℕ :=
  2 * sizeC c1 + sizeC c2 + (4 * n + 1) + 10 * (n + 1) + 3 * n

lemma redB_facts {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2) (ha : a < N) :
    Fr (UB n) (2 * n + 1) (2 * n + 1) (redB n N a c1 c2).nx7 (redB n N a c1 c2).prog ∧
    (redB n N a c1 c2).prog.length ≤ sizeB n c1 c2 ∧
    (redB n N a c1 c2).nx7 ≤ 2 * n + 1 + (sizeB n c1 c2 + 2) ∧
    (∀ i < n, 2 * n + 1 ≤ (redB n N a c1 c2).out i ∧ (redB n N a c1 c2).out i < (redB n N a c1 c2).nx7) ∧
    ∀ (c : Bool) (y r : ℕ), y < N → ∀ i < n,
      runP (redB n N a c1 c2).prog (regsB n c y r) ((redB n N a c1 c2).out i)
        = ((a * y) % N).testBit i := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) H.hN1
  have key : ∀ (c : Bool) (y r : ℕ), y < N →
      Fr (UB n) (2 * n + 1) (2 * n + 1) (redB n N a c1 c2).nx7 (redB n N a c1 c2).prog ∧
      (redB n N a c1 c2).prog.length ≤ sizeB n c1 c2 ∧
      (redB n N a c1 c2).nx7 ≤ 2 * n + 1 + (sizeB n c1 c2 + 2) ∧
      (∀ i < n, 2 * n + 1 ≤ (redB n N a c1 c2).out i ∧ (redB n N a c1 c2).out i < (redB n N a c1 c2).nx7) ∧
      ∀ i < n, runP (redB n N a c1 c2).prog (regsB n c y r) ((redB n N a c1 c2).out i)
        = ((a * y) % N).testBit i := by
    intro c y r hy
    exact red_all (U := UB n) (n0 := 2 * n + 1) (redB n N a c1 c2) H.hn H.hN1 H.hN2 ha H.hc1v H.hc1m
      H.hc2v H.hc2m le_rfl
      (fun k hk => by have hk' : k < n := hk; show 1 + k < 2 * n + 1; omega)
      (fun k hk => by
        have hk' : k < n := hk
        show Cl (UB n) (2 * n + 1) (2 * n + 1) (1 + k)
        exact Or.inl ⟨by omega, by omega⟩)
      (regsB n c y r) (regsB_zero n c y r) y hy
      (fun k hk => by
        have hk' : k < n := hk
        show regsB n c y r (1 + k) = y.testBit k
        simp [regsB, show 1 + k ≠ 0 by omega, show 1 + k ≤ n by omega])
  obtain ⟨k1, k2, k3, k4, -⟩ := key false 0 0 hN
  exact ⟨k1, k2, k3, k4, fun c y r hy => (key c y r hy).2.2.2.2⟩


/-- The three computations of one multiplication by `a`: copy, controlled copy, anti-controlled copy. -/
def circCopy (R : RedP) (n : ℕ) : List RG :=
  compileP R.prog ++ copyG n (fun j => n + 1 + j) R.out ++ (compileP R.prog).reverse

def circCtrl (R : RedP) (n : ℕ) : List RG :=
  compileP R.prog ++ copyGc 0 n (fun j => n + 1 + j) R.out ++ (compileP R.prog).reverse

def circAnti (R : RedP) (n : ℕ) : List RG :=
  compileP R.prog ++ ([RG.not 0] ++ copyGc 0 n (fun j => n + 1 + j) R.out ++ [RG.not 0]) ++
    (compileP R.prog).reverse

lemma setupB {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2) (ha : a < N) (m : ℕ)
    (hm : (redB n N a c1 c2).nx7 ≤ m) :
    (∀ g ∈ (redB n N a c1 c2).prog, g.Valid m) ∧
    (∀ g ∈ (redB n N a c1 c2).prog, g.In (Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7)) ∧
    (∀ j < n, ¬ Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7 (n + 1 + j) ∧ n + 1 + j < m) ∧
    (∀ j < n, Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7 ((redB n N a c1 c2).out j) ∧
      (redB n N a c1 c2).out j < m) ∧
    ¬ Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7 0 ∧ 2 * n + 1 ≤ m := by
  obtain ⟨F, -, -, hout, -⟩ := redB_facts H ha
  have hm0 : 2 * n + 1 ≤ m := le_trans F.mono hm
  refine ⟨fun g hg => (F.valid g hg).mono hm, F.inA, ?_, ?_, ?_, hm0⟩
  · intro j hj
    refine ⟨fun h => ?_, by omega⟩
    rcases h with h | h
    · simp only [UB] at h; omega
    · omega
  · intro j hj
    exact ⟨Or.inr ⟨(hout j hj).1, (hout j hj).2⟩, lt_of_lt_of_le (hout j hj).2 hm⟩
  · intro h
    rcases h with h | h
    · simp only [UB] at h; omega
    · omega

lemma stage_copy {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2) (ha : a < N) (m : ℕ)
    (hm : (redB n N a c1 c2).nx7 ≤ m) (c : Bool) (y r : ℕ) (hy : y < N) :
    (∀ g ∈ circCopy (redB n N a c1 c2) n, g.Wf m) ∧
    (circCopy (redB n N a c1 c2) n).length ≤ 8 * sizeB n c1 c2 + n ∧
    runR (circCopy (redB n N a c1 c2) n) (regsB n c y r) = regsB n c y (r ^^^ (a * y % N)) := by
  obtain ⟨F, hlen, -, -, hval⟩ := redB_facts H ha
  obtain ⟨hV, hA, hza, hoa, hA0, hm0⟩ := setupB H ha m hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := lemma2_copy (A := Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) (m := m)
    (redB n N a c1 c2).prog hV hA n (fun j => n + 1 + j) (redB n N a c1 c2).out hza hoa
    (fun j hj k hk h => by simp at h; omega) (regsB n c y r)
  unfold circCopy
  refine ⟨k1, by omega, ?_⟩
  apply stage_state n c y r (a * y % N) (Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) _ (fun i h1 h2 => Or.inl ⟨h1, h2⟩) hA0 k3
  · intro j hj
    rw [k4 j hj, hval c y r hy j hj]
  · exact k5

lemma stage_ctrl {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2) (ha : a < N) (m : ℕ)
    (hm : (redB n N a c1 c2).nx7 ≤ m) (c : Bool) (y r : ℕ) (hy : y < N) :
    (∀ g ∈ circCtrl (redB n N a c1 c2) n, g.Wf m) ∧
    (circCtrl (redB n N a c1 c2) n).length ≤ 8 * sizeB n c1 c2 + n ∧
    runR (circCtrl (redB n N a c1 c2) n) (regsB n c y r)
      = regsB n c y (r ^^^ (bif c then a * y % N else 0)) := by
  obtain ⟨F, hlen, -, -, hval⟩ := redB_facts H ha
  obtain ⟨hV, hA, hza, hoa, hA0, hm0⟩ := setupB H ha m hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := lemma2_ctrl (A := Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) (m := m)
    (redB n N a c1 c2).prog hV hA 0 n (fun j => n + 1 + j) (redB n N a c1 c2).out ⟨hA0, by omega⟩
    (fun j hj => by omega) hza hoa
    (fun j hj k hk h => by simp at h; omega) (regsB n c y r)
  unfold circCtrl
  refine ⟨k1, by omega, ?_⟩
  apply stage_state n c y r _ (Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) _ (fun i h1 h2 => Or.inl ⟨h1, h2⟩) hA0 k3
  · intro j hj
    rw [k4 j hj, hval c y r hy j hj]
    cases c <;> simp [regsB]
  · exact k5

lemma stage_anti {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2) (ha : a < N) (m : ℕ)
    (hm : (redB n N a c1 c2).nx7 ≤ m) (c : Bool) (y r : ℕ) (hy : y < N) :
    (∀ g ∈ circAnti (redB n N a c1 c2) n, g.Wf m) ∧
    (circAnti (redB n N a c1 c2) n).length ≤ 8 * sizeB n c1 c2 + n + 2 ∧
    runR (circAnti (redB n N a c1 c2) n) (regsB n c y r)
      = regsB n c y (r ^^^ (bif c then 0 else a * y % N)) := by
  obtain ⟨F, hlen, -, -, hval⟩ := redB_facts H ha
  obtain ⟨hV, hA, hza, hoa, hA0, hm0⟩ := setupB H ha m hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := lemma2_anti (A := Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) (m := m)
    (redB n N a c1 c2).prog hV hA 0 n (fun j => n + 1 + j) (redB n N a c1 c2).out ⟨hA0, by omega⟩
    (fun j hj => by omega) hza hoa
    (fun j hj k hk h => by simp at h; omega) (regsB n c y r)
  unfold circAnti
  refine ⟨k1, by omega, ?_⟩
  apply stage_state n c y r _ (Cl (UB n) (2 * n + 1) (redB n N a c1 c2).nx7) _ (fun i h1 h2 => Or.inl ⟨h1, h2⟩) hA0 k3
  · intro j hj
    rw [k4 j hj, hval c y r hy j hj]
    cases c <;> simp [regsB]
  · exact k5


lemma inv_step {N a b y : ℕ} (hb : a * b % N = 1) (hy : y < N) :
    b * (a * y % N) % N = y := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show b * (a * y) = (a * b) * y by ring,
    Nat.mul_mod, hb, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

/-- Controlled modular multiplication by a unit, on the register layout `regsB`. -/
theorem partB_core {n N a : ℕ} {c1 c2 : List Ins} (H : BHyp n N c1 c2)
    (hcop : Nat.Coprime a N) :
    ∃ (C : List RG) (m : ℕ), (∀ g ∈ C, g.Wf m) ∧ 2 * n + 1 ≤ m ∧
      m ≤ 2 * n + 1 + (sizeB n c1 c2 + 2) ∧
      C.length ≤ 24 * sizeB n c1 c2 + 6 * n + 2 ∧
      ∀ (c : Bool) (y : ℕ), y < N →
        runR C (regsB n c y 0) = regsB n c (bif c then a * y % N else y) 0 := by
  have hN1 : 1 < N := by
    have h2 : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by have := H.hn; omega)
    have := H.hN1
    omega
  obtain ⟨b, hbN, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hN1
  have haN : a % N < N := Nat.mod_lt _ (by omega)
  set R1 := redB n N (a % N) c1 c2
  set R2 := redB n N b c1 c2
  obtain ⟨-, -, hx1, -⟩ := redB_facts H haN
  obtain ⟨-, -, hx2, -⟩ := redB_facts H hbN
  set m := max R1.nx7 R2.nx7 with hm
  have hm1 : R1.nx7 ≤ m := le_max_left _ _
  have hm2 : R2.nx7 ≤ m := le_max_right _ _
  have hm0 : 2 * n + 1 ≤ m := by
    obtain ⟨F, -⟩ := redB_facts H haN
    exact le_trans F.mono hm1
  have hn1 : 1 ≤ n := by have := H.hn; omega
  refine ⟨circCopy R1 n ++ cswapG n n ++ circAnti R1 n ++ circCtrl R2 n, m, ?_, hm0,
    max_le hx1 hx2, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact (stage_copy H haN m hm1 true 0 0 (by omega)).1 g hg
    · exact cswapG_wf n n le_rfl m hm0 g hg
    · exact (stage_anti H haN m hm1 true 0 0 (by omega)).1 g hg
    · exact (stage_ctrl H hbN m hm2 true 0 0 (by omega)).1 g hg
  · have e1 := (stage_copy H haN m hm1 true 0 0 (by omega)).2.1
    have e3 := (stage_anti H haN m hm1 true 0 0 (by omega)).2.1
    have e4 := (stage_ctrl H hbN m hm2 true 0 0 (by omega)).2.1
    simp only [List.length_append]
    refine le_trans (add_le_add (add_le_add (add_le_add e1 (le_of_eq (cswapG_length n n))) e3) e4) ?_
    omega
  · intro c y hy
    have hv : a % N * y % N = a * y % N := Nat.mod_mul_mod _ _ _
    have hv1 : a * y % N < N := Nat.mod_lt _ (by omega)
    have s1 := (stage_copy H haN m hm1 c y 0 hy).2.2
    simp only [Nat.zero_xor, hv] at s1
    rw [runR_append, runR_append, runR_append, s1, cswap_state n hn1]
    cases c
    · simp only [Bool.cond_false]
      have s2 := (stage_anti H haN m hm1 false y (a * y % N) hy).2.2
      simp only [Bool.cond_false, hv, Nat.xor_self] at s2
      rw [s2]
      have s3 := (stage_ctrl H hbN m hm2 false y 0 hy).2.2
      simpa using s3
    · simp only [Bool.cond_true]
      have s2 := (stage_anti H haN m hm1 true (a * y % N) y hv1).2.2
      simp only [Bool.cond_true, Nat.xor_zero] at s2
      rw [s2]
      have s3 := (stage_ctrl H hbN m hm2 true (a * y % N) y hv1).2.2
      simp only [Bool.cond_true, inv_step hb hy, Nat.xor_self] at s3
      exact s3

end U10C2
