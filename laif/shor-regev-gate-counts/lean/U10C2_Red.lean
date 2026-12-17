import Mathlib
import ShorB
import U10C2_Rev
import U10C2_Compute
import U10C2_Arith
import U10C2_Blocks

/-!
# The Barrett reduction circuit `y ↦ a y mod N`

The circuit is assembled from constants, the multiplier circuits for `n` and `2n` bit factors, two
ripple subtractions and a multiplexer. It is a straight-line program of assignments.
-/

namespace U10C2
open ShorB

/-- The address list `f 0, ..., f (m-1)` (a stack of wires). -/
def lst (f : ℕ → ℕ) (m : ℕ) : List ℕ := (List.range m).map f

lemma lst_length (f : ℕ → ℕ) (m : ℕ) : (lst f m).length = m := by simp [lst]

lemma mem_lst {f : ℕ → ℕ} {m x : ℕ} (h : x ∈ lst f m) : ∃ k < m, f k = x := by
  simpa [lst] using h

lemma lst_map_eq_bits (f : ℕ → ℕ) (s : St) (m v : ℕ) (h : ∀ k < m, s (f k) = v.testBit k) :
    (lst f m).map s = bits m v := by
  simp only [lst, bits, List.map_map]
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.1 hk)

lemma validC_cst_append (L : List Bool) (c : List Ins) :
    ∀ n, ValidC c (n + L.length) → ValidC (L.map Ins.cst ++ c) n := by
  induction L with
  | nil => intro n h; simpa using h
  | cons b L ih =>
    intro n h
    refine ⟨trivial, ?_⟩
    apply ih
    simpa [Ins.outLen, Nat.add_assoc, Nat.add_comm 1] using h

lemma validC_cstC_append (bs : List Bool) (c : List Ins) (n : ℕ)
    (h : ValidC c (n + bs.length)) : ValidC (cstC bs ++ c) n := by
  unfold cstC
  apply validC_cst_append
  simpa using h

lemma sizeC_append' (c d : List Ins) : sizeC (c ++ d) = sizeC c + sizeC d := sizeC_append c d

/-- Reading a value of a stack of addresses whose values are known as a list of bits. -/
lemma val_at (st : List ℕ) (s : St) (L : List Bool) (m v : ℕ) (h : st.map s = L)
    (h2 : L.take m = bits m v) {k : ℕ} (hk : k < m) :
    k < st.length ∧ s (st.getD k 0) = v.testBit k := by
  have hlen : (L.take m).length = m := by rw [h2]; simp [bits]
  have hL : m ≤ L.length := by rw [List.length_take] at hlen; omega
  have hstl : L.length = st.length := by rw [← h]; simp
  have hk' : k < st.length := by omega
  refine ⟨hk', ?_⟩
  rw [← getD_map_stack st s hk', h]
  have e1 : L.getD k false = (L.take m).getD k false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]
  rw [e1, h2]
  simp [bits, List.getD_eq_getElem?_getD, hk]

/-- Repackaged compile facts for a block. -/
lemma blk {U : ℕ → Prop} {n0 : ℕ} (d : List Ins) (st : List ℕ) (nx : ℕ) (hv : ValidC d st.length)
    (hlt : ∀ a ∈ st, a < nx) (hcl : ∀ a ∈ st, Cl U n0 nx a) (hn : n0 ≤ nx) (s : St)
    (hz : ZeroFrom nx s) :
    Fr U n0 nx (compileC d st nx).2.2 (compileC d st nx).1 ∧
    (compileC d st nx).1.length ≤ sizeC d ∧ (compileC d st nx).2.2 ≤ nx + sizeC d ∧
    (∀ a ∈ (compileC d st nx).2.1, a < (compileC d st nx).2.2 ∧
      Cl U n0 (compileC d st nx).2.2 a) ∧
    (compileC d st nx).2.1.map (runP (compileC d st nx).1 s) = runC d (st.map s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := compileC_spec (U := U) (n0 := n0) d st nx hv hlt hcl hn s hz
  exact ⟨compileC_fr d st nx hv hlt hcl hn, h3, h2, h5, h8⟩

/-! ### The program -/

/-- Parameters of the reduction circuit: width `n`, modulus `N`, multiplier `a`, the multiplier
circuits for `n` and `2n` bit factors, the addresses of the `n` input bits, and the first free bit. -/
structure RedP where
  n : ℕ
  N : ℕ
  a : ℕ
  c1 : List Ins
  c2 : List Ins
  ya : ℕ → ℕ
  nx0 : ℕ

namespace RedP
variable (R : RedP)

/-- The Barrett constant `⌊2^(2n)/N⌋`. -/
def mu : ℕ := 2 ^ (2 * R.n) / R.N

/-- Block 1: `p = a y`. -/
def B1 := compileC (cstC (bits R.n R.a) ++ R.c1) (lst R.ya R.n) R.nx0
def p1 : ℕ → ℕ := fun k => R.B1.2.1.getD k 0
def nx1 : ℕ := R.B1.2.2
/-- Block 2: `t = μ p`. -/
def B2 := compileC (cstC (bits (2 * R.n) R.mu) ++ R.c2) (lst R.p1 (2 * R.n)) R.nx1
def t2 : ℕ → ℕ := fun k => R.B2.2.1.getD k 0
def nx2 : ℕ := R.B2.2.2
/-- Block 3: the constant `N` on `n + 1` bits. -/
def B3 := compileC (cstC (bits (R.n + 1) R.N)) [] R.nx2
def N3 : ℕ → ℕ := fun k => R.B3.2.1.getD k 0
def nx3 : ℕ := R.B3.2.2
/-- Block 4: `u = q̂ N`, with `q̂` the bits `2n, ..., 3n-1` of `t`. -/
def qf : ℕ → ℕ := fun i => R.t2 (2 * R.n + i)
def B4 := compileC R.c1 (lst R.N3 R.n ++ lst R.qf R.n) R.nx3
def u4 : ℕ → ℕ := fun k => R.B4.2.1.getD k 0
def nx4 : ℕ := R.B4.2.2
/-- Block 5: `r' = p - u` on `n + 1` bits. -/
def P5 : List Asg := ripProg R.nx4 R.p1 R.u4 (R.n + 1)
def nx5 : ℕ := R.nx4 + 5 * (R.n + 1) + 1
def rf : ℕ → ℕ := fun k => R.nx4 + 5 * k + 2
/-- Block 6: `r' - N` and the borrow. -/
def P6 : List Asg := ripProg R.nx5 R.rf R.N3 (R.n + 1)
def nx6 : ℕ := R.nx5 + 5 * (R.n + 1) + 1
def df : ℕ → ℕ := fun k => R.nx5 + 5 * k + 2
def bb : ℕ := R.nx5 + 5 * (R.n + 1)
/-- Block 7: select. -/
def P7 : List Asg := muxProg R.nx6 R.rf R.df R.bb R.n
def nx7 : ℕ := R.nx6 + 3 * R.n
/-- The addresses of the result bits. -/
def out : ℕ → ℕ := fun i => R.nx6 + 3 * i + 2
/-- The whole program. -/
def prog : List Asg := R.B1.1 ++ R.B2.1 ++ R.B3.1 ++ R.B4.1 ++ R.P5 ++ R.P6 ++ R.P7

end RedP


lemma bits_length (m v : ℕ) : (bits m v).length = m := by simp [bits]

/-- Correctness, size and frame of the reduction circuit. -/
theorem red_all {U : ℕ → Prop} {n0 : ℕ} (R : RedP) (hn : 2 ≤ R.n)
    (hN1 : 2 ^ (R.n - 1) ≤ R.N) (hN2 : R.N < 2 ^ R.n) (ha : R.a < R.N)
    (hc1v : ValidC R.c1 (2 * R.n)) (hc1m : ComputesMul R.n R.c1)
    (hc2v : ValidC R.c2 (2 * (2 * R.n))) (hc2m : ComputesMul (2 * R.n) R.c2)
    (hn0 : n0 ≤ R.nx0) (hyl : ∀ k < R.n, R.ya k < R.nx0) (hyc : ∀ k < R.n, Cl U n0 R.nx0 (R.ya k))
    (s : St) (hz : ZeroFrom R.nx0 s) (y : ℕ) (hy : y < R.N)
    (hys : ∀ k < R.n, s (R.ya k) = y.testBit k) :
    Fr U n0 R.nx0 R.nx7 R.prog ∧
    R.prog.length ≤ 2 * sizeC R.c1 + sizeC R.c2 + (4 * R.n + 1) + 10 * (R.n + 1) + 3 * R.n ∧
    R.nx7 ≤ R.nx0 + (2 * sizeC R.c1 + sizeC R.c2 + (4 * R.n + 1) + 10 * (R.n + 1) + 3 * R.n + 2) ∧
    (∀ i < R.n, R.nx0 ≤ R.out i ∧ R.out i < R.nx7) ∧
    ∀ i < R.n, runP R.prog s (R.out i) = ((R.a * y) % R.N).testBit i := by
  have hNpos : 0 < R.N := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨hq1, hq2, hq3, hpM, hmuM⟩ := barrett_step R.n R.N R.a y hn hN1 hN2 ha hy
  obtain ⟨hmu1, hmu2⟩ := barrett_mu R.n R.N (by omega) hN1 hN2
  have hmu : R.mu = 2 ^ (2 * R.n) / R.N := rfl
  rw [← hmu] at hq1 hq2 hq3 hmuM
  -- abbreviations
  generalize hp : R.a * y = p at *
  generalize hqq : p * R.mu / 2 ^ (2 * R.n) = q at *
  have hlt2n : R.a < 2 ^ R.n := ha.trans hN2
  have hylt : y < 2 ^ R.n := hy.trans hN2
  -- Block 1
  have hv1 : ValidC (cstC (bits R.n R.a) ++ R.c1) (lst R.ya R.n).length := by
    apply validC_cstC_append
    rw [lst_length, bits_length, ← two_mul]; exact hc1v
  have hlt1 : ∀ x ∈ lst R.ya R.n, x < R.nx0 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact hyl k hk
  have hcl1 : ∀ x ∈ lst R.ya R.n, Cl U n0 R.nx0 x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact hyc k hk
  obtain ⟨f1, l1, a1, st1, v1⟩ := blk (U := U) (n0 := n0) _ _ _ hv1 hlt1 hcl1 hn0 s hz
  have hs1def : runP R.B1.1 s = runP R.B1.1 s := rfl
  have v1' : R.B1.2.1.map (runP R.B1.1 s) = runC R.c1 (bits R.n R.a ++ bits R.n y) := by
    have := v1
    rw [runC_append, runC_cstC, lst_map_eq_bits R.ya s R.n y hys] at this
    exact this
  have m1 := hc1m R.a y hlt2n hylt
  rw [hp] at m1
  have p1v : ∀ k < 2 * R.n, k < R.B1.2.1.length ∧ runP R.B1.1 s (R.p1 k) = p.testBit k :=
    fun k hk => val_at R.B1.2.1 _ _ (2 * R.n) p v1' m1 hk
  have p1m : ∀ k < 2 * R.n, R.p1 k < R.nx1 ∧ Cl U n0 R.nx1 (R.p1 k) :=
    fun k hk => st1 _ (getD_mem_stack _ (p1v k hk).1)
  have f1' : Fr U n0 R.nx0 R.nx1 R.B1.1 := f1
  have hz1 : ZeroFrom R.nx1 (runP R.B1.1 s) := f1'.zero hz
  -- Block 2
  have hv2 : ValidC (cstC (bits (2 * R.n) R.mu) ++ R.c2) (lst R.p1 (2 * R.n)).length := by
    apply validC_cstC_append
    rw [lst_length, bits_length, ← two_mul]; exact hc2v
  have hlt3 : ∀ x ∈ lst R.p1 (2 * R.n), x < R.nx1 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact (p1m k hk).1
  have hcl3 : ∀ x ∈ lst R.p1 (2 * R.n), Cl U n0 R.nx1 x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact (p1m k hk).2
  obtain ⟨f2, l2, a2, st2, v2⟩ := blk (U := U) (n0 := n0) _ _ _ hv2 hlt3 hcl3
    (hn0.trans f1'.mono) (runP R.B1.1 s) hz1
  have f2' : Fr U n0 R.nx1 R.nx2 R.B2.1 := f2
  have v2' : R.B2.2.1.map (runP R.B2.1 (runP R.B1.1 s))
      = runC R.c2 (bits (2 * R.n) R.mu ++ bits (2 * R.n) p) := by
    have := v2
    rw [runC_append, runC_cstC, lst_map_eq_bits R.p1 _ (2 * R.n) p (fun k hk => (p1v k hk).2)] at this
    exact this
  have m2 := hc2m R.mu p hmuM hpM
  have t2v : ∀ k < 2 * (2 * R.n), k < R.B2.2.1.length ∧
      runP R.B2.1 (runP R.B1.1 s) (R.t2 k) = (R.mu * p).testBit k :=
    fun k hk => val_at R.B2.2.1 _ _ (2 * (2 * R.n)) (R.mu * p) v2' m2 hk
  have t2m : ∀ k < 2 * (2 * R.n), R.t2 k < R.nx2 ∧ Cl U n0 R.nx2 (R.t2 k) :=
    fun k hk => st2 _ (getD_mem_stack _ (t2v k hk).1)
  have hz2 : ZeroFrom R.nx2 (runP R.B2.1 (runP R.B1.1 s)) := f2'.zero hz1
  -- Block 3
  have hv3 : ValidC (cstC (bits (R.n + 1) R.N)) ([] : List ℕ).length := validC_cstC _ _
  obtain ⟨f3, l3, a3, st3, v3⟩ := blk (U := U) (n0 := n0) _ [] _ hv3 (by simp) (by simp)
    (hn0.trans (f1'.mono.trans f2'.mono)) (runP R.B2.1 (runP R.B1.1 s)) hz2
  have f3' : Fr U n0 R.nx2 R.nx3 R.B3.1 := f3
  have v3' : R.B3.2.1.map (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s))) = bits (R.n + 1) R.N := by
    have h := v3
    rw [runC_cstC] at h
    simp only [List.map_nil, List.append_nil] at h
    exact h
  have N3v : ∀ k < R.n + 1, k < R.B3.2.1.length ∧
      runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s)) (R.N3 k) = R.N.testBit k :=
    fun k hk => val_at R.B3.2.1 _ _ (R.n + 1) R.N v3' (by rw [List.take_of_length_le (by simp [bits])]) hk
  have N3m : ∀ k < R.n + 1, R.N3 k < R.nx3 ∧ Cl U n0 R.nx3 (R.N3 k) :=
    fun k hk => st3 _ (getD_mem_stack _ (N3v k hk).1)
  have hz3 : ZeroFrom R.nx3 (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s))) := f3'.zero hz2
  -- Block 4
  have hv4 : ValidC R.c1 (lst R.N3 R.n ++ lst R.qf R.n).length := by
    rw [List.length_append, lst_length, lst_length, ← two_mul]; exact hc1v
  have hlt4 : ∀ x ∈ lst R.N3 R.n ++ lst R.qf R.n, x < R.nx3 := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact (N3m k (by omega)).1
    · obtain ⟨k, hk, rfl⟩ := mem_lst hx
      exact lt_of_lt_of_le (t2m _ (by omega)).1 f3'.mono
  have hcl4 : ∀ x ∈ lst R.N3 R.n ++ lst R.qf R.n, Cl U n0 R.nx3 x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := mem_lst hx; exact (N3m k (by omega)).2
    · obtain ⟨k, hk, rfl⟩ := mem_lst hx
      exact (t2m _ (by omega)).2.mono f3'.mono
  obtain ⟨f4, l4, a4, st4, v4⟩ := blk (U := U) (n0 := n0) _ _ _ hv4 hlt4 hcl4
    (hn0.trans (f1'.mono.trans (f2'.mono.trans f3'.mono)))
    (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s))) hz3
  have f4' : Fr U n0 R.nx3 R.nx4 R.B4.1 := f4
  have hq : ∀ i < R.n, runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s)) (R.qf i) = q.testBit i := by
    intro i hi
    have h1 : runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s)) (R.qf i)
        = runP R.B2.1 (runP R.B1.1 s) (R.qf i) := f3'.below _ (t2m _ (by omega)).1
    rw [h1]
    have h2 := (t2v (2 * R.n + i) (by omega)).2
    rw [show R.qf i = R.t2 (2 * R.n + i) from rfl, h2, ← hqq, Nat.testBit_div_two_pow,
      Nat.mul_comm R.mu p, Nat.add_comm i]
  have v4' : R.B4.2.1.map (runP R.B4.1 (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s))))
      = runC R.c1 (bits R.n R.N ++ bits R.n q) := by
    have := v4
    rw [List.map_append, lst_map_eq_bits R.N3 _ R.n R.N (fun k hk => (N3v k (by omega)).2),
      lst_map_eq_bits R.qf _ R.n q hq] at this
    exact this
  have m4 := hc1m R.N q hN2 hq3
  have u4v : ∀ k < 2 * R.n, k < R.B4.2.1.length ∧
      runP R.B4.1 (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s))) (R.u4 k) = (R.N * q).testBit k :=
    fun k hk => val_at R.B4.2.1 _ _ (2 * R.n) (R.N * q) v4' m4 hk
  have u4m : ∀ k < 2 * R.n, R.u4 k < R.nx4 ∧ Cl U n0 R.nx4 (R.u4 k) :=
    fun k hk => st4 _ (getD_mem_stack _ (u4v k hk).1)
  have hz4 : ZeroFrom R.nx4 (runP R.B4.1 (runP R.B3.1 (runP R.B2.1 (runP R.B1.1 s)))) := f4'.zero hz3
  -- name the states
  generalize hs1 : runP R.B1.1 s = s1 at *
  generalize hs2 : runP R.B2.1 s1 = s2 at *
  generalize hs3 : runP R.B3.1 s2 = s3 at *
  generalize hs4 : runP R.B4.1 s3 = s4 at *
  have b2 : ∀ t < R.nx1, s2 t = s1 t := fun t ht => by
    have := f2'.below s1 ht; rwa [hs2] at this
  have b3 : ∀ t < R.nx2, s3 t = s2 t := fun t ht => by
    have := f3'.below s2 ht; rwa [hs3] at this
  have b4 : ∀ t < R.nx3, s4 t = s3 t := fun t ht => by
    have := f4'.below s3 ht; rwa [hs4] at this
  have m12 := f2'.mono
  have m23 := f3'.mono
  have m34 := f4'.mono
  have m01 := f1'.mono
  -- numerics
  have hu_le : R.N * q ≤ p := by rw [Nat.mul_comm]; exact hq1
  have hr_lt : p - R.N * q < 2 * R.N := by
    have : p < q * R.N + 2 * R.N := by have := hq2; rw [Nat.add_mul] at this; exact this
    rw [Nat.mul_comm R.N q]; omega
  have hMpow : 2 ^ (R.n + 1) = 2 ^ R.n * 2 := pow_succ 2 R.n
  have hr_M : p - R.N * q < 2 ^ (R.n + 1) := by omega
  have hN_M : R.N < 2 ^ (R.n + 1) := by omega
  -- Block 5: r' = p - u
  have hxa1 : ∀ k < R.n + 1, R.p1 k < R.nx4 := fun k hk => by
    have := (p1m k (by omega)).1; omega
  have hya1 : ∀ k < R.n + 1, R.u4 k < R.nx4 := fun k hk => (u4m k (by omega)).1
  have hcx1 : ∀ k < R.n + 1, Cl U n0 R.nx4 (R.p1 k) := fun k hk =>
    (p1m k (by omega)).2.mono (by omega)
  have hcy1 : ∀ k < R.n + 1, Cl U n0 R.nx4 (R.u4 k) := fun k hk => (u4m k (by omega)).2
  have hn04 : n0 ≤ R.nx4 := by omega
  have f5 : Fr U n0 R.nx4 R.nx5 R.P5 := ripProg_fr hn04 R.p1 R.u4 (R.n + 1) hxa1 hya1 hcx1 hcy1
  obtain ⟨r1, r2, r3, r4⟩ := ripProg_run R.nx4 R.p1 R.u4 (R.n + 1) hxa1 hya1 s4 hz4
  have r1' : ∀ t < R.nx4, runP R.P5 s4 t = s4 t := r1
  have r4' : ∀ k < R.n + 1, runP R.P5 s4 (R.rf k)
      = dbit (fun j => s4 (R.p1 j)) (fun j => s4 (R.u4 j)) k := r4
  generalize hs5 : runP R.P5 s4 = s5 at r1' r4'
  have hz5 : ZeroFrom R.nx5 s5 := by rw [← hs5]; exact f5.zero hz4
  have hxs : ∀ k < R.n + 1, s4 (R.p1 k) = (p % 2 ^ (R.n + 1)).testBit k := by
    intro k hk
    have e1 : s4 (R.p1 k) = s1 (R.p1 k) := by
      rw [b4 _ (by have := (p1m k (by omega)).1; omega), b3 _ (by have := (p1m k (by omega)).1; omega),
        b2 _ (p1m k (by omega)).1]
    rw [e1, (p1v k (by omega)).2, Nat.testBit_mod_two_pow]
    simp [hk]
  have hys' : ∀ k < R.n + 1, s4 (R.u4 k) = ((R.N * q) % 2 ^ (R.n + 1)).testBit k := by
    intro k hk
    rw [(u4v k (by omega)).2, Nat.testBit_mod_two_pow]
    simp [hk]
  obtain ⟨d1, e1', _, bits1⟩ := ripple_final (R.n + 1) (p % 2 ^ (R.n + 1)) ((R.N * q) % 2 ^ (R.n + 1))
    (fun j => s4 (R.p1 j)) (fun j => s4 (R.u4 j)) hxs hys' (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity))
  have hD1 : sumBits (dbit (fun j => s4 (R.p1 j)) (fun j => s4 (R.u4 j))) (R.n + 1) = p - R.N * q := by
    refine ripple_diff _ _ _ (2 ^ (R.n + 1)) (p - R.N * q) _ d1 hr_M (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (by cases (rbit _ _ _) <;> simp) e1' ?_
    rw [Nat.mod_add_mod]; congr 1; omega
  have hr5 : ∀ k < R.n + 1, s5 (R.rf k) = (p - R.N * q).testBit k := by
    intro k hk
    rw [r4' k hk, bits1 k hk, hD1]
  -- Block 6: r' - N
  have hxa2 : ∀ k < R.n + 1, R.rf k < R.nx5 := fun k hk => by
    simp only [RedP.rf, RedP.nx5]; omega
  have hya2 : ∀ k < R.n + 1, R.N3 k < R.nx5 := fun k hk => by
    have := (N3m k hk).1; have : R.nx4 ≤ R.nx5 := by simp only [RedP.nx5]; omega
    omega
  have hcx2 : ∀ k < R.n + 1, Cl U n0 R.nx5 (R.rf k) := fun k hk =>
    Or.inr ⟨by simp only [RedP.rf]; omega, hxa2 k hk⟩
  have hcy2 : ∀ k < R.n + 1, Cl U n0 R.nx5 (R.N3 k) := fun k hk =>
    (N3m k hk).2.mono (by simp only [RedP.nx5]; omega)
  have hn05 : n0 ≤ R.nx5 := by simp only [RedP.nx5]; omega
  have f6 : Fr U n0 R.nx5 R.nx6 R.P6 := ripProg_fr hn05 R.rf R.N3 (R.n + 1) hxa2 hya2 hcx2 hcy2
  obtain ⟨q1, q2, q3, q4⟩ := ripProg_run R.nx5 R.rf R.N3 (R.n + 1) hxa2 hya2 s5 hz5
  have q1' : ∀ t < R.nx5, runP R.P6 s5 t = s5 t := q1
  have q3' : runP R.P6 s5 R.bb = rbit (fun j => s5 (R.rf j)) (fun j => s5 (R.N3 j)) (R.n + 1) :=
    q3 (R.n + 1) le_rfl
  have q4' : ∀ k < R.n + 1, runP R.P6 s5 (R.df k)
      = dbit (fun j => s5 (R.rf j)) (fun j => s5 (R.N3 j)) k := q4
  generalize hs6 : runP R.P6 s5 = s6 at q1' q3' q4'
  have hz6 : ZeroFrom R.nx6 s6 := by rw [← hs6]; exact f6.zero hz5
  have hNs : ∀ k < R.n + 1, s5 (R.N3 k) = R.N.testBit k := by
    intro k hk
    have h1 := (N3m k hk).1
    rw [r1' _ (by omega), b4 _ h1]
    exact (N3v k hk).2
  have hr5' : ∀ k < R.n + 1, (fun j => s5 (R.rf j)) k = (p - R.N * q).testBit k := hr5
  obtain ⟨g1, g2, g3, g4⟩ := ripple_final (R.n + 1) (p - R.N * q) R.N (fun j => s5 (R.rf j))
    (fun j => s5 (R.N3 j)) hr5' hNs hr_M hN_M
  -- Block 7: select
  have hra : ∀ i < R.n, R.rf i < R.nx6 := fun i hi => by simp only [RedP.rf, RedP.nx6, RedP.nx5]; omega
  have hda : ∀ i < R.n, R.df i < R.nx6 := fun i hi => by simp only [RedP.df, RedP.nx6, RedP.nx5]; omega
  have hbb : R.bb < R.nx6 := by simp only [RedP.bb, RedP.nx6]; omega
  have hn06 : n0 ≤ R.nx6 := by simp only [RedP.nx6, RedP.nx5]; omega
  have f7 : Fr U n0 R.nx6 R.nx7 R.P7 := muxProg_fr hn06 R.rf R.df R.bb R.n hra hda hbb
    (fun i hi => Or.inr ⟨by simp only [RedP.rf]; omega, hra i hi⟩)
    (fun i hi => Or.inr ⟨by simp only [RedP.df, RedP.nx5]; omega, hda i hi⟩)
    (Or.inr ⟨by simp only [RedP.bb, RedP.nx5]; omega, hbb⟩)
  obtain ⟨u1, u2, u3⟩ := muxProg_run R.nx6 R.rf R.df R.bb R.n hra hda hbb s6 hz6
  have hprog : runP R.prog s = runP R.P7 s6 := by
    simp only [RedP.prog, runP_append]
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
  have fall : Fr U n0 R.nx0 R.nx7 R.prog :=
    (((((f1'.append f2').append f3').append f4').append f5).append f6).append f7
  refine ⟨fall, ?_, ?_, ?_, ?_⟩
  · have e1 := l1; have e2 := l2; have e3 := l3; have e4 := l4
    simp only [sizeC_append, sizeC_cstC, bits_length] at e1 e2 e3
    have e5 : R.P5.length = 5 * (R.n + 1) := ripProg_length _ _ _ _
    have e6 : R.P6.length = 5 * (R.n + 1) := ripProg_length _ _ _ _
    have e7 : R.P7.length = 3 * R.n := muxProg_length _ _ _ _ _
    simp only [RedP.prog, List.length_append]
    have : (R.B1.1).length ≤ R.n + sizeC R.c1 := e1
    have : (R.B2.1).length ≤ 2 * R.n + sizeC R.c2 := e2
    have : (R.B3.1).length ≤ R.n + 1 := e3
    have : (R.B4.1).length ≤ sizeC R.c1 := e4
    omega
  · have e1 := a1; have e2 := a2; have e3 := a3; have e4 := a4
    simp only [sizeC_append, sizeC_cstC, bits_length] at e1 e2 e3
    have h1 : R.nx1 ≤ R.nx0 + (R.n + sizeC R.c1) := e1
    have h2 : R.nx2 ≤ R.nx1 + (2 * R.n + sizeC R.c2) := e2
    have h3 : R.nx3 ≤ R.nx2 + (R.n + 1) := e3
    have h4 : R.nx4 ≤ R.nx3 + sizeC R.c1 := e4
    simp only [RedP.nx7, RedP.nx6, RedP.nx5]
    omega
  · intro i hi
    have : R.nx0 ≤ R.nx6 := by simp only [RedP.nx6, RedP.nx5]; omega
    simp only [RedP.out, RedP.nx7]
    omega
  · intro i hi
    rw [hprog]
    have hv := u3 i hi
    have e0 : R.out i = R.nx6 + 3 * i + 2 := rfl
    rw [e0]
    show runP (muxProg R.nx6 R.rf R.df R.bb R.n) s6 (R.nx6 + 3 * i + 2) = _
    rw [hv]
    have hrs : s6 (R.rf i) = (p - R.N * q).testBit i := by
      rw [q1' _ (by have := hra i hi; simp only [RedP.rf, RedP.nx5] at *; omega)]
      exact hr5 i (by omega)
    have hds : s6 (R.df i) = (sumBits (dbit (fun j => s5 (R.rf j)) (fun j => s5 (R.N3 j))) (R.n + 1)).testBit i := by
      rw [q4' i (by omega), g4 i (by omega)]
    have hbs : s6 R.bb = decide (p - R.N * q < R.N) := by
      rw [q3', g3]
    rw [hrs, hds, hbs]
    have hmod := barrett_mod R.N p q hq1 hq2
    rw [Nat.mul_comm q R.N] at hmod
    by_cases hlt : p - R.N * q < R.N
    · rw [hmod, if_pos hlt]
      simp only [hlt, decide_true, Bool.true_and]
      generalize (p - R.N * q).testBit i = a'
      generalize (sumBits (dbit (fun j => s5 (R.rf j)) (fun j => s5 (R.N3 j))) (R.n + 1)).testBit i = d'
      cases a' <;> cases d' <;> rfl
    · rw [hmod, if_neg hlt]
      simp only [hlt, decide_false, Bool.false_and, Bool.xor_false]
      have : sumBits (dbit (fun j => s5 (R.rf j)) (fun j => s5 (R.N3 j))) (R.n + 1)
          = p - R.N * q - R.N := by
        have h := g2
        rw [g3] at h
        simp only [hlt, decide_false, Bool.toNat_false, zero_mul, add_zero] at h
        omega
      rw [this]

end U10C2
