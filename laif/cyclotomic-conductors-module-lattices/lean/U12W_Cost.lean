import CycG

/-!
# Bit lengths and operation counts of Theorem 20

The four primitives are exact arithmetic, Gram-Schmidt with basis reduction,
canonical filtration and enumeration of one node at level zero. The filtration
multiplier is measured at m* and the exponent C is uniform over the chain.
The size estimates use integral upper bounds on binary logarithms.
-/

namespace U12W
open CycE

def m (C c k J : ℕ) := CycB.mStar C c.totient (kstar k c J) (bigP c)

/-- Theorem 3(a) with binary logarithms rounded upwards. -/
def factor (quantum : Bool) (C c k J : ℕ) :=
  let M := m C c k J
  let l := Nat.log 2 M + 1
  if quantum then 2 ^ (C * l ^ 2)
  else 2 ^ (C * (Nat.log 2 (2 * c.totient) + 1) * l) * M ^ C

def dim (c k : ℕ) := (k+1) * c.totient

/-- Upper bounds for the bit lengths in the ambient basis and a reduced basis. -/
def radiusBits (C N J β : ℕ) := (1 + J * N * β) ^ C
def ambientBits (C N J β : ℕ) := 7 * N * (β + radiusBits C N J β + N + J)
def phiBits (C N J β : ℕ) :=
  N^2 + N * ambientBits C N J β + N * (ambientBits C N J β + N) +
    (N * (radiusBits C N J β + 1 + J) + N^2)
def queryBits (C N J β : ℕ) :=
  β + 2 * N^2 + 2 * N^3 * (phiBits C N J β + ambientBits C N J β + 2*N + 1)

/-- Bit lengths of the radius, ambient Gram matrix, inverse metric, determinant
bound, reduced vectors, power basis and both matrices of a query. -/
structure Sizes where
  radius : ℕ
  gram : ℕ
  inverseRoot : ℕ
  height : ℕ
  reduced : ℕ
  powerBasis : ℕ
  encoding : ℕ

/-- Our own statement; [1, Theorem 11.14(b), Step 3 and Corollary 11.17] give only
polynomial bounds. Local estimates
for a reduced basis. The determinant loss of the projected ring contributes n².
The inverse metric enters through its square root. -/
def BitEstimates (C N J β : ℕ) (s : Sizes) : Prop :=
  s.radius ≤ radiusBits C N J β ∧
  s.gram ≤ 7 * N * (β + s.radius + Nat.log 2 N + Nat.log 2 J) ∧
  s.inverseRoot ≤ N * (s.gram + Nat.log 2 N) ∧
  s.height ≤ N * (s.radius + 1 + Nat.log 2 J) + N^2 ∧
  s.reduced ≤ N^2 + N * s.gram + s.inverseRoot + s.height ∧
  s.powerBasis ≤ 2 * N^2 ∧
  s.encoding ≤ β + s.powerBasis + 2 * N^3 * (s.reduced + s.gram + 2 * Nat.log 2 N + 1)

theorem encoding_le {C N J β : ℕ} {s : Sizes} (h : BitEstimates C N J β s) :
    s.reduced ≤ phiBits C N J β ∧ s.encoding ≤ queryBits C N J β := by
  obtain ⟨hr, hg, ha, hh, hb, hp, hd⟩ := h
  have hn := Nat.log_le_self 2 N
  have hj := Nat.log_le_self 2 J
  have hg' : s.gram ≤ ambientBits C N J β := by
    refine hg.trans ?_
    unfold ambientBits
    gcongr
  have ha' : s.inverseRoot ≤ N * (ambientBits C N J β + N) := by
    refine ha.trans ?_
    gcongr
  have hh' : s.height ≤ N * (radiusBits C N J β + 1 + J) + N^2 := by
    refine hh.trans ?_
    gcongr
  have hb' : s.reduced ≤ phiBits C N J β := by
    refine hb.trans ?_
    unfold phiBits
    gcongr
  refine ⟨hb', hd.trans ?_⟩
  unfold queryBits
  gcongr

/-- With s orthogonal coordinates and at most b choices per coordinate,
the nonroot nodes number at most s b^s. -/
def nodes (s b : ℕ) := ∑ i ∈ Finset.range s, b ^ (i+1)

theorem nodes_le {C c k J s b : ℕ} (hc : 3 ≤ c) (hC : 1 ≤ C)
    (hj : J + 1 ≤ 2 * kstar k c J) (hs : s ≤ J) (hb : b ≤ 2^(J+2)) :
    nodes s b ≤ J * m C c k J := by
  let K := kstar k c J
  let r := bigP c
  have hr : 2 ≤ r := bigP_ge_two (by omega)
  have hk : J + 1 ≤ 2 * K := hj
  have hk' : J + 2 ≤ (K + r)^2 := by
    nlinarith [Nat.mul_le_mul_left K hr, Nat.mul_le_mul hr hr]
  have he : (J+2) * J ≤ C * (K + r)^4 := by
    calc
      _ ≤ (K+r)^2 * (K+r)^2 := Nat.mul_le_mul hk' (by omega)
      _ = (K+r)^4 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ hC
  have hn := CycG.two_le_totient c hc
  have hm : 2 ^ ((J+2)*J) ≤ m C c k J := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans ?_
    unfold m CycB.mStar
    exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  calc
    nodes s b ≤ ∑ _i ∈ Finset.range s, m C c k J := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < s := Finset.mem_range.mp hi
      refine (Nat.pow_le_pow_left hb (i+1)).trans ?_
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (by omega : i+1 ≤ J))).trans hm
    _ = s * m C c k J := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

structure Charge where
  size : Sizes
  arithmetic : ℕ
  filterCost : ℕ
  gramSchmidt : ℕ

def Charge.total (q : Charge) := q.arithmetic + q.filterCost + q.gramSchmidt

structure Ledger where
  setup : ℕ
  call : ℕ → Charge
  branches : ℕ
  perNode : ℕ
  finish : ℕ

def Ledger.time (L : Ledger) (t s : ℕ) :=
  L.setup + (∑ i ∈ Finset.range (t+2), (L.call i).total) +
    nodes s L.branches * L.perNode + L.finish

def work (C N J β : ℕ) := 1 + N + J + queryBits C N J β
def filterBound (C N J β F : ℕ) := F * work C N J β ^ C
def callBound (C N J β F : ℕ) :=
  work C N J β ^ C + filterBound C N J β F +
    (work C N J β + filterBound C N J β F)^C

/-- A polynomial in the dimensions, bit length, m*, level count and filtration multiplier. -/
def polynomial (C N J β M levels F : ℕ) :=
  (J+1) * work C N J β ^ C + levels * callBound C N J β F +
    J * M * work C N J β ^ C + work C N J β ^ C

/-- Our own statement of explicit bounds; [1, Corollary 11.17 and Theorem 11.14(b)] give
polynomial bounds. Arithmetic for J comparisons,
radius selection, intersections, and output. -/
def ArithmeticCost (L : Ledger) (C N J β t : ℕ) : Prop :=
  L.setup ≤ (J+1) * work C N J β ^ C ∧ L.finish ≤ work C N J β ^ C ∧
  ∀ i, i < t+2 → (L.call i).arithmetic ≤ (1 + N + J + (L.call i).size.encoding)^C

/-- Our own statement of explicit bounds; [1, Theorem 11.14(b), Step 3] gives polynomial
bounds. Orthogonalization and basis reduction
are charged on the input plus the length of the filtration answer. -/
def GramSchmidtCost (L : Ledger) (C N J t : ℕ) : Prop :=
  ∀ i, i < t+2 → (L.call i).gramSchmidt ≤
    (1 + N + J + (L.call i).size.encoding + (L.call i).filterCost)^C

/-- [1, Theorem A and Theorem 11.14(b)]. The filtration primitive at a divisor of c, with
rank bounded by k*, has multiplier F from Theorem 3(a). The classical form is a bound that
holds for every run, which is stronger than the bound on the expected number of steps of
the randomized search in [1, Theorem A]; the quantum form is that of [1, Theorem B]. -/
def FiltrationCost (L : Ledger) (C N J t F c K : ℕ) (rank conductor : ℕ → ℕ) : Prop :=
  ∀ i, i < t+2 → conductor i ∣ c → rank i ≤ K →
    (L.call i).filterCost ≤ F * (1 + N + J + (L.call i).size.encoding)^C

/-- [1, Theorem 11.14(b), Step 4]. Branches per orthogonal coordinate and
arithmetic per node for a reduced basis of rank s. -/
def EnumerationCost (L : Ledger) (C N J β s : ℕ) : Prop :=
  s ≤ J → (L.branches - 1)^2 ≤ (J+1) * 2^(s+1) ∧ L.perNode ≤ work C N J β ^ C

theorem total_le {L : Ledger} {C c k J β t s F : ℕ} {rank conductor : ℕ → ℕ}
    (hc : 3 ≤ c) (hC : 1 ≤ C) (hj : J + 1 ≤ 2 * kstar k c J)
    (ht : t ≤ Nat.log 2 c) (hs : s ≤ J)
    (hq : ∀ i, i < t+2 → conductor i ∣ c ∧ rank i ≤ kstar k c J)
    (bits : ∀ i, i < t+2 → BitEstimates C (dim c k) J β (L.call i).size)
    (a : ArithmeticCost L C (dim c k) J β t)
    (g : GramSchmidtCost L C (dim c k) J t)
    (f : FiltrationCost L C (dim c k) J t F c (kstar k c J) rank conductor)
    (e : EnumerationCost L C (dim c k) J β s) :
    L.time t s ≤ polynomial C (dim c k) J β (m C c k J) (Nat.log 2 c + 2) F := by
  let N := dim c k
  have calls : ∀ i, i < t+2 → (L.call i).total ≤ callBound C N J β F := by
    intro i hi
    have hw : 1 + N + J + (L.call i).size.encoding ≤ work C N J β :=
      Nat.add_le_add_left (encoding_le (bits i hi)).2 _
    have hf : (L.call i).filterCost ≤ filterBound C N J β F :=
      (f i hi (hq i hi).1 (hq i hi).2).trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_left hw _))
    exact Nat.add_le_add (Nat.add_le_add ((a.2.2 i hi).trans (Nat.pow_le_pow_left hw _)) hf)
      ((g i hi).trans (Nat.pow_le_pow_left (Nat.add_le_add hw hf) _))
  have sum : (∑ i ∈ Finset.range (t+2), (L.call i).total) ≤
      (Nat.log 2 c + 2) * callBound C N J β F := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (t+2), callBound C N J β F :=
        Finset.sum_le_sum (fun i hi => calls i (Finset.mem_range.mp hi))
      _ = (t+2) * callBound C N J β F := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hb : L.branches ≤ 2^(J+2) := by
    have hh : L.branches - 1 ≤ 2^(J+1) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _) ?_
      rw [sq (2^(J+1) : ℕ)]
      exact (e hs).1.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)))
    have hp : 1 ≤ 2^(J+1) := Nat.one_le_two_pow
    change L.branches ≤ 2 ^ ((J + 1) + 1)
    rw [pow_succ 2 (J+1)]
    omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.1 sum)
    (Nat.mul_le_mul (nodes_le hc hC hj hs hb) (e hs).2)) a.2.1

end U12W
