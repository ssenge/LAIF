import U05CM_Generic
import U05T1_Depth
import U05C2_Content

namespace U05CM
open PolyFactor U05T1 U05C2

def depth (n : ℕ) := 2 * Nat.log 2 n + 1
def bits (n : ℕ) := (Nat.log 2 n + 2) ^ 2
def trials (n : ℕ) := 2 * (Nat.log 2 n + 2)

/-- The roots correspond to the nonconstant remainders of the squarefree pieces.
The edge and order conditions are those of [1, Algorithm 3, Lemma 7]. -/
structure Forest (n t : ℕ) where
  roots : List RT
  valid : ∀ a ∈ roots, Wf n t a
  total : degSum roots ≤ n

variable {n t : ℕ}

def degrees (F : Forest n t) (k : ℕ) : List ℕ :=
  (levelAt k F.roots).map fun a => a.degs.sum

def nodes (F : Forest n t) : ℕ :=
  ((List.range (depth n)).map fun k => (degrees F k).length).sum

noncomputable def charge (F : Forest n t) (X : ℕ → ℝ) : ℝ :=
  ((List.range (depth n)).map fun k => ((degrees F k).map X).sum).sum

theorem forest_complete (F : Forest n t) (k : ℕ) (hk : depth n ≤ k) :
    levelAt k F.roots = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  rw [levelAt_flatMap] at hb
  obtain ⟨a, ha, hba⟩ := List.mem_flatMap.mp hb
  have hs : a.degs.sum ≤ degSum F.roots :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [levels_cover (F.valid a ha) (hs.trans F.total) k hk] at hba
  simp at hba

theorem degree_budget (F : Forest n t) (k : ℕ) :
    (degrees F k).sum ≤ n ∧ ∀ m ∈ degrees F k, 1 ≤ m := by
  obtain ⟨hw, hs⟩ := levelAt_wf k F.roots F.valid
  refine ⟨hs.trans F.total, ?_⟩
  intro m hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have h := hw a ha
  have hlo := length_mul_succ_le t a.degs h.degs_gt
  have hlen : 1 ≤ a.degs.length := List.length_pos_iff.mpr h.degs_ne
  have : 0 < a.degs.length * (t + 1) := Nat.mul_pos hlen (Nat.succ_pos t)
  omega

theorem charge_le (F : Forest n t) {X : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hx : ∀ m, 1 ≤ m → m ≤ n → X m ≤ m * u) :
    charge F X ≤ (depth n : ℝ) * (n * u) := by
  unfold charge
  have h := sum_le_length_mul (List.range (depth n))
    (fun k => ((degrees F k).map X).sum) (n * u) (by
      intro k _
      obtain ⟨hs, hp⟩ := degree_budget F k
      refine (sum_le_mul_of_le (degrees F k) X u ?_).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hu)
      exact fun m hm => hx m (hp m hm) ((List.le_sum_of_mem hm).trans hs))
  rwa [List.length_range] at h

theorem nodes_le (F : Forest n t) : nodes F ≤ depth n * n := by
  have h := charge_le F (X := fun _ => 1) (u := 1) zero_le_one
    (fun m hm _ => by rw [mul_one]; exact_mod_cast hm)
  have he : (nodes F : ℝ) = charge F (fun _ => 1) := by
    simp only [nodes, Nat.cast_list_sum, List.map_map, Function.comp_def, charge, sum_map_const, mul_one]
  rw [← he, mul_one] at h
  exact_mod_cast h

/-- Prime divisors of the order are at most m. At most m successful divisions
and at most m unsuccessful tests suffice for trial division. -/
theorem trial_budget {a : RT} (ha : Wf n t a) :
    (∀ p : ℕ, p.Prime → p ∣ a.d → p ≤ a.degs.sum) ∧
    a.degs.sum + Nat.log 2 a.d ≤ 2 * a.degs.sum := by
  have hpos : ∀ x ∈ a.degs, 0 < x := fun x hx => (Nat.zero_le t).trans_lt (ha.degs_gt x hx)
  have hd := ha.d_dvd.trans (lcmList_dvd_prod a.degs)
  refine ⟨fun p hp h => prime_le_sum hp _ hpos (h.trans hd), ?_⟩
  have hb := (Nat.le_of_dvd (PolyFactor.prod_pos a.degs hpos) hd).trans (prod_le_two_sum a.degs)
  have h := Nat.log_mono_right (b := 2) hb
  rw [Nat.log_pow (by norm_num : 1 < 2)] at h
  omega

theorem slow_precision (F : Forest n t) (ht : 1 ≤ t) (k : ℕ) (a : RT)
    (ha : a ∈ levelAt k F.roots) : a.d < 2 ^ ell n t := by
  obtain ⟨hw, hs⟩ := levelAt_wf k F.roots F.valid
  have h := hw a ha
  have hm : a.degs.sum ≤ degSum (levelAt k F.roots) :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact (Nat.le_of_dvd (lcmList_pos (fun x hx => (Nat.zero_le t).trans_lt (h.degs_gt x hx)))
    h.d_dvd).trans_lt (lcmList_lt_two_pow ht h.degs_gt (hm.trans (hs.trans F.total)))

theorem order_inherited {M : ℕ} (k : ℕ) (roots : List RT) (hw : ∀ a ∈ roots, Wf n t a)
    (hdiv : ∀ a ∈ roots, a.d ∣ M) : ∀ a ∈ levelAt k roots, a.d ∣ M := by
  induction k generalizing roots with
  | zero => exact hdiv
  | succ k ih =>
    rw [levelAt]
    apply ih
    · intro a ha
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact (hw b hb).kids a hab
    · intro a ha
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact ((hw b hb).edge a hab).2.1.trans (hdiv b hb)

/-- Degree counters for the squarefree pieces, the full recursion and the
recursion after extraction. M is the lcm of the input factor degrees. -/
structure Trace (n t M : ℕ) where
  pieces : List ℕ
  positive : ∀ m ∈ pieces, 1 ≤ m
  sum_le : pieces.sum ≤ n
  fast : Forest n 0
  slow : Forest n t
  order_pos : 0 < M
  divides : ∀ a ∈ fast.roots, a.d ∣ M

theorem fast_precision {M : ℕ} (R : Trace n t M) (h : M < 2 ^ bits n)
    (k : ℕ) (a : RT) (ha : a ∈ levelAt k R.fast.roots) : a.d < 2 ^ bits n :=
  (Nat.le_of_dvd R.order_pos (order_inherited k _ R.fast.valid R.divides a ha)).trans_lt h

end U05CM
