import Units.T03_Ell_real
import U05Z_Checked

/-!
# Large degrees in Theorem 1

Lean: cost model with named primitive costs.

The primitives are one order finding trial [1, Algorithm 1, Proposition 2],
power sequences and splitting [1, Algorithm 3, Proposition 8, Theorem 10],
and smooth integer factorization [1, Proposition 9].

For a level of disjoint factors, the degree sum bounds the first two
charges. The number of nodes bounds the third. The precision is
ℓ = ⌈(n/t) log₂ n⌉ + 1 and the smoothness and bit size parameter is n + 2.
-/

namespace U05B
open PolyFactor U05C2 U05CM Targets

/-- Disjoint nodes of [1, Algorithm 3] with the depth bound of [1, Lemma 7].
Each node lists the degrees of its irreducible factors. -/
def Levels (c n t : ℕ) (ls : List (List (List ℕ))) : Prop :=
  ls.length ≤ c * (Nat.log 2 n + 1) ∧ ∀ lv ∈ ls, ValidLevel n t lv

/-- An order dividing the lcm fits the order register. Its prime divisors
are at most n and its binary length is strictly less than n + 2. -/
theorem order_size {n t d : ℕ} {lv : List (List ℕ)} {ds : List ℕ}
    (ht : 1 ≤ t) (hv : ValidLevel n t lv) (hm : ds ∈ lv) (hd : d ∣ lcmList ds) :
    d < 2 ^ ellReal n t ∧ (∀ p : ℕ, p.Prime → p ∣ d → p ≤ n) ∧
      Nat.log 2 d + 1 < n + 2 := by
  have hs : ds.sum ≤ n := by
    refine le_trans ?_ hv.2
    rw [List.sum_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem hm)
  have hg := (hv.1 ds hm).2
  have hp : ∀ a ∈ ds, 0 < a := fun a ha => (Nat.zero_le t).trans_lt (hg a ha)
  have hdiv := hd.trans (lcmList_dvd_prod ds)
  have hle : d ≤ 2 ^ n :=
    (Nat.le_of_dvd (PolyFactor.prod_pos ds hp) hdiv).trans
      ((prod_le_two_sum ds).trans (Nat.pow_le_pow_right (by norm_num) hs))
  have hl := Nat.log_mono_right (b := 2) hle
  rw [Nat.log_pow (by norm_num : 1 < 2)] at hl
  exact ⟨(Nat.le_of_dvd (lcmList_pos hp) hd).trans_lt (lcmList_lt_two_pow_real ht hg hs),
    fun p hpr hpd => (prime_le_sum hpr ds hp (hpd.trans hdiv)).trans hs, by omega⟩

/-- Independent order trials until success, followed by the power sequences
and splitting at degree m. -/
noncomputable def work (P : Prims) (b : ℕ) (L : ℝ) (m : ℕ) : ℝ :=
  repeatCost P.pc1 (P.Cord m b L) + P.Cstep m b L

/-- Expected bit charge of one level, including one order factorization per node. -/
noncomputable def levelCost (P : Prims) (n t : ℕ) (L : ℝ) (lv : List (List ℕ)) : ℝ :=
  (lv.map fun ds => work P (ellReal n t) L ds.sum + P.Cfac (n + 2) L).sum

/-- The order and splitting charge per degree and per bit is subpolynomial. -/
theorem work_bound {P : Prims} (ho : OrderBound P) (hs : StepBound P) :
    ∃ R, Bnd 0 R ∧ ∀ n m b : ℕ, ∀ L : ℝ, 1 ≤ m → m ≤ n → 1 ≤ b → 2 ≤ L →
      work P b L m ≤ (b : ℝ) * R n L * m := by
  obtain ⟨⟨O, hO, hOrd⟩, hp, hp1⟩ := ho
  obtain ⟨S, hS, hStep⟩ := hs
  refine ⟨_, Bnd.add (Bnd.const_mul (1 / P.pc1) (by positivity) hO) hS, ?_⟩
  intro n m b L hm hmn hb hL
  unfold work
  rw [repeatCost_eq hp hp1]
  calc
    _ ≤ (m * (b : ℝ) * O n L) / P.pc1 + m * (b : ℝ) * S n L :=
      add_le_add (div_le_div_of_nonneg_right (hOrd n m b L hm hmn hb hL).2 hp.le)
        (hStep n m b L hm hmn hb hL).2
    _ = _ := by ring

/-- The smooth integer bound at size n + 2 still has exponent one. -/
theorem factor_bound {P : Prims} (hf : FactorOrderBound P) :
    ∃ F, Bnd 1 F ∧ ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → P.Cfac (n + 2) L ≤ F n L := by
  obtain ⟨U, hu, h⟩ := hf
  have hsize : SBnd 1 (fun n => ((n + 2 : ℕ) : ℝ)) := by
    intro η hη
    refine ⟨3, by norm_num, fun n hn => ⟨by positivity, ?_⟩⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + η) :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    rw [Real.rpow_one] at hpow
    push_cast
    linarith
  have hu' : Bnd 1 (fun n L => n * U n L) := Bnd.mulE Bnd.nat hu (by norm_num)
  have hb := hu'.comp (N := fun n => n + 2) hsize (by intros; omega) zero_le_one zero_le_one
  rw [one_mul] at hb
  exact ⟨_, hb, fun n L _ hL => (h (n + 2) L (by omega) hL).2⟩

/-- The two sums on a level are bounded by n times the charge per degree
and n/t times the charge per order, respectively. -/
theorem level_sum {P : Prims} {n t : ℕ} {L R F : ℝ} {lv : List (List ℕ)}
    (ht : 1 ≤ t) (hv : ValidLevel n t lv) (hr : 0 ≤ R) (hf : 0 ≤ F)
    (hw : ∀ m : ℕ, 1 ≤ m → m ≤ n → work P (ellReal n t) L m ≤ R * m)
    (hfac : P.Cfac (n + 2) L ≤ F) :
    levelCost P n t L lv ≤ R * n + ((n : ℝ) / t) * F := by
  have hnode : ∀ ds ∈ lv, work P (ellReal n t) L ds.sum + P.Cfac (n + 2) L ≤
      R * ds.sum + F := by
    intro ds hm
    have hs : ds.sum ≤ n := by
      refine le_trans ?_ hv.2
      rw [List.sum_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem hm)
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr (hv.1 ds hm).1)
    have hpos : 1 ≤ ds.sum :=
      (ht.trans ((hv.1 ds hm).2 a ha).le).trans (List.le_sum_of_mem ha)
    exact add_le_add (hw _ hpos hs) hfac
  unfold levelCost
  refine (PolyFactor.sum_map_le lv _ _ hnode).trans ?_
  rw [List.sum_map_add, PolyFactor.sum_map_mul, PolyFactor.sum_map_sum_cast,
    PolyFactor.sum_map_const]
  have hlen : (lv.length : ℝ) ≤ ((n / t : ℕ) : ℝ) := by
    exact_mod_cast level_length_le ht hv
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hv.2) hr)
    (mul_le_mul_of_nonneg_right (hlen.trans Nat.cast_div_le) hf)

/-- The real precision costs at most the integer precision plus one
binary logarithm and one bit. -/
theorem precision_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    Bnd (γ / (1 + γ)) (fun n _ => (ellReal n (tpar γ n) : ℝ)) := by
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have h := Bnd.add (sb_ell γ hγ).toBnd (Bnd.logn.mono_exp hg)
  refine h.of_le (fun n L => by positivity) ?_
  intro n L hn _
  have he := ellReal_le_ell_add (n := n) (one_le_tpar hγ hn)
  rw [add_assoc] at he
  exact_mod_cast he

/-- For every admissible list the sum over levels has exponent
1 + γ/(1+γ), uniformly in the field size. -/
theorem levels_bound {P : Prims} (ho : OrderBound P) (hs : StepBound P)
    (hf : FactorOrderBound P) {γ : ℝ} (hγ : 0 ≤ γ) (c : ℕ) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧
      ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → ∀ ls, Levels c n (tpar γ n) ls →
        (ls.map (levelCost P n (tpar γ n) L)).sum ≤ V n L := by
  obtain ⟨R, hr, hw⟩ := work_bound ho hs
  obtain ⟨F, hf', hfac⟩ := factor_bound hf
  have hd := Bnd.const_mul (c : ℝ) (by positivity) Bnd.logn
  have ha := Bnd.mul (Bnd.mul (precision_bound hγ) hr) Bnd.nat
  have hb := Bnd.mul (sb_nt γ hγ).toBnd hf'
  have hu : Bnd (1 + γ / (1 + γ)) _ := Bnd.addE ha hb (by linarith) (by linarith)
  refine ⟨_, Bnd.mulE hd hu (by simp), ?_⟩
  intro n L hn hL ls hl
  have ht := one_le_tpar hγ hn
  have he : 1 ≤ ellReal n (tpar γ n) := by unfold ellReal; omega
  have hlen : (ls.length : ℝ) ≤ c * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hl.1
  have hlev := fun lv (hm : lv ∈ ls) =>
    level_sum ht (hl.2 lv hm) (mul_nonneg (Nat.cast_nonneg (ellReal n (tpar γ n))) (hr.nonneg hn hL))
      (hf'.nonneg hn hL) (fun m h1 h2 => hw n m _ L h1 h2 he hL) (hfac n L hn hL)
  exact (sum_le_length_mul ls _ _ hlev).trans
    (mul_le_mul_of_nonneg_right hlen (hu.nonneg hn hL))

end U05B
