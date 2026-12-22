import WMNP.Defs
import PEqualNP.MetaComplexity.Helpers.Machines.Lookup
import PEqualNP.Library.Machines.Mul
import PEqualNP.Library.Machines.ReduceNP

/-!
# Closure of the polynomial-time string functions under counting and bounded quantifiers
-/

namespace WeightMatching

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.MetaComplexity.Helpers.Machines

@[simp] theorem env_pack (c w : List Bool) : env (pack c w) = c := by
  simp [env, pack, unpack_pack]
@[simp] theorem arg_pack (c w : List Bool) : arg (pack c w) = w := by
  simp [arg, pack, unpack_pack]

theorem pt_id : PT fun c => c := cpt_id
theorem pt_const (l : List Bool) : PT fun _ => l := constList_polyTime l
theorem pt_comp {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) : PT fun c => g (f c) :=
  cpt_comp hf hg
theorem ut_comp {f : List Bool → List Bool} {e : List Bool → ℕ} (hf : PT f) (he : UT e) :
    UT fun c => e (f c) := cpt_comp hf he
theorem bt_comp {f : List Bool → List Bool} {p : List Bool → Bool} (hf : PT f) (hp : BT p) :
    BT fun c => p (f c) := cpt_comp hf hp
theorem pt_append {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) : PT fun c => f c ++ g c :=
  cpt_comp (cpt_pair hf hg) cpt_append
theorem pt_pack {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT fun c => pack (f c) (g c) := by
  have h := cpt_comp (cpt_pair hf hg) cpt_pack
  exact h
theorem pt_env : PT env := by
  have h := cpt_comp cpt_unpack cpt_fst
  exact h
theorem pt_arg : PT arg := by
  have h := cpt_comp cpt_unpack cpt_snd
  exact h

/-- Skip the leading ones and the first zero, copy the rest. -/
def δrest : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, a => (true, some a)

theorem restRun_true (x : List Bool) : fstRun δrest (fun _ => none) true x = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [fstRun, δrest, ih]

theorem restRun (x : List Bool) : fstRun δrest (fun _ => none) false x = rest x := by
  induction x with
  | nil => simp [fstRun, rest]
  | cons a x ih =>
    cases a
    · simp [fstRun, δrest, rest, restRun_true]
    · simpa [fstRun, δrest, rest] using ih

theorem pt_rest : PT rest := cpt_congr (cpt_fstRun δrest (fun _ => none) false) restRun

/-- Write a one for every leading one. -/
def δblk : Bool → Bool → Bool × Option Bool
  | false, true => (false, some true)
  | false, false => (true, none)
  | true, _ => (true, none)

theorem blkRun_true (x : List Bool) : fstRun δblk (fun _ => none) true x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [fstRun, δblk, ih]

theorem blkRun (x : List Bool) :
    fstRun δblk (fun _ => none) false x = List.replicate (blk x) true := by
  induction x with
  | nil => simp [fstRun, blk]
  | cons a x ih =>
    cases a
    · simp [fstRun, δblk, blk, blkRun_true]
    · simp [fstRun, δblk, blk] at ih ⊢
      rw [ih]; simp [List.replicate_succ]

theorem ut_blk : UT blk := cpt_congr (cpt_fstRun δblk (fun _ => none) false) blkRun

theorem ut_length_run (l : List Bool) :
    fstRun (fun (_ : Unit) (_ : Bool) => ((), some true)) (fun _ => none) () l =
      List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, ih, List.replicate_succ]

theorem ut_length {f : List Bool → List Bool} (hf : PT f) : UT fun c => (f c).length :=
  cpt_comp hf (cpt_congr (cpt_fstRun (fun (_ : Unit) (_ : Bool) => ((), some true))
    (fun _ => none) ()) ut_length_run)

theorem ut_const (n : ℕ) : UT fun _ => n := pt_const _

theorem ut_add {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : UT fun c => a c + b c := by
  refine cpt_congr (pt_append ha hb) fun c => ?_
  exact (List.replicate_add ..).symm

theorem ut_mul {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : UT fun c => a c * b c := by
  obtain ⟨m⟩ := mul_polyTime
  have h := cpt_comp (cpt_pair ha hb) ⟨m⟩
  exact cpt_congr h fun c => by simp

theorem bt_le {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : BT fun c => decide (a c ≤ b c) := by
  have h := cpt_comp (cpt_pair ha hb) (pair_lenLE (f := fun p => p.2) (g := fun p => p.1) cpt_snd cpt_fst)
  exact cpt_bit_of_dec (cpt_congr h fun c => by simp)

theorem bt_eq {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : BT fun c => decide (a c = b c) := by
  have h := cpt_comp (cpt_pair ha hb) (pair_eq (f := fun p => p.1) (g := fun p => p.2) cpt_fst cpt_snd)
  refine cpt_bit_of_dec (cpt_congr h fun c => ?_)
  simp only [decide_eq_decide]
  constructor
  · intro h; simpa using congrArg List.length h
  · intro h; rw [h]

theorem bt_and {p q : List Bool → Bool} (hp : BT p) (hq : BT q) : BT fun c => p c && q c := by
  have h := cpt_comp (cpt_pair hp hq) (pair_allTrue (f := fun p => p.1 ++ p.2) cpt_append)
  refine cpt_bit_of_dec (cpt_congr h fun c => ?_)
  simp

theorem bt_not {p : List Bool → Bool} (hp : BT p) : BT fun c => !p c := by
  have h := cpt_comp hp (cpt_fstRun (fun (_ : Unit) (b : Bool) => ((), some (!b)))
    (fun _ => none) ())
  exact cpt_congr h fun c => by simp [fstRun]

/-- Drop the first symbol. -/
def δtail : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, a => (true, some a)

theorem tailRun_true (x : List Bool) : fstRun δtail (fun _ => none) true x = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [fstRun, δtail, ih]

theorem tailRun (x : List Bool) : fstRun δtail (fun _ => none) false x = x.tail := by
  cases x with
  | nil => rfl
  | cons a x => simp [fstRun, δtail, tailRun_true]

theorem pt_tail : PT List.tail := cpt_congr (cpt_fstRun δtail (fun _ => none) false) tailRun

/-- Write the first symbol, or `false` when there is none. -/
def δhead : Bool → Bool → Bool × Option Bool
  | false, a => (true, some a)
  | true, _ => (true, none)

def finHead : Bool → Option Bool
  | false => some false
  | true => none

theorem headRun_true (x : List Bool) : fstRun δhead finHead true x = [] := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [fstRun, δhead, ih]

theorem headRun (x : List Bool) : fstRun δhead finHead false x = [x.getD 0 false] := by
  cases x with
  | nil => rfl
  | cons a x => simp [fstRun, δhead, headRun_true]

theorem tail_iterate (n : ℕ) : ∀ l : List Bool, List.tail^[n] l = l.drop n := by
  induction n with
  | zero => intro l; rfl
  | succ n ih => intro l; rw [Function.iterate_succ_apply, ih]; cases l <;> simp

theorem bt_getD {f : List Bool → List Bool} {e : List Bool → ℕ} (hf : PT f) (he : UT e) :
    BT fun c => (f c).getD (e c) false := by
  obtain ⟨ct⟩ := pt_tail
  have hI := Iter.iter_polyTime List.tail ct 0 (fun y => by simpa using List.length_tail_le y)
  have h1 := cpt_comp (cpt_pair hf he) hI
  have h2 := cpt_comp h1 (cpt_fstRun δhead finHead false)
  refine cpt_congr h2 fun c => ?_
  simp only [headRun, List.length_replicate, tail_iterate]
  simp [List.getD_eq_getElem?_getD]

theorem length_unpack_aux (w : List Bool) : ∀ q : Option Bool,
    2 * ((fstRun (δun false) (fun _ => none) q w).length +
      (fstRun (δun true) (fun _ => none) q w).length) ≤ w.length + (if q.isSome then 1 else 0) := by
  induction w with
  | nil => intro q; simp [fstRun]
  | cons x w ih =>
    intro q
    rcases q with _ | a
    · have h := ih (some x)
      simp [fstRun, δun] at h ⊢
      omega
    · have h := ih none
      cases a <;> simp [fstRun, δun] at h ⊢ <;> omega

theorem length_unpack (y : List Bool) : 2 * ((env y).length + (arg y).length) ≤ y.length := by
  have := length_unpack_aux y none
  simpa [env, arg, unpack] using this

theorem length_pack (c w : List Bool) : (pack c w).length = 2 * (c.length + w.length) := by
  simp [pack, length_packRaw, encodePair]

theorem tab_iter {ψ : List Bool → ℕ → Bool} (c : List Bool) (i : ℕ) :
    (fun s => pack (env s) (arg s ++ [ψ (env s) (arg s).length]))^[i] (pack c []) =
      pack c ((List.range i).map (ψ c)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [List.range_succ]

/-- **Tabulation.** The string of the bits `ψ c 0, ψ c 1, …` below a unary bound. -/
theorem pt_tab {ψ : List Bool → ℕ → Bool} {N : List Bool → ℕ} (hψ : BT fun s => ψ (env s) (arg s).length)
    (hN : UT N) : PT fun c => (List.range (N c)).map (ψ c) := by
  have hg : PT fun s => pack (env s) (arg s ++ [ψ (env s) (arg s).length]) :=
    pt_pack pt_env (pt_append pt_arg hψ)
  obtain ⟨cg⟩ := hg
  have hI := Iter.iter_polyTime _ cg 2 (fun y => by
    have := length_unpack y
    simp only [length_pack, List.length_append, List.length_singleton]
    omega)
  have h1 := cpt_comp (cpt_pair (pt_pack pt_id (pt_const [])) hN) hI
  have h2 := cpt_comp h1 pt_arg
  refine cpt_congr h2 fun c => ?_
  simp only [List.length_replicate]
  rw [tab_iter]
  simp

/-- Write a one for every one. -/
def δcount : Unit → Bool → Unit × Option Bool
  | _, true => ((), some true)
  | _, false => ((), none)

theorem countRun (ψ : ℕ → Bool) (l : List ℕ) :
    fstRun δcount (fun _ => none) () (l.map ψ) = List.replicate (l.countP ψ) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : ψ a <;> simp [fstRun, δcount, h, ih, List.countP_cons, List.replicate_succ]

theorem ut_count {ψ : List Bool → ℕ → Bool} {N : List Bool → ℕ} (hψ : BT fun s => ψ (env s) (arg s).length)
    (hN : UT N) : UT fun c => (List.range (N c)).countP (ψ c) := by
  have h := cpt_comp (pt_tab hψ hN) (cpt_fstRun δcount (fun _ => none) ())
  exact cpt_congr h fun c => countRun (ψ c) _

theorem bt_all {ψ : List Bool → ℕ → Bool} {N : List Bool → ℕ} (hψ : BT fun s => ψ (env s) (arg s).length)
    (hN : UT N) : BT fun c => (List.range (N c)).all (ψ c) := by
  have h := bt_eq (ut_count hψ hN) hN
  refine cpt_congr h fun c => ?_
  have : decide ((List.range (N c)).countP (ψ c) = N c) = (List.range (N c)).all (ψ c) := by
    rw [Bool.eq_iff_iff]
    have key := List.countP_eq_length (p := ψ c) (l := List.range (N c))
    rw [List.length_range] at key
    simpa using key
  exact congrArg (fun b => [b]) this

theorem bt_any {ψ : List Bool → ℕ → Bool} {N : List Bool → ℕ} (hψ : BT fun s => ψ (env s) (arg s).length)
    (hN : UT N) : BT fun c => (List.range (N c)).any (ψ c) := by
  have h := bt_not (bt_all (ψ := fun c i => !ψ c i) (bt_not hψ) hN)
  refine cpt_congr h fun c => ?_
  have : (!(List.range (N c)).all (fun i => !ψ c i)) = (List.range (N c)).any (ψ c) := by
    rw [Bool.eq_iff_iff]
    simp
  exact congrArg (fun b => [b]) this

theorem countP_lt_range (n q : ℕ) : (List.range n).countP (fun j => decide (j < q)) = min n q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < q <;> simp [h] <;> omega

theorem countP_ge_range (n q : ℕ) : (List.range n).countP (fun j => decide (q ≤ j)) = n - q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : q ≤ n <;> simp [h] <;> omega

theorem count_div (a b : ℕ) :
    (List.range a).countP (fun j => decide (1 ≤ b) && decide ((j + 1) * b ≤ a)) = a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have : (List.range a).countP (fun j => decide (1 ≤ b) && decide ((j + 1) * b ≤ a)) =
        (List.range a).countP (fun j => decide (j < a / b)) := by
      apply List.countP_congr
      intro j _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h⟩
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hb).2 h)
      · intro h
        exact ⟨hb, (Nat.le_div_iff_mul_le hb).1 h⟩
    rw [this, countP_lt_range]
    exact min_eq_right (Nat.div_le_self a b)

theorem ut_div {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : UT fun c => a c / b c := by
  have ha' : UT fun s => a (env s) := ut_comp pt_env ha
  have hb' : UT fun s => b (env s) := ut_comp pt_env hb
  have hj : UT fun s => (arg s).length := ut_length pt_arg
  have hψ : BT fun s => (decide (1 ≤ b (env s)) && decide (((arg s).length + 1) * b (env s) ≤ a (env s))) :=
    bt_and (bt_le (ut_const 1) hb') (bt_le (ut_mul (ut_add hj (ut_const 1)) hb') ha')
  have h := ut_count (ψ := fun c j => decide (1 ≤ b c) && decide ((j + 1) * b c ≤ a c)) (N := a) hψ ha
  exact cpt_congr h fun c => by simp only [count_div]

theorem ut_mod {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : UT fun c => a c % b c := by
  have hq : UT fun c => b c * (a c / b c) := ut_mul hb (ut_div ha hb)
  have hq' : UT fun s => b (env s) * (a (env s) / b (env s)) := ut_comp pt_env hq
  have hj : UT fun s => (arg s).length := ut_length pt_arg
  have hψ : BT fun s => decide (b (env s) * (a (env s) / b (env s)) ≤ (arg s).length) := bt_le hq' hj
  have h := ut_count (ψ := fun c j => decide (b c * (a c / b c) ≤ j)) (N := a) hψ ha
  refine cpt_congr h fun c => ?_
  beta_reduce
  congr 1
  rw [countP_ge_range]
  have := Nat.div_add_mod (a c) (b c)
  generalize b c * (a c / b c) = q at this ⊢
  omega

theorem map_getD_range (l : List Bool) : (List.range l.length).map (fun i => l.getD i false) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1]

theorem pt_guard {p : List Bool → Bool} {f : List Bool → List Bool} (hp : BT p) (hf : PT f) :
    PT fun c => if p c then f c else [] := by
  have hp' : BT fun s => p (env s) := bt_comp pt_env hp
  have hcnt : UT fun c => (List.range 1).countP (fun _ => p c) :=
    ut_count (ψ := fun c _ => p c) (N := fun _ => 1) hp' (ut_const 1)
  have hN : UT fun c => (f c).length * (List.range 1).countP (fun _ => p c) :=
    ut_mul (ut_length hf) hcnt
  have hψ : BT fun s => (f (env s)).getD (arg s).length false :=
    bt_getD (pt_comp pt_env hf) (ut_length pt_arg)
  have h := pt_tab (ψ := fun c i => (f c).getD i false) hψ hN
  refine cpt_congr h fun c => ?_
  cases hpc : p c
  · simp [hpc]
  · have h1 : (List.range 1).countP (fun _ => true) = 1 := by simp
    beta_reduce
    rw [h1]
    simp only [Nat.mul_one, ite_true]
    exact map_getD_range _

/-- A polynomial over the naturals is eventually below `n ^ n`. -/
theorem poly_lt_pow (q : Polynomial ℕ) : ∃ n : ℕ, q.eval n < n ^ n := by
  set d := q.natDegree
  set S := ∑ i ∈ Finset.range (d + 1), q.coeff i
  refine ⟨d + S + 1, ?_⟩
  set n := d + S + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have h1 : q.eval n ≤ S * n ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 this)
  have h2 : n ^ (d + 1) ≤ n ^ n := Nat.pow_le_pow_right hn1 (by omega)
  have h3 : S * n ^ d < n ^ (d + 1) := by
    rw [pow_succ, mul_comm (n ^ d) n]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  omega

/-- Content: not every string function is computable in polynomial time. -/
theorem not_all_pt : ∃ f : List Bool → List Bool, ¬ PT f := by
  refine ⟨fun x => List.replicate (x.length ^ x.length) true, fun hf => ?_⟩
  obtain ⟨q, hq⟩ := output_length_poly _ hf
  obtain ⟨n, hn⟩ := poly_lt_pow q
  have := hq (List.replicate n true)
  simp at this
  omega

end WeightMatching
