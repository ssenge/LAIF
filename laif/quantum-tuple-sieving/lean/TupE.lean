import Mathlib
import TupA
import TupB
import TupC1
import TupC2
import TupMain
/-! # Derivation of `NestedSearchCost` from an abstract cost model of the nested quantum search

Model. A *strategy* is a list `L = [(t_1, a_1), ..., (t_{k-1}, a_{k-1})]` of levels (chain cosine `t_i`, bucket
cosine `a_i`). The nested search of README Sections 1 and 2 is the program `sieveProg`: `ell` repetitions, each
builds the table of the list (cost `m`) and runs a two-oracle search over the pairs `(x_1, x_2)` sharing a centre,
whose check completes the prefix by nested searches (`complete`). A search over `2^{N d}` candidates with
`2^{S d}` marked ones costs `grover N S c` (check cost `c`); sequential parts cost the maximum, repetitions add.

The model has four ingredients, `Model.grover`, `Model.cap`, `Model.wedge`, `Model.count`; the cited primitives are
the named hypotheses
* `GroverRule` (amplitude amplification, BBHT; two-oracle search [1, Sec. 2.3.3]),
* `CapVolume` ([1, Lemma 2.7]), `WedgeVolume` ([1, Lemma 2.8]),
* `RandomLike` (heuristic of [1, Sec. 4]: a list of `2^{m d}` random-looking vectors has `2^{(m+v)d}` vectors in a
  region of volume `2^{v d}`).
`Ach M k m t` says that some valid strategy with `k` tuples has memory at most `m` and model cost at most `t`
(`t` is at least the minimum over strategies). Everything else (the derivation of the cost formula from the
program, the transfer to the three renderings of `NestedSearchCost`, monotonicity, non-vacuity) is proved.
-/
namespace TupE

open TupC2

/-- Range data of one level used by the volume hypotheses. -/
def Rng' (x : ℝ × ℝ) : Prop :=
  0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1 ∧ wq x.2 x.2 x.1 < 1 ∧ wq x.1 x.2 x.2 < 1

/-- A wedge `W(a, a | t)` is no larger than the cap `p(a)` (so the number of repetitions is nonnegative). -/
lemma Wf_le_p {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t < 1) (hw : wq a a t < 1) :
    Wf a a t ≤ p a := by
  unfold Wf p
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hle : a ^ 2 ≤ wq a a t := by
    unfold wq
    rw [le_div_iff₀ h1t]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (1 - t))]
  apply Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

lemma p_nonpos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : p a ≤ 0 := by
  unfold p
  have : Real.logb 2 (1 - a ^ 2) ≤ 0 := Real.logb_nonpos (by norm_num) (by nlinarith) (by nlinarith)
  linarith

/-- The range lemma behind `WedgeVolume`: for cosines in `(0,1)` the condition `wq a b t < 1` already implies
`|alpha - beta| <= theta <= alpha + beta` for the angles `alpha = arccos a`, `beta = arccos b`, `theta = arccos t`. -/
lemma wedge_range {a b t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hw : wq a b t < 1) :
    |Real.arccos a - Real.arccos b| ≤ Real.arccos t ∧ Real.arccos t ≤ Real.arccos a + Real.arccos b := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hq : a ^ 2 + b ^ 2 - 2 * a * b * t < 1 - t ^ 2 := by
    unfold wq at hw
    rw [div_lt_one h1t] at hw
    exact hw
  have key : (a * b - t) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by nlinarith
  have hsq : |a * b - t| ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    rw [← Real.sqrt_mul (by nlinarith)]
    exact Real.abs_le_sqrt key
  have hcA : Real.cos (Real.arccos a) = a := Real.cos_arccos (by linarith) (by linarith)
  have hcB : Real.cos (Real.arccos b) = b := Real.cos_arccos (by linarith) (by linarith)
  have hcT : Real.cos (Real.arccos t) = t := Real.cos_arccos (by linarith) (by linarith)
  have hsA : Real.sin (Real.arccos a) = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  have hsB : Real.sin (Real.arccos b) = Real.sqrt (1 - b ^ 2) := Real.sin_arccos b
  have aA : Real.arccos a < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]; exact ha0
  have aB : Real.arccos b < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]; exact hb0
  have a0 := Real.arccos_nonneg a
  have b0 := Real.arccos_nonneg b
  have t0 := Real.arccos_nonneg t
  have tπ := Real.arccos_le_pi t
  have hab := abs_le.1 hsq
  constructor
  · by_contra hcon
    push_neg at hcon
    have habs : |Real.arccos a - Real.arccos b| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith
    have := Real.strictAntiOn_cos ⟨t0, tπ⟩ ⟨abs_nonneg _, habs⟩ hcon
    rw [hcT] at this
    have hc : Real.cos |Real.arccos a - Real.arccos b| = Real.cos (Real.arccos a - Real.arccos b) := Real.cos_abs _
    rw [hc, Real.cos_sub, hcA, hcB, hsA, hsB] at this
    linarith [hab.1, hab.2]
  · by_contra hcon
    push_neg at hcon
    have := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨t0, tπ⟩ hcon
    rw [hcT, Real.cos_add, hcA, hcB, hsA, hsB] at this
    linarith [hab.1, hab.2]

lemma ell_nonneg {L : List (ℝ × ℝ)} (hL : ∀ x ∈ L, Rng' x) : 0 ≤ ell L := by
  unfold ell
  apply List.sum_nonneg
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  have h := hL y hy
  have := Wf_le_p h.2.2.1 h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.1
  show 0 ≤ p y.2 - Wf y.2 y.2 y.1
  linarith


/-! ## The abstract model -/

/-- Primitives of the model: `grover N S c` is the cost exponent of a search over `2^{N d}` candidates with
`2^{S d}` marked ones and check cost `2^{c d}`; `cap c` and `wedge a b t` are the cap and wedge volume exponents;
`count m v` is the exponent of the number of list vectors (list size `2^{m d}`) in a region of volume `2^{v d}`. -/
structure Model where
  grover : ℝ → ℝ → ℝ → ℝ
  cap : ℝ → ℝ
  wedge : ℝ → ℝ → ℝ → ℝ
  count : ℝ → ℝ → ℝ

/-- Programs of the nested search (cost exponents). -/
inductive Prog where
  | pre (c : ℝ) : Prog
  | grover (n s : ℝ) (chk : Prog) : Prog
  | seq (a b : Prog) : Prog
  | rep (l : ℝ) (q : Prog) : Prog

/-- Cost exponent of a program: a search costs `M.grover`, sequential composition the maximum, `l` repetitions
add `l`. -/
noncomputable def Prog.cost (M : Model) : Prog → ℝ
  | .pre c => c
  | .grover n s q => M.grover n s (Prog.cost M q)
  | .seq a b => max (Prog.cost M a) (Prog.cost M b)
  | .rep l q => l + Prog.cost M q

/-- HYPOTHESIS (classical): amplitude amplification / Grover search (BBHT) and the two-oracle search of
[1, Sec. 2.3.3]: finding all `2^{S d}` marked elements among `2^{N d}` candidates, each checked at cost `2^{c d}`,
costs `2^{((N + S)/2 + c) d}` up to `2^{o(d)}`. The rule is only meaningful for `0 <= S <= N` and `c >= 0` (the
number of marked elements is between one and the number of candidates, the check cost is nonnegative), and is
assumed only there. -/
def GroverRule (M : Model) : Prop :=
  ∀ N S c : ℝ, 0 ≤ S → S ≤ N → 0 ≤ c → M.grover N S c = (N + S) / 2 + c

/-- HYPOTHESIS ([1, Lemma 2.7]): the volume exponent of a spherical cap of cosine `c` is `(1/2) log2 (1 - c^2)`. -/
def CapVolume (M : Model) : Prop := ∀ c, 0 < c → c < 1 → M.cap c = p c

/-- HYPOTHESIS ([1, Lemma 2.8]): the volume exponent of the wedge (intersection of two caps of cosines `a`, `b`
with centres of cosine `t`) is `(1/2) log2 (1 - (a^2 + b^2 - 2abt)/(1 - t^2))` when this argument is below one
and the angles `alpha = arccos a`, `beta = arccos b`, `theta = arccos t` satisfy `|alpha - beta| <= theta <= alpha + beta`
(the range of the lemma). -/
def WedgeVolume (M : Model) : Prop :=
  ∀ a b t, 0 < a → a < 1 → 0 < b → b < 1 → 0 < t → t < 1 → wq a b t < 1 →
    |Real.arccos a - Real.arccos b| ≤ Real.arccos t → Real.arccos t ≤ Real.arccos a + Real.arccos b →
    M.wedge a b t = Wf a b t

/-- HYPOTHESIS (heuristic of [1, Sec. 4], random-looking list vectors): `2^{m d}` list vectors put
`2^{(m + v) d}` of them in a region of volume `2^{v d}` (expected count exponent). -/
def RandomLike (M : Model) : Prop := ∀ m v, M.count m v = m + v

/-- All four hypotheses on the primitives. -/
def ModelHyp (M : Model) : Prop := GroverRule M ∧ CapVolume M ∧ WedgeVolume M ∧ RandomLike M

/-- The range condition adds nothing: `WedgeVolume` is equivalent to the statement with only `wq a b t < 1`. -/
lemma wedgeVolume_iff (M : Model) : WedgeVolume M ↔
    ∀ a b t, 0 < a → a < 1 → 0 < b → b < 1 → 0 < t → t < 1 → wq a b t < 1 → M.wedge a b t = Wf a b t :=
  ⟨fun h a b t ha0 ha1 hb0 hb1 ht0 ht1 hw =>
      h a b t ha0 ha1 hb0 hb1 ht0 ht1 hw (wedge_range ha0 ha1 hb0 hb1 ht0 ht1 hw).1
        (wedge_range ha0 ha1 hb0 hb1 ht0 ht1 hw).2,
   fun h a b t ha0 ha1 hb0 hb1 ht0 ht1 hw _ _ => h a b t ha0 ha1 hb0 hb1 ht0 ht1 hw⟩

/-! ## The nested search for a strategy -/

/-- Vectors of the list (size `2^m`) in the bucket of a centre (cap of cosine `a`). -/
noncomputable def bucketN (M : Model) (m a : ℝ) : ℝ := M.count m (M.cap a)

/-- Vectors in a bucket at the right angle to the prefix direction (wedge `W(t, a | a)`). -/
noncomputable def rightN (M : Model) (m t a : ℝ) : ℝ := M.count m (M.wedge t a a)

/-- Exponent `ell` of the number of repetitions: the product codes are independent, a pair shares a centre
at level `i` with probability `2^{(W(a_i, a_i | t_i) - p(a_i)) d}`. -/
noncomputable def reps (M : Model) (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun x => M.cap x.2 - M.wedge x.2 x.2 x.1).sum

/-- Memory exponent of the chain, `m = -(sum_i p(t_i))/(k - 1)`. -/
noncomputable def memM (M : Model) (L : List (ℝ × ℝ)) : ℝ :=
  -(L.map fun x => M.cap x.1).sum / L.length

/-- Expected number of chains (`k` lists of size `2^m`, angles `t_i`). -/
noncomputable def chainsM (M : Model) (m : ℝ) (L : List (ℝ × ℝ)) : ℝ :=
  M.count (((L.length : ℝ) + 1) * m) ((L.map fun x => M.cap x.1).sum)

/-- Solutions per repetition `S = max(0, chains - ell)`. -/
noncomputable def solM (M : Model) (m : ℝ) (L : List (ℝ × ℝ)) : ℝ := max 0 (chainsM M m L - reps M L)

/-- Completion of a prefix at the levels `L` (README Section 2, `c_i`): at the last level a search over the
bucket; at an inner level a search over the vectors at the right angle (at least one operation), whose check is
the bucket scan with the angle test followed by the completion at the next level. -/
noncomputable def complete (M : Model) (m : ℝ) : List (ℝ × ℝ) → Prog
  | [] => .pre 0
  | [x] => .grover (bucketN M m x.2) 0 (.pre 0)
  | x :: y :: r =>
    .grover (max 0 (rightN M m x.1 x.2)) 0
      (.seq (.grover (bucketN M m x.2) 0 (.pre 0)) (complete M m (y :: r)))

/-- The nested search of README Section 1: `ell` repetitions of: build the table (cost `m`), then a two-oracle
search over the `2^{m + bucket}` pairs sharing a centre at the first level, whose check is the angle test
(`2^{m + right-angle}` candidates) and the completion of the prefix. -/
noncomputable def sieveProg (M : Model) (m : ℝ) : List (ℝ × ℝ) → Prog
  | [] => .pre 0
  | x :: r =>
    .rep (reps M (x :: r))
      (.seq (.pre m)
        (.seq (.grover (m + bucketN M m x.2) (solM M m (x :: r)) (.pre 0))
          (.grover (m + rightN M m x.1 x.2) (solM M m (x :: r)) (complete M m r))))

/-- Model cost of the strategy `L` (at its memory exponent). -/
noncomputable def costM (M : Model) (L : List (ℝ × ℝ)) : ℝ := (sieveProg M (memM M L) L).cost M

/-- Valid strategies: the regime in which the cost formula is the cost of the program (README Section 2: cap
and wedge exponents defined, `m + p(a_i) >= 0`, `m + W(t_1, a_1 | a_1) >= 0`, at most one completion per prefix in
expectation), at the memory exponent of the chain, and the chain closes (`chainOK`: all squared norms of the chain are positive
and the last one is at most one, so the tuple is realizable). The three renderings of `NestedSearchCost` all imply it. -/
def Valid (L : List (ℝ × ℝ)) : Prop :=
  2 ≤ L.length ∧
  (∀ x ∈ L, 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1 ∧ wq x.2 x.2 x.1 < 1 ∧ wq x.1 x.2 x.2 < 1) ∧
  (∀ x ∈ L, 0 ≤ memOf L + p x.2) ∧
  (match L with
    | [] => False
    | x :: r => 0 ≤ memOf L + Wf x.1 x.2 x.2 ∧
        noExcess (memOf L) (max 0 (memOf L - ell L)) (2 * memOf L + Wf x.1 x.2 x.2) r) ∧
  chainOK 1 (L.map Prod.fst)

/-- The sieve predicate of the model: some valid `k`-tuple strategy of memory at most `m` has cost at most `t`
(so `Ach M k m t` iff `t` is at least the minimum cost over strategies of memory at most `m`). -/
def Ach (M : Model) (k : ℕ) (m t : ℝ) : Prop :=
  ∃ L : List (ℝ × ℝ), L.length + 1 = k ∧ Valid L ∧ memOf L ≤ m ∧ costM M L ≤ t

/-- The sieve predicate is monotone in memory and time (padding the list, waiting). -/
theorem achMono (M : Model) : TupMain.AchMono (Ach M) := by
  intro k m m' t t' ⟨L, hk, hv, hm, ht⟩ hmm htt
  exact ⟨L, hk, hv, le_trans hm hmm, le_trans ht htt⟩

/-! ## The cost formula with the maximum in `S` -/

/-- The cost formula of README Section 2 with `S = max(0, m - ell)` (equal to `TupC2.sieveTime` when `m >= ell`). -/
noncomputable def sieveTimeS (m : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: r =>
    max (ell (x :: r) + m) (ell (x :: r) + max 0 (m - ell (x :: r)) +
      max ((2 * m + p x.2) - max 0 (m - ell (x :: r)))
        ((2 * m + Wf x.1 x.2 x.2) - max 0 (m - ell (x :: r)) + 2 * cc m r) / 2)

lemma max_half (a c : ℝ) : max (a / 2) c = max a (2 * c) / 2 := by
  rcases le_total a (2 * c) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]

lemma alg (l m S P W c : ℝ) :
    l + max m (max ((m + (m + P) + S) / 2 + 0) ((m + (m + W) + S) / 2 + c)) =
      max (l + m) (l + S + max ((2 * m + P) - S) ((2 * m + W) - S + 2 * c) / 2) := by
  rcases le_total (2 * m + P - S) (2 * m + W - S + 2 * c) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : (m + (m + P) + S) / 2 + 0 ≤ (m + (m + W) + S) / 2 + c)]
    rcases le_total m ((m + (m + W) + S) / 2 + c) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h2, max_eq_left (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith : (m + (m + W) + S) / 2 + c ≤ (m + (m + P) + S) / 2 + 0)]
    rcases le_total m ((m + (m + P) + S) / 2 + 0) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h2, max_eq_left (by linarith)]


/-! ## The program computes the cost formula -/

section Core
variable {M : Model}

abbrev Rng := Rng'


lemma cap_eq (hC : CapVolume M) {x : ℝ × ℝ} (h : Rng x) : M.cap x.1 = p x.1 ∧ M.cap x.2 = p x.2 :=
  ⟨hC _ h.1 h.2.1, hC _ h.2.2.1 h.2.2.2.1⟩

lemma wedge_eq (hW : WedgeVolume M) {x : ℝ × ℝ} (h : Rng x) :
    M.wedge x.2 x.2 x.1 = Wf x.2 x.2 x.1 ∧ M.wedge x.1 x.2 x.2 = Wf x.1 x.2 x.2 := by
  have r1 := wedge_range h.2.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.1
  have r2 := wedge_range h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2
  exact ⟨hW _ _ _ h.2.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.1 r1.1 r1.2,
   hW _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2 r2.1 r2.2⟩

lemma reps_eq (hC : CapVolume M) (hW : WedgeVolume M) {L : List (ℝ × ℝ)} (hL : ∀ x ∈ L, Rng x) :
    reps M L = ell L := by
  unfold reps ell
  congr 1
  refine List.map_congr_left (fun x hx => ?_)
  rw [(cap_eq hC (hL x hx)).2, (wedge_eq hW (hL x hx)).1]

lemma memM_eq (hC : CapVolume M) {L : List (ℝ × ℝ)} (hL : ∀ x ∈ L, Rng x) : memM M L = memOf L := by
  have h1 : (L.map fun x => M.cap x.1) = L.map fun x => p x.1 :=
    List.map_congr_left (fun x hx => (cap_eq hC (hL x hx)).1)
  unfold memM memOf
  rw [h1]

lemma chains_eq (hC : CapVolume M) (hR : RandomLike M) {x : ℝ × ℝ} {r : List (ℝ × ℝ)}
    (hL : ∀ y ∈ x :: r, Rng y) : chainsM M (memOf (x :: r)) (x :: r) = memOf (x :: r) := by
  unfold chainsM
  rw [hR]
  have h1 : ((x :: r).map fun y => M.cap y.1) = (x :: r).map fun y => p y.1 :=
    List.map_congr_left (fun y hy => (cap_eq hC (hL y hy)).1)
  rw [h1]
  have hlen : ((x :: r).length : ℝ) ≠ 0 := by rw [List.length_cons]; push_cast; positivity
  have : memOf (x :: r) * ((x :: r).length : ℝ) = -((x :: r).map fun y => p y.1).sum := by
    unfold memOf; field_simp
  nlinarith [this]

lemma sol_eq (hC : CapVolume M) (hW : WedgeVolume M) (hR : RandomLike M) {x : ℝ × ℝ} {r : List (ℝ × ℝ)}
    (hL : ∀ y ∈ x :: r, Rng y) :
    solM M (memOf (x :: r)) (x :: r) = max 0 (memOf (x :: r) - ell (x :: r)) := by
  unfold solM
  rw [chains_eq hC hR hL, reps_eq hC hW hL]

lemma bucket_eq (hC : CapVolume M) (hR : RandomLike M) (m : ℝ) {x : ℝ × ℝ} (h : Rng x) :
    bucketN M m x.2 = m + p x.2 := by
  unfold bucketN; rw [hR, (cap_eq hC h).2]

lemma right_eq (hW : WedgeVolume M) (hR : RandomLike M) (m : ℝ) {x : ℝ × ℝ} (h : Rng x) :
    rightN M m x.1 x.2 = m + Wf x.1 x.2 x.2 := by
  unfold rightN; rw [hR, (wedge_eq hW h).2]

lemma complete_cost (hG : GroverRule M) (hC : CapVolume M) (hW : WedgeVolume M) (hR : RandomLike M) (m : ℝ) :
    ∀ r : List (ℝ × ℝ), (∀ x ∈ r, Rng x) → (∀ x ∈ r, 0 ≤ m + p x.2) →
      Prog.cost M (complete M m r) = cc m r ∧ 0 ≤ cc m r := by
  unfold GroverRule at hG
  intro r
  induction r with
  | nil => intro _ _; simp [complete, Prog.cost, cc]
  | cons x t ih =>
    intro h hB
    have hx : Rng x := h x (by simp)
    have hbx : 0 ≤ m + p x.2 := hB x (by simp)
    have hbk : bucketN M m x.2 = m + p x.2 := bucket_eq hC hR m hx
    cases t with
    | nil =>
      have e : M.grover (bucketN M m x.2) 0 0 = (m + p x.2) / 2 := by
        rw [hG _ _ _ le_rfl (by rw [hbk]; exact hbx) le_rfl, hbk]; ring
      refine ⟨?_, ?_⟩
      · simp only [complete, Prog.cost, e, cc]
      · simp only [cc]; linarith
    | cons y r =>
      obtain ⟨ih1, ih2⟩ := ih (fun z hz => h z (by simp [hz])) (fun z hz => hB z (by simp [hz]))
      have e : M.grover (bucketN M m x.2) 0 0 = (m + p x.2) / 2 := by
        rw [hG _ _ _ le_rfl (by rw [hbk]; exact hbx) le_rfl, hbk]; ring
      have hc0 : 0 ≤ max ((m + p x.2) / 2) (cc m (y :: r)) :=
        le_trans (by linarith) (le_max_left _ _)
      have hN : 0 ≤ max 0 (rightN M m x.1 x.2) := le_max_left _ _
      have e2 : M.grover (max 0 (rightN M m x.1 x.2)) 0
          (max ((m + p x.2) / 2) (cc m (y :: r))) =
          (max 0 (rightN M m x.1 x.2) + 0) / 2 + max ((m + p x.2) / 2) (cc m (y :: r)) :=
        hG _ _ _ le_rfl hN hc0
      have hcc : 0 ≤ cc m (x :: y :: r) := by
        simp only [cc]
        exact add_nonneg (div_nonneg (le_max_left _ _) (by norm_num))
          (div_nonneg (le_trans hbx (le_max_left _ _)) (by norm_num))
      refine ⟨?_, hcc⟩
      simp only [complete, Prog.cost, e, ih1, add_zero] at e2 ⊢
      rw [e2, right_eq hW hR m hx, cc, max_half]

/-- **The nested search computes the cost formula.** Under the hypotheses on the primitives, the cost of the
program of a valid strategy is the formula of README Section 2. Every search of the program lies in the range of
`GroverRule` (`0 <= S <= N`, check cost `>= 0`), as shown in the proof. -/
theorem cost_eq (hH : ModelHyp M) {L : List (ℝ × ℝ)} (hv : Valid L) :
    costM M L = sieveTimeS (memOf L) L := by
  obtain ⟨hG, hC, hW, hR⟩ := hH
  have hG' := hG
  unfold GroverRule at hG'
  rcases L with _ | ⟨x, r⟩
  · exact absurd hv.1 (by simp)
  have hrng : ∀ y ∈ x :: r, Rng y := hv.2.1
  have hx : Rng x := hrng x (by simp)
  have hr : ∀ y ∈ r, Rng y := fun y hy => hrng y (by simp [hy])
  have hmem : memM M (x :: r) = memOf (x :: r) := memM_eq hC hrng
  have hrep : reps M (x :: r) = ell (x :: r) := reps_eq hC hW hrng
  have hsol := sol_eq hC hW hR hrng
  have hB : ∀ y ∈ x :: r, 0 ≤ memOf (x :: r) + p y.2 := hv.2.2.1
  have hcomp := complete_cost hG hC hW hR (memOf (x :: r)) r hr (fun y hy => hB y (by simp [hy]))
  have hb1 : 0 ≤ memOf (x :: r) + p x.2 := hB x (by simp)
  have hp1 : p x.2 ≤ 0 := p_nonpos hx.2.2.1 hx.2.2.2.1
  have hm0 : 0 ≤ memOf (x :: r) := by linarith
  have hw1 : 0 ≤ memOf (x :: r) + Wf x.1 x.2 x.2 := hv.2.2.2.1.1
  have hell : 0 ≤ ell (x :: r) := ell_nonneg hrng
  have hS0 : 0 ≤ max 0 (memOf (x :: r) - ell (x :: r)) := le_max_left _ _
  have hS1 : max 0 (memOf (x :: r) - ell (x :: r)) ≤ memOf (x :: r) + (memOf (x :: r) + p x.2) :=
    max_le (by linarith) (by linarith)
  have hS2 : max 0 (memOf (x :: r) - ell (x :: r)) ≤ memOf (x :: r) + (memOf (x :: r) + Wf x.1 x.2 x.2) :=
    max_le (by linarith) (by linarith)
  unfold costM sieveProg sieveTimeS
  rw [hmem]
  simp only [Prog.cost, hrep, hsol, bucket_eq hC hR _ hx, right_eq hW hR _ hx, hcomp.1]
  rw [hG' _ _ _ hS0 hS1 le_rfl, hG' _ _ _ hS0 hS2 hcomp.2]
  exact alg _ _ _ _ _ _

end Core


/-! ## Rendering 2: `TupC2.NestedSearchCost` (lists of pairs) -/

section C2
variable {M : Model}

lemma valid_of_adm {m : ℝ} {L : List (ℝ × ℝ)} (h : Admissible m L) : Valid L ∧ m = memOf L := by
  obtain ⟨h2, hm, hlev, hch, hs, hp, hmatch⟩ := h
  subst hm
  refine ⟨⟨h2, fun x hx => ?_, hp, ?_, hch⟩, rfl⟩
  · have := hlev x hx
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  · rcases L with _ | ⟨x, r⟩
    · exact hmatch.elim
    · obtain ⟨a, b⟩ := hmatch
      refine ⟨a, ?_⟩
      rwa [max_eq_right hs]

lemma sieveTimeS_eq {m : ℝ} {L : List (ℝ × ℝ)} (h : 0 ≤ m - ell L) : sieveTimeS m L = sieveTime m L := by
  rcases L with _ | ⟨x, r⟩
  · rfl
  · simp only [sieveTimeS, sieveTime, max_eq_right h]

/-- The model gives `TupC2.NestedSearchCost`: every admissible configuration achieves its cost formula. -/
theorem nsc_c2 (hH : ModelHyp M) : TupC2.NestedSearchCost (Ach M) := by
  intro m L h
  obtain ⟨hv, hm⟩ := valid_of_adm h
  refine ⟨L, rfl, hv, hm.symm.le, ?_⟩
  have hs : 0 ≤ m - ell L := h.2.2.2.2.1
  rw [cost_eq hH hv, ← hm, sieveTimeS_eq hs]

end C2


/-! ## Rendering 1: `TupMain.NestedSearchCostC1` (chains given as lists) -/

section C1
variable {M : Model}

lemma levelsOK_len : ∀ ts cs : List ℝ, TupC1.LevelsOK ts cs → ts.length = cs.length := by
  intro ts
  induction ts with
  | nil => intro cs h; cases cs <;> simp_all [TupC1.LevelsOK]
  | cons t ts ih =>
    intro cs h
    cases cs with
    | nil => simp [TupC1.LevelsOK] at h
    | cons c cs => exact congrArg Nat.succ (ih cs h.2)

lemma levelsOK_rng : ∀ ts cs : List ℝ, TupC1.LevelsOK ts cs → ∀ x ∈ ts.zip cs, Rng x := by
  intro ts
  induction ts with
  | nil => intro cs _ x hx; simp at hx
  | cons t ts ih =>
    intro cs h x hx
    cases cs with
    | nil => simp [TupC1.LevelsOK] at h
    | cons c cs =>
      obtain ⟨⟨h1, h2, h3, h4, _, h6, h7⟩, hr⟩ := h
      rcases List.mem_cons.1 (by simpa using hx : x ∈ (t, c) :: ts.zip cs) with rfl | hx'
      · exact ⟨h3, h4, h1, h2, h7, h6⟩
      · exact ih cs hr x hx'

lemma capList_eq : ∀ cs : List ℝ, TupC1.capList cs = cs.map p := by
  intro cs; induction cs with
  | nil => rfl
  | cons c cs ih => simp [TupC1.capList, ih, p, TupC1.capExp, TupC1.lg2, Real.logb]

lemma wlList_eq : ∀ ts cs : List ℝ, TupC1.wlList ts cs = (ts.zip cs).map fun x => Wf x.1 x.2 x.2 := by
  intro ts; induction ts with
  | nil => intro cs; cases cs <;> rfl
  | cons t ts ih =>
    intro cs; cases cs with
    | nil => rfl
    | cons c cs => simp [TupC1.wlList, ih, Wf, wq, TupC1.wedgeExp, TupC1.lg2, Real.logb]

lemma waList_eq : ∀ ts cs : List ℝ, TupC1.waList ts cs = (ts.zip cs).map fun x => Wf x.2 x.2 x.1 := by
  intro ts; induction ts with
  | nil => intro cs; cases cs <;> rfl
  | cons t ts ih =>
    intro cs; cases cs with
    | nil => rfl
    | cons c cs => simp [TupC1.waList, ih, Wf, wq, TupC1.wedgeExp, TupC1.lg2, Real.logb]

lemma diffSum_eq : ∀ ts cs : List ℝ, TupC1.diffSum (TupC1.capList cs) (TupC1.waList ts cs) = ell (ts.zip cs) := by
  intro ts; induction ts with
  | nil => intro cs; cases cs <;> simp [TupC1.capList, TupC1.waList, TupC1.diffSum, ell]
  | cons t ts ih =>
    intro cs; cases cs with
    | nil => simp [TupC1.capList, TupC1.waList, TupC1.diffSum, ell]
    | cons c cs =>
      have := ih cs
      simp only [TupC1.capList, TupC1.waList, TupC1.diffSum, this, List.zip_cons_cons, ell, List.map_cons,
        List.sum_cons]
      simp [p, Wf, wq, TupC1.capExp, TupC1.wedgeExp, TupC1.lg2, Real.logb]

lemma capSum_eq : ∀ ts : List ℝ, TupC1.capSum ts = (ts.map p).sum := by
  intro ts; induction ts with
  | nil => rfl
  | cons t ts ih => simp [TupC1.capSum, ih, p, TupC1.capExp, TupC1.lg2, Real.logb]

lemma memExp_eq {ts cs : List ℝ} (hl : ts.length = cs.length) : TupC1.memExp ts = memOf (ts.zip cs) := by
  have h1 : ((ts.zip cs).map fun x => p x.1) = ts.map p := by
    rw [show (fun x : ℝ × ℝ => p x.1) = p ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip hl.le]
  unfold TupC1.memExp memOf
  rw [h1, capSum_eq, List.length_zip, ← hl, min_self]

lemma max_half2 (X Y c : ℝ) : max ((1 / 2) * X) ((1 / 2) * Y + c) = max X (Y + 2 * c) / 2 := by
  rcases le_total X (Y + 2 * c) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

lemma capExp_eq (c : ℝ) : TupC1.capExp c = p c := rfl

lemma wedgeExp_eq (a b t : ℝ) : TupC1.wedgeExp a b t = Wf a b t := rfl

lemma max_half3 (X C : ℝ) : max ((1 / 2) * X) C = max X (2 * C) / 2 := by
  rw [← max_half]; ring_nf

lemma completeCost_eq (m : ℝ) : ∀ ts cs : List ℝ, ts.length = cs.length → cs ≠ [] →
    TupC1.completeCost m (TupC1.capList cs) (TupC1.wlList ts cs) = cc m (ts.zip cs) := by
  intro ts
  induction ts with
  | nil => intro cs hl hne; cases cs with | nil => exact absurd rfl hne | cons => simp at hl
  | cons t ts ih =>
    intro cs hl hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs =>
      cases ts with
      | nil =>
        cases cs with
        | nil => simp [TupC1.capList, TupC1.wlList, TupC1.completeCost, cc, p, TupC1.capExp, TupC1.lg2,
            Real.logb]; ring
        | cons => simp at hl
      | cons t' ts' =>
        cases cs with
        | nil => simp at hl
        | cons c' cs' =>
          have := ih (c' :: cs') (by simpa using hl) (by simp)
          simp only [TupC1.capList, TupC1.wlList, TupC1.completeCost, List.zip_cons_cons] at this ⊢
          rw [this, cc]
          rw [capExp_eq, wedgeExp_eq, max_comm (m + Wf t c c) 0, max_half3]
          ring


lemma timeCore_cons (m p0 w0 : ℝ) (Pt Wt Wa : List ℝ) :
    TupC1.timeCore m (p0 :: Pt) (w0 :: Wt) Wa =
      max (TupC1.diffSum (p0 :: Pt) Wa + m)
        (TupC1.diffSum (p0 :: Pt) Wa + TupC1.solPerRep m (p0 :: Pt) Wa +
          max ((1 / 2) * ((2 * m + p0) - TupC1.solPerRep m (p0 :: Pt) Wa))
            ((1 / 2) * ((2 * m + w0) - TupC1.solPerRep m (p0 :: Pt) Wa) + TupC1.completeCost m Pt Wt)) := rfl

lemma timeK_eq (m : ℝ) {ts cs : List ℝ} (hl : ts.length = cs.length) (h2 : 2 ≤ cs.length) :
    TupC1.timeK m ts cs = sieveTimeS m (ts.zip cs) := by
  rcases ts with _ | ⟨t, ts'⟩
  · simp at hl; simp [← hl] at h2
  rcases cs with _ | ⟨c, cs'⟩
  · simp at hl
  have hne : cs' ≠ [] := by rintro rfl; simp at h2
  have hl' : ts'.length = cs'.length := by simpa using hl
  have hd := diffSum_eq (t :: ts') (c :: cs')
  have e : TupC1.timeK m (t :: ts') (c :: cs') =
      TupC1.timeCore m (TupC1.capExp c :: TupC1.capList cs') (TupC1.wedgeExp t c c :: TupC1.wlList ts' cs')
        (TupC1.waList (t :: ts') (c :: cs')) := rfl
  rw [e, timeCore_cons]
  have hd' : TupC1.diffSum (TupC1.capExp c :: TupC1.capList cs') (TupC1.waList (t :: ts') (c :: cs')) =
      ell ((t :: ts').zip (c :: cs')) := hd
  rw [TupC1.solPerRep, hd', completeCost_eq m ts' cs' hl' hne, capExp_eq, wedgeExp_eq,
    max_half2]
  simp only [sieveTimeS, List.zip_cons_cons]

lemma compOK_noExcess (m S : ℝ) : ∀ ts cs : List ℝ, ∀ pref : ℝ,
    TupC1.compOK S pref m (TupC1.wlList ts cs) → noExcess m S pref (ts.zip cs) := by
  intro ts
  induction ts with
  | nil => intro cs pref _; cases cs <;> simp [noExcess]
  | cons t ts ih =>
    intro cs pref h
    cases cs with
    | nil => simp [noExcess]
    | cons c cs =>
      simp only [TupC1.wlList, TupC1.compOK] at h
      refine ⟨h.1, ?_⟩
      exact ih cs _ h.2

lemma allNonneg_zip (m : ℝ) : ∀ ts cs : List ℝ, TupC1.allNonneg m (TupC1.capList cs) →
    ∀ x ∈ ts.zip cs, 0 ≤ m + p x.2 := by
  intro ts
  induction ts with
  | nil => intro cs _ x hx; simp at hx
  | cons t ts ih =>
    intro cs h x hx
    cases cs with
    | nil => simp at hx
    | cons c cs =>
      simp only [TupC1.capList, TupC1.allNonneg] at h
      rcases List.mem_cons.1 (by simpa using hx : x ∈ (t, c) :: ts.zip cs) with rfl | hx'
      · exact h.1
      · exact ih cs h.2 x hx'

lemma regime_len {m : ℝ} {cs : List ℝ} {Wl Wa : List ℝ} (h : TupC1.CostRegime m (TupC1.capList cs) Wl Wa) :
    2 ≤ cs.length := by
  rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · simp [TupC1.CostRegime, TupC1.capList] at h
  · simp [TupC1.CostRegime, TupC1.capList] at h
  · simp

lemma chainOK_of_c1 : ∀ (ts : List ℝ) (s : ℝ), TupC1.ChainPos ts s → TupC1.chainEnd ts s ≤ 1 → chainOK s ts := by
  intro ts
  induction ts with
  | nil => intro s _ h; exact h
  | cons t ts ih =>
    intro s h1 h2
    exact ⟨h1.1, ih _ h1.2 h2⟩

lemma valid_of_c1 {ts cs : List ℝ} (hlev : TupC1.LevelsOK ts cs) (hch : TupC1.ChainOK ts)
    (hreg : TupC1.CostRegime (TupC1.memExp ts) (TupC1.capList cs) (TupC1.wlList ts cs) (TupC1.waList ts cs)) :
    Valid (ts.zip cs) := by
  have hl := levelsOK_len ts cs hlev
  have h2 := regime_len hreg
  have hm := memExp_eq hl
  rcases ts with _ | ⟨t0, ts'⟩
  · simp at hl; simp [← hl] at h2
  rcases cs with _ | ⟨c0, cs'⟩
  · simp at hl
  rcases ts' with _ | ⟨t1, ts''⟩
  · simp at hl; subst hl; simp at h2
  rcases cs' with _ | ⟨c1, cs''⟩
  · simp at hl
  simp only [TupC1.CostRegime, TupC1.capList, TupC1.wlList] at hreg
  obtain ⟨hnn, hw0, hco⟩ := hreg
  have hd := diffSum_eq (t0 :: t1 :: ts'') (c0 :: c1 :: cs'')
  refine ⟨?_, levelsOK_rng _ _ hlev, ?_, ?_, ?_⟩
  · simp
  · rw [← hm]; exact allNonneg_zip _ _ _ (by simpa [TupC1.capList] using hnn)
  · show 0 ≤ memOf _ + Wf t0 c0 c0 ∧ _
    rw [← hm]
    refine ⟨hw0, ?_⟩
    have hsol : TupC1.solPerRep (TupC1.memExp (t0 :: t1 :: ts''))
        (TupC1.capExp c0 :: TupC1.capExp c1 :: TupC1.capList cs'')
        (TupC1.waList (t0 :: t1 :: ts'') (c0 :: c1 :: cs'')) =
        max 0 (TupC1.memExp (t0 :: t1 :: ts'') - ell ((t0 :: t1 :: ts'').zip (c0 :: c1 :: cs''))) := by
      unfold TupC1.solPerRep
      rw [show (TupC1.capExp c0 :: TupC1.capExp c1 :: TupC1.capList cs'') =
        TupC1.capList (c0 :: c1 :: cs'') from rfl, hd]
    rw [hsol] at hco
    exact compOK_noExcess _ _ (t1 :: ts'') (c1 :: cs'') _ hco
  · rw [List.map_fst_zip hl.le]
    exact chainOK_of_c1 _ _ hch.1 hch.2

/-- The model gives `TupMain.NestedSearchCostC1`. -/
theorem nsc_c1 (hH : ModelHyp M) : TupMain.NestedSearchCostC1 (Ach M) := by
  intro ts cs hlev hch hreg
  have hl := levelsOK_len ts cs hlev
  have h2 := regime_len hreg
  have hv := valid_of_c1 hlev hch hreg
  have hm := memExp_eq hl
  refine ⟨ts.zip cs, by simp [hl], hv, hm.symm.le, ?_⟩
  rw [cost_eq hH hv, ← hm, timeK_eq _ hl h2]

end C1


/-! ## Rendering 3: `TupB.NestedSearchCost4` (`k = 4`, records) -/

section B
variable {M : Model}

/-- The levels of a `k = 4` configuration as a list of pairs. -/
def lvl4 (C : TupB.Cfg4) : List (ℝ × ℝ) := [(C.t1, C.a1), (C.t2, C.a2), (C.t3, C.a3)]

lemma capExpB_eq (c : ℝ) : TupB.capExp c = p c := rfl

lemma wedgeExpB_eq (a b t : ℝ) : TupB.wedgeExp a b t = Wf a b t := rfl

lemma memOf_lvl4 (C : TupB.Cfg4) : memOf (lvl4 C) = TupB.memExp4 C.t1 C.t2 C.t3 := by
  simp [memOf, lvl4, TupB.memExp4, capExpB_eq]
  ring

lemma ell_lvl4 (C : TupB.Cfg4) : ell (lvl4 C) = TupB.ell4 C := by
  simp only [ell, lvl4, TupB.ell4, capExpB_eq, wedgeExpB_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

lemma valid_of_valid4 {C : TupB.Cfg4} (h : TupB.Valid4 (TupB.memExp4 C.t1 C.t2 C.t3) C) :
    Valid (lvl4 C) ∧ 0 ≤ TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C) := by
  obtain ⟨⟨a1p, a1l⟩, ⟨a2p, a2l⟩, ⟨a3p, a3l⟩, ⟨t1p, t1l⟩, ⟨t2p, t2l⟩, ⟨t3p, t3l⟩, g1, g2, g3, w1, w2, w3,
    c1, c2, c3, hw1, hS, hS1, hS2, hch⟩ := h
  have hm := memOf_lvl4 C
  have hS' : 0 ≤ TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C) := by
    rw [ell_lvl4]; exact hS
  refine ⟨⟨by simp [lvl4], ?_, ?_, ?_, ?_⟩, hS'⟩
  · intro x hx
    simp only [lvl4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨t1p, t1l, a1p, a1l, g1, w1⟩
    · exact ⟨t2p, t2l, a2p, a2l, g2, w2⟩
    · exact ⟨t3p, t3l, a3p, a3l, g3, w3⟩
  · intro x hx
    simp only [lvl4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hm]
    rcases hx with rfl | rfl | rfl
    · exact c1
    · exact c2
    · exact c3
  · show 0 ≤ memOf (lvl4 C) + Wf C.t1 C.a1 C.a1 ∧ _
    rw [hm]
    refine ⟨hw1, ?_⟩
    rw [← hm, max_eq_right (hm ▸ hS'), hm]
    rw [ell_lvl4]
    exact ⟨hS1, hS2, trivial⟩
  · obtain ⟨q1, q2, q3, q4⟩ := hch
    simp only [lvl4, List.map_cons, List.map_nil, chainOK, stepS]
    exact ⟨q1, q2, q3, q4⟩

lemma sieveTimeS_lvl4 {C : TupB.Cfg4} (hS : 0 ≤ TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C)) :
    sieveTimeS (TupB.memExp4 C.t1 C.t2 C.t3) (lvl4 C) = TupB.time4 (TupB.memExp4 C.t1 C.t2 C.t3) C := by
  have e : sieveTimeS (TupB.memExp4 C.t1 C.t2 C.t3) (lvl4 C) =
      max (ell (lvl4 C) + TupB.memExp4 C.t1 C.t2 C.t3)
        (ell (lvl4 C) + max 0 (TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C)) +
          max ((2 * TupB.memExp4 C.t1 C.t2 C.t3 + p C.a1) -
              max 0 (TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C)))
            ((2 * TupB.memExp4 C.t1 C.t2 C.t3 + Wf C.t1 C.a1 C.a1) -
              max 0 (TupB.memExp4 C.t1 C.t2 C.t3 - ell (lvl4 C)) +
              2 * cc (TupB.memExp4 C.t1 C.t2 C.t3) [(C.t2, C.a2), (C.t3, C.a3)]) / 2) := rfl
  rw [e, max_eq_right hS, ell_lvl4]
  rfl

/-- The model gives `TupB.NestedSearchCost4` for `Ach M 4`. -/
theorem nsc_b (hH : ModelHyp M) : TupB.NestedSearchCost4 (Ach M 4) := by
  intro C hC
  obtain ⟨hv, hS⟩ := valid_of_valid4 hC
  refine ⟨lvl4 C, rfl, hv, (memOf_lvl4 C).le, ?_⟩
  rw [cost_eq hH hv, memOf_lvl4, sieveTimeS_lvl4 hS]

end B


/-! ## The derived hypothesis and Theorem 1 -/

section Main

/-- **`NestedSearchCost` is derived.** Under the hypotheses on the primitives of the model (Grover cost rule,
cap and wedge volumes, random-looking list vectors), the sieve predicate `Ach M` of the model satisfies the three
renderings of the cost-formula hypothesis used in `TupMain`. -/
theorem nestedSearchCost_derived {M : Model} (hH : ModelHyp M) : TupMain.NestedSearchCost (Ach M) :=
  ⟨nsc_c1 hH, nsc_c2 hH, nsc_b hH⟩

/-- **Theorem 1, part 1, from the model.** In the model, the minimal 4-tuple memory exponent is
`0.172369 +- 1e-6` and 4-tuple sieving with this memory runs in time exponent `0.3045`. -/
theorem theorem1_part1_derived (M : Model) (hH : ModelHyp M) :
    ((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
    Ach M 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045 :=
  TupMain.theorem1_part1 (Ach M) (nestedSearchCost_derived hH) (achMono M)

/-- **Theorem 1, part 2, from the model.** For every memory exponent `m` in `[0.1625, 0.1887)` there are `k` in
`{4, 5, 6}` and a time exponent `t < 0.2989` such that `k`-tuple sieving runs with memory exponent `m` and time
exponent `t`. -/
theorem theorem1_part2_derived (M : Model) (hH : ModelHyp M) {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ Ach M k m t :=
  TupMain.theorem1_part2 (Ach M) (nestedSearchCost_derived hH) (achMono M) h0 h1

/-! ## Non-vacuity -/

/-- The standard model: Grover cost `(N + S)/2 + c`, cap and wedge volumes `p`, `Wf`, expected counts `m + v`. -/
noncomputable def stdModel : Model :=
  ⟨fun N S c => (N + S) / 2 + c, p, Wf, fun m v => m + v⟩

/-- The hypotheses on the primitives are satisfiable: the standard model satisfies all four. -/
lemma stdModel_hyp : ModelHyp stdModel :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The conclusion of part 1 holds in the standard model (not vacuous). -/
theorem part1_std :
    ((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
    Ach stdModel 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045 :=
  theorem1_part1_derived stdModel stdModel_hyp

/-- The conclusion of part 2 holds in the standard model. -/
theorem part2_std {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ Ach stdModel k m t :=
  theorem1_part2_derived stdModel stdModel_hyp h0 h1

/-- The model with a wrong search cost: a search always costs `1000` (violating `GroverRule`), the rest as in the
standard model. -/
noncomputable def badModel : Model := { stdModel with grover := fun _ _ _ => 1000 }

lemma badModel_hyp_rest : CapVolume badModel ∧ WedgeVolume badModel ∧ RandomLike badModel :=
  ⟨stdModel_hyp.2.1, stdModel_hyp.2.2.1, stdModel_hyp.2.2.2⟩

lemma badModel_not_grover : ¬ GroverRule badModel := by
  intro h
  have := h 0 0 0 le_rfl le_rfl le_rfl
  simp [badModel, stdModel] at this

/-- Without the Grover rule every strategy costs at least `1000`. -/
lemma badModel_cost_ge {L : List (ℝ × ℝ)} (hv : Valid L) : 1000 ≤ costM badModel L := by
  rcases L with _ | ⟨x, r⟩
  · exact absurd hv.1 (by simp)
  have hrng : ∀ y ∈ x :: r, Rng y := hv.2.1
  have hrep : 0 ≤ reps badModel (x :: r) := by
    show 0 ≤ ((x :: r).map fun y => p y.2 - Wf y.2 y.2 y.1).sum
    apply List.sum_nonneg
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have h := hrng y hy
    have := Wf_le_p h.2.2.1 h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    show 0 ≤ p y.2 - Wf y.2 y.2 y.1
    linarith
  have e : costM badModel (x :: r) = reps badModel (x :: r) + max (memM badModel (x :: r)) (max 1000 1000) := rfl
  rw [e]
  have := le_max_left (1000 : ℝ) 1000
  have h2 := le_max_right (memM badModel (x :: r)) (max (1000 : ℝ) 1000)
  linarith

/-- Without the Grover rule the cost hypothesis fails: for the model `badModel` the rendering
`TupC2.NestedSearchCost` is false (the table row 8 configuration would have to cost below `1000`). -/
theorem nestedSearchCost_fails_without_grover : ¬ TupC2.NestedSearchCost (Ach badModel) := by
  intro h
  obtain ⟨L, m, _, hadm, _, ht⟩ := TupC2.row08_arith
  obtain ⟨L', _, hv, _, hc⟩ := h m L hadm
  have := badModel_cost_ge hv
  unfold TupC2.eps at ht
  linarith

/-- Without the Grover rule the conclusion of part 1 fails: no strategy of the model `badModel` reaches time
`0.3045`. -/
theorem part1_fails_without_grover (m : ℝ) : ¬ Ach badModel 4 m 0.3045 := by
  rintro ⟨L, _, hv, _, hc⟩
  have := badModel_cost_ge hv
  linarith

/-- The cost of the program of the `k = 4` configuration of the written proof, in the standard model, is the
cost formula `time4` (the program computes the formula). -/
theorem std_cost_cfg4 (hv : Valid (lvl4 TupB.cfg4)) :
    costM stdModel (lvl4 TupB.cfg4) = sieveTimeS (memOf (lvl4 TupB.cfg4)) (lvl4 TupB.cfg4) :=
  cost_eq stdModel_hyp hv


/-! ## Non-vacuity of the repaired statements -/

/-- `Valid` is satisfiable: the `k = 4` configuration of the written proof is valid (including the chain-closing
condition). -/
theorem valid_cfg4 : Valid (lvl4 TupB.cfg4) := by
  have h : TupB.Valid4 (TupB.memExp4 TupB.cfg4.t1 TupB.cfg4.t2 TupB.cfg4.t3) TupB.cfg4 := by
    rw [TupB.cfg4_t1, TupB.cfg4_t2, TupB.cfg4_t3]; exact TupB.valid4_main
  exact (valid_of_valid4 h).1

/-- The chain-closing condition is needed: a list of two levels whose chain does not close is not valid. -/
theorem not_valid_open_chain : ¬ Valid [((1 : ℝ) / 100, (1 : ℝ) / 2), ((1 : ℝ) / 100, (1 : ℝ) / 2)] := by
  intro h
  have h5 := h.2.2.2.2
  simp only [List.map_cons, List.map_nil, chainOK, stepS] at h5
  obtain ⟨_, _, h3⟩ := h5
  have e1 : (1 : ℝ) + 1 - 2 * Real.sqrt 1 * (1 / 100) = 1.98 := by simp; norm_num
  rw [e1] at h3
  have hs : Real.sqrt 1.98 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 := Real.sqrt_nonneg 1.98
  nlinarith

/-- Hence `Ach` has content: in every model, no strategy with the open chain above is counted. -/
theorem not_ach_open_chain (M : Model) (m t : ℝ)
    (h : ∀ L : List (ℝ × ℝ), L.length + 1 = 3 → Valid L → memOf L ≤ m → costM M L ≤ t → False) : ¬ Ach M 3 m t := by
  rintro ⟨L, hk, hv, hm, hc⟩
  exact h L hk hv hm hc

/-- `GroverRule` constrains the model only on `0 <= S <= N`, `c >= 0`: a model with an arbitrary search cost
outside this range still satisfies it, but not the unrestricted equation. -/
theorem grover_range_only :
    ∃ M : Model, GroverRule M ∧ ¬ (∀ N S c : ℝ, M.grover N S c = (N + S) / 2 + c) := by
  refine ⟨{ stdModel with grover := fun N S c => if 0 ≤ S ∧ S ≤ N ∧ 0 ≤ c then (N + S) / 2 + c else 7 }, ?_, ?_⟩
  · intro N S c h0 h1 h2
    simp [h0, h1, h2]
  · intro h
    have := h 0 1 0
    norm_num at this

end Main

#print axioms nestedSearchCost_derived
#print axioms theorem1_part1_derived
#print axioms theorem1_part2_derived
#print axioms stdModel_hyp
#print axioms part1_std
#print axioms part2_std
#print axioms nestedSearchCost_fails_without_grover
#print axioms part1_fails_without_grover
#print axioms achMono
#print axioms valid_cfg4
#print axioms not_valid_open_chain
#print axioms grover_range_only
#print axioms wedgeVolume_iff
#print axioms wedge_range
#print axioms cost_eq
#print axioms nsc_c1
#print axioms nsc_c2
#print axioms nsc_b

end TupE
