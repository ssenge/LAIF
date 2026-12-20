import Mathlib
import UnitriHSP

/-!
# Hidden subgroups of U₄ over a prime field

The superdiagonal detects the unique direction with new generators. The search
uses a verified witness and a fresh subgroup computation at the selected direction.
The cost model charges a common upper bound for queries and further gates.
-/

namespace UnitriHSP
variable {p : ℕ} [Fact p.Prime]

def inverse (g : U4 p) : U4 p :=
  ⟨-g.b1, -g.z, -g.c2, g.b1 * g.z - g.b2, g.z * g.c2 - g.c1,
    -g.a + g.b1 * g.c1 + g.b2 * g.c2 - g.b1 * g.z * g.c2⟩

instance : Group (U4 p) where
  mul := mul
  one := one
  inv := inverse
  mul_assoc g h i := by
    change mul (mul g h) i = mul g (mul h i)
    ext <;> simp [mul] <;> ring
  one_mul g := by
    change mul one g = g
    ext <;> simp [mul, one]
  mul_one g := by
    change mul g one = g
    ext <;> simp [mul, one]
  inv_mul_cancel g := by
    change mul (inverse g) g = one
    ext <;> simp [mul, inverse, one] <;> ring

theorem pw_eq_pow (g : U4 p) (n : ℕ) : pw g n = g ^ n := by
  induction n with
  | zero => rw [pw, pow_zero] <;> rfl
  | succ n ih => rw [pw, ih, pow_succ] <;> rfl

/-- The superdiagonal and the three higher entries of a power, with denominators cleared. -/
theorem pw_entries (g : U4 p) (n : ℕ) :
    (pw g n).z = n * g.z ∧
    2 * (pw g n).b2 = 2 * (n : ZMod p) * g.b2 + n * ((n : ZMod p) - 1) * g.b1 * g.z ∧
    2 * (pw g n).c1 = 2 * (n : ZMod p) * g.c1 + n * ((n : ZMod p) - 1) * g.z * g.c2 ∧
    6 * (pw g n).a = 6 * (n : ZMod p) * g.a +
      3 * (n : ZMod p) * ((n : ZMod p) - 1) * (g.b1 * g.c1 + g.b2 * g.c2) +
      n * ((n : ZMod p) - 1) * ((n : ZMod p) - 2) * g.b1 * g.z * g.c2 := by
  induction n with
  | zero => simp [pw, one]
  | succ n ih =>
    obtain ⟨hz, hb, hc, ha⟩ := ih
    simp only [pw, mul, Nat.cast_succ, pw_b1, hz]
    refine ⟨by ring, ?_, ?_, ?_⟩
    · linear_combination hb
    · linear_combination hc
    · linear_combination ha + 3 * g.c2 * hb

theorem pw_cast_zero (hp : 5 ≤ p) (g : U4 p) (n : ℕ) (hn : (n : ZMod p) = 0) :
    pw g n = 1 := by
  have small : ∀ i : ℕ, 0 < i → i < p → (i : ZMod p) ≠ 0 := by
    intro i hi hip he
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp he))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small 3 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by ring]
    exact mul_ne_zero h2 h3
  obtain ⟨hz, hb, hc, ha⟩ := pw_entries g n
  simp only [hn, mul_zero, zero_mul, zero_add] at hz hb hc ha
  change pw g n = one
  ext
  · simp [one, pw_b1, hn]
  · exact hz
  · simp [one, pw_c2, hn]
  · exact (mul_eq_zero.mp hb).resolve_left h2
  · exact (mul_eq_zero.mp hc).resolve_left h2
  · exact (mul_eq_zero.mp ha).resolve_left h6

theorem mem_cyclic (hp : 5 ≤ p) {h x : U4 p} :
    x ∈ Subgroup.zpowers h ↔ ∃ k : ℕ, pw h k = x := by
  have hf : IsOfFinOrder h := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p, by omega, by rw [← pw_eq_pow]; exact pw_cast_zero hp h p (ZMod.natCast_self p)⟩
  rw [← hf.mem_powers_iff_mem_zpowers]
  simp only [Submonoid.mem_powers_iff, pw_eq_pow]

/-- The preimage of the line of slope s. -/
def line (s : ZMod p) : Subgroup (U4 p) where
  carrier := {g | inF s g}
  one_mem' := by change (0 : ZMod p) = s * 0; simp
  mul_mem' := fun hx hy => inF_mul hx hy
  inv_mem' := by
    intro g hg
    change g.c2 = s * g.b1 at hg
    change -g.c2 = s * -g.b1
    rw [hg, mul_neg]

theorem mem_line (s : ZMod p) (g : U4 p) : g ∈ line s ↔ inF s g := Iff.rfl

/-- Lemma 2 in the cyclic case. -/
theorem lemma2_case1 (h : U4 p) (hb : h.b1 ≠ 0) (s : ZMod p) (k : ℕ) (hk : (k : ZMod p) ≠ 0) :
    inF s (pw h k) ↔ s = h.c2 / h.b1 := by
  rw [pw_inF_iff h s k hk, eq_div_iff hb]

theorem lemma2_case2 (h0 h1 : U4 p) (hb : h0.b1 ≠ 0) (h1b : h1.b1 = 0) (h1c : h1.c2 = 0) (s : ZMod p)
    (hs : s ≠ h0.c2 / h0.b1) (k j : ℕ) (hk : (k : ZMod p) ≠ 0) :
    ¬ inF s (mul (pw h0 k) (pw h1 j)) := by
  intro h
  have hjb : (pw h1 j).b1 = 0 := by rw [pw_b1, h1b, mul_zero]
  have hjc : (pw h1 j).c2 = 0 := by rw [pw_c2, h1c, mul_zero]
  exact hs ((lemma2_case1 h0 hb s k hk).mp ((inF_mul_K s _ _ hjb hjc).mp h))

/-- Commuting generators can be collected into two powers. -/
theorem collect_powers (hp : 5 ≤ p) {g h x : U4 p} (hc : Commute g h)
    (hx : x ∈ Subgroup.zpowers g ⊔ Subgroup.zpowers h) :
    ∃ k j : ℕ, mul (pw g k) (pw h j) = x := by
  have commuteAll : ∀ a ∈ Subgroup.zpowers g, ∀ b ∈ Subgroup.zpowers h, Commute a b := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact hc.zpow_zpow i j
  have hpair : ∃ a ∈ Subgroup.zpowers g, ∃ b ∈ Subgroup.zpowers h, a * b = x := by
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (hy | hy)
      · exact ⟨y, hy, 1, (Subgroup.zpowers h).one_mem, mul_one y⟩
      · exact ⟨1, (Subgroup.zpowers g).one_mem, y, hy, one_mul y⟩
    · exact ⟨1, (Subgroup.zpowers g).one_mem, 1, (Subgroup.zpowers h).one_mem, mul_one _⟩
    · rintro _ _ _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc', d, hd, rfl⟩
      refine ⟨a * c, (Subgroup.zpowers g).mul_mem ha hc', b * d,
        (Subgroup.zpowers h).mul_mem hb hd, ?_⟩
      rw [mul_assoc a c, ← mul_assoc c, (commuteAll c hc' b hb).eq, mul_assoc b, mul_assoc a]
    · rintro _ _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨a⁻¹, (Subgroup.zpowers g).inv_mem ha, b⁻¹, (Subgroup.zpowers h).inv_mem hb,
        by rw [← mul_inv_rev, (commuteAll a ha b hb).eq]⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hpair
  obtain ⟨k, rfl⟩ := (mem_cyclic hp).mp ha
  obtain ⟨j, rfl⟩ := (mem_cyclic hp).mp hb
  exact ⟨k, j, hab⟩

theorem cyclic_in_line (g : U4 p) (hb : g.b1 ≠ 0) :
    Subgroup.zpowers g ≤ line (g.c2 / g.b1) :=
  Subgroup.zpowers_le.mpr (show g.c2 = g.c2 / g.b1 * g.b1 from (div_mul_cancel₀ _ hb).symm)

theorem known_in_line (h : U4 p) (hb : h.b1 = 0) (hc : h.c2 = 0) (s : ZMod p) :
    Subgroup.zpowers h ≤ line s :=
  Subgroup.zpowers_le.mpr (show h.c2 = s * h.b1 by rw [hb, hc, mul_zero])

theorem lemma2_cyclic (hp : 5 ≤ p) (g : U4 p) (hb : g.b1 ≠ 0) :
    Subgroup.zpowers g ≤ line (g.c2 / g.b1) ∧
    ∀ s : ZMod p, s ≠ g.c2 / g.b1 → Subgroup.zpowers g ⊓ line s = ⊥ := by
  refine ⟨cyclic_in_line g hb, fun s hs => le_antisymm ?_ bot_le⟩
  rintro x ⟨hx, hxs⟩
  obtain ⟨k, rfl⟩ := (mem_cyclic hp).mp hx
  by_cases hk : (k : ZMod p) = 0
  · exact Subgroup.mem_bot.mpr (pw_cast_zero hp g k hk)
  · exact (hs ((lemma2_case1 g hb s k hk).mp hxs)).elim

theorem lemma2_pair (hp : 5 ≤ p) (g h : U4 p) (hb : g.b1 ≠ 0)
    (hb' : h.b1 = 0) (hc' : h.c2 = 0) (hc : Commute g h) :
    Subgroup.zpowers g ⊔ Subgroup.zpowers h ≤ line (g.c2 / g.b1) ∧
    ∀ s : ZMod p, s ≠ g.c2 / g.b1 →
      (Subgroup.zpowers g ⊔ Subgroup.zpowers h) ⊓ line s = Subgroup.zpowers h := by
  refine ⟨sup_le (cyclic_in_line g hb) (known_in_line h hb' hc' _), fun s hs =>
    le_antisymm ?_ (le_inf le_sup_right (known_in_line h hb' hc' s))⟩
  rintro x ⟨hx, hxs⟩
  obtain ⟨k, j, rfl⟩ := collect_powers hp hc hx
  by_cases hk : (k : ZMod p) = 0
  · change pw g k * pw h j ∈ Subgroup.zpowers h
    rw [pw_cast_zero hp g k hk, one_mul, pw_eq_pow]
    exact Subgroup.npow_mem_zpowers h j
  · exact (lemma2_case2 g h hb hb' hc' s hs k j hk hxs).elim

noncomputable section

/-- Lemma 3, with inverse conjugation by the reciprocal diagonal. -/
def conjugate (r : (ZMod p)ˣ) : U4 p ≃* U4 p where
  toFun := sigma (r : ZMod p)
  invFun := sigma ((r : ZMod p)⁻¹)
  left_inv g := by
    have cancel (x : ZMod p) : x / (r : ZMod p) / (r : ZMod p)⁻¹ = x := by
      rw [div_inv_eq_mul, div_mul_cancel₀ _ r.ne_zero]
    apply U4.ext <;> simp only [sigma, cancel]
  right_inv g := by
    have cancel (x : ZMod p) : x / (r : ZMod p)⁻¹ / (r : ZMod p) = x := by
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ r.ne_zero]
    apply U4.ext <;> simp only [sigma, cancel]
  map_mul' := fun x y => sigma_mul (r : ZMod p) x y

theorem conjugate_line (r : (ZMod p)ˣ) (x : U4 p) :
    (conjugate r).symm x ∈ line (r : ZMod p) ↔ x ∈ line 1 := by
  rw [mem_line, ← sigma_inF (r : ZMod p) r.ne_zero]
  change inF 1 (conjugate r ((conjugate r).symm x)) ↔ inF 1 x
  rw [MulEquiv.apply_symm_apply]

/-- An internal semidirect product with additive normal factor of dimension four. -/
abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def Split4 (A : Subgroup (U4 p)) : Prop :=
  ∃ (i : V p → U4 p) (d : ZMod p → U4 p),
    (∀ v w, i (v + w) = i v * i w) ∧ (∀ t u, d (t + u) = d t * d u) ∧
    (∀ g ∈ A, ∀ v, ∃ w, g * i v * g⁻¹ = i w) ∧
    Function.Injective (fun z : V p × ZMod p => i z.1 * d z.2) ∧
    ∀ x, x ∈ A ↔ ∃ v t, x = i v * d t

def block (v : V p) : U4 p := ⟨0, v.1, 0, v.2.1, v.2.2.1, v.2.2.2⟩
def diagonalStep (s t : ZMod p) : U4 p := ⟨t, 0, s * t, 0, 0, 0⟩

theorem line_split (s : ZMod p) : Split4 (line s) := by
  refine ⟨block, diagonalStep s, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    change block (v + w) = mul (block v) (block w)
    ext <;> simp [block, mul]
  · intro t u
    change diagonalStep s (t + u) = mul (diagonalStep s t) (diagonalStep s u)
    ext <;> simp [diagonalStep, mul, mul_add]
  · intro g _ v
    let x := mul (mul g (block v)) (inverse g)
    refine ⟨(x.z, x.b2, x.c1, x.a), ?_⟩
    change x = block _
    ext <;> simp [x, block, mul, inverse]
  · rintro ⟨v,t⟩ ⟨w,u⟩ he
    change mul (block v) (diagonalStep s t) = mul (block w) (diagonalStep s u) at he
    have ht : t = u := by simpa [mul, block, diagonalStep] using congrArg U4.b1 he
    subst u
    have hz : v.1 = w.1 := by simpa [mul, block, diagonalStep] using congrArg U4.z he
    have hb : v.2.1 = w.2.1 := by simpa [mul, block, diagonalStep] using congrArg U4.b2 he
    have hc : v.2.2.1 = w.2.2.1 := by
      simpa [mul, block, diagonalStep, hz] using congrArg U4.c1 he
    have ha : v.2.2.2 = w.2.2.2 := by
      simpa [mul, block, diagonalStep, hb] using congrArg U4.a he
    exact Prod.ext (Prod.ext hz (Prod.ext hb (Prod.ext hc ha))) rfl
  · intro x
    constructor
    · intro hx
      change x.c2 = s * x.b1 at hx
      refine ⟨(x.z, x.b2, x.c1 - x.z * x.c2, x.a - x.b2 * x.c2), x.b1, ?_⟩
      change x = mul (block _) (diagonalStep _ _)
      ext <;> simp [block, diagonalStep, mul, hx]
    · rintro ⟨v,t,rfl⟩
      change inF s (mul (block v) (diagonalStep s t))
      simp [inF, mul, block, diagonalStep]

/-- Equality of oracle labels is equality of left cosets. -/
def Hides {S : Type} (f : U4 p → S) (H : Subgroup (U4 p)) : Prop :=
  ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H

def HidesOn {S : Type} (A : Subgroup (U4 p)) (f : A → S) (H : Subgroup (U4 p)) : Prop :=
  H ≤ A ∧ ∀ x y : A, f x = f y ↔ (x.val)⁻¹ * y.val ∈ H

def restrictOracle {S : Type} (f : U4 p → S) (r : (ZMod p)ˣ)
    (x : line (1 : ZMod p)) : S := f ((conjugate r).symm x.val)

def hiddenAt (H : Subgroup (U4 p)) (r : (ZMod p)ˣ) : Subgroup (U4 p) :=
  (H ⊓ line r).map (conjugate r).toMonoidHom

def undo (r : (ZMod p)ˣ) (L : Subgroup (U4 p)) : Subgroup (U4 p) :=
  L.comap (conjugate r).toMonoidHom

theorem restricted_hides {S : Type} {f : U4 p → S} {H : Subgroup (U4 p)}
    (hf : Hides f H) (r : (ZMod p)ˣ) :
    HidesOn (line 1) (restrictOracle f r) (hiddenAt H r) := by
  constructor
  · intro x hx
    unfold hiddenAt at hx
    rw [Subgroup.mem_map_equiv] at hx
    exact (conjugate_line r x).mp hx.2
  · intro x y
    have hxy := (conjugate_line r (x.val⁻¹ * y.val)).mpr
      ((line 1).mul_mem ((line 1).inv_mem x.property) y.property)
    unfold restrictOracle hiddenAt
    rw [hf _ _, Subgroup.mem_map_equiv, Subgroup.mem_inf, and_iff_left hxy, map_mul, map_inv]

theorem undo_hiddenAt (H : Subgroup (U4 p)) (r : (ZMod p)ˣ) :
    undo r (hiddenAt H r) = H ⊓ line r := by
  ext x
  change conjugate r x ∈ (H ⊓ line r).map (conjugate r).toMonoidHom ↔ _
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

theorem output_correct {H : Subgroup (U4 p)} {r : (ZMod p)ˣ} (hr : H ≤ line r) :
    undo r (hiddenAt H r) = H := by rw [undo_hiddenAt, inf_eq_left.mpr hr]

theorem candidate_count (p : ℕ) [Fact p.Prime] : Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [Fintype.card_units, ZMod.card]

theorem marked_iff_case1 (h : U4 p) (hb : h.b1 ≠ 0) (s : ZMod p) :
    (∃ k : ℕ, (k : ZMod p) ≠ 0 ∧ inF s (pw h k)) ↔ s = h.c2 / h.b1 := by
  constructor
  · rintro ⟨k, hk, hs⟩
    exact (lemma2_case1 h hb s k hk).mp hs
  · intro hs
    have hk : ((1 : ℕ) : ZMod p) ≠ 0 := by simp
    exact ⟨1, hk, (lemma2_case1 h hb s 1 hk).mpr hs⟩

/-- The remaining cyclic and commuting two-generator cases, including no new generator. -/
def Remaining (H K : Subgroup (U4 p)) : Prop :=
  H = K ∨ ∃ g : U4 p, g.b1 ≠ 0 ∧ g.c2 ≠ 0 ∧
    ((H = Subgroup.zpowers g ∧ K = ⊥) ∨
      ∃ h : U4 p, h.b1 = 0 ∧ h.z = 0 ∧ h.c2 = 0 ∧ Commute g h ∧
        H = Subgroup.zpowers g ⊔ Subgroup.zpowers h ∧ K = Subgroup.zpowers h)

def Marked (H K : Subgroup (U4 p)) (r : (ZMod p)ˣ) : Prop :=
  ∃ x ∈ H ⊓ line r, x ∉ K

def Direction (H K : Subgroup (U4 p)) (r : (ZMod p)ˣ) : Prop :=
  H ≤ line r ∧ (∃ x ∈ H, x ∉ K) ∧ ∀ s : (ZMod p)ˣ, s ≠ r → H ⊓ line s = K

theorem remaining_direction (hp : 5 ≤ p) {H K : Subgroup (U4 p)} (hrem : Remaining H K) :
    H = K ∨ ∃ r, Direction H K r := by
  rcases hrem with h | ⟨g, hb, hc, h⟩
  · exact Or.inl h
  let r : (ZMod p)ˣ := Units.mk0 (g.c2 / g.b1) (div_ne_zero hc hb)
  have ne : ∀ s : (ZMod p)ˣ, s ≠ r → (s : ZMod p) ≠ g.c2 / g.b1 :=
    fun _ hs he => hs (Units.ext he)
  right
  refine ⟨r, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨h, hb', _, hc', comm, rfl, rfl⟩
  · obtain ⟨hle, hmeet⟩ := lemma2_cyclic hp g hb
    refine ⟨hle, ⟨g, Subgroup.mem_zpowers g, ?_⟩, fun s hs => hmeet s (ne s hs)⟩
    intro hg
    exact hb (congrArg U4.b1 (Subgroup.mem_bot.mp hg))
  · obtain ⟨hle, hmeet⟩ := lemma2_pair hp g h hb hb' hc' comm
    refine ⟨hle, ⟨g, (show Subgroup.zpowers g ≤ Subgroup.zpowers g ⊔ Subgroup.zpowers h
      from le_sup_left) (Subgroup.mem_zpowers g), ?_⟩, fun s hs => hmeet s (ne s hs)⟩
    intro hg
    obtain ⟨j, hj⟩ := (mem_cyclic hp).mp hg
    apply hb
    rw [← hj, pw_b1, hb', mul_zero]

theorem marked_unique {H K : Subgroup (U4 p)} {r : (ZMod p)ˣ}
    (hd : Direction H K r) (s : (ZMod p)ˣ) : Marked H K s ↔ s = r := by
  constructor
  · rintro ⟨x, hx, hn⟩
    by_contra hne
    rw [hd.2.2 s hne] at hx
    exact hn hx
  · rintro rfl
    obtain ⟨x,hx,hn⟩ := hd.2.1
    exact ⟨x, ⟨hx, hd.1 hx⟩, hn⟩

theorem wrong_output {H K : Subgroup (U4 p)} {r s : (ZMod p)ˣ}
    (hd : Direction H K r) (hs : s ≠ r) : undo s (hiddenAt H s) = K :=
  (undo_hiddenAt H s).trans (hd.2.2 s hs)

open Classical

/-- A witness is chosen before querying the hiding function. -/
def verify {S : Type} (f : U4 p → S) (K : Subgroup (U4 p)) (r : (ZMod p)ˣ)
    (L : Subgroup (U4 p)) : Bool :=
  if h : ∃ x ∈ undo r L, x ∉ K then
    decide (h.choose ∈ line r ∧ f 1 = f h.choose)
  else false

theorem verify_sound {S : Type} {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H)
    (K : Subgroup (U4 p)) (r : (ZMod p)ˣ) (L : Subgroup (U4 p))
    (hv : verify f K r L = true) : Marked H K r := by
  unfold verify at hv
  split at hv
  next h =>
    obtain ⟨hl, he⟩ := of_decide_eq_true hv
    have hm := (hf 1 h.choose).mp he
    rw [inv_one, one_mul] at hm
    exact ⟨h.choose, ⟨hm, hl⟩, h.choose_spec.2⟩
  next => contradiction

theorem verify_complete {S : Type} {f : U4 p → S} {H K : Subgroup (U4 p)}
    {r : (ZMod p)ˣ} (hf : Hides f H) (hm : Marked H K r) :
    verify f K r (hiddenAt H r) = true := by
  unfold verify
  split
  next h =>
    have hx : h.choose ∈ H ⊓ line r := (undo_hiddenAt H r).le h.choose_spec.1
    apply decide_eq_true
    exact ⟨hx.2, (hf 1 _).mpr (by rw [inv_one, one_mul]; exact hx.1)⟩
  next h =>
    rw [undo_hiddenAt] at h
    exact (h hm).elim

namespace QueryModel

/-- A normalized positive expectation and a simultaneous bound on expected queries and gates. -/
structure Prog (α : Type) where
  avg : (α → ℝ) → ℝ
  const : ∀ c, avg (fun _ => c) = c
  mono : ∀ {f g : α → ℝ}, (∀ x, f x ≤ g x) → avg f ≤ avg g
  scale : ∀ (c : ℝ) (f : α → ℝ), avg (fun x => c * f x) = c * avg f
  add : ∀ f g : α → ℝ, avg (fun x => f x + g x) = avg f + avg g
  cost : ℝ
  nonneg : 0 ≤ cost

namespace Prog
variable {α β : Type}

def point (x : α) : Prog α where
  avg f := f x
  const _ := rfl
  mono h := h x
  scale _ _ := rfl
  add _ _ := rfl
  cost := 0
  nonneg := le_rfl

def bind (a : Prog α) (b : α → Prog β) : Prog β where
  avg f := a.avg fun x => (b x).avg f
  const c := by simp only [Prog.const]
  mono h := a.mono fun x => (b x).mono h
  scale c f := by simp only [Prog.scale]
  add f g := by simp only [Prog.add]
  cost := a.cost + a.avg (fun x => (b x).cost)
  nonneg := add_nonneg a.nonneg
    ((a.const 0).ge.trans (a.mono fun x => (b x).nonneg))

def post (a : Prog α) (f : α → β) (overhead : ℝ) : Prog β where
  avg g := a.avg fun x => g (f x)
  const c := a.const c
  mono h := a.mono fun x => h (f x)
  scale c g := a.scale c (fun x => g (f x))
  add g h := a.add (fun x => g (f x)) (fun x => h (f x))
  cost := a.cost + max overhead 0
  nonneg := add_nonneg a.nonneg (le_max_right _ _)

def prob (a : Prog α) (P : α → Prop) : ℝ := a.avg fun x => if P x then 1 else 0

theorem prob_nonneg (a : Prog α) (P : α → Prop) : 0 ≤ a.prob P := by
  refine (a.const 0).ge.trans (a.mono ?_)
  intro x
  change (0 : ℝ) ≤ if P x then 1 else 0
  split <;> norm_num

theorem prob_point {x : α} {P : α → Prop} (h : P x) : (point x).prob P = 1 := by
  simp [prob, point, h]

theorem prob_post (a : Prog α) (f : α → β) (b : ℝ) (P : α → Prop) (Q : β → Prop)
    (h : ∀ x, P x → Q (f x)) : a.prob P ≤ (a.post f b).prob Q := by
  unfold prob post
  apply a.mono
  intro x
  by_cases hx : P x
  · simp [hx, h x hx]
  · simp [hx] <;> split <;> norm_num

theorem prob_bind (a : Prog α) (b : α → Prog β) (P : α → Prop) (Q : β → Prop)
    {u v : ℝ} (hv : 0 ≤ v) (ha : u ≤ a.prob P)
    (hb : ∀ x, P x → v ≤ (b x).prob Q) : v * u ≤ (a.bind b).prob Q := by
  refine (mul_le_mul_of_nonneg_left ha hv).trans ?_
  unfold prob
  rw [← a.scale]
  apply a.mono
  intro x
  by_cases hx : P x
  · rw [if_pos hx, mul_one]
    exact hb x hx
  · rw [if_neg hx, mul_zero]
    exact (b x).prob_nonneg Q

theorem cost_bind (a : Prog α) (b : α → Prog β) {u v : ℝ}
    (ha : a.cost ≤ u) (hb : ∀ x, (b x).cost ≤ v) : (a.bind b).cost ≤ u + v :=
  add_le_add ha ((a.mono hb).trans (a.const v).le)

theorem cost_post (a : Prog α) (f : α → β) {B : ℝ} (ha : a.cost ≤ B) :
    (a.post f B).cost ≤ 2 * B := by
  change a.cost + max B 0 ≤ _
  rw [max_eq_left (a.nonneg.trans ha), two_mul]
  exact add_le_add ha le_rfl

end Prog
end QueryModel

open QueryModel

abbrev Solver (p : ℕ) [Fact p.Prime] (S : Type) :=
  (A : Subgroup (U4 p)) → (A → S) → Prog (Subgroup (U4 p))

def heisenberg (p : ℕ) [Fact p.Prime] : Subgroup (U4 p) where
  carrier := {g | g.z = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.z + h.z = 0
    exact (congrArg₂ (· + ·) (show g.z = 0 from hg) (show h.z = 0 from hh)).trans (zero_add _)
  inv_mem' := by
    intro g hg
    change -g.z = 0
    rw [show g.z = 0 from hg, neg_zero]

variable {S : Type}

/-- Bounded error at fixed confidence, with a uniform cost cap on all inputs. -/
def SolvesOn (a : Solver p S) (B : ℝ) (A : Subgroup (U4 p)) : Prop :=
  ∀ f : A → S, (a A f).cost ≤ B ∧ ∀ H, HidesOn A f H →
    9 / 10 ≤ (a A f).prob (fun L => L = H)

/-- The algorithm of [2, Theorem 6], specialized to rank four and arbitrary action. -/
def HSP_FpmZp (a : Solver p S) (B : ℝ) : Prop :=
  ∀ A, Split4 A → SolvesOn a B A

/-- The algorithm of [5], the Weyl-Heisenberg HSP of order p⁵. -/
def HSP_Heisenberg (a : Solver p S) (B : ℝ) : Prop :=
  SolvesOn a B (heisenberg p)

/-- A reduction can finish immediately or specify a residual oracle and a reconstruction map. -/
inductive Stage (p : ℕ) [Fact p.Prime] (S : Type) where
  | done (H : Subgroup (U4 p))
  | search (f : U4 p → S) (K : Subgroup (U4 p)) (decode : Subgroup (U4 p) → Subgroup (U4 p))

def ValidStage (H : Subgroup (U4 p)) : Stage p S → Prop
  | .done L => L = H
  | .search f K decode => ∃ T, Hides f T ∧ Remaining T K ∧ decode T = H

abbrev Reduction (p : ℕ) [Fact p.Prime] (S : Type) :=
  Solver p S → Solver p S → (U4 p → S) → Prog (Stage p S)

/-- The reduction of [1, Proposition 2], with the axis and Heisenberg branches solved by [2] and [5].
The budget includes reconstruction and the residual oracle is supplied in the query model. -/
def HSPReduction (red : Reduction p S) (B : ℝ) : Prop :=
  ∀ a b, HSP_FpmZp a B → HSP_Heisenberg b B → ∀ f H, Hides f H →
    (red a b f).cost ≤ B ∧ 9 / 10 ≤ (red a b f).prob (ValidStage H)

abbrev Amplifier (p : ℕ) := ((ZMod p)ˣ → Prog Bool) → Prog (Option (ZMod p)ˣ)

def Reliable (test : (ZMod p)ˣ → Prog Bool) (target : Option (ZMod p)ˣ) : Prop :=
  ∀ r, (target = some r → 2 / 3 ≤ (test r).prob (· = true)) ∧
       (target ≠ some r → (test r).prob (· = true) = 0)

/-- Amplitude amplification [4], amplification with unknown success probability.
With zero or one marked item the search is capped at the one-item budget. -/
def BBHT_unknown (amp : Amplifier p) (C : ℝ) (E : ℕ → ℕ → ℝ) : Prop :=
  (∀ N M : ℕ, 1 ≤ M → M ≤ N → E N M ≤ C * Real.sqrt ((N : ℝ) / M)) ∧
  (∀ (test : (ZMod p)ˣ → Prog Bool) (D : ℝ), 0 ≤ D → (∀ r, (test r).cost ≤ D) →
    (amp test).cost ≤ E (Fintype.card (ZMod p)ˣ) 1 * D) ∧
  ∀ test target, Reliable test target → 9 / 10 ≤ (amp test).prob (· = target)

def runAt (a : Solver p S) (f : U4 p → S) (r : (ZMod p)ˣ) :=
  a (line 1) (restrictOracle f r)

def trial (a : Solver p S) (B : ℝ) (f : U4 p → S) (K : Subgroup (U4 p)) (r : (ZMod p)ˣ) :=
  (runAt a f r).post (verify f K r) B

theorem runAt_success {a : Solver p S} {B : ℝ} (ha : HSP_FpmZp a B)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) (r : (ZMod p)ˣ) :
    9 / 10 ≤ (runAt a f r).prob (· = hiddenAt H r) :=
  (ha _ (line_split 1) _).2 _ (restricted_hides hf r)

theorem trial_success {a : Solver p S} {B : ℝ} (ha : HSP_FpmZp a B)
    {f : U4 p → S} {H K : Subgroup (U4 p)} (hf : Hides f H)
    {r : (ZMod p)ˣ} (hm : Marked H K r) :
    2 / 3 ≤ (trial a B f K r).prob (· = true) := by
  refine le_trans (show (2 : ℝ) / 3 ≤ 9 / 10 by norm_num) ((runAt_success ha hf r).trans ?_)
  exact Prog.prob_post _ _ _ _ _ (by rintro _ rfl; exact verify_complete hf hm)

theorem trial_zero (a : Solver p S) (B : ℝ) {f : U4 p → S} {H K : Subgroup (U4 p)}
    (hf : Hides f H) {r : (ZMod p)ˣ} (hm : ¬ Marked H K r) :
    (trial a B f K r).prob (· = true) = 0 := by
  have hn : ∀ L, verify f K r L ≠ true := fun L hv => hm (verify_sound hf K r L hv)
  simp [trial, Prog.prob, Prog.post, hn, Prog.const]

theorem trial_reliable {a : Solver p S} {B : ℝ} (ha : HSP_FpmZp a B)
    {f : U4 p → S} {H K : Subgroup (U4 p)} (hf : Hides f H)
    {t : Option (ZMod p)ˣ} (ht : ∀ r, Marked H K r ↔ t = some r) :
    Reliable (trial a B f K) t :=
  fun r => ⟨fun h => trial_success ha hf ((ht r).mpr h),
    fun h => trial_zero a B hf (fun hm => h ((ht r).mp hm))⟩

/-- A fresh run at the amplified direction avoids conditioning a subgroup answer on acceptance. -/
def recover (a : Solver p S) (B : ℝ) (f : U4 p → S) (K : Subgroup (U4 p))
    (decode : Subgroup (U4 p) → Subgroup (U4 p)) :
    Option (ZMod p)ˣ → Prog (Subgroup (U4 p))
  | none => Prog.point (decode K)
  | some r => (runAt a f r).post (fun L => decode (undo r L)) B

def finish (a : Solver p S) (amp : Amplifier p) (B : ℝ) :
    Stage p S → Prog (Subgroup (U4 p))
  | .done L => Prog.point L
  | .search f K decode => (amp (trial a B f K)).bind (recover a B f K decode)

def algorithm (red : Reduction p S) (a b : Solver p S) (amp : Amplifier p) (B : ℝ)
    (f : U4 p → S) : Prog (Subgroup (U4 p)) :=
  (red a b f).bind (finish a amp B)

variable {a b : Solver p S} {amp : Amplifier p} {red : Reduction p S}
variable {C B : ℝ} {E : ℕ → ℕ → ℝ}

theorem correct_choice (hp : 5 ≤ p) {H K : Subgroup (U4 p)} (hr : Remaining H K) :
    ∃ t : Option (ZMod p)ˣ, (∀ s, Marked H K s ↔ t = some s) ∧
      (match t with
      | none => K = H
      | some r => H ≤ line r) := by
  rcases remaining_direction hp hr with h | ⟨r, hd⟩
  · refine ⟨none, fun s => ?_, h.symm⟩
    constructor
    · rintro ⟨x, hx, hn⟩
      exact (hn (h ▸ hx.1)).elim
    · intro he
      contradiction
  · refine ⟨some r, fun s => ?_, hd.1⟩
    rw [marked_unique hd s]
    exact ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩

theorem finish_success (hp : 5 ≤ p) (ha : HSP_FpmZp a B) (hamp : BBHT_unknown amp C E)
    {H : Subgroup (U4 p)} (stage : Stage p S) (hs : ValidStage H stage) :
    81 / 100 ≤ (finish a amp B stage).prob (· = H) := by
  cases stage with
  | done L =>
    change L = H at hs
    change 81 / 100 ≤ (Prog.point L).prob (· = H)
    rw [Prog.prob_point (P := fun x => x = H) hs]
    norm_num
  | search f K decode =>
    obtain ⟨T, hf, hr, hd⟩ := hs
    obtain ⟨t, ht, hrec⟩ := correct_choice hp hr
    have ham := hamp.2.2 _ _ (trial_reliable ha hf ht)
    rw [show (81 : ℝ) / 100 = 9 / 10 * (9 / 10) by norm_num]
    refine Prog.prob_bind _ (recover a B f K decode) (· = t) (· = H) (by norm_num) ham ?_
    intro y hy
    subst y
    cases t with
    | none =>
      change K = T at hrec
      change 9 / 10 ≤ (Prog.point (decode K)).prob (· = H)
      rw [hrec, Prog.prob_point (P := fun x => x = H) hd]
      norm_num
    | some r =>
      change T ≤ line r at hrec
      refine (runAt_success ha hf r).trans ?_
      apply Prog.prob_post
      rintro _ rfl
      rw [output_correct hrec, hd]

theorem algorithm_success (hp : 5 ≤ p) (hr : HSPReduction red B) (ha : HSP_FpmZp a B)
    (hb : HSP_Heisenberg b B) (hamp : BBHT_unknown amp C E)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) :
    2 / 3 ≤ (algorithm red a b amp B f).prob (· = H) := by
  have hstage := (hr a b ha hb f H hf).2
  exact le_trans (show (2 : ℝ) / 3 ≤ 81 / 100 * (9 / 10) by norm_num)
    (Prog.prob_bind _ (finish a amp B) (ValidStage H) (· = H) (by norm_num)
      hstage (finish_success hp ha hamp))

/-- The expected cost of amplification over p minus one candidates with one marked item. -/
theorem hsp_total_cost (C c0 k : ℝ) (hC : 0 ≤ C) (hc0 : 0 ≤ c0) (E : ℕ → ℕ → ℝ)
    (hE : ∀ N M : ℕ, 1 ≤ M → M ≤ N → E N M ≤ C * Real.sqrt ((N : ℝ) / M)) (p : ℕ) (hp : 5 ≤ p) :
    E (p - 1) 1 * (c0 * Real.log p ^ k) ≤ C * c0 * Real.sqrt p * Real.log p ^ k := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have he := hE (p - 1) 1 le_rfl (by omega)
  rw [Nat.cast_one, div_one] at he
  have hroot : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt p :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)
  have hn := mul_nonneg hc0 (Real.rpow_nonneg (Real.log_nonneg hp1) k)
  calc
    _ ≤ C * Real.sqrt p * (c0 * Real.log p ^ k) :=
      mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hroot hC)) hn
    _ = _ := by ring

theorem finish_cost (ha : HSP_FpmZp a B) (hamp : BBHT_unknown amp C E)
    (hB : 0 ≤ B) (stage : Stage p S) :
    (finish a amp B stage).cost ≤ E (p - 1) 1 * (2 * B) + 2 * B := by
  have hcap : ∀ test : (ZMod p)ˣ → Prog Bool, (∀ r, (test r).cost ≤ 2 * B) →
      (amp test).cost ≤ E (p - 1) 1 * (2 * B) := by
    intro test htest
    simpa only [candidate_count] using hamp.2.1 test (2 * B) (by positivity) htest
  cases stage with
  | done L =>
    have h := hcap (fun _ => Prog.point false) (fun _ => show (0 : ℝ) ≤ 2 * B by positivity)
    exact add_nonneg ((Prog.nonneg _).trans h) (by positivity)
  | search f K decode =>
    have hrun : ∀ r, (runAt a f r).cost ≤ B :=
      fun r => (ha _ (line_split 1) (restrictOracle f r)).1
    refine Prog.cost_bind (amp (trial a B f K)) (recover a B f K decode)
      (hcap (trial a B f K) ?_) ?_
    · intro r
      exact Prog.cost_post _ _ (hrun r)
    · intro t
      cases t with
      | none => change (0 : ℝ) ≤ 2 * B; positivity
      | some r => exact Prog.cost_post _ _ (hrun r)

theorem algorithm_cost (hr : HSPReduction red B) (ha : HSP_FpmZp a B)
    (hb : HSP_Heisenberg b B) (hamp : BBHT_unknown amp C E)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) :
    (algorithm red a b amp B f).cost ≤ B + (E (p - 1) 1 * (2 * B) + 2 * B) := by
  have hred := (hr a b ha hb f H hf).1
  exact Prog.cost_bind _ _ hred (finish_cost ha hamp ((Prog.nonneg _).trans hred))

/-- Theorem 1. The same constant bounds expected oracle queries and further gates.
The polylogarithmic budget covers one primitive or its coordinate and verification work. -/
theorem unitriangular_hsp (hp : 5 ≤ p) (c₀ k : ℝ) (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀)
    (hr : HSPReduction red (c₀ * Real.log p ^ k))
    (ha : HSP_FpmZp a (c₀ * Real.log p ^ k))
    (hb : HSP_Heisenberg b (c₀ * Real.log p ^ k)) (hamp : BBHT_unknown amp C E)
    (f : U4 p → S) (H : Subgroup (U4 p)) (hf : Hides f H) :
    let alg := algorithm red a b amp (c₀ * Real.log p ^ k) f
    2 / 3 ≤ alg.prob (· = H) ∧
    alg.cost ≤ (2 * C + 3) * c₀ * Real.sqrt p * Real.log p ^ k := by
  refine ⟨algorithm_success hp hr ha hb hamp hf, (algorithm_cost hr ha hb hamp hf).trans ?_⟩
  have h := hsp_total_cost C c₀ k hC hc₀ E hamp.1 p hp
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hB := mul_nonneg hc₀ (Real.rpow_nonneg (Real.log_nonneg hp1) k)
  have hroot := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hp1) hB
  linear_combination 2 * h + 3 * hroot

theorem marked_content : ∀ s : ZMod 5, (∃ k : ℕ, (k : ZMod 5) ≠ 0 ∧ inF s (pw (⟨1, 0, 2, 0, 0, 0⟩ : U4 5) k)) ↔ s = 2 := by
  intro s
  let g : U4 5 := ⟨1, 0, 2, 0, 0, 0⟩
  have hb : g.b1 ≠ 0 := one_ne_zero
  simpa only [g, div_one] using marked_iff_case1 g hb s

theorem hsp_total_cost_content :
    (∀ N M : ℕ, 1 ≤ M → M ≤ N → (1 : ℝ) ≤ 1 * Real.sqrt ((N : ℝ) / M)) ∧
    ¬ ((10 : ℝ) * (1 * Real.log 5 ^ (0 : ℝ)) ≤
      1 * 1 * Real.sqrt 5 * Real.log 5 ^ (0 : ℝ)) ∧
    ∃ E : ℕ → ℕ → ℝ,
      ¬ (∀ N M : ℕ, 1 ≤ M → M ≤ N → E N M ≤ 1 * Real.sqrt ((N : ℝ) / M)) ∧
      ¬ (E (5 - 1) 1 * (1 * Real.log (5 : ℕ) ^ (0 : ℝ)) ≤
        1 * 1 * Real.sqrt (5 : ℕ) * Real.log (5 : ℕ) ^ (0 : ℝ)) := by
  have h5 : Real.sqrt 5 < 10 := by
    have h : Real.sqrt 5 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  refine ⟨?_, ?_, fun _ => 10, ?_, ?_⟩
  · intro N M hM hN
    have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [one_mul, Real.one_le_sqrt, le_div_iff₀ hm, one_mul]
    exact_mod_cast hN
  · simp only [Real.rpow_zero, mul_one]
    intro h; linarith
  · intro h
    have := h 4 1 le_rfl (by norm_num)
    have h2 : Real.sqrt ((4 : ℕ) / ((1 : ℕ) : ℝ)) = 2 := by
      rw [show (((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2] at this; norm_num at this
  · simp only [Real.rpow_zero, mul_one]
    intro h; norm_num at h; linarith

namespace Five

/-- On a finite group the identity fiber determines the hidden subgroup. -/
def fiber (A : Subgroup (U4 5)) (f : A → S) : Subgroup (U4 5) :=
  Subgroup.closure {x | ∃ hx : x ∈ A, f 1 = f ⟨x, hx⟩}

theorem fiber_eq {A H : Subgroup (U4 5)} {f : A → S} (hf : HidesOn A f H) :
    fiber A f = H := by
  apply Subgroup.closure_eq_of_le
  · rintro x ⟨hx, he⟩
    have h := (hf.2 1 ⟨x,hx⟩).mp he
    simpa using h
  · intro x hx
    apply Subgroup.subset_closure
    exact ⟨hf.1 hx, (hf.2 1 ⟨x,hf.1 hx⟩).mpr (by simpa using hx)⟩

def table : Solver 5 S :=
  fun A f => (Prog.point (fiber A f)).post id (5 ^ 6)

theorem table_solves (A : Subgroup (U4 5)) : SolvesOn (table (S := S)) (5 ^ 6) A := by
  intro f
  constructor
  · norm_num [table, Prog.post, Prog.point]
  · intro H hf
    simp [table, Prog.prob, Prog.post, Prog.point, fiber_eq hf] <;> norm_num

def stageFor (f : U4 5 → S) (H : Subgroup (U4 5)) : Stage 5 S :=
  if Remaining H ⊥ then .search f ⊥ id else .done H

def reduction : Reduction 5 S := fun _ _ f =>
  (Prog.point (stageFor f (fiber ⊤ (fun x => f x.val)))).post id (5 ^ 6)

theorem reduction_valid : HSPReduction (reduction (S := S)) (5 ^ 6) := by
  intro _ _ _ _ f H hf
  have ho : HidesOn ⊤ (fun x => f x.val) H := ⟨le_top, fun x y => hf x.val y.val⟩
  have hv : ValidStage H (stageFor f H) := by
    unfold stageFor
    split
    next h => exact ⟨H, hf, h, rfl⟩
    next => rfl
  constructor
  · norm_num [reduction, Prog.point, Prog.post]
  · simp [reduction, Prog.point, Prog.post, Prog.prob, fiber_eq ho, hv] <;> norm_num

/-- The probability table has four entries. Only one can be positive under the promise. -/
def select (test : (ZMod 5)ˣ → Prog Bool) : Option (ZMod 5)ˣ :=
  if h : ∃ r, 0 < (test r).prob (· = true) then some h.choose else none

theorem select_eq {test : (ZMod 5)ˣ → Prog Bool} {t : Option (ZMod 5)ˣ}
    (ht : Reliable test t) : select test = t := by
  unfold select
  split
  next h =>
    symm
    by_contra hn
    exact (ne_of_gt h.choose_spec) ((ht h.choose).2 hn)
  next h =>
    cases t with
    | none => rfl
    | some r => exact (h ⟨r, lt_of_lt_of_le (by norm_num) ((ht r).1 rfl)⟩).elim

def amplify : Amplifier 5 := fun test =>
  (Prog.point (select test)).post id (∑ r, (test r).cost)

def calls (N M : ℕ) : ℝ := 4 * Real.sqrt ((N : ℝ) / M)

theorem amplify_valid : BBHT_unknown amplify 4 calls := by
  refine ⟨fun _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro test D hD hc
    have hsum : (∑ r, (test r).cost) ≤ ∑ _r : (ZMod 5)ˣ, D :=
      Finset.sum_le_sum (fun r _ => hc r)
    rw [Finset.sum_const, Finset.card_univ, candidate_count, nsmul_eq_mul] at hsum
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    change 0 + max (∑ r, (test r).cost) 0 ≤ _
    rw [zero_add, candidate_count]
    apply max_le
    · norm_num [calls, h4] at hsum ⊢
      linarith
    · unfold calls
      positivity
  · intro test target ht
    simp [amplify, Prog.prob, Prog.post, Prog.point, select_eq ht] <;> norm_num

def g : U4 5 := ⟨2, 1, 1, 0, 0, 0⟩
def hidden : Subgroup (U4 5) := Subgroup.zpowers g
abbrev Labels := U4 5 ⧸ hidden
def oracle (x : U4 5) : Labels := (x : U4 5 ⧸ hidden)
def rightSlope : (ZMod 5)ˣ := Units.mk0 3 (by decide)
def wrongSlope : (ZMod 5)ˣ := Units.mk0 2 (by decide)

theorem hides : Hides oracle hidden := fun _ _ => QuotientGroup.eq

theorem hard : Remaining hidden ⊥ :=
  Or.inr ⟨g, show (2 : ZMod 5) ≠ 0 by decide, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩

theorem direction : Direction hidden ⊥ rightSlope := by
  have hb : g.b1 ≠ 0 := by change (2 : ZMod 5) ≠ 0; decide
  have hr : g.c2 / g.b1 = (rightSlope : ZMod 5) := by
    rw [div_eq_iff hb]
    change (1 : ZMod 5) = 3 * 2
    decide
  obtain ⟨hle, hmeet⟩ := lemma2_cyclic (by decide) g hb
  rw [hr] at hle hmeet
  refine ⟨hle, ⟨g, Subgroup.mem_zpowers g, ?_⟩, fun s hs =>
    hmeet s (fun h => hs (Units.ext h))⟩
  intro hg
  exact hb (congrArg U4.b1 (Subgroup.mem_bot.mp hg))

theorem wrong_ne : wrongSlope ≠ rightSlope := by
  intro h
  have he : (2 : ZMod 5) = 3 := congrArg Units.val h
  revert he
  decide

def badReduction : Reduction 5 Labels := fun _ _ _ => Prog.point (.done ⊥)

theorem fails_without_reduction :
    ¬ (2 / 3 ≤ (algorithm badReduction table table amplify (5 ^ 6) oracle).prob (· = hidden)) := by
  have hn : (⊥ : Subgroup (U4 5)) ≠ hidden := by
    obtain ⟨x,hx,hx'⟩ := direction.2.1
    intro he
    apply hx'
    rw [he]
    exact hx
  norm_num [algorithm, badReduction, finish, Prog.prob, Prog.bind, Prog.point, hn]

end Five

open Five in
/-- At p = 5 the cyclic instance has slope three. Slope two returns only the identity.
An incorrect reduction returning the trivial subgroup fails on this same oracle. -/
theorem unitriangular_hsp_content :
    HSPReduction (reduction (S := Labels)) (5 ^ 6) ∧
    HSP_FpmZp (table (S := Labels)) (5 ^ 6) ∧
    HSP_Heisenberg (table (S := Labels)) (5 ^ 6) ∧
    BBHT_unknown amplify 4 calls ∧ Hides oracle Five.hidden ∧ Remaining Five.hidden ⊥ ∧
    Marked Five.hidden ⊥ rightSlope ∧ undo wrongSlope (hiddenAt Five.hidden wrongSlope) = ⊥ ∧
    (trial table (5 ^ 6) oracle ⊥ wrongSlope).prob (· = true) = 0 ∧
    ¬ (2 / 3 ≤ (algorithm badReduction table table amplify (5 ^ 6) oracle).prob (· = Five.hidden)) :=
  ⟨reduction_valid, fun A _ => table_solves A, table_solves _, amplify_valid, hides, hard,
    (marked_unique direction _).mpr rfl, wrong_output direction wrong_ne,
    trial_zero _ _ hides (fun hm => wrong_ne ((marked_unique direction _).mp hm)),
    fails_without_reduction⟩

end
end UnitriHSP

#print axioms UnitriHSP.lemma2_case1
#print axioms UnitriHSP.lemma2_case2
#print axioms UnitriHSP.marked_iff_case1
#print axioms UnitriHSP.hsp_total_cost
#print axioms UnitriHSP.hsp_total_cost_content
#print axioms UnitriHSP.algorithm_success
#print axioms UnitriHSP.algorithm_cost
#print axioms UnitriHSP.marked_content
#print axioms UnitriHSP.unitriangular_hsp
#print axioms UnitriHSP.unitriangular_hsp_content
#print axioms UnitriHSP.lemma2_cyclic
#print axioms UnitriHSP.lemma2_pair
#print axioms UnitriHSP.remaining_direction
#print axioms UnitriHSP.marked_unique
#print axioms UnitriHSP.line_split
#print axioms UnitriHSP.conjugate_line
#print axioms UnitriHSP.restricted_hides
#print axioms UnitriHSP.undo_hiddenAt
#print axioms UnitriHSP.output_correct
#print axioms UnitriHSP.verify_sound
#print axioms UnitriHSP.verify_complete
#print axioms UnitriHSP.wrong_output
#print axioms UnitriHSP.trial_zero
