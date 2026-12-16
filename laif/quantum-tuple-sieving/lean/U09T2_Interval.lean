import Mathlib
import TupC2
/-! # Certified interval evaluation of the cost formula

Rational interval arithmetic with soundness lemmas, used to certify the regime conditions and the time exponent
of a configuration `[(t₁, a₁), ..., (t_{k-1}, a_{k-1})]` of chain cosines and bucket cosines. The enclosures of
`log₂` come from the series of `log (1 - x)` with the enclosure of `log 2` of Mathlib. -/
namespace U09T2

open TupC2

/-- Rational interval. -/
abbrev I := ℚ × ℚ

/-- Membership of a real number in a rational interval. -/
def In (x : ℝ) (i : I) : Prop := (i.1 : ℝ) ≤ x ∧ x ≤ (i.2 : ℝ)

def Iadd (a b : I) : I := (a.1 + b.1, a.2 + b.2)
def Isub (a b : I) : I := (a.1 - b.2, a.2 - b.1)
def Imax (a b : I) : I := (max a.1 b.1, max a.2 b.2)
def Ihalf (a : I) : I := (a.1 / 2, a.2 / 2)
def Itwo (a : I) : I := (2 * a.1, 2 * a.2)

lemma In_add {x y : ℝ} {a b : I} (hx : In x a) (hy : In y b) : In (x + y) (Iadd a b) := by
  unfold In Iadd at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma In_sub {x y : ℝ} {a b : I} (hx : In x a) (hy : In y b) : In (x - y) (Isub a b) := by
  unfold In Isub at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma In_max {x y : ℝ} {a b : I} (hx : In x a) (hy : In y b) : In (max x y) (Imax a b) := by
  unfold In Imax at *; push_cast
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

lemma In_half {x : ℝ} {a : I} (hx : In x a) : In (x / 2) (Ihalf a) := by
  unfold In Ihalf at *; push_cast; constructor <;> linarith [hx.1, hx.2]

lemma In_two {x : ℝ} {a : I} (hx : In x a) : In (2 * x) (Itwo a) := by
  unfold In Itwo at *; push_cast; constructor <;> linarith [hx.1, hx.2]

lemma In_zero : In 0 ((0 : ℚ), (0 : ℚ)) := by simp [In]

/-- Number of series terms. -/
def NT : ℕ := 40

/-- Enclosure of `log₂ y` (for `y` a rational with `|1 - y| < 1`). -/
def logbI (y : ℚ) : I :=
  ((if (logEnc y 0 NT).1 < 0 then (logEnc y 0 NT).1 / L2lo else (logEnc y 0 NT).1 / L2hi),
   (if (logEnc y 0 NT).2 < 0 then (logEnc y 0 NT).2 / L2hi else (logEnc y 0 NT).2 / L2lo))

def logbOk (y : ℚ) : Bool := decide (0 < y) && decide (|1 - y * 2 ^ 0| < 1)

lemma logbI_sound {y : ℝ} {q : ℚ} (hq : (q : ℝ) = y) (h : logbOk q = true) :
    In (Real.logb 2 y) (logbI q) := by
  have := logb_enc y q hq 0 NT (logbI q).1 (logbI q).2 (by
    simp only [logbOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [logbChk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [logbI]
    exact ⟨⟨⟨h.1, h.2⟩, le_refl _⟩, le_refl _⟩)
  exact this

/-- Exact rational value of the wedge quantity `γ²`. -/
def wqQ (a b t : ℚ) : ℚ := (a ^ 2 + b ^ 2 - 2 * a * b * t) / (1 - t ^ 2)

lemma wqQ_cast (a b t : ℚ) : ((wqQ a b t : ℚ) : ℝ) = wq a b t := by
  unfold wqQ wq; push_cast; rfl

/-- Enclosure of the cap exponent. -/
def pI (c : ℚ) : I := Ihalf (logbI (1 - c ^ 2))
def pOk (c : ℚ) : Bool := logbOk (1 - c ^ 2)

/-- Enclosure of the wedge exponent `W(a, b | t)`. -/
def WI (a b t : ℚ) : I := Ihalf (logbI (1 - wqQ a b t))
def WOk (a b t : ℚ) : Bool := logbOk (1 - wqQ a b t)

lemma pI_sound {c : ℚ} (h : pOk c = true) : In (p (c : ℝ)) (pI c) := by
  have := logbI_sound (y := 1 - (c : ℝ) ^ 2) (q := 1 - c ^ 2) (by push_cast; ring) h
  have := In_half this
  unfold p; unfold pI
  have e : (1 / 2 : ℝ) * Real.logb 2 (1 - (c:ℝ) ^ 2) = Real.logb 2 (1 - (c:ℝ) ^ 2) / 2 := by ring
  rw [e]; exact this

lemma WI_sound {a b t : ℚ} (h : WOk a b t = true) : In (Wf (a : ℝ) (b : ℝ) (t : ℝ)) (WI a b t) := by
  have := logbI_sound (y := 1 - wq (a : ℝ) b t) (q := 1 - wqQ a b t) (by rw [Rat.cast_sub, wqQ_cast]; norm_num) h
  have := In_half this
  unfold Wf; unfold WI
  have e : (1 / 2 : ℝ) * Real.logb 2 (1 - wq a b t) = Real.logb 2 (1 - wq a b t) / 2 := by ring
  rw [e]; exact this

/-! ## Lists of levels -/

/-- The real configuration of a rational one. -/
def castL (L : List (ℚ × ℚ)) : List (ℝ × ℝ) := L.map fun x => ((x.1 : ℝ), (x.2 : ℝ))

def sumI (f : ℚ × ℚ → I) : List (ℚ × ℚ) → I
  | [] => (0, 0)
  | x :: r => Iadd (f x) (sumI f r)

lemma sumI_sound (f : ℚ × ℚ → I) (g : ℚ × ℚ → ℝ) :
    ∀ L : List (ℚ × ℚ), (∀ x ∈ L, In (g x) (f x)) → In ((L.map g).sum) (sumI f L)
  | [], _ => by simpa [sumI] using In_zero
  | x :: r, h => by
    simp only [List.map_cons, List.sum_cons, sumI]
    exact In_add (h x (by simp)) (sumI_sound f g r (fun y hy => h y (by simp [hy])))

def levelOk (x : ℚ × ℚ) : Bool :=
  pOk x.1 && pOk x.2 && WOk x.2 x.2 x.1 && WOk x.1 x.2 x.2

def memI (L : List (ℚ × ℚ)) : I :=
  let s := sumI (fun x => pI x.1) L
  (-s.2 / L.length, -s.1 / L.length)

def ellI (L : List (ℚ × ℚ)) : I := sumI (fun x => Isub (pI x.2) (WI x.2 x.2 x.1)) L

lemma memI_sound (L : List (ℚ × ℚ)) (hok : ∀ x ∈ L, levelOk x = true) (hL : L ≠ []) :
    In (memOf (castL L)) (memI L) := by
  have hs := sumI_sound (fun x => pI x.1) (fun x => p (x.1 : ℝ)) L
    (fun x hx => pI_sound (by have := hok x hx; simp only [levelOk, Bool.and_eq_true] at this; exact this.1.1.1))
  have hlen : (0 : ℝ) < L.length := by exact_mod_cast List.length_pos_iff.mpr hL
  have e : memOf (castL L) = -((L.map fun x => p (x.1 : ℝ)).sum) / L.length := by
    unfold memOf castL; simp [List.map_map, Function.comp_def]
  rw [e]
  unfold memI In at *
  simp only
  push_cast
  constructor
  · rw [div_le_div_iff_of_pos_right hlen]; linarith [hs.2]
  · rw [div_le_div_iff_of_pos_right hlen]; linarith [hs.1]

lemma ellI_sound (L : List (ℚ × ℚ)) (hok : ∀ x ∈ L, levelOk x = true) :
    In (ell (castL L)) (ellI L) := by
  have hs := sumI_sound (fun x => Isub (pI x.2) (WI x.2 x.2 x.1))
    (fun x => p (x.2 : ℝ) - Wf (x.2 : ℝ) (x.2 : ℝ) (x.1 : ℝ)) L (fun x hx => by
      have := hok x hx; simp only [levelOk, Bool.and_eq_true] at this
      exact In_sub (pI_sound this.1.1.2) (WI_sound this.1.2))
  have e : ell (castL L) = (L.map fun x => p (x.2 : ℝ) - Wf (x.2 : ℝ) (x.2 : ℝ) (x.1 : ℝ)).sum := by
    unfold ell castL; simp [List.map_map, Function.comp_def]
  rw [e]; exact hs

/-- Interval version of the completion cost `cc`. -/
def ccI (m : I) : List (ℚ × ℚ) → I
  | [] => (0, 0)
  | [x] => Ihalf (Iadd m (pI x.2))
  | x :: y :: r =>
    Iadd (Ihalf (Imax (0, 0) (Iadd m (WI x.1 x.2 x.2))))
      (Ihalf (Imax (Iadd m (pI x.2)) (Itwo (ccI m (y :: r)))))

lemma ccI_sound {m : ℝ} {mI : I} (hm : In m mI) :
    ∀ L : List (ℚ × ℚ), (∀ x ∈ L, levelOk x = true) → In (cc m (castL L)) (ccI mI L)
  | [], _ => by simpa [cc, castL, ccI] using In_zero
  | [x], h => by
    have hx := h x (by simp); simp only [levelOk, Bool.and_eq_true] at hx
    simp only [castL, List.map_cons, List.map_nil, cc, ccI]
    exact In_half (In_add hm (pI_sound hx.1.1.2))
  | x :: y :: r, h => by
    have hx := h x (by simp); simp only [levelOk, Bool.and_eq_true] at hx
    have ih := ccI_sound hm (y :: r) (fun z hz => h z (by simp at hz ⊢; tauto))
    simp only [castL, List.map_cons, cc, ccI] at ih ⊢
    exact In_add (In_half (In_max In_zero (In_add hm (WI_sound hx.2))))
      (In_half (In_max (In_add hm (pI_sound hx.1.1.2)) (In_two ih)))

/-- Interval version of `sieveTime`. -/
def timeI (m : I) : List (ℚ × ℚ) → I
  | [] => (0, 0)
  | x :: r =>
    let l := ellI (x :: r)
    Imax (Iadd l m) (Iadd (Iadd l (Isub m l))
      (Ihalf (Imax (Isub (Iadd (Itwo m) (pI x.2)) (Isub m l))
        (Iadd (Isub (Iadd (Itwo m) (WI x.1 x.2 x.2)) (Isub m l)) (Itwo (ccI m r))))))

lemma timeI_sound {m : ℝ} {mI : I} (hm : In m mI) (x : ℚ × ℚ) (r : List (ℚ × ℚ))
    (h : ∀ y ∈ x :: r, levelOk y = true) :
    In (sieveTime m (castL (x :: r))) (timeI mI (x :: r)) := by
  have hl := ellI_sound (x :: r) h
  have hx := h x (by simp); simp only [levelOk, Bool.and_eq_true] at hx
  have hc := ccI_sound hm r (fun z hz => h z (by simp [hz]))
  simp only [castL, List.map_cons, sieveTime, timeI] at hl hc ⊢
  have hl' : In (ell ((↑x.1, ↑x.2) :: List.map (fun x => ((x.1 : ℝ), (x.2 : ℝ))) r)) (ellI (x :: r)) := hl
  refine In_max (In_add hl' hm) (In_add (In_add hl' (In_sub hm hl'))
    (In_half (In_max (In_sub (In_add (In_two hm) (pI_sound hx.1.1.2)) (In_sub hm hl'))
      (In_add (In_sub (In_add (In_two hm) (WI_sound hx.2)) (In_sub hm hl')) (In_two hc)))))


/-! ## Regime conditions -/

/-- Interval version of `noExcess`. -/
def noExI (m S : I) : I → List (ℚ × ℚ) → Bool
  | _, [] => true
  | acc, x :: r => decide (S.2 ≤ acc.1) && noExI m S (Iadd (Iadd acc m) (WI x.1 x.2 x.2)) r

lemma noExI_sound {m S : ℝ} {mI SI : I} (hm : In m mI) (hS : In S SI) :
    ∀ (r : List (ℚ × ℚ)) (acc : ℝ) (accI : I), In acc accI → (∀ y ∈ r, levelOk y = true) →
      noExI mI SI accI r = true → noExcess m S acc (castL r)
  | [], acc, accI, _, _, _ => by simp [noExcess, castL]
  | x :: r, acc, accI, hacc, h, hn => by
    have hx := h x (by simp); simp only [levelOk, Bool.and_eq_true] at hx
    simp only [noExI, Bool.and_eq_true, decide_eq_true_eq] at hn
    simp only [castL, List.map_cons, noExcess]
    refine ⟨?_, ?_⟩
    · have := hS.2; have := hacc.1; have h3 : (SI.2 : ℝ) ≤ accI.1 := by exact_mod_cast hn.1
      linarith
    · exact noExI_sound hm hS r _ _ (In_add (In_add hacc hm) (WI_sound hx.2))
        (fun y hy => h y (by simp [hy])) hn.2

/-- Exact rational checks of one level (`LevelOK`). -/
def levelChk (x : ℚ × ℚ) : Bool :=
  decide (0 < x.1) && decide (x.1 < 1) && decide (0 < x.2) && decide (x.2 < 1) &&
  decide (2 * x.2 ^ 2 - 1 < x.1) && decide (wqQ x.2 x.2 x.1 < 1) && decide (wqQ x.1 x.2 x.2 < 1)

lemma levelChk_sound {x : ℚ × ℚ} (h : levelChk x = true) :
    LevelOK (x.1 : ℝ) (x.2 : ℝ) := by
  simp only [levelChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4, ?_, ?_, ?_⟩
  · have : ((2 * x.2 ^ 2 - 1 : ℚ) : ℝ) < x.1 := by exact_mod_cast h5
    push_cast at this; exact this
  · rw [← wqQ_cast]; exact_mod_cast h6
  · rw [← wqQ_cast]; exact_mod_cast h7

/-- Chain check with square root enclosures given as hints `(t, sl, su)`. -/
def chainI : ℚ → ℚ → List (ℚ × ℚ × ℚ) → Bool
  | _, hi, [] => decide (hi ≤ 1)
  | lo, hi, (t, sl, su) :: r =>
    decide (0 ≤ sl) && decide (0 ≤ su) && decide (sl ^ 2 ≤ lo) && decide (hi ≤ su ^ 2) && decide (0 < t) &&
    decide (0 < lo + 1 - 2 * su * t) && chainI (lo + 1 - 2 * su * t) (hi + 1 - 2 * sl * t) r

lemma chainI_sound : ∀ (hs : List (ℚ × ℚ × ℚ)) (lo hi : ℚ) (s : ℝ), (lo : ℝ) ≤ s → s ≤ hi →
    chainI lo hi hs = true → chainOK s (hs.map fun h => (h.1 : ℝ))
  | [], lo, hi, s, _, hs, h => by
    simp only [chainI, decide_eq_true_eq] at h
    simp only [List.map_nil, chainOK]
    have : (hi : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  | (t, sl, su) :: r, lo, hi, s, hlo, hhi, h => by
    simp only [chainI, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have c0'' : (0 : ℝ) ≤ su := by exact_mod_cast h0'
    have c0 : (0 : ℝ) ≤ sl := by exact_mod_cast h0
    have c1 : (sl : ℝ) ^ 2 ≤ lo := by exact_mod_cast h1
    have c2 : (hi : ℝ) ≤ su ^ 2 := by exact_mod_cast h2
    have c3 : (0 : ℝ) < t := by exact_mod_cast h3
    have c4 : (0 : ℝ) < lo + 1 - 2 * su * t := by exact_mod_cast h4
    have hsq := sqrt_between s sl su c0 (by linarith) (by linarith) c0''
    have hstep : stepS s t = s + 1 - 2 * Real.sqrt s * t := rfl
    simp only [List.map_cons, chainOK]
    have e1 : ((lo + 1 - 2 * su * t : ℚ) : ℝ) ≤ stepS s t := by
      rw [hstep]; push_cast; nlinarith [hsq.2]
    have e2 : stepS s t ≤ ((hi + 1 - 2 * sl * t : ℚ) : ℝ) := by
      rw [hstep]; push_cast; nlinarith [hsq.1]
    refine ⟨by push_cast at e1; linarith, ?_⟩
    exact chainI_sound r _ _ _ e1 e2 h5

/-- Full check of a configuration: regime conditions, memory `≤ M` and time `≤ T`. -/
def rowChk (L : List (ℚ × ℚ)) (sq : List (ℚ × ℚ × ℚ)) (M T : ℚ) : Bool :=
  decide (2 ≤ L.length) && L.all levelOk && L.all levelChk && chainI 1 1 sq &&
  decide ((sq.map fun h => h.1) = L.map Prod.fst) &&
  (match L with
    | [] => false
    | x :: r =>
      let mI := memI L
      let lI := ellI L
      decide (0 ≤ (Isub mI lI).1) && L.all (fun y => decide (0 ≤ (Iadd mI (pI y.2)).1)) &&
      decide (0 ≤ (Iadd mI (WI x.1 x.2 x.2)).1) &&
      noExI mI (Isub mI lI) (Iadd (Itwo mI) (WI x.1 x.2 x.2)) r) &&
  decide ((memI L).2 ≤ M) && decide ((timeI (memI L) L).2 ≤ T)

theorem rowChk_sound {L : List (ℚ × ℚ)} {sq : List (ℚ × ℚ × ℚ)} {M T : ℚ}
    (h : rowChk L sq M T = true) :
    ∃ m : ℝ, Admissible m (castL L) ∧ m ≤ M ∧ sieveTime m (castL L) ≤ T := by
  cases L with
  | nil => simp [rowChk] at h
  | cons x r =>
    simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hok⟩, hlv⟩, hch⟩, hsq⟩, hrest⟩, hmem⟩, htime⟩ := h
    have hok' : ∀ y ∈ x :: r, levelOk y = true := fun y hy => hok y hy
    have hne : x :: r ≠ [] := by simp
    have hm := memI_sound (x :: r) hok' hne
    have hl := ellI_sound (x :: r) hok'
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := hrest
    have hx := hok' x (by simp); simp only [levelOk, Bool.and_eq_true] at hx
    have hS := In_sub hm hl
    have hWx := WI_sound hx.2
    refine ⟨memOf (castL (x :: r)), ?_, ?_, ?_⟩
    · refine ⟨by simpa [castL] using hlen, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        simp only [castL, List.mem_map] at hy
        obtain ⟨y0, hy0, rfl⟩ := hy
        exact levelChk_sound (hlv y0 hy0)
      · have e : (castL (x :: r)).map Prod.fst = sq.map (fun h => (h.1 : ℝ)) := by
          have e1 : (castL (x :: r)).map Prod.fst = ((x :: r).map Prod.fst).map (fun q : ℚ => (q : ℝ)) := by
            simp [castL, List.map_map, Function.comp_def]
          have e2 : sq.map (fun h => (h.1 : ℝ)) = (sq.map fun h => h.1).map (fun q : ℚ => (q : ℝ)) := by
            simp [List.map_map, Function.comp_def]
          rw [e1, e2, hsq]
        rw [e]
        have := chainI_sound sq 1 1 1 (by norm_num) (by norm_num) hch
        exact this
      · have := hS.1; unfold Isub at this; push_cast at this
        have h0 : (0 : ℝ) ≤ ((memI (x :: r)).1 - (ellI (x :: r)).2 : ℚ) := by exact_mod_cast hA
        unfold Isub at h0; push_cast at h0
        linarith [hS.1]
      · intro y hy
        simp only [castL, List.mem_map] at hy
        obtain ⟨y0, hy0, rfl⟩ := hy
        have h1 := hB y0 hy0
        have h2 := hok' y0 hy0; simp only [levelOk, Bool.and_eq_true] at h2
        have := In_add hm (pI_sound h2.1.1.2)
        have h3 : (0 : ℝ) ≤ (((Iadd (memI (x :: r)) (pI y0.2)).1 : ℚ) : ℝ) := by exact_mod_cast h1
        simp only
        linarith [this.1]
      · simp only [castL, List.map_cons]
        refine ⟨?_, ?_⟩
        · have := In_add hm hWx
          have h3 : (0 : ℝ) ≤ (((Iadd (memI (x :: r)) (WI x.1 x.2 x.2)).1 : ℚ) : ℝ) := by exact_mod_cast hC
          show 0 ≤ memOf (castL (x :: r)) + Wf (x.1 : ℝ) (x.2 : ℝ) (x.2 : ℝ); linarith [this.1]
        · exact noExI_sound hm hS r _ _ (In_add (In_two hm) hWx) (fun y hy => hok' y (by simp [hy])) hD
    · have := hm.2
      have h3 : ((memI (x :: r)).2 : ℝ) ≤ M := by exact_mod_cast hmem
      linarith
    · have := (timeI_sound hm x r hok').2
      have h3 : (((timeI (memI (x :: r)) (x :: r)).2 : ℚ) : ℝ) ≤ T := by exact_mod_cast htime
      linarith

end U09T2
