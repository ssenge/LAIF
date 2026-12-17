import Mathlib
import U10C3b_NF
/-! Bounded number-level circuits: `NFB a b s G` adds the bound `G v < 2^b` on `v < 2^a`, so that
compositions need no reduction modulo powers of two. -/
namespace U10C3b

/-- `NF` together with the output bound. -/
def NFB (a b s : ℕ) (G : ℕ → ℕ) : Prop := NF a b s G ∧ ∀ v < 2 ^ a, G v < 2 ^ b

lemma NFB.mono {a b s s' : ℕ} {G : ℕ → ℕ} (h : NFB a b s G) (hs : s ≤ s') : NFB a b s' G :=
  ⟨h.1.mono hs, h.2⟩

lemma NFB.congr {a b s : ℕ} {G G' : ℕ → ℕ} (h : NFB a b s G) (hG : ∀ v < 2 ^ a, G v = G' v) :
    NFB a b s G' :=
  ⟨h.1.congr hG, fun v hv => by rw [← hG v hv]; exact h.2 v hv⟩

lemma NFB.comp {a b c s t : ℕ} {G H : ℕ → ℕ} (hf : NFB a b s G) (hg : NFB b c t H) :
    NFB a c (s + t) (fun v => H (G v)) := by
  refine ⟨((hf.1.comp hg.1).congr ?_), fun v hv => hg.2 _ (hf.2 v hv)⟩
  intro v hv
  simp only [Nat.mod_eq_of_lt (hf.2 v hv)]

lemma NFB.fan {a b b' s t : ℕ} {G H : ℕ → ℕ} (hG : NFB a b s G) (hH : NFB a b' t H) :
    NFB a (b + b') (s + t) (fun v => G v + 2 ^ b * H v) := by
  refine ⟨((NF.fan hG.1 hH.1).congr ?_), fun v hv => pack_lt _ _ _ _ (hG.2 v hv) (hH.2 v hv)⟩
  intro v hv
  simp only [Nat.mod_eq_of_lt (hG.2 v hv), Nat.mod_eq_of_lt (hH.2 v hv)]

lemma NFB.par {a₁ a₂ b₁ b₂ s t : ℕ} {G H : ℕ → ℕ} (hG : NFB a₁ b₁ s G) (hH : NFB a₂ b₂ t H) :
    NFB (a₁ + a₂) (b₁ + b₂) (s + t) (fun v => G (v % 2 ^ a₁) + 2 ^ b₁ * H (v / 2 ^ a₁)) := by
  have hd : ∀ v < 2 ^ (a₁ + a₂), v / 2 ^ a₁ < 2 ^ a₂ := by
    intro v hv
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add]; exact hv
  have hm : ∀ v, v % 2 ^ a₁ < 2 ^ a₁ := fun v => Nat.mod_lt _ (by positivity)
  refine ⟨((NF.par hG.1 hH.1).congr ?_), fun v hv =>
    pack_lt _ _ _ _ (hG.2 _ (hm v)) (hH.2 _ (hd v hv))⟩
  intro v hv
  simp only [Nat.mod_eq_of_lt (hG.2 _ (hm v)), Nat.mod_eq_of_lt (hH.2 _ (hd v hv))]

lemma NFB.id (a : ℕ) : NFB a a 0 (fun v => v) := ⟨NF.id a, fun v hv => hv⟩

lemma NFB.slice (a off len : ℕ) (h : off + len ≤ a) :
    NFB a len 0 (fun v => v / 2 ^ off % 2 ^ len) :=
  ⟨NF.slice a off len h, fun v _ => Nat.mod_lt _ (by positivity)⟩

lemma NFB.const (a b c : ℕ) (hc : c < 2 ^ b) : NFB a b 0 (fun _ => c) := ⟨NF.const a b c, fun _ _ => hc⟩

lemma NFB.mulConst {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) (c : ℕ)
    (hc : c < 2 ^ j') : NFB j (j + j') s (fun v => v * c) :=
  ⟨NF.mulConst h j j' hj hj' c hc, fun v hv => by
    rw [pow_add]; exact Nat.mul_lt_mul'' hv hc⟩

lemma NFB.sq {k s : ℕ} (h : MulC k s) : NFB k (k + k) s (fun v => v * v) :=
  ⟨NF.sq h, fun v hv => by rw [pow_add]; exact Nat.mul_lt_mul'' hv hv⟩

lemma NFB.mulPair {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) :
    NFB (j + j') (j + j') s (fun v => (v % 2 ^ j) * (v / 2 ^ j)) :=
  ⟨NF.mulGen h j j' hj hj', fun v hv => by
    have hd : v / 2 ^ j < 2 ^ j' := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hv
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.mod_lt _ (by positivity)) hd⟩

lemma NFB.subNum (w : ℕ) :
    NFB (w + w) (w + 1) (w * (2 * (3 * 2 ^ 3))) (fun v => v % 2 ^ w + 2 ^ w - v / 2 ^ w) :=
  ⟨NF.subNum w, fun v hv => by
    have : v % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    beta_reduce
    have h2 := Nat.sub_le (v % 2 ^ w + 2 ^ w) (v / 2 ^ w)
    rw [pow_succ]; omega⟩

lemma NFB.muxNum (w : ℕ) :
    NFB (1 + (w + w)) (w + 1) (w * (2 * (3 * 2 ^ 3)))
      (fun v => (if v % 2 = 1 then v / 2 % 2 ^ w else v / 2 / 2 ^ w) + 2 ^ w * (v % 2)) :=
  ⟨NF.muxNum w, fun v hv => by
    have h1 : v / 2 % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have h2 : v / 2 / 2 ^ w < 2 ^ w := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add]
      apply Nat.div_lt_of_lt_mul
      rw [show 2 * 2 ^ (w + w) = 2 ^ (1 + (w + w)) by ring]; exact hv
    have h3 : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    beta_reduce
    rw [pow_succ]
    by_cases hc : v % 2 = 1
    · rw [if_pos hc, hc]; omega
    · rw [if_neg hc, show v % 2 = 0 by omega]; omega⟩

end U10C3b
