import Mathlib
import U01C3_Defs
import U01C3_Rev

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- `(p, q)` is the first repetition of `w`. -/
def FR (w : Fin k → V) (p q : Fin k) : Prop :=
  p.val < q.val ∧ w p = w q ∧ ∀ i j : Fin k, j.val < q.val → i.val < j.val → w i ≠ w j

theorem exists_FR (w : Fin k → V) (h : ¬ Function.Injective w) : ∃ p q, FR w p q := by
  have hne : (univ.filter (fun q : Fin k => ∃ p : Fin k, p.val < q.val ∧ w p = w q)).Nonempty := by
    rw [Function.not_injective_iff] at h
    obtain ⟨a, b, hab, hne⟩ := h
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h1 | h1
    · exact ⟨b, by simp; exact ⟨a, h1, hab⟩⟩
    · exact ⟨a, by simp; exact ⟨b, h1, hab.symm⟩⟩
  set q := (univ.filter (fun q : Fin k => ∃ p : Fin k, p.val < q.val ∧ w p = w q)).min' hne with hq
  have hmem := Finset.min'_mem _ hne
  rw [← hq] at hmem
  simp only [mem_filter, mem_univ, true_and] at hmem
  obtain ⟨p, hp1, hp2⟩ := hmem
  refine ⟨p, q, hp1, hp2, fun i j hj hij hw => ?_⟩
  have : j ∈ univ.filter (fun q : Fin k => ∃ p : Fin k, p.val < q.val ∧ w p = w q) := by
    simp; exact ⟨i, hij, hw⟩
  have := Finset.min'_le _ _ this
  rw [← hq] at this
  exact absurd hj (not_lt.2 this)

theorem FR_unique {w : Fin k → V} {p q p' q' : Fin k} (h : FR w p q) (h' : FR w p' q') :
    p = p' ∧ q = q' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hq : q = q' := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with c | c
    · exact h3' p q c h1 h2
    · exact h3 p' q' c h1' h2'
  subst hq
  refine ⟨?_, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with c | c
  · exact h3 p p' h1' c (h2.trans h2'.symm)
  · exact h3 p' p h1 c (h2'.trans h2.symm)


/-- A triple `(w, f, g)`. -/
abbrev Tm (V : Type*) (k : ℕ) := (Fin k → V) × (Fin k → ℕ) × (Fin k → ℕ)

theorem w_swap {w : Fin k → V} {p q : Fin k} (h : w p = w q) (i : Fin k) :
    w (Equiv.swap p q i) = w i := by
  rw [Equiv.swap_apply_def]; split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

theorem swap_mem_A {V1 : Finset V} {w : Fin k → V} {p q : Fin k} (h : w p = w q) (i : Fin k) :
    Equiv.swap p q i ∈ Aset V1 w ↔ i ∈ Aset V1 w := by
  simp [Aset, w_swap h]

theorem normInj_comp_swap {S : Finset (Fin k)} {m : ℕ} {f : Fin k → ℕ} (p q : Fin k)
    (hS : ∀ i, Equiv.swap p q i ∈ S ↔ i ∈ S) (hf : NormInj S m f) :
    NormInj S m (f ∘ Equiv.swap p q) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun i hi => h1 _ ((hS i).2 hi), fun i hi => h2 _ (fun h => hi ((hS i).1 h)), ?_⟩
  intro a ha b hb hab
  have := h3 ((hS a).2 ha) ((hS b).2 hb) hab
  exact (Equiv.swap p q).injective this

/-- Case (a): exchange the labels at the two occurrences. -/
theorem caseA_mu (V1 : Finset V) {w : Fin k → V} {p q : Fin k} (h : w p = w q)
    (f g : Fin k → ℕ) : mu V1 w (f ∘ Equiv.swap p q) g = mu V1 w f g := by
  unfold mu
  congr 2
  refine Finset.sum_equiv (Equiv.swap p q) (fun i => ?_) (fun i _ => ?_)
  · exact (swap_mem_A h i).symm
  · simp [w_swap h]


theorem caseA_valid {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k}
    (ht : Valid G s V1 k k1 l2 t) {p q : Fin k} (h : t.1 p = t.1 q) :
    Valid G s V1 k k1 l2 (t.1, t.2.1 ∘ Equiv.swap p q, t.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  exact ⟨h1, h2, h3, h4, normInj_comp_swap p q (swap_mem_A h) h5, h6⟩

theorem caseA_ne {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k}
    (ht : Valid G s V1 k k1 l2 t) {p q : Fin k} (hpq : p ≠ q) (hp : t.1 p ∈ V1)
    (h : t.1 p = t.1 q) :
    (t.1, t.2.1 ∘ Equiv.swap p q, t.2.2) ≠ t := by
  intro heq
  have h1 : (t.2.1 ∘ Equiv.swap p q) = t.2.1 := congrArg (fun x => x.2.1) heq
  have h2 := congrFun h1 p
  simp only [Function.comp, Equiv.swap_apply_left] at h2
  have hpA : p ∈ Aset V1 t.1 := by simp [Aset, hp]
  have hqA : q ∈ Aset V1 t.1 := by simp [Aset, ← h, hp]
  exact hpq.symm (ht.2.2.2.2.1.2.2 hqA hpA h2)

theorem caseA_invol (t : Tm V k) (p q : Fin k) :
    (t.1, (t.2.1 ∘ Equiv.swap p q) ∘ Equiv.swap p q, t.2.2) = t := by
  ext <;> simp [Function.comp_def]


/-- The middle position `q - 1` of a repetition at distance two. -/
def midF (q : Fin k) : Fin k := ⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩

theorem nx_val {i : Fin k} (h : i.val + 1 < k) : nx i = ⟨i.val + 1, h⟩ := by
  simp [nx, h]

theorem caseB_facts {w : Fin k → V} {V1 : Finset V} {p q : Fin k} (hf : FFree V1 w)
    (hq : q.val = p.val + 2) (hw : w p = w q) (hp : w p ∉ V1) :
    nx p = midF q ∧ nx (midF q) = q ∧ p ∈ Steps k ∧ midF q ∈ Steps k ∧ w (midF q) ∉ V1 ∧
      edge w p = edge w (midF q) := by
  have h1 : p.val + 1 < k := by have := q.2; omega
  have h2 : (midF q).val + 1 < k := by have := q.2; simp [midF]; omega
  have e1 : nx p = midF q := by rw [nx_val h1]; ext; simp [midF]; omega
  have e2 : nx (midF q) = q := by rw [nx_val h2]; ext; simp [midF]; omega
  have hps : p ∈ Steps k := by simp [Steps, h1]
  have hms : midF q ∈ Steps k := by simp [Steps, h2]
  refine ⟨e1, e2, hps, hms, ?_, ?_⟩
  · intro hm
    apply hf p hps (by rw [e1]; exact hms)
    rw [e1, e2]; exact ⟨hw, hp, hm⟩
  · unfold edge; rw [e1, e2, ← hw, Sym2.eq_swap]

theorem edge_swap_mid {w : Fin k → V} {p q : Fin k} (hE : edge w p = edge w (midF q))
    (i : Fin k) : edge w (Equiv.swap p (midF q) i) = edge w i := by
  rw [Equiv.swap_apply_def]; split_ifs with h1 h2
  · subst h1; exact hE.symm
  · subst h2; exact hE
  · rfl

theorem swap_mem_B {V1 : Finset V} {w : Fin k → V} {p q : Fin k}
    (hE : edge w p = edge w (midF q)) (hps : p ∈ Steps k) (hms : midF q ∈ Steps k)
    (i : Fin k) : Equiv.swap p (midF q) i ∈ Bset V1 w ↔ i ∈ Bset V1 w := by
  have hS : Equiv.swap p (midF q) i ∈ Steps k ↔ i ∈ Steps k := by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · subst h1; simp [hms, hps]
    · subst h2; simp [hms, hps]
    · rfl
  simp only [Bset, mem_filter, hS, edge_swap_mid hE]

theorem caseB_mu (V1 : Finset V) {w : Fin k → V} {p q : Fin k}
    (hE : edge w p = edge w (midF q)) (hps : p ∈ Steps k) (hms : midF q ∈ Steps k)
    (f g : Fin k → ℕ) : mu V1 w f (g ∘ Equiv.swap p (midF q)) = mu V1 w f g := by
  unfold mu
  congr 1
  refine Finset.sum_equiv (Equiv.swap p (midF q)) (fun i => ?_) (fun i _ => ?_)
  · exact (swap_mem_B hE hps hms i).symm
  · simp [edge_swap_mid hE]

theorem caseB_valid {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k}
    (ht : Valid G s V1 k k1 l2 t) {p q : Fin k}
    (hE : edge t.1 p = edge t.1 (midF q)) (hps : p ∈ Steps k) (hms : midF q ∈ Steps k) :
    Valid G s V1 k k1 l2 (t.1, t.2.1, t.2.2 ∘ Equiv.swap p (midF q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  exact ⟨h1, h2, h3, h4, h5, normInj_comp_swap p (midF q) (swap_mem_B hE hps hms) h6⟩

theorem caseB_ne {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k}
    (ht : Valid G s V1 k k1 l2 t) {p q : Fin k} (hq : q.val = p.val + 2)
    (hpB : p ∈ Bset V1 t.1) (hmB : midF q ∈ Bset V1 t.1) :
    (t.1, t.2.1, t.2.2 ∘ Equiv.swap p (midF q)) ≠ t := by
  intro heq
  have h1 : (t.2.2 ∘ Equiv.swap p (midF q)) = t.2.2 := congrArg (fun x => x.2.2) heq
  have h2 := congrFun h1 p
  simp only [Function.comp, Equiv.swap_apply_left] at h2
  have hne : midF q ≠ p := by
    intro h; have := congrArg Fin.val h; simp [midF] at this; omega
  exact hne (ht.2.2.2.2.2.2.2 hmB hpB h2)

theorem caseB_B {V1 : Finset V} {w : Fin k → V} {p q : Fin k} (hps : p ∈ Steps k)
    (hms : midF q ∈ Steps k) (hp : w p ∉ V1) (hm : w (midF q) ∉ V1) (e1 : nx p = midF q)
    (hw : w p = w q) (e2 : nx (midF q) = q) :
    p ∈ Bset V1 w ∧ midF q ∈ Bset V1 w := by
  constructor
  · simp only [Bset, mem_filter, hps, true_and, edge, e1, Sym2.mem_iff]
    rintro v (rfl | rfl) <;> assumption
  · simp only [Bset, mem_filter, hms, true_and, edge, e2, Sym2.mem_iff]
    rintro v (rfl | rfl)
    · exact hm
    · rw [← hw]; exact hp


theorem nx_val' {i : Fin k} (h : i.val + 1 < k) : (nx i).val = i.val + 1 := by
  rw [nx_val h]

theorem steps_iff {i : Fin k} : i ∈ Steps k ↔ i.val + 1 < k := by simp [Steps]

section Rev

variable {w : Fin k → V} {p q : Fin k}

/-- Equal values at positions that coincide or are the two ends of a repetition. -/
theorem hw_of (hw : w p = w q) (a b : Fin k)
    (h : a.val = b.val ∨ (a.val = p.val ∧ b.val = q.val) ∨ (a.val = q.val ∧ b.val = p.val)) :
    w a = w b := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Fin.ext h]
  · rw [Fin.ext h1, Fin.ext h2]; exact hw
  · rw [Fin.ext h1, Fin.ext h2]; exact hw.symm

theorem sigF_steps (hpq : p ≤ q) (i : Fin k) :
    sigF p.val q.val hpq q.2 i ∈ Steps k ↔ i ∈ Steps k := by
  rw [steps_iff, steps_iff, sigF_val]
  have := q.2
  unfold sig; split_ifs <;> omega

theorem edge_rev (hpq : p ≤ q) (hw : w p = w q) (i : Fin k) (hi : i ∈ Steps k) :
    edge (w ∘ rhoF p.val q.val hpq q.2) i = edge w (sigF p.val q.val hpq q.2 i) := by
  have hi' := steps_iff.1 hi
  have hs := steps_iff.1 ((sigF_steps hpq i).2 hi)
  have hq := q.2
  simp only [edge, Function.comp]
  rw [Sym2.eq_iff]
  have e1 : (rhoF p.val q.val hpq q.2 (nx i)).val = rho p.val q.val (i.val + 1) := by
    rw [rhoF_val, nx_val' hi']
  have e2 : (rhoF p.val q.val hpq q.2 i).val = rho p.val q.val i.val := rfl
  have e3 : (sigF p.val q.val hpq q.2 i).val = sig p.val q.val i.val := rfl
  have e4 : (nx (sigF p.val q.val hpq q.2 i)).val = sig p.val q.val i.val + 1 := by
    rw [nx_val' hs, sigF_val]
  have : ((rho p.val q.val i.val = sig p.val q.val i.val ∨
          (rho p.val q.val i.val = p.val ∧ sig p.val q.val i.val = q.val) ∨
          (rho p.val q.val i.val = q.val ∧ sig p.val q.val i.val = p.val)) ∧
        (rho p.val q.val (i.val + 1) = sig p.val q.val i.val + 1 ∨
          (rho p.val q.val (i.val + 1) = p.val ∧ sig p.val q.val i.val + 1 = q.val) ∨
          (rho p.val q.val (i.val + 1) = q.val ∧ sig p.val q.val i.val + 1 = p.val))) ∨
      ((rho p.val q.val i.val = sig p.val q.val i.val + 1 ∨
          (rho p.val q.val i.val = p.val ∧ sig p.val q.val i.val + 1 = q.val) ∨
          (rho p.val q.val i.val = q.val ∧ sig p.val q.val i.val + 1 = p.val)) ∧
        (rho p.val q.val (i.val + 1) = sig p.val q.val i.val ∨
          (rho p.val q.val (i.val + 1) = p.val ∧ sig p.val q.val i.val = q.val) ∨
          (rho p.val q.val (i.val + 1) = q.val ∧ sig p.val q.val i.val = p.val))) := by
    unfold rho sig; split_ifs <;> omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨hw_of hw _ _ (by rw [e2, e3]; exact h1), hw_of hw _ _ (by rw [e1, e4]; exact h2)⟩
  · right; exact ⟨hw_of hw _ _ (by rw [e2, e4]; exact h1), hw_of hw _ _ (by rw [e1, e3]; exact h2)⟩


theorem rho_w_out (hpq : p ≤ q) (hw : w p = w q) (x : Fin k) (hx : x.val ≤ p.val ∨ q.val ≤ x.val) :
    w (rhoF p.val q.val hpq q.2 x) = w x := by
  apply hw_of hw
  rw [rhoF_val]
  unfold rho; split_ifs <;> omega

theorem rho_w_mid (hpq : p ≤ q) (hw : w p = w q) (x : Fin k) (hx : p.val ≤ x.val ∧ x.val ≤ q.val) :
    w (rhoF p.val q.val hpq q.2 x) = w ⟨p.val + q.val - x.val, by have := q.2; omega⟩ := by
  apply hw_of hw
  rw [rhoF_val]
  left
  simp only [rho, if_pos hx]

theorem isWalk_rev {G : SimpleGraph V} {s : V} (hpq : p ≤ q) (hw : w p = w q)
    (hW : IsWalk G s w) : IsWalk G s (w ∘ rhoF p.val q.val hpq q.2) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Function.comp]
    rw [← hW.1 i hi]
    apply hw_of hw
    rw [rhoF_val]; unfold rho; split_ifs <;> omega
  · have h := hW.2 _ ((sigF_steps hpq i).2 hi)
    have e := edge_rev hpq hw i hi
    have h' : s(w (sigF p.val q.val hpq q.2 i), w (nx (sigF p.val q.val hpq q.2 i))) ∈ G.edgeSet := h
    unfold edge at e
    rw [← e] at h'
    exact h'

theorem ffree_rev {V1 : Finset V} (hpq : p ≤ q) (hw : w p = w q) (hp : w p ∉ V1)
    (hf : FFree V1 w) : FFree V1 (w ∘ rhoF p.val q.val hpq q.2) := by
  intro i hi hni h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Function.comp] at h1 h2 h3
  have hI := steps_iff.1 hi
  have hI2 := steps_iff.1 hni
  rw [nx_val' hI] at hI2
  have hk := q.2
  have e1 : nx i = ⟨i.val + 1, hI⟩ := nx_val hI
  have e2 : nx (nx i) = ⟨i.val + 2, hI2⟩ := by
    rw [e1, nx_val (by simpa using hI2)]
  rw [e2] at h1
  rw [e1] at h3
  by_cases hmid : p.val < i.val + 1 ∧ i.val + 1 < q.val
  · -- the pattern is read backwards
    have m0 := rho_w_mid hpq hw i ⟨by omega, by omega⟩
    have m1 := rho_w_mid hpq hw ⟨i.val + 1, hI⟩ ⟨by simp; omega, by simp; omega⟩
    have m2 := rho_w_mid hpq hw ⟨i.val + 2, hI2⟩ ⟨by simp; omega, by simp; omega⟩
    rw [m0, m2] at h1
    rw [m0] at h2
    rw [m1] at h3
    let c : Fin k := ⟨p.val + q.val - i.val - 2, by omega⟩
    have hc1 : c.val + 1 < k := by simp [c]; omega
    have hc2 : (nx c).val = p.val + q.val - i.val - 1 := by
      rw [nx_val' hc1]; simp [c]; omega
    have hc3 : nx (nx c) = ⟨p.val + q.val - i.val, by omega⟩ := by
      have h2' : (nx c).val + 1 < k := by rw [hc2]; omega
      rw [nx_val h2']; ext; simp [hc2]; omega
    have hc4 : nx c = ⟨p.val + q.val - i.val - 1, by omega⟩ := by ext; exact hc2
    apply hf c (steps_iff.2 hc1) (steps_iff.2 (by rw [hc2]; omega))
    rw [hc3]
    refine ⟨?_, ?_, ?_⟩
    · exact h1.symm
    · intro hh; apply h2; rw [h1]; exact hh
    · rw [hc4]; exact h3
  · by_cases hedge : i.val + 1 = p.val ∨ i.val + 1 = q.val
    · exfalso
      have o1 := rho_w_out hpq hw ⟨i.val + 1, hI⟩ (by simp; omega)
      rw [o1] at h3
      apply hp
      rcases hedge with h | h
      · have : (⟨i.val + 1, hI⟩ : Fin k) = p := Fin.ext h
        rw [this] at h3; exact h3
      · have : (⟨i.val + 1, hI⟩ : Fin k) = q := Fin.ext h
        rw [this, ← hw] at h3; exact h3
    · have o0 := rho_w_out hpq hw i (by omega)
      have o1 := rho_w_out hpq hw ⟨i.val + 1, hI⟩ (by simp; omega)
      have o2 := rho_w_out hpq hw ⟨i.val + 2, hI2⟩ (by simp; omega)
      rw [o0, o2] at h1
      rw [o0] at h2
      rw [o1] at h3
      apply hf i hi (by rw [e1]; exact steps_iff.2 (by omega))
      rw [e2, e1]
      exact ⟨h1, h2, h3⟩

theorem normInj_comp {S S' : Finset (Fin k)} {m : ℕ} {f : Fin k → ℕ} (e : Equiv.Perm (Fin k))
    (hS : ∀ i, i ∈ S' ↔ e i ∈ S) (hf : NormInj S m f) : NormInj S' m (f ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun i hi => h1 _ ((hS i).1 hi), fun i hi => h2 _ (fun h => hi ((hS i).2 h)), ?_⟩
  intro a ha b hb hab
  exact e.injective (h3 ((hS a).1 ha) ((hS b).1 hb) hab)

theorem memA_rev {V1 : Finset V} (hpq : p ≤ q) (i : Fin k) :
    i ∈ Aset V1 (w ∘ rhoF p.val q.val hpq q.2) ↔ rhoF p.val q.val hpq q.2 i ∈ Aset V1 w := by
  simp [Aset]

theorem memB_rev {V1 : Finset V} (hpq : p ≤ q) (hw : w p = w q) (i : Fin k) :
    i ∈ Bset V1 (w ∘ rhoF p.val q.val hpq q.2) ↔ sigF p.val q.val hpq q.2 i ∈ Bset V1 w := by
  simp only [Bset, mem_filter, sigF_steps hpq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← edge_rev hpq hw i h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [edge_rev hpq hw i h1]; exact h2⟩

theorem valid_rev {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} (hpq : p ≤ q)
    (hw : w p = w q) (hp : w p ∉ V1) {f g : Fin k → ℕ}
    (ht : Valid G s V1 k k1 l2 (w, f, g)) :
    Valid G s V1 k k1 l2
      (w ∘ rhoF p.val q.val hpq q.2, f ∘ rhoF p.val q.val hpq q.2,
        g ∘ sigF p.val q.val hpq q.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  refine ⟨isWalk_rev hpq hw h1, ffree_rev hpq hw hp h2, ?_, ?_, ?_, ?_⟩
  · rw [← h3]
    exact Finset.card_equiv (rhoF p.val q.val hpq q.2) (fun i => memA_rev hpq i)
  · rw [← h4]
    exact Finset.card_equiv (sigF p.val q.val hpq q.2) (fun i => memB_rev hpq hw i)
  · exact normInj_comp _ (fun i => memA_rev hpq i) h5
  · exact normInj_comp _ (fun i => memB_rev hpq hw i) h6

theorem mu_rev (V1 : Finset V) (hpq : p ≤ q) (hw : w p = w q) (f g : Fin k → ℕ) :
    mu V1 (w ∘ rhoF p.val q.val hpq q.2) (f ∘ rhoF p.val q.val hpq q.2)
        (g ∘ sigF p.val q.val hpq q.2) = mu V1 w f g := by
  unfold mu
  have e1 : ∑ i ∈ Steps k, Finsupp.single (Sum.inl (edge (w ∘ rhoF p.val q.val hpq q.2) i)) (1 : ℕ)
      = ∑ i ∈ Steps k, (Finsupp.single (Sum.inl (edge w i)) 1 : Var V →₀ ℕ) := by
    refine Finset.sum_equiv (sigF p.val q.val hpq q.2) (fun i => ?_) (fun i hi => ?_)
    · exact (sigF_steps hpq i).symm
    · rw [edge_rev hpq hw i hi]
  have e2 : ∑ i ∈ Aset V1 (w ∘ rhoF p.val q.val hpq q.2),
        (Finsupp.single (Sum.inr (Sum.inl ((w ∘ rhoF p.val q.val hpq q.2) i,
          (f ∘ rhoF p.val q.val hpq q.2) i))) 1 : Var V →₀ ℕ)
      = ∑ i ∈ Aset V1 w, (Finsupp.single (Sum.inr (Sum.inl (w i, f i))) 1 : Var V →₀ ℕ) :=
    Finset.sum_equiv (rhoF p.val q.val hpq q.2) (fun i => memA_rev hpq i) (fun i hi => rfl)
  have e3 : ∑ i ∈ Bset V1 (w ∘ rhoF p.val q.val hpq q.2),
        (Finsupp.single (Sum.inr (Sum.inr (edge (w ∘ rhoF p.val q.val hpq q.2) i,
          (g ∘ sigF p.val q.val hpq q.2) i))) 1 : Var V →₀ ℕ)
      = ∑ i ∈ Bset V1 w, (Finsupp.single (Sum.inr (Sum.inr (edge w i, g i))) 1 : Var V →₀ ℕ) := by
    refine Finset.sum_equiv (sigF p.val q.val hpq q.2) (fun i => memB_rev hpq hw i) (fun i hi => ?_)
    rw [edge_rev hpq hw i (Finset.mem_filter.1 hi).1]
    rfl
  rw [e1, e2, e3]

theorem FR_rev (hpq : p ≤ q) (hFR : FR w p q) : FR (w ∘ rhoF p.val q.val hpq q.2) p q := by
  obtain ⟨h1, hw, h3⟩ := hFR
  have hdist : ∀ x y : Fin k, x.val < q.val → y.val < q.val → x ≠ y → w x ≠ w y := by
    intro x y hx hy hxy
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hxy) with c | c
    · exact h3 x y hy c
    · exact (h3 y x hx c).symm
  have hd2 : ∀ a b : Fin k, a ≠ b → a.val ≤ q.val → b.val ≤ q.val → a.val ≠ p.val →
      b.val ≠ p.val → w a ≠ w b := by
    intro a b hab ha hb hap hbp
    by_cases haq : a.val = q.val
    · have : a = q := Fin.ext haq
      subst this
      have hbq : b.val < a.val := by
        rcases lt_or_eq_of_le hb with h | h
        · exact h
        · exact absurd (Fin.ext h).symm hab
      rw [← hw]
      exact hdist p b h1 hbq (fun h => hbp (by rw [← h]))
    · by_cases hbq : b.val = q.val
      · have : b = q := Fin.ext hbq
        subst this
        rw [← hw]
        exact hdist a p (by omega) h1 (fun h => hap (by rw [h]))
      · exact hdist a b (by omega) (by omega) hab
  refine ⟨h1, ?_, ?_⟩
  · simp only [Function.comp]
    rw [rho_w_out hpq hw p (Or.inl le_rfl), rho_w_out hpq hw q (Or.inr le_rfl), hw]
  · intro i j hj hij
    simp only [Function.comp]
    apply hd2
    · intro h; have := (rhoF p.val q.val hpq q.2).injective h; omega
    · rw [rhoF_val]; unfold rho; split_ifs <;> omega
    · rw [rhoF_val]; unfold rho; split_ifs <;> omega
    · rw [rhoF_val]; unfold rho; split_ifs <;> omega
    · rw [rhoF_val]; unfold rho; split_ifs <;> omega

theorem ne_rev (hpq : p ≤ q) (hFR : FR w p q) (hgap : p.val + 3 ≤ q.val) (f g : Fin k → ℕ) :
    (w ∘ rhoF p.val q.val hpq q.2, f ∘ rhoF p.val q.val hpq q.2, g ∘ sigF p.val q.val hpq q.2)
      ≠ (w, f, g) := by
  intro h
  have h1 : (w ∘ rhoF p.val q.val hpq q.2) = w := congrArg (fun x => x.1) h
  obtain ⟨h1', hw, h3⟩ := hFR
  have := congrFun h1 ⟨p.val + 1, by have := q.2; omega⟩
  simp only [Function.comp] at this
  have e : rhoF p.val q.val hpq q.2 ⟨p.val + 1, by have := q.2; omega⟩ = ⟨q.val - 1, by omega⟩ := by
    apply Fin.ext
    show rho p.val q.val (p.val + 1) = q.val - 1
    unfold rho; split_ifs <;> omega
  rw [e] at this
  have hlt : p.val + 1 < q.val - 1 ∨ q.val - 1 < p.val + 1 := by omega
  rcases hlt with c | c
  · exact h3 ⟨p.val + 1, by omega⟩ ⟨q.val - 1, by omega⟩ (by simp; omega) c this.symm
  · exact h3 ⟨q.val - 1, by omega⟩ ⟨p.val + 1, by omega⟩ (by simp; omega) c this

end Rev


theorem FR_gap {G : SimpleGraph V} {s : V} {w : Fin k → V}
    (hW : IsWalk G s w) {p q : Fin k} (h : FR w p q) : p.val + 2 ≤ q.val := by
  by_contra hlt
  have h1 : q.val = p.val + 1 := by have := h.1; omega
  have hp : p.val + 1 < k := by have := q.2; omega
  have e : nx p = q := by rw [nx_val hp]; ext; simp [h1]
  have := hW.2 p (steps_iff.2 hp)
  rw [e, h.2.1] at this
  exact G.loopless.irrefl _ this

/-- The involution on terms, given the first repetition `(p, q)`. -/
noncomputable def tauPQ (V1 : Finset V) (t : Tm V k) (p q : Fin k) : Tm V k :=
  if t.1 p ∈ V1 then (t.1, t.2.1 ∘ Equiv.swap p q, t.2.2)
  else if q.val = p.val + 2 then (t.1, t.2.1, t.2.2 ∘ Equiv.swap p (midF q))
  else if h : p.val ≤ q.val then
    (t.1 ∘ rhoF p.val q.val h q.2, t.2.1 ∘ rhoF p.val q.val h q.2, t.2.2 ∘ sigF p.val q.val h q.2)
  else t

/-- The involution on terms. -/
noncomputable def tau (V1 : Finset V) (t : Tm V k) : Tm V k :=
  if h : ∃ pq : Fin k × Fin k, FR t.1 pq.1 pq.2 then
    tauPQ V1 t (Classical.choose h).1 (Classical.choose h).2
  else t

theorem tau_eq {V1 : Finset V} {t : Tm V k} {p q : Fin k} (h : FR t.1 p q) :
    tau V1 t = tauPQ V1 t p q := by
  have hex : ∃ pq : Fin k × Fin k, FR t.1 pq.1 pq.2 := ⟨(p, q), h⟩
  unfold tau
  rw [dif_pos hex]
  have := FR_unique (Classical.choose_spec hex) h
  rw [this.1, this.2]

theorem tauPQ_A {V1 : Finset V} {t : Tm V k} {p q : Fin k} (h : t.1 p ∈ V1) :
    tauPQ V1 t p q = (t.1, t.2.1 ∘ Equiv.swap p q, t.2.2) := by
  unfold tauPQ; rw [if_pos h]

theorem tauPQ_B {V1 : Finset V} {t : Tm V k} {p q : Fin k} (h : t.1 p ∉ V1)
    (hq : q.val = p.val + 2) :
    tauPQ V1 t p q = (t.1, t.2.1, t.2.2 ∘ Equiv.swap p (midF q)) := by
  unfold tauPQ; rw [if_neg h, if_pos hq]

theorem tauPQ_C {V1 : Finset V} {t : Tm V k} {p q : Fin k} (h : t.1 p ∉ V1)
    (hq : ¬ q.val = p.val + 2) (hpq : p.val ≤ q.val) :
    tauPQ V1 t p q = (t.1 ∘ rhoF p.val q.val hpq q.2, t.2.1 ∘ rhoF p.val q.val hpq q.2,
      t.2.2 ∘ sigF p.val q.val hpq q.2) := by
  unfold tauPQ; rw [if_neg h, if_neg hq, dif_pos hpq]

theorem tauPQ_props {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k}
    (ht : Valid G s V1 k k1 l2 t) {p q : Fin k} (h : FR t.1 p q) :
    Valid G s V1 k k1 l2 (tauPQ V1 t p q) ∧ mu V1 (tauPQ V1 t p q).1 (tauPQ V1 t p q).2.1
      (tauPQ V1 t p q).2.2 = mu V1 t.1 t.2.1 t.2.2 ∧ FR (tauPQ V1 t p q).1 p q ∧
      tauPQ V1 (tauPQ V1 t p q) p q = t ∧ tauPQ V1 t p q ≠ t := by
  have hgap := FR_gap ht.1 h
  have hw : t.1 p = t.1 q := h.2.1
  by_cases hp : t.1 p ∈ V1
  · have hpq : p ≠ q := by intro e; have := h.1; rw [e] at this; omega
    rw [tauPQ_A hp]
    refine ⟨caseA_valid ht hw, caseA_mu V1 hw t.2.1 t.2.2, h, ?_, caseA_ne ht hpq hp hw⟩
    rw [tauPQ_A (t := (t.1, t.2.1 ∘ Equiv.swap p q, t.2.2)) hp]
    exact caseA_invol t p q
  · by_cases hq : q.val = p.val + 2
    · obtain ⟨e1, e2, hps, hms, hm, hE⟩ := caseB_facts ht.2.1 hq hw hp
      obtain ⟨hpB, hmB⟩ := caseB_B hps hms hp hm e1 hw e2
      rw [tauPQ_B hp hq]
      refine ⟨caseB_valid ht hE hps hms, caseB_mu V1 hE hps hms t.2.1 t.2.2, h, ?_,
        caseB_ne ht hq hpB hmB⟩
      rw [tauPQ_B (t := (t.1, t.2.1, t.2.2 ∘ Equiv.swap p (midF q))) hp hq]
      ext <;> simp [Function.comp_def]
    · have hpq : p ≤ q := le_of_lt h.1
      have hgap3 : p.val + 3 ≤ q.val := by omega
      rw [tauPQ_C hp hq hpq]
      refine ⟨valid_rev (w := t.1) (f := t.2.1) (g := t.2.2) hpq hw hp ht,
        mu_rev V1 hpq hw t.2.1 t.2.2, FR_rev hpq h, ?_, ne_rev hpq h hgap3 t.2.1 t.2.2⟩
      have hp' : (t.1 ∘ rhoF p.val q.val hpq q.2) p ∉ V1 := by
        simp only [Function.comp]
        rw [rho_w_out hpq hw p (Or.inl le_rfl)]; exact hp
      rw [tauPQ_C (t := (t.1 ∘ rhoF p.val q.val hpq q.2, t.2.1 ∘ rhoF p.val q.val hpq q.2,
        t.2.2 ∘ sigF p.val q.val hpq q.2)) hp' hq hpq]
      ext i
      · simp [Function.comp_def, rhoF_rhoF]
      · simp [Function.comp_def, rhoF_rhoF]
      · simp [Function.comp_def, sigF_sigF]


theorem mem_terms_iff {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ} {t : Tm V k} :
    t ∈ terms G s V1 k k1 l2 ↔ Valid G s V1 k k1 l2 t := by
  unfold terms
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · intro hv
    refine ⟨?_, hv⟩
    simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_range]
    constructor
    · intro i
      by_cases hi : i ∈ Aset V1 t.1
      · have := hv.2.2.2.2.1.1 i hi; omega
      · have := hv.2.2.2.2.1.2.1 i hi; omega
    · intro i
      by_cases hi : i ∈ Bset V1 t.1
      · have := hv.2.2.2.2.2.1 i hi; omega
      · have := hv.2.2.2.2.2.2.1 i hi; omega

/-- Terms whose walk repeats a vertex cancel in characteristic two. -/
theorem nonpath_sum_zero (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) :
    ∑ t ∈ (terms G s V1 k k1 l2).filter (fun t => ¬ Function.Injective t.1),
      MvPolynomial.monomial (mu V1 t.1 t.2.1 t.2.2) (1 : F) = 0 := by
  refine Finset.sum_involution (fun t _ => tau V1 t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htt, hnon⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, hFR⟩ := exists_FR t.1 hnon
    have hv := mem_terms_iff.1 htt
    rw [tau_eq hFR]
    obtain ⟨-, hmu, -⟩ := tauPQ_props hv hFR
    rw [hmu]
    exact CharTwo.add_self_eq_zero _
  · intro t ht _
    obtain ⟨htt, hnon⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, hFR⟩ := exists_FR t.1 hnon
    have hv := mem_terms_iff.1 htt
    rw [tau_eq hFR]
    exact (tauPQ_props hv hFR).2.2.2.2
  · intro t ht
    obtain ⟨htt, hnon⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, hFR⟩ := exists_FR t.1 hnon
    have hv := mem_terms_iff.1 htt
    rw [tau_eq hFR]
    obtain ⟨h1, -, h3, -⟩ := tauPQ_props hv hFR
    refine Finset.mem_filter.2 ⟨mem_terms_iff.2 h1, ?_⟩
    intro hinj
    have := hinj (h3.2.1)
    have := h3.1
    rw [‹p = q›] at this
    omega
  · intro t ht
    obtain ⟨htt, hnon⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, hFR⟩ := exists_FR t.1 hnon
    have hv := mem_terms_iff.1 htt
    obtain ⟨h1, -, h3, h4, -⟩ := tauPQ_props hv hFR
    rw [tau_eq hFR, tau_eq h3, h4]

end U01C3
