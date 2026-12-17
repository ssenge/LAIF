import Mathlib
import ShorB
import U10C2_Rev
import U10C2_Compute
import U10C2_Arith

/-!
# Program segments: frames, constants, ripple subtraction and selection
-/

namespace U10C2
open ShorB

/-- Frame facts of a program segment that allocates the bits `[nx, nx')`: well-formed on `nx'` bits,
every target is a fresh bit, and every bit it touches is an input (`U`) or allocated from `n0` on. -/
structure Fr (U : ℕ → Prop) (n0 nx nx' : ℕ) (P : List Asg) : Prop where
  mono : nx ≤ nx'
  valid : ∀ g ∈ P, g.Valid nx'
  tgt : ∀ g ∈ P, nx ≤ g.tgt
  inA : ∀ g ∈ P, g.In (Cl U n0 nx')

lemma runP_of_forall_tgt {P : List Asg} {i : ℕ} (h : ∀ g ∈ P, g.tgt ≠ i) (s : St) :
    runP P s i = s i := by
  induction P generalizing s with
  | nil => rfl
  | cons g P ih =>
    simp only [runP_cons]
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    exact Asg.run_of_ne (fun e => h g (List.mem_cons_self ..) e.symm)

lemma Fr.below {U : ℕ → Prop} {n0 nx nx' : ℕ} {P : List Asg} (h : Fr U n0 nx nx' P) (s : St) {t : ℕ}
    (ht : t < nx) : runP P s t = s t := runP_of_lt h.tgt ht s

lemma Fr.zero {U : ℕ → Prop} {n0 nx nx' : ℕ} {P : List Asg} (h : Fr U n0 nx nx' P) {s : St}
    (hz : ZeroFrom nx s) : ZeroFrom nx' (runP P s) := by
  intro t ht
  rw [runP_of_forall_tgt (fun g hg e => by
    have := (h.valid g hg); have h2 := h.tgt g hg
    cases g <;> simp_all [Asg.Valid, Asg.tgt] <;> omega)]
  exact hz t (le_trans h.mono ht)

lemma Fr.nil (U : ℕ → Prop) (n0 nx : ℕ) : Fr U n0 nx nx [] :=
  ⟨le_rfl, by simp, by simp, by simp⟩

lemma Fr.append {U : ℕ → Prop} {n0 nx nx1 nx2 : ℕ} {P Q : List Asg} (h1 : Fr U n0 nx nx1 P)
    (h2 : Fr U n0 nx1 nx2 Q) : Fr U n0 nx nx2 (P ++ Q) := by
  refine ⟨h1.mono.trans h2.mono, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact (h1.valid g hg).mono h2.mono
    · exact h2.valid g hg
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h1.tgt g hg
    · exact h1.mono.trans (h2.tgt g hg)
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact (h1.inA g hg).mono (fun i hi => hi.mono h2.mono)
    · exact h2.inA g hg

lemma compileC_fr {U : ℕ → Prop} {n0 : ℕ} (c : List Ins) (st : List ℕ) (nx : ℕ)
    (hv : ValidC c st.length) (hlt : ∀ a ∈ st, a < nx) (hcl : ∀ a ∈ st, Cl U n0 nx a) (hn : n0 ≤ nx) :
    Fr U n0 nx (compileC c st nx).2.2 (compileC c st nx).1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := compileC_spec (U := U) (n0 := n0) c st nx hv hlt hcl hn (fun _ => false)
    (fun _ _ => rfl)
  exact ⟨h1, fun g hg => (h4 g hg).1, fun g hg => (h4 g hg).2.1, fun g hg => (h4 g hg).2.2⟩

/-! ### Constants -/

/-- The circuit pushing the constants `bs` (so that `bs` is on top of the stack, first entry on top). -/
def cstC (bs : List Bool) : List Ins := bs.reverse.map Ins.cst

lemma runC_cstC (bs : List Bool) (l : List Bool) : runC (cstC bs) l = bs ++ l := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have : cstC (b :: bs) = cstC bs ++ [Ins.cst b] := by simp [cstC]
    rw [this, runC_append, ih]
    simp [runC, Ins.step]

lemma validC_map_cst (L : List Bool) : ∀ n, ValidC (L.map Ins.cst) n := by
  induction L with
  | nil => intro n; trivial
  | cons b L ih => intro n; exact ⟨trivial, ih _⟩

lemma validC_cstC (bs : List Bool) (n : ℕ) : ValidC (cstC bs) n := validC_map_cst _ _

lemma sizeC_map_cst (L : List Bool) : sizeC (L.map Ins.cst) = L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [sizeC_cons, ih, Ins.cost]; omega

lemma sizeC_cstC (bs : List Bool) : sizeC (cstC bs) = bs.length := by
  unfold cstC
  rw [sizeC_map_cst]
  simp

/-! ### Ripple subtraction -/

/-- The five assignments of one position of the ripple subtraction. The borrow into position `k` is
bit `nx + 5k`; the five new bits are `e = x ⊕ y`, `d = e ⊕ b`, `f = y ⊕ b`, `h = ¬e ∧ f`,
and the next borrow `y ⊕ h`. -/
def ripPos (nx : ℕ) (xa ya : ℕ → ℕ) (k : ℕ) : List Asg :=
  [Asg.bin (nx + 5 * k + 1) (xa k) (ya k) xor,
   Asg.bin (nx + 5 * k + 2) (nx + 5 * k + 1) (nx + 5 * k) xor,
   Asg.bin (nx + 5 * k + 3) (ya k) (nx + 5 * k) xor,
   Asg.bin (nx + 5 * k + 4) (nx + 5 * k + 1) (nx + 5 * k + 3) (fun e f => !e && f),
   Asg.bin (nx + 5 * k + 5) (ya k) (nx + 5 * k + 4) xor]

/-- The ripple subtraction program on `L` positions. -/
def ripProg (nx : ℕ) (xa ya : ℕ → ℕ) (L : ℕ) : List Asg := (List.range L).flatMap (ripPos nx xa ya)

lemma ripProg_succ (nx : ℕ) (xa ya : ℕ → ℕ) (L : ℕ) :
    ripProg nx xa ya (L + 1) = ripProg nx xa ya L ++ ripPos nx xa ya L := by
  simp [ripProg, List.range_succ]

lemma ripProg_length (nx : ℕ) (xa ya : ℕ → ℕ) : ∀ L, (ripProg nx xa ya L).length = 5 * L
  | 0 => rfl
  | L + 1 => by rw [ripProg_succ, List.length_append, ripProg_length nx xa ya L]; simp [ripPos]; ring

lemma ripPos_fr {U : ℕ → Prop} {n0 nx : ℕ} (hn : n0 ≤ nx) (xa ya : ℕ → ℕ) (k : ℕ)
    (hxa : xa k < nx) (hya : ya k < nx) (hcx : Cl U n0 nx (xa k))
    (hcy : Cl U n0 nx (ya k)) :
    Fr U n0 (nx + 5 * k + 1) (nx + 5 * k + 6) (ripPos nx xa ya k) := by
  have hcx' : Cl U n0 (nx + 5 * k + 6) (xa k) := hcx.mono (by omega)
  have hcy' : Cl U n0 (nx + 5 * k + 6) (ya k) := hcy.mono (by omega)
  have hc : ∀ j, nx ≤ j → j < nx + 5 * k + 6 → Cl U n0 (nx + 5 * k + 6) j :=
    fun j h1 h2 => Or.inr ⟨by omega, h2⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro g hg
    simp only [ripPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Asg.Valid] <;> omega
  · intro g hg
    simp only [ripPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Asg.tgt] <;> omega
  · intro g hg
    simp only [ripPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Asg.In]
    · exact ⟨hc _ (by omega) (by omega), hcx', hcy'⟩
    · exact ⟨hc _ (by omega) (by omega), hc _ (by omega) (by omega), hc _ (by omega) (by omega)⟩
    · exact ⟨hc _ (by omega) (by omega), hcy', hc _ (by omega) (by omega)⟩
    · exact ⟨hc _ (by omega) (by omega), hc _ (by omega) (by omega), hc _ (by omega) (by omega)⟩
    · exact ⟨hc _ (by omega) (by omega), hcy', hc _ (by omega) (by omega)⟩

lemma Fr.nil_le {U : ℕ → Prop} {n0 nx nx' : ℕ} (h : nx ≤ nx') : Fr U n0 nx nx' [] :=
  ⟨h, by simp, by simp, by simp⟩

lemma ripProg_fr {U : ℕ → Prop} {n0 nx : ℕ} (hn : n0 ≤ nx) (xa ya : ℕ → ℕ) (L : ℕ)
    (hxa : ∀ k < L, xa k < nx) (hya : ∀ k < L, ya k < nx)
    (hcx : ∀ k < L, Cl U n0 nx (xa k)) (hcy : ∀ k < L, Cl U n0 nx (ya k)) :
    Fr U n0 nx (nx + 5 * L + 1) (ripProg nx xa ya L) := by
  induction L with
  | zero => exact Fr.nil_le (by omega)
  | succ L ih =>
    have h1 := ih (fun k hk => hxa k (by omega)) (fun k hk => hya k (by omega))
      (fun k hk => hcx k (by omega)) (fun k hk => hcy k (by omega))
    have h2 := ripPos_fr hn xa ya L (hxa L (by omega)) (hya L (by omega))
      (hcx L (by omega)) (hcy L (by omega))
    rw [ripProg_succ]
    have e : nx + 5 * (L + 1) + 1 = nx + 5 * L + 6 := by ring
    rw [e]
    exact h1.append h2

/-- One position of the ripple subtraction computes the next borrow and the difference bit. -/
lemma ripPos_run (nx : ℕ) (xa ya : ℕ → ℕ) (k : ℕ) (hxa : xa k < nx) (hya : ya k < nx)
    (u : St) (hz : ZeroFrom (nx + 5 * k + 1) u) :
    runP (ripPos nx xa ya k) u (nx + 5 * k + 5)
      = xor (u (ya k)) ((!(xor (u (xa k)) (u (ya k)))) && xor (u (ya k)) (u (nx + 5 * k))) ∧
    runP (ripPos nx xa ya k) u (nx + 5 * k + 2)
      = xor (xor (u (xa k)) (u (ya k))) (u (nx + 5 * k)) ∧
    (∀ t, t < nx + 5 * k + 1 → runP (ripPos nx xa ya k) u t = u t) ∧
    ZeroFrom (nx + 5 * k + 6) (runP (ripPos nx xa ya k) u) := by
  have z1 : u (nx + 5 * k + 1) = false := hz _ (by omega)
  have z2 : u (nx + 5 * k + 2) = false := hz _ (by omega)
  have z3 : u (nx + 5 * k + 3) = false := hz _ (by omega)
  have z4 : u (nx + 5 * k + 4) = false := hz _ (by omega)
  have z5 : u (nx + 5 * k + 5) = false := hz _ (by omega)
  have n1 : xa k ≠ nx + 5 * k + 1 := by omega
  have n2 : xa k ≠ nx + 5 * k + 2 := by omega
  have n3 : ya k ≠ nx + 5 * k + 1 := by omega
  have n4 : ya k ≠ nx + 5 * k + 2 := by omega
  have n5 : ya k ≠ nx + 5 * k + 3 := by omega
  have n6 : ya k ≠ nx + 5 * k + 4 := by omega
  have n7 : xa k ≠ nx + 5 * k + 3 := by omega
  have n8 : xa k ≠ nx + 5 * k + 4 := by omega
  have n9 : xa k ≠ nx + 5 * k + 5 := by omega
  have n10 : ya k ≠ nx + 5 * k + 5 := by omega
  have n11 : xa k ≠ nx + 5 * k := by omega
  have n12 : ya k ≠ nx + 5 * k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ripPos, runP, Asg.run, Function.update_apply, z1, z2, z3, z4, z5, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11, Ne.symm n12]
  · simp [ripPos, runP, Asg.run, Function.update_apply, z1, z2, z3, z4, z5, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11, Ne.symm n12]
  · intro t ht
    have t1 : t ≠ nx + 5 * k + 1 := by omega
    have t2 : t ≠ nx + 5 * k + 2 := by omega
    have t3 : t ≠ nx + 5 * k + 3 := by omega
    have t4 : t ≠ nx + 5 * k + 4 := by omega
    have t5 : t ≠ nx + 5 * k + 5 := by omega
    simp [ripPos, runP, Asg.run, Function.update_apply, t1, t2, t3, t4, t5]
  · intro t ht
    have t1 : t ≠ nx + 5 * k + 1 := by omega
    have t2 : t ≠ nx + 5 * k + 2 := by omega
    have t3 : t ≠ nx + 5 * k + 3 := by omega
    have t4 : t ≠ nx + 5 * k + 4 := by omega
    have t5 : t ≠ nx + 5 * k + 5 := by omega
    simp [ripPos, runP, Asg.run, Function.update_apply, t1, t2, t3, t4, t5]
    exact hz t (by omega)


/-- Values after the ripple subtraction program. -/
lemma ripProg_run (nx : ℕ) (xa ya : ℕ → ℕ) (L : ℕ)
    (hxa : ∀ k < L, xa k < nx) (hya : ∀ k < L, ya k < nx)
    (s : St) (hz : ZeroFrom nx s) :
    (∀ t, t < nx → runP (ripProg nx xa ya L) s t = s t) ∧
    ZeroFrom (nx + 5 * L + 1) (runP (ripProg nx xa ya L) s) ∧
    (∀ k ≤ L, runP (ripProg nx xa ya L) s (nx + 5 * k)
      = rbit (fun j => s (xa j)) (fun j => s (ya j)) k) ∧
    (∀ k < L, runP (ripProg nx xa ya L) s (nx + 5 * k + 2)
      = dbit (fun j => s (xa j)) (fun j => s (ya j)) k) := by
  induction L with
  | zero =>
    refine ⟨fun t _ => rfl, fun t ht => hz t (by omega), ?_, fun k hk => by omega⟩
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [ripProg, rbit, hz nx le_rfl]
  | succ L ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun k hk => hxa k (by omega)) (fun k hk => hya k (by omega))
    obtain ⟨p1, p2, p3, p4⟩ := ripPos_run nx xa ya L (hxa L (by omega)) (hya L (by omega))
      _ i2
    rw [ripProg_succ, runP_append]
    have e : nx + 5 * (L + 1) + 1 = nx + 5 * L + 6 := by ring
    have hxs : runP (ripProg nx xa ya L) s (xa L) = s (xa L) := i1 _ (hxa L (by omega))
    have hys : runP (ripProg nx xa ya L) s (ya L) = s (ya L) := i1 _ (hya L (by omega))
    refine ⟨fun t ht => ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [p3 t (by omega)]; exact i1 t ht
    · rw [e]; exact p4
    · by_cases hkL : k = L + 1
      · subst hkL
        have e2 : nx + 5 * (L + 1) = nx + 5 * L + 5 := by ring
        rw [e2, p1, hxs, hys, i3 L le_rfl]
        simp [rbit]
      · rw [p3 _ (by omega)]; exact i3 k (by omega)
    · by_cases hkL : k = L
      · subst hkL
        rw [p2, hxs, hys, i3 k le_rfl]
        simp [dbit]
      · rw [p3 _ (by omega)]; exact i4 k (by omega)


/-! ### Selection -/

/-- One position of the multiplexer `out = d ⊕ (b ∧ (r ⊕ d))`, which is `r` if `b` and `d` otherwise. -/
def muxPos (nx : ℕ) (ra da : ℕ → ℕ) (b i : ℕ) : List Asg :=
  [Asg.bin (nx + 3 * i) (ra i) (da i) xor,
   Asg.bin (nx + 3 * i + 1) b (nx + 3 * i) (· && ·),
   Asg.bin (nx + 3 * i + 2) (da i) (nx + 3 * i + 1) xor]

/-- The multiplexer program on `n` positions. -/
def muxProg (nx : ℕ) (ra da : ℕ → ℕ) (b n : ℕ) : List Asg :=
  (List.range n).flatMap (muxPos nx ra da b)

lemma muxProg_succ (nx : ℕ) (ra da : ℕ → ℕ) (b n : ℕ) :
    muxProg nx ra da b (n + 1) = muxProg nx ra da b n ++ muxPos nx ra da b n := by
  simp [muxProg, List.range_succ]

lemma muxProg_length (nx : ℕ) (ra da : ℕ → ℕ) (b : ℕ) : ∀ n, (muxProg nx ra da b n).length = 3 * n
  | 0 => rfl
  | n + 1 => by rw [muxProg_succ, List.length_append, muxProg_length nx ra da b n]; simp [muxPos]; ring

lemma muxPos_fr {U : ℕ → Prop} {n0 nx : ℕ} (hn : n0 ≤ nx) (ra da : ℕ → ℕ) (b i : ℕ)
    (hra : ra i < nx) (hda : da i < nx) (hb : b < nx) (hcr : Cl U n0 nx (ra i))
    (hcd : Cl U n0 nx (da i)) (hcb : Cl U n0 nx b) :
    Fr U n0 (nx + 3 * i) (nx + 3 * i + 3) (muxPos nx ra da b i) := by
  have hcr' : Cl U n0 (nx + 3 * i + 3) (ra i) := hcr.mono (by omega)
  have hcd' : Cl U n0 (nx + 3 * i + 3) (da i) := hcd.mono (by omega)
  have hcb' : Cl U n0 (nx + 3 * i + 3) b := hcb.mono (by omega)
  have hc : ∀ j, nx ≤ j → j < nx + 3 * i + 3 → Cl U n0 (nx + 3 * i + 3) j :=
    fun j h1 h2 => Or.inr ⟨by omega, h2⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro g hg
    simp only [muxPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [Asg.Valid] <;> omega
  · intro g hg
    simp only [muxPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [Asg.tgt] <;> omega
  · intro g hg
    simp only [muxPos, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [Asg.In]
    · exact ⟨hc _ (by omega) (by omega), hcr', hcd'⟩
    · exact ⟨hc _ (by omega) (by omega), hcb', hc _ (by omega) (by omega)⟩
    · exact ⟨hc _ (by omega) (by omega), hcd', hc _ (by omega) (by omega)⟩

lemma muxProg_fr {U : ℕ → Prop} {n0 nx : ℕ} (hn : n0 ≤ nx) (ra da : ℕ → ℕ) (b n : ℕ)
    (hra : ∀ i < n, ra i < nx) (hda : ∀ i < n, da i < nx) (hb : b < nx)
    (hcr : ∀ i < n, Cl U n0 nx (ra i))
    (hcd : ∀ i < n, Cl U n0 nx (da i)) (hcb : Cl U n0 nx b) :
    Fr U n0 nx (nx + 3 * n) (muxProg nx ra da b n) := by
  induction n with
  | zero => exact Fr.nil_le (by omega)
  | succ n ih =>
    have h1 := ih (fun i hi => hra i (by omega)) (fun i hi => hda i (by omega))
      (fun i hi => hcr i (by omega)) (fun i hi => hcd i (by omega))
    have h2 := muxPos_fr hn ra da b n (hra n (by omega)) (hda n (by omega)) hb
      (hcr n (by omega)) (hcd n (by omega)) hcb
    rw [muxProg_succ]
    have e : nx + 3 * (n + 1) = nx + 3 * n + 3 := by ring
    rw [e]
    exact h1.append h2

lemma muxPos_run (nx : ℕ) (ra da : ℕ → ℕ) (b i : ℕ) (hra : ra i < nx) (hda : da i < nx)
    (hb : b < nx) (u : St) (hz : ZeroFrom (nx + 3 * i) u) :
    runP (muxPos nx ra da b i) u (nx + 3 * i + 2)
      = xor (u (da i)) (u b && xor (u (ra i)) (u (da i))) ∧
    (∀ t, t < nx + 3 * i → runP (muxPos nx ra da b i) u t = u t) ∧
    ZeroFrom (nx + 3 * i + 3) (runP (muxPos nx ra da b i) u) := by
  have z0 : u (nx + 3 * i) = false := hz _ (by omega)
  have z1 : u (nx + 3 * i + 1) = false := hz _ (by omega)
  have z2 : u (nx + 3 * i + 2) = false := hz _ (by omega)
  have n1 : ra i ≠ nx + 3 * i := by omega
  have n2 : ra i ≠ nx + 3 * i + 1 := by omega
  have n3 : ra i ≠ nx + 3 * i + 2 := by omega
  have n4 : da i ≠ nx + 3 * i := by omega
  have n5 : da i ≠ nx + 3 * i + 1 := by omega
  have n6 : da i ≠ nx + 3 * i + 2 := by omega
  have n7 : b ≠ nx + 3 * i := by omega
  have n8 : b ≠ nx + 3 * i + 1 := by omega
  have n9 : b ≠ nx + 3 * i + 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [muxPos, runP, Asg.run, Function.update_apply, z0, z1, z2, n1, n2, n3, n4, n5, n6, n7, n8,
      n9, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
      Ne.symm n8, Ne.symm n9]
  · intro t ht
    have t0 : t ≠ nx + 3 * i := by omega
    have t1 : t ≠ nx + 3 * i + 1 := by omega
    have t2 : t ≠ nx + 3 * i + 2 := by omega
    simp [muxPos, runP, Asg.run, Function.update_apply, t0, t1, t2]
  · intro t ht
    have t0 : t ≠ nx + 3 * i := by omega
    have t1 : t ≠ nx + 3 * i + 1 := by omega
    have t2 : t ≠ nx + 3 * i + 2 := by omega
    simp [muxPos, runP, Asg.run, Function.update_apply, t0, t1, t2]
    exact hz t (by omega)

lemma muxProg_run (nx : ℕ) (ra da : ℕ → ℕ) (b n : ℕ)
    (hra : ∀ i < n, ra i < nx) (hda : ∀ i < n, da i < nx) (hb : b < nx)
    (s : St) (hz : ZeroFrom nx s) :
    (∀ t, t < nx → runP (muxProg nx ra da b n) s t = s t) ∧
    ZeroFrom (nx + 3 * n) (runP (muxProg nx ra da b n) s) ∧
    (∀ i < n, runP (muxProg nx ra da b n) s (nx + 3 * i + 2)
      = xor (s (da i)) (s b && xor (s (ra i)) (s (da i)))) := by
  induction n with
  | zero => exact ⟨fun t _ => rfl, fun t ht => hz t (by omega), fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun i hi => hra i (by omega)) (fun i hi => hda i (by omega))
    obtain ⟨p1, p2, p3⟩ := muxPos_run nx ra da b n (hra n (by omega)) (hda n (by omega)) hb _ i2
    rw [muxProg_succ, runP_append]
    have e : nx + 3 * (n + 1) = nx + 3 * n + 3 := by ring
    have hrs : runP (muxProg nx ra da b n) s (ra n) = s (ra n) := i1 _ (hra n (by omega))
    have hds : runP (muxProg nx ra da b n) s (da n) = s (da n) := i1 _ (hda n (by omega))
    have hbs : runP (muxProg nx ra da b n) s b = s b := i1 _ hb
    refine ⟨fun t ht => ?_, ?_, fun i hi => ?_⟩
    · rw [p2 t (by omega)]; exact i1 t ht
    · rw [e]; exact p3
    · by_cases hin : i = n
      · subst hin; rw [p1, hrs, hds, hbs]
      · rw [p2 _ (by omega)]; exact i3 i (by omega)

end U10C2
