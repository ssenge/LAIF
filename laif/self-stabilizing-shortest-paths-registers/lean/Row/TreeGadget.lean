import Mathlib
import Row.Core
import Row.ParamsSS
import Row.Tree2
import Row.Assemble

/-!
# The shortest-path-tree instance as a `Gadget`

The extra edge `s t_ℓ` adds the outer endpoint `s` to the boundary of the one-way cut in every round `t < ℓ`.
Since `t < 2 ^ h - 1`, some bit of `t` below `h` is zero, and at the corresponding level the left child of the ancestor of
leaf `t` is already inside `B t`, so that this slot is free for `s`. Hence at most `h` slots suffice.
-/

namespace Row

/-- Admissible instances for the tree theorem: weights in `{1, ..., √n}`, every node reachable. -/
def Adm3 (n : ℕ) (N : Net n) : Prop :=
  (∀ u v c, N.w u v = some c → 1 ≤ c ∧ c * c ≤ n) ∧ ∀ v, ∃ d, Reach N v d

/-- The output `d` of `v` is (the index of) a neighbour of `v` on a shortest path from `v` to the source; the source
has no condition. -/
def ParentGood {n : ℕ} (N : Net n) (v : Fin n) (d : ℕ) : Prop :=
  v = N.src ∨ ∃ (u : Fin n) (c du : ℕ), u.val = d ∧ N.w v u = some c ∧ IsDist N u du ∧ IsDist N v (du + c)

theorem allones : ∀ (h t : ℕ), (∀ k, k < h → (t / 2 ^ k) % 2 = 1) → 2 ^ h ≤ t + 1 := by
  intro h
  induction h with
  | zero => intro t _; simp
  | succ h ih =>
    intro t ht
    have h0 := ht 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have h1 := ih (t / 2) (fun k hk => by
      have := ht (k + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
      exact this)
    rw [pow_succ]
    omega

namespace V
variable {N p h m : ℕ}

theorem useless_exists {t : ℕ} (ht : t + 1 < 2 ^ h) :
    ∃ r : Fin h, ∀ b, bndV (N := N) (p := p) (m := m) t r = some b → inB t b := by
  obtain ⟨k, hk, hbit⟩ : ∃ k, k < h ∧ (t / 2 ^ k) % 2 = 0 := by
    by_contra hcon
    push_neg at hcon
    have := allones h t (fun k hk => by have := hcon k hk; omega)
    omega
  refine ⟨⟨h - 1 - k, by omega⟩, fun b hb => ?_⟩
  have hsub : h - (h - 1 - k) = k + 1 := by omega
  unfold bndV at hb
  simp only [hsub] at hb
  split_ifs at hb with hh
  · cases hb
    simp only [inB]
    have e1 : h - (h - 1 - k + 1) = k := by omega
    rw [e1]
    have hq : 0 < 2 ^ k := by positivity
    have e2 : t / 2 ^ (k + 1) = (t / 2 ^ k) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e2]
    have h3 := Nat.div_add_mod t (2 ^ k)
    have h4 := Nat.mod_lt t hq
    obtain ⟨u, hu⟩ : ∃ u, u = t / 2 ^ k := ⟨_, rfl⟩
    rw [← hu] at hbit h3 ⊢
    have h5 : 2 * (u / 2) = u := by omega
    nlinarith

open Classical in
/-- The level at which the source is placed in round `t`. -/
noncomputable def r0 (N p h m : ℕ) (t : ℕ) : ℕ :=
  if hex : ∃ r : Fin h, ∀ b, bndV (N := N) (p := p) (m := m) t r = some b → inB t b then hex.choose.val else 0

theorem r0_spec {t : ℕ} (ht : t + 1 < 2 ^ h) :
    ∃ r : Fin h, r.val = r0 N p h m t ∧ ∀ b, bndV (N := N) (p := p) (m := m) t r = some b → inB t b := by
  have hex := useless_exists (N := N) (p := p) (m := m) ht
  unfold r0
  rw [dif_pos hex]
  exact ⟨hex.choose, rfl, hex.choose_spec⟩

/-- The boundary slots of the shortest-path-tree instance: those of `G(M)`, with the source in a free slot. -/
noncomputable def bnd2 (t : ℕ) (r : Fin h) : Option (V N p h m) :=
  if r.val = r0 N p h m t then some .s else bndV t r

theorem adm3 {n : ℕ} (e : V N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N))
    (hp : 0 < p) (hN : 0 < N) (hY : (2 ^ h + 6) * (2 ^ h + 6) ≤ n) : Adm3 n (mkNet2 e M o) := by
  refine ⟨fun u v c hc => ?_, fun v => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    rw [mkNet2_w] at hc
    exact wV2_range M hY o hc
  · have h0 := (V.hop_all (L := 1) (M := M) (o := none) hp hN .s (e.symm v))
    have h1 : HopW (wV2 (h := h) (m := m) M o) (2 * h + 9) .s (e.symm v) :=
      h0.edges_mono (fun x y ex => wV2_of_wV M M o ex)
    have := h1.map e
    simp only [Equiv.apply_symm_apply] at this
    exact reach_of_hop (mkNet2 e M o) this rfl

end V

theorem gadget_exists3 (n S h p N D : ℕ) (hh : 2 ≤ h) (hc : 9 * h * (S + 1) * (2 ^ h) ^ 2 ≤ n)
    (hp : p = n / (4 * 2 ^ h)) (hN : N = 4 * (S + 1) * 2 ^ h) (hD : 2 * h + 9 ≤ D) :
    Nonempty (Gadget n N p 1 (2 ^ h - 1) h (p * 2 ^ h + 2 * 2 ^ h) D (Adm3 n) ParentGood) := by
  classical
  open V in
  obtain ⟨hcount, -, -, -⟩ := param_choice_ss_bit n S h (2 ^ h) p N 0 rfl hh hc hp hN
  have hY : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h18 : 18 * (2 ^ h) ^ 2 ≤ n := by
    have : 18 * (2 ^ h) ^ 2 ≤ 9 * h * (S + 1) * (2 ^ h) ^ 2 := by
      have : 2 ≤ h * (S + 1) := by nlinarith
      nlinarith [Nat.zero_le ((2 ^ h) ^ 2)]
    omega
  have hp1 : 0 < p := by
    rw [hp]
    apply Nat.div_pos _ (by omega)
    have : 4 * 2 ^ h ≤ 18 * (2 ^ h) ^ 2 := by nlinarith
    omega
  have hN0 : 0 < N := by rw [hN]; positivity
  have hW : (2 ^ h + 6) * (2 ^ h + 6) ≤ n := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, m = n - (N + p + p * 2 ^ h + 2 * 2 ^ h) := ⟨_, rfl⟩
  have hcard : Fintype.card (V N p h m) = n := by
    rw [V.card_V, pow_succ]; omega
  let e : V N p h m ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let M0 : Mat N p 1 := fun _ _ => ⟨0, by positivity⟩
  let B : ℕ → Finset (Fin n) := fun t => Finset.univ.filter (fun u => V.inB t (e.symm u))
  have hB : ∀ t u, u ∈ B t ↔ V.inB t (e.symm u) := fun t u => by simp [B]
  have hlast : 2 ^ h - 1 < 2 ^ h := by omega
  refine ⟨{
    net0 := fun M => V.mkNet2 e M none
    net := fun M i => V.mkNet2 e M (some i)
    s := e .s
    B := B
    wP := fun v u => V.wV2 M0 none (e.symm v) (e.symm u)
    bnd := fun t r => (V.bnd2 t r).map e
    x := fun j => e (.c j ⟨2 ^ h - 1, hlast⟩)
    dec := fun j d => ⟨if d = (e (.c j ⟨2 ^ h - 2, by omega⟩)).val then 1 else 0, by split_ifs <;> norm_num⟩
    adm0 := fun M => V.adm3 e M none hp1 hN0 hW
    adm := fun M i => V.adm3 e M (some i) hp1 hN0 hW
    hop := fun M i => V.hopLe2 e M hp1 hN0 _ D hD
    decOne := ?_
    src1 := fun M i => rfl
    s_not := ?_
    mono := ?_
    card_le := ?_
    inp1 := ?_
    nbr := ?_
    x_mem := ?_
    reveal := ?_ }⟩
  · intro M i
    refine ⟨e .s, e (.v i), V.Hw3 h, 1, by unfold V.Hw3; omega, ?_, ?_, ?_⟩
    · show (V.mkNet2 e M none).w (e .s) (e (.v i)) = _
      rw [V.mkNet2_w]; simp [V.wV2]
    · show (V.mkNet2 e M (some i)).w (e .s) (e (.v i)) = _
      rw [V.mkNet2_w]; simp [V.wV2]
    · intro x y hxy
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      show (V.mkNet2 e M (some i)).w (e a) (e b) = (V.mkNet2 e M none).w (e a) (e b)
      rw [V.mkNet2_w, V.mkNet2_w]
      simp only [Equiv.apply_eq_iff_eq] at hxy
      rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
        simp [V.wV2] at hxy ⊢
      · by_cases hi : i = i'' <;> simp_all
      · by_cases hi : i = i' <;> simp_all
  · intro hs; rw [hB] at hs; simp [V.inB] at hs
  · intro t u hu
    rw [hB] at hu ⊢
    exact V.inB_mono t hu
  · let S1 : Finset (V N p h m) :=
      (Finset.univ : Finset (Fin p × Fin (2 ^ h))).image (fun q => V.c q.1 q.2) ∪
      (Finset.univ : Finset (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ)))).image (fun q => V.t q.1 q.2)
    have hsub : B 0 ⊆ S1.image e := by
      intro u hu
      rw [hB] at hu
      rw [Finset.mem_image]
      refine ⟨e.symm u, ?_, by simp⟩
      generalize e.symm u = a at hu
      rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> simp [V.inB] at hu
      · simp [S1]
      · simp [S1]
    calc (B 0).card ≤ (S1.image e).card := Finset.card_le_card hsub
      _ ≤ S1.card := Finset.card_image_le
      _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        have a1 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin p × Fin (2 ^ h))))
          (f := fun q => (V.c q.1 q.2 : V N p h m)))
        have a2 := (Finset.card_image_le (s := (Finset.univ : Finset (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ)))))
          (f := fun q => (V.t q.1 q.2 : V N p h m)))
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_tree] at a1 a2
        rw [pow_succ] at a2
        omega
  · intro M i v hv
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hB] at hv
    simp only [Equiv.symm_apply_apply] at hv
    funext u
    show V.wV2 M (some i) (e.symm (e a)) (e.symm u) = _
    simp only [Equiv.symm_apply_apply]
    exact V.inp_V2 M M0 _ _ hv _
  · intro t ht v hv u hu
    rw [hB] at hv
    have hts : t + 1 < 2 ^ h := by omega
    obtain ⟨r1, hr1v, hr1⟩ := V.r0_spec (N := N) (p := p) (m := m) hts
    rcases V.wV_of_wV2 M0 M0 none hu with h1 | h1 | h1
    · rcases V.nbr_V (L := 1) M0 none t hv h1 with h2 | ⟨r, hr⟩
      · left; rw [hB]; exact h2
      · by_cases hrr : r.val = V.r0 N p h m t
        · left
          rw [hB]
          have : r = r1 := Fin.ext (by omega)
          subst this
          exact hr1 _ hr
        · right
          exact ⟨r, by simp [V.bnd2, hrr, hr]⟩
    · right
      exact ⟨r1, by simp [V.bnd2, hr1v]; rw [← h1]; simp⟩
    · rw [h1] at hv; simp [V.inB] at hv
  · intro j
    rw [hB]
    simp [V.inB]
  · intro M i j d hd
    have hM : (M i j : ℕ) < 2 := by simpa using (M i j).2
    rcases hd with hd | ⟨u, c, du, hud, hw, hdu, hdv⟩
    · exfalso
      have := e.injective hd
      cases this
    · obtain ⟨u', rfl⟩ := e.surjective u
      change (V.mkNet2 e M (some i)).w (e (.c j ⟨2 ^ h - 1, hlast⟩)) (e u') = some c at hw
      rw [V.mkNet2_w] at hw
      rcases u' with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q
      · simp [V.wV2] at hw
      · simp [V.wV2] at hw
      · simp [V.wV2] at hw
        obtain ⟨⟨_, h0⟩, _⟩ := hw
        omega
      · simp [V.wV2] at hw
        obtain ⟨⟨hj, hk⟩, rfl⟩ := hw
        subst hj
        have hk2 := k'.2
        have hk' : k' = ⟨2 ^ h - 2, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hk'] at hud hdu
        have e1 := V.dist_pre e M hh i j hdu
        have e2 := V.dist_x e M hh i j hdv
        apply Fin.ext
        show (if d = (e (.c j ⟨2 ^ h - 2, by omega⟩)).val then 1 else 0) = (M i j : ℕ)
        rw [if_pos hud.symm]
        omega
      · simp [V.wV2] at hw
        obtain ⟨⟨hd1, hr1⟩, rfl⟩ := hw
        have ht : (V.t d' r' : V N p h m) = .t ⟨h, by omega⟩ ⟨2 ^ h - 1, by show 2 ^ h - 1 < 2 ^ h; omega⟩ :=
          V.t_eq hd1 hr1
        rw [ht] at hdu hud
        have e1 := V.dist_tl e M hh i hdu
        have e2 := V.dist_x e M hh i j hdv
        apply Fin.ext
        show (if d = (e (.c j ⟨2 ^ h - 2, by omega⟩)).val then 1 else 0) = (M i j : ℕ)
        rw [if_neg]
        · omega
        · intro hdd
          rw [← hud] at hdd
          have := e.injective (Fin.ext hdd)
          cases this
      · simp [V.wV2] at hw

end Row
