import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H2_R1

namespace OpgLongDirCycle

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma finRotate_val {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (finRotate k i).val = (i.val + 1) % k := by
  cases k with
  | zero => omega
  | succ n =>
    by_cases h : i = Fin.last n
    · subst h; rw [finRotate_last]; simp
    · rw [coe_finRotate_of_ne_last h]
      have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun heq => h (Fin.ext heq))
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_iterate_val {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (i : Fin k) :
    ((finRotate k)^[s] i).val = (i.val + s) % k := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    rw [Function.iterate_succ_apply', finRotate_val hk, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma finRotate_closed_univ {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k))
    (hne : S.Nonempty) (hcl : ∀ x ∈ S, finRotate k x ∈ S) :
    S = Finset.univ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hiter : ∀ t : ℕ, (finRotate k)^[t] x₀ ∈ S := by
    intro t
    induction t with
    | zero => exact hx₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hcl _ ih
  ext y
  simp only [Finset.mem_univ, iff_true]
  let t := (k + y.val - x₀.val) % k
  have heq : (finRotate k)^[t] x₀ = y := by
    apply Fin.ext
    rw [finRotate_iterate_val hk]
    have h1 : (x₀.val + t) % k = (x₀.val + (k + y.val - x₀.val)) % k := by
      dsimp only [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x₀.val + (k + y.val - x₀.val) = y.val + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  rw [← heq]
  exact hiter t

private def expandRot {k : ℕ} (S : Finset (Fin k)) : ℕ → Finset (Fin k)
  | 0 => S
  | t + 1 => expandRot S t ∪ (expandRot S t).image (finRotate k)

private lemma mem_expandRot {k : ℕ} (S : Finset (Fin k)) (t : ℕ) (x : Fin k) :
    x ∈ expandRot S t ↔ ∃ a ∈ S, ∃ s ≤ t, x = (finRotate k)^[s] a := by
  induction t generalizing x with
  | zero =>
    simp only [expandRot, Nat.le_zero, exists_eq_left, Function.iterate_zero, id_eq]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨a, ha, hx⟩ => hx ▸ ha⟩
  | succ t ih =>
    simp only [expandRot, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨a, ha, s, hs, rfl⟩ | ⟨y, ⟨a, ha, s, hs, rfl⟩, rfl⟩)
      · exact ⟨a, ha, s, by omega, rfl⟩
      · exact ⟨a, ha, s + 1, by omega, (Function.iterate_succ_apply' (finRotate k) s a).symm⟩
    · rintro ⟨a, ha, s, hs, rfl⟩
      by_cases hst : s ≤ t
      · exact Or.inl ⟨a, ha, s, hst, rfl⟩
      · have hs' : s = t + 1 := by omega
        subst hs'
        exact Or.inr ⟨(finRotate k)^[t] a, ⟨a, ha, t, le_refl t, rfl⟩,
          (Function.iterate_succ_apply' (finRotate k) t a).symm⟩

private lemma expandRot_subset {k : ℕ} (S : Finset (Fin k)) (t : ℕ) :
    S ⊆ expandRot S t := by
  intro a ha
  exact (mem_expandRot S t a).mpr ⟨a, ha, 0, Nat.zero_le t, rfl⟩

private lemma card_expandRot_ge {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k))
    (hne : S.Nonempty) (t : ℕ) (hnu : expandRot S t ≠ Finset.univ) :
    S.card + t ≤ (expandRot S t).card := by
  induction t with
  | zero => simp [expandRot]
  | succ t ih =>
    have hsub : expandRot S t ⊆ expandRot S (t + 1) := Finset.subset_union_left
    have hnu_t : expandRot S t ≠ Finset.univ := fun heq => by
      apply hnu
      ext x; simp only [Finset.mem_univ, iff_true]
      exact hsub (heq ▸ Finset.mem_univ x)
    have hih := ih hnu_t
    have hex : ∃ y ∈ (expandRot S t).image (finRotate k), y ∉ expandRot S t := by
      by_contra hall
      push_neg at hall
      have hcl : ∀ x ∈ expandRot S t, finRotate k x ∈ expandRot S t := fun x hx =>
        hall (finRotate k x) (Finset.mem_image_of_mem _ hx)
      exact hnu_t (finRotate_closed_univ hk (expandRot S t) (hne.mono (expandRot_subset S t)) hcl)
    obtain ⟨y, hy_im, hy_not⟩ := hex
    have hsub2 : insert y (expandRot S t) ⊆ expandRot S (t + 1) := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact Finset.mem_union_right _ hy_im
      · exact hsub hz
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hy_not] at hc
    omega

private lemma exists_directed_cycle {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hout : ∀ v, 1 ≤ outdegree G v) :
    ∃ k, 1 ≤ k ∧ HasDirectedCycleOfLength G k := by
  have hex_next : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      have := hout v; unfold outdegree at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let next : V → V := fun v => Classical.choose (hex_next v)
  have hnext : ∀ v : V, G.Adj v (next v) := fun v => Classical.choose_spec (hex_next v)
  let v₀ : V := Classical.arbitrary V
  let seq : ℕ → V := fun t => next^[t] v₀
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => seq i.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    omega
  have hex_rep : ∃ len : ℕ, 1 ≤ len ∧ ∃ a : ℕ, seq (a + len) = seq a := by
    unfold Function.Injective at hnotinj
    push_neg at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by
        have : i.val + (j.val - i.val) = j.val := by omega
        rw [this]; exact hij.symm⟩
    · exact ⟨i.val - j.val, by omega, j.val, by
        have : j.val + (i.val - j.val) = i.val := by omega
        rw [this]; exact hij⟩
  classical
  let len := Nat.find hex_rep
  have hspec := Nat.find_spec hex_rep
  have hlen1 : 1 ≤ len := hspec.1
  obtain ⟨a, ha⟩ := hspec.2
  refine ⟨len, hlen1, fun i => seq (a + i.val), ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hlt_len : j.val - i.val < len := by omega
      have hbad := Nat.find_min hex_rep hlt_len
      exact hbad ⟨by omega, a + i.val, by
        have : a + i.val + (j.val - i.val) = a + j.val := by omega
        rw [this]; exact hij.symm⟩
    · have hlt_len : i.val - j.val < len := by omega
      have hbad := Nat.find_min hex_rep hlt_len
      exact hbad ⟨by omega, a + j.val, by
        have : a + j.val + (i.val - j.val) = a + i.val := by omega
        rw [this]; exact hij⟩
  · intro i
    have hrot := finRotate_val hlen1 i
    by_cases hlast : i.val + 1 < len
    · have hval : (finRotate len i).val = i.val + 1 := by
        rw [hrot, Nat.mod_eq_of_lt hlast]
      dsimp only
      rw [hval, ← Nat.add_assoc]
      change G.Adj (next^[a + i.val] v₀) (next^[a + i.val + 1] v₀)
      rw [Function.iterate_succ_apply']
      exact hnext _
    · have heq_len : i.val + 1 = len := by omega
      have hval : (finRotate len i).val = 0 := by
        rw [hrot, heq_len, Nat.mod_self]
      dsimp only
      rw [hval, Nat.add_zero, ← ha]
      change G.Adj (next^[a + i.val] v₀) (next^[a + len] v₀)
      have htgt : next^[a + i.val + 1] v₀ = next^[a + len] v₀ := by congr 1; omega
      rw [← htgt, Function.iterate_succ_apply']
      exact hnext _

private def IsDirPathIn {V : Type} (G : Digraph V) (R : Finset V) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ p : Fin m → V, Function.Injective p ∧ (∀ i, p i ∈ R) ∧
    ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

private lemma cycle_of_path_segment {V : Type} (G : Digraph V) {m : ℕ}
    (p : Fin m → V) (hinj : Function.Injective p)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
    (a b : ℕ) (hab : a < b) (hbm : b < m)
    (hclose : G.Adj (p ⟨b, hbm⟩) (p ⟨a, by omega⟩)) :
    HasDirectedCycleOfLength G (b - a + 1) := by
  refine ⟨fun i => p ⟨a + i.val, by omega⟩, ?_, ?_⟩
  · intro i j hij
    have h := hinj hij
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i
    have hrot := finRotate_val (k := b - a + 1) (by omega) i
    by_cases hlast : i.val + 1 < b - a + 1
    · have hval : (finRotate (b - a + 1) i).val = i.val + 1 := by
        rw [hrot, Nat.mod_eq_of_lt hlast]
      have harg : (⟨a + (finRotate (b - a + 1) i).val, by omega⟩ : Fin m) =
          ⟨a + i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only
      rw [harg]
      exact hstep (a + i.val) (by omega)
    · have hval : (finRotate (b - a + 1) i).val = 0 := by
        have : i.val + 1 = b - a + 1 := by omega
        rw [hrot, this, Nat.mod_self]
      have harg1 : (⟨a + i.val, by omega⟩ : Fin m) = ⟨b, hbm⟩ := Fin.ext (by dsimp; omega)
      have harg2 : (⟨a + (finRotate (b - a + 1) i).val, by omega⟩ : Fin m) = ⟨a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rw [harg1, harg2]
      exact hclose

private lemma cycle_bypass {V : Type} (G : Digraph V) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m)
    (C : Fin k → V) (hCinj : Function.Injective C)
    (hCadj : ∀ i : Fin k, G.Adj (C i) (C (finRotate k i)))
    (p : Fin m → V) (hpinj : Function.Injective p)
    (hpdisj : ∀ j : Fin m, p j ∉ Set.range C)
    (hpstep : ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
    (a : Fin k) (hin : G.Adj (C a) (p ⟨0, by omega⟩))
    (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hout : G.Adj (p ⟨m - 1, by omega⟩) (C ((finRotate k)^[s] a))) :
    ∃ L : ℕ, k < L ∧ HasDirectedCycleOfLength G L := by
  let s' := (s - 1) % k + 1
  have hs'1 : 1 ≤ s' := by omega
  have hs'k : s' ≤ k := by
    have := Nat.mod_lt (s - 1) (by omega : 0 < k); omega
  have hs'm : s' ≤ m := by
    have := Nat.mod_le (s - 1) k; omega
  have hrot_eq : (finRotate k)^[s'] a = (finRotate k)^[s] a := by
    apply Fin.ext
    rw [finRotate_iterate_val hk, finRotate_iterate_val hk]
    dsimp only [s']
    have h1 : (a.val + ((s - 1) % k + 1)) % k = (a.val + 1 + (s - 1) % k) % k := by
      congr 1; omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  let seg := k - s' + 1
  let L := seg + m
  have hL_gt : k < L := by omega
  let c : Fin L → V := fun i =>
    if hi : i.val < seg then C ((finRotate k)^[s' + i.val] a)
    else p ⟨i.val - seg, by omega⟩
  refine ⟨L, hL_gt, c, ?_, ?_⟩
  · intro i j hij
    dsimp only [c] at hij
    by_cases hi : i.val < seg <;> by_cases hj : j.val < seg
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hrot := hCinj hij
      have hv := congrArg Fin.val hrot
      rw [finRotate_iterate_val hk, finRotate_iterate_val hk] at hv
      have hsub : i.val = j.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiff : j.val - i.val < k := by omega
          have h0 : (j.val - i.val) % k = 0 := by
            have hmod : (a.val + (s' + i.val) + (j.val - i.val)) % k = (a.val + (s' + i.val)) % k := by
              have : a.val + (s' + i.val) + (j.val - i.val) = a.val + (s' + j.val) := by omega
              rw [this]; exact hv.symm
            have hsub0 : ∀ x d : ℕ, 0 < k → d < k → (x + d) % k = x % k → d = 0 := by
              intro x d hkpos hdk hxm
              have h1 := Nat.add_mod x d k
              rw [hxm, Nat.mod_eq_of_lt hdk] at h1
              have hlt1 : x % k < k := Nat.mod_lt x hkpos
              by_cases hsum : x % k + d < k
              · rw [Nat.mod_eq_of_lt hsum] at h1; omega
              · have hsub1 : (x % k + d) % k = x % k + d - k := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hsub1] at h1; omega
            have := hsub0 (a.val + (s' + i.val)) (j.val - i.val) (by omega) hdiff hmod
            omega
          rw [Nat.mod_eq_of_lt hdiff] at h0; omega
        · have hdiff : i.val - j.val < k := by omega
          have hsub0 : ∀ x d : ℕ, 0 < k → d < k → (x + d) % k = x % k → d = 0 := by
            intro x d hkpos hdk hxm
            have h1 := Nat.add_mod x d k
            rw [hxm, Nat.mod_eq_of_lt hdk] at h1
            have hlt1 : x % k < k := Nat.mod_lt x hkpos
            by_cases hsum : x % k + d < k
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · have hsub1 : (x % k + d) % k = x % k + d - k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub1] at h1; omega
          have hmod : (a.val + (s' + j.val) + (i.val - j.val)) % k = (a.val + (s' + j.val)) % k := by
            have : a.val + (s' + j.val) + (i.val - j.val) = a.val + (s' + i.val) := by omega
            rw [this]; exact hv
          have := hsub0 (a.val + (s' + j.val)) (i.val - j.val) (by omega) hdiff hmod
          omega
      exact Fin.ext hsub
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd ⟨(finRotate k)^[s' + i.val] a, hij⟩ (hpdisj ⟨j.val - seg, by omega⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd ⟨(finRotate k)^[s' + j.val] a, hij.symm⟩ (hpdisj ⟨i.val - seg, by omega⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h := hpinj hij
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i
    have hrot := finRotate_val (k := L) (by omega) i
    by_cases h1 : i.val + 1 < seg
    · have hi : i.val < seg := by omega
      have hval : (finRotate L i).val = i.val + 1 := by
        rw [hrot, Nat.mod_eq_of_lt (by omega)]
      have hi' : (finRotate L i).val < seg := by omega
      dsimp only [c]
      rw [dif_pos hi, dif_pos hi', hval]
      have hstep_rot : (finRotate k)^[s' + (i.val + 1)] a =
          finRotate k ((finRotate k)^[s' + i.val] a) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [hstep_rot]
      exact hCadj _
    · by_cases h2 : i.val + 1 = seg
      · have hi : i.val < seg := by omega
        have hval : (finRotate L i).val = seg := by
          rw [hrot, h2, Nat.mod_eq_of_lt (by omega)]
        have hi' : ¬ (finRotate L i).val < seg := by omega
        dsimp only [c]
        simp only [hi, hi', ↓reduceDIte]
        have hCa : (finRotate k)^[s' + i.val] a = a := by
          apply Fin.ext
          rw [finRotate_iterate_val hk]
          have : s' + i.val = k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        have hp0 : (⟨(finRotate L i).val - seg, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hCa, hp0]
        exact hin
      · by_cases h3 : i.val + 1 < L
        · have hi : ¬ i.val < seg := by omega
          have hval : (finRotate L i).val = i.val + 1 := by
            rw [hrot, Nat.mod_eq_of_lt h3]
          have hi' : ¬ (finRotate L i).val < seg := by omega
          dsimp only [c]
          simp only [hi, hi', ↓reduceDIte]
          have harg : (⟨(finRotate L i).val - seg, by omega⟩ : Fin m) =
              ⟨(i.val - seg) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [harg]
          exact hpstep (i.val - seg) (by omega)
        · have hi : ¬ i.val < seg := by omega
          have heqL : i.val + 1 = L := by omega
          have hval : (finRotate L i).val = 0 := by
            rw [hrot, heqL, Nat.mod_self]
          have hi' : (finRotate L i).val < seg := by omega
          dsimp only [c]
          simp only [hi, hi', ↓reduceDIte, hval, Nat.add_zero]
          have hpm : (⟨i.val - seg, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hpm, hrot_eq]
          exact hout

/-- Every oriented graph on `2d + 2` vertices (`d ≥ 1`) with `indeg, outdeg ≥ d` has a
directed cycle of length at least `2d + 1`. -/
theorem long_cycle_2d2
    (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 1 ≤ d) (hori : IsOriented G)
    (hdeg : ∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v)
    (hcard : Fintype.card V = 2 * d + 2) :
    ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k := by
  haveI : DecidableEq V := Classical.decEq V
  have hout1 : ∀ v, 1 ≤ outdegree G v := fun v => le_trans hd (hdeg v).2
  obtain ⟨k0, hk0_pos, hk0_cyc⟩ := exists_directed_cycle G hout1
  letI : DecidablePred (fun k => 1 ≤ k ∧ HasDirectedCycleOfLength G k) := Classical.decPred _
  let cycSet := (Finset.range (Fintype.card V + 1)).filter
    (fun k => 1 ≤ k ∧ HasDirectedCycleOfLength G k)
  have hcyc_ne : cycSet.Nonempty := by
    refine ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk0_pos, hk0_cyc⟩⟩
    obtain ⟨c0, hc0_inj, _⟩ := hk0_cyc
    have hle := Fintype.card_le_of_injective c0 hc0_inj
    rw [Fintype.card_fin] at hle; omega
  let k := cycSet.max' hcyc_ne
  have hk_mem := Finset.max'_mem cycSet hcyc_ne
  have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk_mem).2.1
  have hk_cyc : HasDirectedCycleOfLength G k := (Finset.mem_filter.mp hk_mem).2.2
  have hk_max : ∀ k', 1 ≤ k' → HasDirectedCycleOfLength G k' → k' ≤ k := by
    intro k' hk'1 hk'c
    refine Finset.le_max' cycSet k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk'1, hk'c⟩)
    obtain ⟨c', hc'_inj, _⟩ := hk'c
    have hle := Fintype.card_le_of_injective c' hc'_inj
    rw [Fintype.card_fin] at hle; omega
  by_cases hdone : 2 * d + 1 ≤ k
  · exact ⟨k, hdone, hk_cyc⟩
  exfalso
  have hk_le : k ≤ 2 * d := by omega
  obtain ⟨C, hCinj, hCadj⟩ := hk_cyc
  letI : DecidablePred (fun v : V => v ∈ Set.range C) := Classical.decPred _
  let R : Finset V := Finset.univ.filter (fun v => v ∉ Set.range C)
  have hR_card : R.card = Fintype.card V - k := by
    have himg : Finset.univ.image C = Finset.univ.filter (fun v => v ∈ Set.range C) := by
      ext v; simp [Set.mem_range]
    have h1 := card_filter_split (Finset.univ : Finset V) (fun v => v ∈ Set.range C)
    rw [← himg, Finset.card_image_of_injective _ hCinj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin] at h1
    have hReq : R.card = (Finset.univ.filter (fun v => v ∉ Set.range C)).card := by
      congr 1
    rw [hReq]; omega
  have hR_ge2 : 2 ≤ R.card := by omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  letI : DecidablePred (IsDirPathIn G R) := Classical.decPred _
  let pathSet := (Finset.range (R.card + 1)).filter (IsDirPathIn G R)
  have hpath_ne : pathSet.Nonempty := by
    obtain ⟨r0, hr0⟩ := hR_ne
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_refl 1,
      fun _ => r0, fun i j _ => Subsingleton.elim i j, fun _ => hr0, fun i hi => by omega⟩⟩
  let m := pathSet.max' hpath_ne
  have hm_mem := Finset.max'_mem pathSet hpath_ne
  have hm_spec : IsDirPathIn G R m := (Finset.mem_filter.mp hm_mem).2
  have hm1 : 1 ≤ m := hm_spec.1
  obtain ⟨p, hpinj, hpR, hpstep⟩ := hm_spec.2
  have hm_le_R : m ≤ R.card := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hkm_le : k + m ≤ 2 * d + 2 := by omega
  have hm_max : ¬ IsDirPathIn G R (m + 1) := by
    intro hmp1
    have hleR : m + 1 ≤ R.card := by
      obtain ⟨_, p', hp'inj, hp'R, _⟩ := hmp1
      have hsub : Finset.univ.image p' ⊆ R := by
        intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hp'R i
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hp'inj, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hle := Finset.le_max' pathSet (m + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmp1⟩)
    omega
  have hpdisj : ∀ j : Fin m, p j ∉ Set.range C := fun j => (Finset.mem_filter.mp (hpR j)).2
  let x₁ := p ⟨0, by omega⟩
  let xₘ := p ⟨m - 1, by omega⟩
  have hno_ext_left : ∀ z ∈ R, G.Adj z x₁ → z ∈ Set.range p := by
    intro z hzR hzx
    by_contra hnot
    apply hm_max
    refine ⟨by omega, fun i => if hi : i.val = 0 then z else p ⟨i.val - 1, by omega⟩, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd ⟨⟨j.val - 1, by omega⟩, hij.symm⟩ hnot
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd ⟨⟨i.val - 1, by omega⟩, hij⟩ hnot
      · simp only [hi, hj, ↓reduceDIte] at hij
        have h := hpinj hij
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]; exact hzR
      · simp only [hi, ↓reduceDIte]; exact hpR _
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        exact hzx
      · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have harg : (⟨i, by omega⟩ : Fin m) = ⟨(i - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [harg]
        exact hpstep (i - 1) (by omega)
  have hno_ext_right : ∀ z ∈ R, G.Adj xₘ z → z ∈ Set.range p := by
    intro z hzR hxz
    by_contra hnot
    apply hm_max
    refine ⟨by omega, fun i => if hi : i.val < m then p ⟨i.val, hi⟩ else z, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte] at hij
        have h := hpinj hij
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd ⟨⟨i.val, hi⟩, hij⟩ hnot
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hnot
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]; exact hpR _
      · simp only [hi, ↓reduceDIte]; exact hzR
    · intro i hi
      by_cases hil : i + 1 < m
      · have hil0 : i < m := by omega
        simp only [hil0, hil, ↓reduceDIte]
        exact hpstep i hil
      · have hil0 : i < m := by omega
        simp only [hil0, hil, ↓reduceDIte]
        have harg : (⟨i, hil0⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [harg]
        exact hxz
  let I : Finset (Fin k) := Finset.univ.filter (fun i => G.Adj (C i) x₁)
  let O : Finset (Fin k) := Finset.univ.filter (fun i => G.Adj xₘ (C i))
  let InR : Finset (Fin m) := Finset.univ.filter (fun i => G.Adj (p i) x₁)
  let OutR : Finset (Fin m) := Finset.univ.filter (fun i => G.Adj xₘ (p i))
  have hI_sum : I.card + InR.card = indegree G x₁ := by
    unfold indegree
    let N := Finset.univ.filter (fun w => G.Adj w x₁)
    have hsplit := card_filter_split N (fun w => w ∈ Set.range C)
    have h1 : (N.filter (fun w => w ∈ Set.range C)).card = I.card := by
      refine (Finset.card_bij (fun i _ => C i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [I, N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact hCinj h
      · intro w hw
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hadj, i, rfl⟩ := hw
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have h2 : (N.filter (fun w => w ∉ Set.range C)).card = InR.card := by
      refine (Finset.card_bij (fun i _ => p i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [InR, N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, hpdisj i⟩
      · intro i₁ _ i₂ _ h; exact hpinj h
      · intro w hw
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
        obtain ⟨i, rfl⟩ := hno_ext_left w hwR hw.1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩
    change I.card + InR.card = N.card
    omega
  have hO_sum : O.card + OutR.card = outdegree G xₘ := by
    unfold outdegree
    let N := Finset.univ.filter (fun w => G.Adj xₘ w)
    have hsplit := card_filter_split N (fun w => w ∈ Set.range C)
    have h1 : (N.filter (fun w => w ∈ Set.range C)).card = O.card := by
      refine (Finset.card_bij (fun i _ => C i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [O, N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact hCinj h
      · intro w hw
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hadj, i, rfl⟩ := hw
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have h2 : (N.filter (fun w => w ∉ Set.range C)).card = OutR.card := by
      refine (Finset.card_bij (fun i _ => p i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [OutR, N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, hpdisj i⟩
      · intro i₁ _ i₂ _ h; exact hpinj h
      · intro w hw
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
        obtain ⟨i, rfl⟩ := hno_ext_right w hwR hw.1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩
    change O.card + OutR.card = N.card
    omega
  have hInR_ge2 : ∀ i ∈ InR, 2 ≤ i.val := by
    intro i hi
    have hadj : G.Adj (p i) x₁ := (Finset.mem_filter.mp hi).2
    by_contra hlt
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    rcases h01 with h0 | h1
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0] at hadj; exact hori _ _ hadj hadj
    · have h1m : 0 + 1 < m := by omega
      have h01_adj : G.Adj x₁ (p ⟨1, h1m⟩) := hpstep 0 h1m
      have hi1 : i = ⟨1, h1m⟩ := Fin.ext h1
      rw [hi1] at hadj; exact hori _ _ h01_adj hadj
  have hOutR_le : ∀ i ∈ OutR, i.val + 2 < m := by
    intro i hi
    have hadj : G.Adj xₘ (p i) := (Finset.mem_filter.mp hi).2
    by_contra hge
    by_cases h1 : i.val = m - 1
    · have hi1 : i = ⟨m - 1, by omega⟩ := Fin.ext h1
      rw [hi1] at hadj; exact hori _ _ hadj hadj
    · have h2 : i.val = m - 2 := by omega
      have hm2 : (m - 2) + 1 < m := by omega
      have hstep_last : G.Adj (p ⟨m - 2, by omega⟩) xₘ := by
        have := hpstep (m - 2) hm2
        have harg : (⟨(m - 2) + 1, hm2⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [harg] at this
      have hi2 : i = ⟨m - 2, by omega⟩ := Fin.ext h2
      rw [hi2] at hadj; exact hori _ _ hstep_last hadj
  have hInR_bound : InR.card ≤ m - 2 := by
    have hsub : InR.image Fin.val ⊆ Finset.Ico 2 m := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨hInR_ge2 i hi, i.isLt⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
    exact hc
  have hOutR_bound : OutR.card ≤ m - 2 := by
    have hsub : OutR.image Fin.val ⊆ Finset.range (m - 2) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have := hOutR_le i hi
      exact Finset.mem_range.mpr (by omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc
    exact hc
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    have hInR_ge : d ≤ InR.card := by
      have := (hdeg x₁).1; rw [hI_empty, Finset.card_empty] at hI_sum; omega
    have hInR_ne : InR.Nonempty := Finset.card_pos.mp (by omega)
    let j := InR.max' hInR_ne
    have hj_mem : j ∈ InR := Finset.max'_mem InR hInR_ne
    have hj2 : 2 ≤ j.val := hInR_ge2 j hj_mem
    have hsub : InR.image Fin.val ⊆ Finset.Icc 2 j.val := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨hInR_ge2 i hi, Finset.le_max' InR i hi⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hc
    have hcyc_j := cycle_of_path_segment G p hpinj hpstep 0 j.val (by omega) j.isLt
      (Finset.mem_filter.mp hj_mem).2
    have hkj : j.val + 1 ≤ k := hk_max (j.val - 0 + 1) (by omega) hcyc_j
    omega
  have hO_ne : O.Nonempty := by
    by_contra hO_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hO_empty
    have hOutR_ge : d ≤ OutR.card := by
      have := (hdeg xₘ).2; rw [hO_empty, Finset.card_empty] at hO_sum; omega
    have hOutR_ne : OutR.Nonempty := Finset.card_pos.mp (by omega)
    let j := OutR.min' hOutR_ne
    have hj_mem : j ∈ OutR := Finset.min'_mem OutR hOutR_ne
    have hj_lt : j.val + 2 < m := hOutR_le j hj_mem
    have hsub : OutR.image Fin.val ⊆ Finset.Ico j.val (m - 2) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le OutR i hi, by have := hOutR_le i hi; omega⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
    have hcyc_j := cycle_of_path_segment G p hpinj hpstep j.val (m - 1) (by omega) (by omega)
      (Finset.mem_filter.mp hj_mem).2
    have hkj : m - j.val ≤ k := by
      have := hk_max ((m - 1) - j.val + 1) (by omega) hcyc_j; omega
    omega
  -- No bypass from I to O at shifts 1..m
  have hno_bypass : ∀ a ∈ I, ∀ s : ℕ, 1 ≤ s → s ≤ m → (finRotate k)^[s] a ∉ O := by
    intro a ha s hs1 hsm hb
    obtain ⟨L, hLk, hLcyc⟩ := cycle_bypass G hk1 hm1 C hCinj hCadj p hpinj hpdisj hpstep
      a (Finset.mem_filter.mp ha).2 s hs1 hsm (Finset.mem_filter.mp hb).2
    have hle := hk_max L (by omega) hLcyc
    omega
  by_cases hm2 : 2 ≤ m
  · let S0 := I.image (finRotate k)
    have hS0_ne : S0.Nonempty := hI_ne.image _
    have hS0_card : S0.card = I.card := Finset.card_image_of_injective _ (finRotate k).injective
    let E := expandRot S0 (m - 1)
    have hdisj_EO : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro x hxE hxO
      obtain ⟨y, hyS0, t, ht, rfl⟩ := (mem_expandRot S0 (m - 1) x).mp hxE
      obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hyS0
      have hiter : (finRotate k)^[t] (finRotate k a) = (finRotate k)^[t + 1] a :=
        (Function.iterate_succ_apply (finRotate k) t a).symm
      rw [hiter] at hxO
      exact hno_bypass a haI (t + 1) (by omega) (by omega) hxO
    have hE_nu : E ≠ Finset.univ := by
      intro heq
      obtain ⟨b, hbO⟩ := hO_ne
      exact Finset.disjoint_left.mp hdisj_EO (heq ▸ Finset.mem_univ b) hbO
    have hE_ge : I.card + (m - 1) ≤ E.card := by
      rw [← hS0_card]
      exact card_expandRot_ge hk1 S0 hS0_ne (m - 1) hE_nu
    have hEO_le : E.card + O.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj_EO]
      calc (E ∪ O).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    have hI_ge : d ≤ I.card + (m - 2) := by have := (hdeg x₁).1; omega
    have hO_ge : d ≤ O.card + (m - 2) := by have := (hdeg xₘ).2; omega
    omega
  · have hm_eq1 : m = 1 := by omega
    have hInR0 : InR.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hadj
      have harg : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [harg] at hadj; exact hori _ _ hadj hadj
    have hOutR0 : OutR.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hadj
      have harg : i = ⟨m - 1, by omega⟩ := Fin.ext (by omega)
      rw [harg] at hadj; exact hori _ _ hadj hadj
    have hInR_le : InR.card ≤ m := by
      calc InR.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hOutR_le : OutR.card ≤ m := by
      calc OutR.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hI_ge : d ≤ I.card := by have := (hdeg x₁).1; omega
    have hO_ge : d ≤ O.card := by have := (hdeg xₘ).2; omega
    have hxm_eq : xₘ = x₁ := by
      dsimp only [xₘ, x₁]
      congr 1; exact Fin.ext (by omega)
    have hdisj_IO : Disjoint I O := by
      rw [Finset.disjoint_left]
      intro i hiI hiO
      have h1 : G.Adj (C i) x₁ := (Finset.mem_filter.mp hiI).2
      have h2 : G.Adj x₁ (C i) := hxm_eq ▸ (Finset.mem_filter.mp hiO).2
      exact hori _ _ h1 h2
    have hIO_le : I.card + O.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj_IO]
      calc (I ∪ O).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    have hI_eq_d : I.card = d := by omega
    have hO_eq_d : O.card = d := by omega
    have hk_eq_2d : k = 2 * d := by omega
    have hIO_univ : I ∪ O = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj_IO, Fintype.card_fin]; omega
    have hI_cl : ∀ i ∈ I, finRotate k i ∈ I := by
      intro i hi
      have hnotO : finRotate k i ∉ O := by
        simpa using hno_bypass i hi 1 (le_refl 1) (by omega)
      have hmem : finRotate k i ∈ I ∪ O := hIO_univ ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hmem).resolve_right hnotO
    have hI_univ : I = Finset.univ := finRotate_closed_univ hk1 I hI_ne hI_cl
    have hI_k : I.card = k := by rw [hI_univ, Finset.card_univ, Fintype.card_fin]
    omega

end OpgLongDirCycle

theorem OMA.solution :
    OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H2_R1.H2 := by
  intro V _ _ G _ d _ hd hori _ hdeg hcard
  exact OpgLongDirCycle.long_cycle_2d2 V G d hd hori hdeg hcard
