import OMAReductions.R_every_real_k_below_random_R1
import Mathlib

-- Step every-real-k-below-random.R1.H2: hypothesis H2 of reduction every-real-k-below-random.R1
-- Credit: @chrisneeley

open OMA.S_every_real_k_below_random
open scoped Classical ENNReal

private lemma prefix_or_prefix_of_prefix {α : Type*} {p q w : List α}
    (hp : p <+: w) (hq : q <+: w) : p <+: q ∨ q <+: p := by
  obtain ⟨r1, rfl⟩ := hp
  obtain ⟨r2, hr2⟩ := hq
  rcases le_total p.length q.length with hle | hle
  · left
    have htake : (p ++ r1).take q.length = q := by
      rw [← hr2, List.take_left]
    rw [List.take_append] at htake
    refine ⟨r1.take (q.length - p.length), ?_⟩
    rw [List.take_of_length_le hle] at htake
    exact htake
  · right
    have htake : (q ++ r2).take p.length = p := by
      rw [hr2, List.take_left]
    rw [List.take_append] at htake
    refine ⟨r2.take (p.length - q.length), ?_⟩
    rw [List.take_of_length_le hle] at htake
    exact htake

private lemma kraft_finset (S : Finset (List Bool))
    (hpf : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, (2 : ℝ≥0∞)⁻¹ ^ p.length ≤ 1 := by
  let N : ℕ := S.sup List.length
  have hleN : ∀ p ∈ S, p.length ≤ N := fun p hp => Finset.le_sup (f := List.length) hp
  let ext (p : List Bool) : Finset (List Bool) :=
    Finset.univ.image (fun f : Fin (N - p.length) → Bool => p ++ List.ofFn f)
  have hcard_ext : ∀ p ∈ S, (ext p).card = 2 ^ (N - p.length) := by
    intro p _
    rw [Finset.card_image_of_injective]
    · simp
    · intro f g hfg
      have h1 : List.ofFn f = List.ofFn g := List.append_cancel_left hfg
      exact List.ofFn_injective h1
  have hdisj : Set.PairwiseDisjoint (S : Set (List Bool)) ext := by
    intro p hp q hq hpq
    change Disjoint (ext p) (ext q)
    rw [Finset.disjoint_left]
    intro w hwp hwq
    simp only [ext, Finset.mem_image, Finset.mem_univ, true_and] at hwp hwq
    obtain ⟨f, rfl⟩ := hwp
    obtain ⟨g, hg⟩ := hwq
    have hp' : p <+: p ++ List.ofFn f := ⟨List.ofFn f, rfl⟩
    have hq' : q <+: p ++ List.ofFn f := ⟨List.ofFn g, hg⟩
    rcases prefix_or_prefix_of_prefix hp' hq' with h | h
    · exact hpq (hpf p hp q hq h)
    · exact hpq (hpf q hq p hp h).symm
  have hsub : S.biUnion ext ⊆ Finset.univ.image (fun f : Fin N → Bool => List.ofFn f) := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨p, hp, hwp⟩ := hw
    simp only [ext, Finset.mem_image, Finset.mem_univ, true_and] at hwp
    obtain ⟨f, rfl⟩ := hwp
    have hlen : (p ++ List.ofFn f).length = N := by
      simp [Nat.add_sub_of_le (hleN p hp)]
    rw [Finset.mem_image]
    refine ⟨fun i => (p ++ List.ofFn f)[i.1]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp
  have hnat : ∑ p ∈ S, 2 ^ (N - p.length) ≤ 2 ^ N := by
    calc
      ∑ p ∈ S, 2 ^ (N - p.length) = ∑ p ∈ S, (ext p).card :=
        Finset.sum_congr rfl fun p hp => (hcard_ext p hp).symm
      _ = (S.biUnion ext).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.image (fun f : Fin N → Bool => List.ofFn f)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_image_le
      _ = 2 ^ N := by simp
  have hnat_enn : ∑ p ∈ S, (2 : ℝ≥0∞) ^ (N - p.length) ≤ (2 : ℝ≥0∞) ^ N := by
    calc
      ∑ p ∈ S, (2 : ℝ≥0∞) ^ (N - p.length)
          = ((∑ p ∈ S, 2 ^ (N - p.length) : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ((2 ^ N : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hnat
      _ = (2 : ℝ≥0∞) ^ N := by push_cast; rfl
  have hterm : ∀ p ∈ S,
      (2 : ℝ≥0∞)⁻¹ ^ p.length = (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ (N - p.length) := by
    intro p hp
    have hle := hleN p hp
    have hsplit : (2 : ℝ≥0∞)⁻¹ ^ N = (2 : ℝ≥0∞)⁻¹ ^ p.length * (2 : ℝ≥0∞)⁻¹ ^ (N - p.length) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,
      one_pow, mul_one]
  calc
    ∑ p ∈ S, (2 : ℝ≥0∞)⁻¹ ^ p.length
        = ∑ p ∈ S, (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ (N - p.length) :=
      Finset.sum_congr rfl hterm
    _ = (2 : ℝ≥0∞)⁻¹ ^ N * ∑ p ∈ S, (2 : ℝ≥0∞) ^ (N - p.length) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ N := by gcongr
    _ = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]

private lemma initSeg_succ (x : ℕ → Bool) (n : ℕ) :
    initSeg x (n + 1) = initSeg x n ++ [x n] := by
  apply List.ext_getElem
  · simp [initSeg]
  · intro i hi1 hi2
    simp only [initSeg, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · simp
    · have hi : i = n := by simp [initSeg] at hi1; omega
      subst hi
      simp

theorem OMA.solution : OMA.R_every_real_k_below_random_R1.H2 := by
  intro U hU
  have hpf : ∀ p q : List Bool, (U p).Dom → (U q).Dom → p <+: q → p = q := hU.1.2
  let isBad (v : List Bool) : Prop := ∃ p : List Bool, v ∈ U p ∧ p.length < v.length
  let wt (v : List Bool) : ℝ≥0∞ := if isBad v then (2 : ℝ≥0∞)⁻¹ ^ v.length else 0
  let W (u : List Bool) : ℝ≥0∞ := ∑' v : List Bool, if u <+: v then wt v else 0
  have hW_nil : W [] ≤ (2 : ℝ≥0∞)⁻¹ := by
    simp only [W, List.nil_prefix, ite_true]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    let T' := T.filter isBad
    have hsum_eq : ∑ v ∈ T, wt v = ∑ v ∈ T', (2 : ℝ≥0∞)⁻¹ ^ v.length := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    choose prog hprog_mem hprog_lt using fun v (hv : isBad v) => hv
    let pfn (v : List Bool) : List Bool := if hv : isBad v then prog v hv else []
    have hpfn_inj : Set.InjOn pfn (T' : Set (List Bool)) := by
      intro v1 hv1 v2 hv2 heq
      have h1 : isBad v1 := (Finset.mem_filter.mp hv1).2
      have h2 : isBad v2 := (Finset.mem_filter.mp hv2).2
      simp only [pfn, h1, h2, dite_true] at heq
      have hm1 : v1 ∈ U (prog v1 h1) := hprog_mem v1 h1
      have hm2 : v2 ∈ U (prog v1 h1) := heq ▸ hprog_mem v2 h2
      exact Part.mem_unique hm1 hm2
    have hS_pf : ∀ p ∈ T'.image pfn, ∀ q ∈ T'.image pfn, p <+: q → p = q := by
      intro p hp q hq hpq
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hq
      have h1 : isBad v1 := (Finset.mem_filter.mp hv1).2
      have h2 : isBad v2 := (Finset.mem_filter.mp hv2).2
      simp only [pfn, h1, h2, dite_true] at hpq ⊢
      exact hpf _ _ (Part.dom_iff_mem.mpr ⟨v1, hprog_mem v1 h1⟩)
        (Part.dom_iff_mem.mpr ⟨v2, hprog_mem v2 h2⟩) hpq
    have hterm_le : ∀ v ∈ T',
        (2 : ℝ≥0∞)⁻¹ ^ v.length ≤ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ (pfn v).length := by
      intro v hv
      have h1 : isBad v := (Finset.mem_filter.mp hv).2
      simp only [pfn, h1, dite_true]
      have hlt : (prog v h1).length + 1 ≤ v.length := hprog_lt v h1
      calc
        (2 : ℝ≥0∞)⁻¹ ^ v.length ≤ (2 : ℝ≥0∞)⁻¹ ^ ((prog v h1).length + 1) :=
          pow_le_pow_right_of_le_one' (by norm_num) hlt
        _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ (prog v h1).length := by
          rw [pow_succ']
    calc
      ∑ v ∈ T', (2 : ℝ≥0∞)⁻¹ ^ v.length
          ≤ ∑ v ∈ T', (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ (pfn v).length :=
        Finset.sum_le_sum hterm_le
      _ = (2 : ℝ≥0∞)⁻¹ * ∑ v ∈ T', (2 : ℝ≥0∞)⁻¹ ^ (pfn v).length :=
        (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ≥0∞)⁻¹ * ∑ q ∈ T'.image pfn, (2 : ℝ≥0∞)⁻¹ ^ q.length := by
        rw [Finset.sum_image hpfn_inj]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        exact kraft_finset _ hS_pf
      _ = (2 : ℝ≥0∞)⁻¹ := mul_one _
  have hW_split : ∀ u : List Bool, W u = wt u + W (u ++ [false]) + W (u ++ [true]) := by
    intro u
    have hpt : ∀ v : List Bool,
        (if u <+: v then wt v else 0) =
          (if v = u then wt v else 0) +
          (if u ++ [false] <+: v then wt v else 0) +
          (if u ++ [true] <+: v then wt v else 0) := by
      intro v
      by_cases huv : u <+: v
      · obtain ⟨r, rfl⟩ := huv
        cases r with
        | nil =>
          simp only [List.append_nil, List.prefix_refl, ite_true]
          have h1 : ¬ (u ++ [false] <+: u) := fun h => by
            have := h.length_le; simp at this
          have h2 : ¬ (u ++ [true] <+: u) := fun h => by
            have := h.length_le; simp at this
          simp [h1, h2]
        | cons b r' =>
          have hne : u ++ b :: r' ≠ u := fun h => by
            have := congrArg List.length h; simp at this
          cases b
          · have h1 : u ++ [false] <+: u ++ false :: r' := ⟨r', by simp⟩
            have h2 : ¬ (u ++ [true] <+: u ++ false :: r') := by
              rintro ⟨t, ht⟩
              simp [List.append_assoc] at ht
            simp [hne, h1, h2]
          · have h1 : ¬ (u ++ [false] <+: u ++ true :: r') := by
              rintro ⟨t, ht⟩
              simp [List.append_assoc] at ht
            have h2 : u ++ [true] <+: u ++ true :: r' := ⟨r', by simp⟩
            simp [hne, h1, h2]
      · have hne : v ≠ u := fun h => huv (h ▸ List.prefix_refl u)
        have h1 : ¬ (u ++ [false] <+: v) := fun h => huv ((List.prefix_append u [false]).trans h)
        have h2 : ¬ (u ++ [true] <+: v) := fun h => huv ((List.prefix_append u [true]).trans h)
        simp [huv, hne, h1, h2]
    calc
      W u = ∑' v : List Bool, ((if v = u then wt v else 0) +
              (if u ++ [false] <+: v then wt v else 0) +
              (if u ++ [true] <+: v then wt v else 0)) := tsum_congr hpt
      _ = (∑' v : List Bool, if v = u then wt v else 0) +
          (∑' v : List Bool, if u ++ [false] <+: v then wt v else 0) +
          (∑' v : List Bool, if u ++ [true] <+: v then wt v else 0) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
      _ = wt u + W (u ++ [false]) + W (u ++ [true]) := by
        rw [tsum_ite_eq]
  have hstep : ∀ u : List Bool, W u < (2 : ℝ≥0∞)⁻¹ ^ u.length →
      ∃ b : Bool, W (u ++ [b]) < (2 : ℝ≥0∞)⁻¹ ^ (u.length + 1) := by
    intro u hWu
    by_contra! hall
    have hfalse := hall false
    have htrue := hall true
    have hsum : (2 : ℝ≥0∞)⁻¹ ^ u.length ≤ W (u ++ [false]) + W (u ++ [true]) := by
      calc
        (2 : ℝ≥0∞)⁻¹ ^ u.length
            = (2 : ℝ≥0∞)⁻¹ ^ (u.length + 1) + (2 : ℝ≥0∞)⁻¹ ^ (u.length + 1) := by
          rw [← two_mul, pow_succ', ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
        _ ≤ W (u ++ [false]) + W (u ++ [true]) := add_le_add hfalse htrue
    have hle : W (u ++ [false]) + W (u ++ [true]) ≤ W u := by
      rw [hW_split u, add_assoc]
      exact le_add_self
    exact hWu.not_ge (hsum.trans hle)
  let nextBit (u : List Bool) (n : ℕ) (hlen : u.length = n)
      (h : W u < (2 : ℝ≥0∞)⁻¹ ^ n) : Bool :=
    (hstep u (by simpa [hlen] using h)).choose
  have hnext : ∀ u n hlen h, W (u ++ [nextBit u n hlen h]) < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    intro u n hlen h
    dsimp only [nextBit]
    have hb := (hstep u (by simpa [hlen] using h)).choose_spec
    simpa [hlen] using hb
  let seq : ∀ n : ℕ, { u : List Bool // u.length = n ∧ W u < (2 : ℝ≥0∞)⁻¹ ^ n } :=
    Nat.rec
      ⟨[], rfl, lt_of_le_of_lt hW_nil (by norm_num)⟩
      (fun n prev =>
        ⟨prev.1 ++ [nextBit prev.1 n prev.2.1 prev.2.2], by simp [prev.2.1],
          hnext prev.1 n prev.2.1 prev.2.2⟩)
  let y : ℕ → Bool := fun n => nextBit (seq n).1 n (seq n).2.1 (seq n).2.2
  have hinit : ∀ n : ℕ, initSeg y n = (seq n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [initSeg_succ, ih]
  refine ⟨y, 0, fun n => ?_⟩
  simp only [Nat.cast_zero, add_zero, hinit n]
  have hnotbad : ¬ isBad (seq n).1 := by
    intro hbad
    have hwt : wt (seq n).1 = (2 : ℝ≥0∞)⁻¹ ^ n := by
      simp [wt, hbad, (seq n).2.1]
    have hle : wt (seq n).1 ≤ W (seq n).1 := by
      rw [hW_split (seq n).1, add_assoc]
      exact le_self_add
    rw [hwt] at hle
    exact (seq n).2.2.not_ge hle
  unfold K
  refine le_iInf fun p => le_iInf fun hp => ?_
  have hge : (seq n).1.length ≤ p.length := by
    by_contra! hlt
    exact hnotbad ⟨p, hp, hlt⟩
  rw [(seq n).2.1] at hge
  exact_mod_cast hge
