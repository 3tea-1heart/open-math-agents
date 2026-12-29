import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R1_H2_R1

namespace Cub

def bit (g i j : ℕ) : Bool := g.testBit (10 * i + j)
def setb (g i j : ℕ) : ℕ := g ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))
def row (g i : ℕ) : ℕ := (g >>> (10 * i)) % 1024
def pop (x : ℕ) : ℕ :=
  let x := (x &&& 0x155) + ((x >>> 1) &&& 0x155)
  let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33) + (x >>> 8)
  (x &&& 0xf) + (x >>> 4)
def deg (g i : ℕ) : ℕ := pop (row g i)


def pms (g n : ℕ) : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => []
  | fuel + 1, i, u =>
    if i = n then [[]]
    else if u.testBit i then pms g n fuel (i + 1) u
    else ((List.range' (i + 1) (n - (i + 1))).filter fun j => bit g i j && !u.testBit j).flatMap fun j =>
      (pms g n fuel (i + 1) (u ||| (1 <<< i) ||| (1 <<< j))).map fun m => (i, j) :: m

def sh (m m' : List (ℕ × ℕ)) : ℕ := (m.filter fun e => m'.contains e).length

def leaf (g n : ℕ) : Bool :=
  let P := pms g n (n + 1) 0 0
  P.all fun m => P.any fun m' => decide (sh m m' ≤ 1)

-- subsets of a list
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => let s := subs xs; s ++ s.map (x :: ·)

def addAll (g i : ℕ) (l : List ℕ) : ℕ := l.foldl (fun g j => setb g i j) g

def go (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, nxt, g =>
    if i = n then (if nxt = n then leaf g n else true)
    else if nxt ≤ i then true
    else
      let need := 3 - deg g i
      let old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
      (subs old).all fun c =>
        if c.length ≤ need && nxt + (need - c.length) ≤ n then
          let nw := need - c.length
          go n fuel (i + 1) (nxt + nw) (addAll g i (c ++ List.range' nxt nw))
        else true

def init : ℕ := setb (setb (setb 0 0 1) 0 2) 0 3
def all (n : ℕ) : Bool := go n (n + 1) 1 4 init


lemma mem_subs {l c : List ℕ} (h : c.Sublist l) : c ∈ subs l := by
  induction h with
  | slnil => simp [subs]
  | cons x _ ih => simp [subs, ih]
  | cons_cons x _ ih => simp [subs, ih]

lemma testBit_setb (g i j x y : ℕ) (hj : j < 10) (hi : i < 10) (hy : y < 10) :
    bit (setb g i j) x y = (bit g x y || decide (x = i ∧ y = j) || decide (x = j ∧ y = i)) := by
  simp only [bit, setb, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have h1 : decide (10 * i + j = 10 * x + y) = decide (x = i ∧ y = j) := by
    rw [decide_eq_decide]; omega
  have h2 : decide (10 * j + i = 10 * x + y) = decide (x = j ∧ y = i) := by
    rw [decide_eq_decide]; omega
  rw [h1, h2]

lemma row_testBit (g i j : ℕ) (hj : j < 10) : (row g i).testBit j = bit g i j := by
  simp only [row, bit]
  rw [show (1024:ℕ) = 2^10 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

lemma pop_eq : ∀ x < 1024, pop x = (List.range 10).countP (fun j => x.testBit j) := by decide +kernel

lemma deg_eq (g i : ℕ) : deg g i = ((Finset.range 10).filter fun j => bit g i j).card := by
  simp only [deg]
  rw [pop_eq (row g i) (Nat.mod_lt _ (by omega))]
  rw [List.countP_eq_length_filter]
  have : ((Finset.range 10).filter fun j => bit g i j) = ((List.range 10).filter fun j => (row g i).testBit j).toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor <;> rintro ⟨h1,h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [row_testBit _ _ _ h1]
    · rwa [row_testBit _ _ _ h1] at h2
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

lemma addAll_bit (i : ℕ) (hi : i < 10) : ∀ (l : List ℕ) (g x y : ℕ), (∀ j ∈ l, j < 10) → y < 10 →
    bit (addAll g i l) x y = (bit g x y || decide (x = i ∧ y ∈ l) || decide (y = i ∧ x ∈ l)) := by
  intro l
  induction l with
  | nil => intro g x y _ _; simp [addAll]
  | cons j l ih =>
    intro g x y hl hy
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih _ x y (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hy,
      testBit_setb g i j x y (hl j (by simp)) hi hy]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

structure Canon (n G0 : ℕ) : Prop where
  hn : n ≤ 10
  hn6 : 4 ≤ n
  sym : ∀ x y, x < 10 → y < 10 → bit G0 x y = bit G0 y x
  out : ∀ x y, x < 10 → y < 10 → bit G0 x y → x < n ∧ y < n ∧ x ≠ y
  deg3 : ∀ x, x < n → deg G0 x = 3
  e01 : bit G0 0 1
  e02 : bit G0 0 2
  e03 : bit G0 0 3
  par : ∀ v, 4 ≤ v → v < n → ∃ p, p < v ∧ bit G0 p v
  mono : ∀ u v p, 4 ≤ u → u < v → v < n → p < 10 → bit G0 p v → ∃ q, q ≤ p ∧ bit G0 q u

lemma init_bit (x y : ℕ) (hy : y < 10) : bit init x y = decide
    ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3))) := by
  simp only [init]
  rw [testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy,
    testBit_setb _ _ _ _ _ (by omega) (by omega) hy]
  apply Bool.eq_iff_iff.mpr
  simp only [bit, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  omega

def Inv (n G0 i nxt g : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ 4 ≤ nxt ∧ nxt ≤ n ∧
  (∀ v, 4 ≤ v → v < n → (v < nxt ↔ ∃ p, p < i ∧ bit G0 p v)) ∧
  ∀ x y, x < 10 → y < 10 → bit g x y = (bit init x y || (bit G0 x y && decide (x < i ∨ y < i)))

lemma inv_sub {n G0 i nxt g : ℕ} (C : Canon n G0) (I : Inv n G0 i nxt g) {x y : ℕ}
    (hx : x < 10) (hy : y < 10) (h : bit g x y) : bit G0 x y := by
  rw [I.2.2.2.2.2 x y hx hy] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [init_bit x y hy] at h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    exacts [C.e01, C.e02, C.e03, (C.sym 0 1 (by omega) (by omega)) ▸ C.e01,
      (C.sym 0 2 (by omega) (by omega)) ▸ C.e02, (C.sym 0 3 (by omega) (by omega)) ▸ C.e03]
  · exact h.1

lemma deg_le {g h x : ℕ} (H : ∀ y, y < 10 → bit g x y → bit h x y) : deg g x ≤ deg h x := by
  rw [deg_eq, deg_eq]
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
  exact ⟨hy.1, H y hy.1 hy.2⟩

lemma go_spec {n G0 : ℕ} (C : Canon n G0) : ∀ fuel i nxt g, Inv n G0 i nxt g → go n fuel i nxt g = true →
    ∃ g', (∀ x y, x < 10 → y < 10 → bit g' x y = bit G0 x y) ∧ leaf g' n = true := by
  intro fuel
  induction fuel with
  | zero => intro i nxt g _ h; simp [go] at h
  | succ fuel ih =>
    intro i nxt g I h
    have hn := C.hn
    have hn6 := C.hn6
    obtain ⟨hi1, hin, hx4, hxn, hfr, hg⟩ := id I
    unfold go at h
    by_cases hi : i = n
    · subst hi
      have hnx : nxt = i := by
        by_contra hne
        have := (hfr nxt hx4 (by omega)).mpr (by
          obtain ⟨p, hp, hb⟩ := C.par nxt hx4 (by omega); exact ⟨p, by omega, hb⟩)
        omega
      rw [if_pos rfl, if_pos hnx] at h
      refine ⟨g, fun x y hx hy => ?_, h⟩
      apply Bool.eq_iff_iff.mpr
      refine ⟨inv_sub C I hx hy, fun hb => ?_⟩
      rw [hg x y hx hy]
      have := C.out x y hx hy hb
      simp [hb, this.1]
    rw [if_neg hi] at h
    have hlt : i < nxt := by
      by_contra hle
      have : ∃ p, p < i ∧ bit G0 p i := C.par i (by omega) (by omega)
      have := (hfr i (by omega) (by omega)).mp
      have := (hfr i (by omega) (by omega)).mpr ‹_›
      omega
    rw [if_neg (by omega)] at h
    simp only at h
    set need := 3 - deg g i
    set old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
    set c := old.filter fun j => bit G0 i j
    -- new frontier
    have hnew : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ ∀ u, nxt ≤ u → u ≤ v → bit G0 i u) := by
      intro v hv hvn
      refine ⟨fun hb u hu huv => ?_, fun H => H v hv le_rfl⟩
      rcases eq_or_lt_of_le huv with rfl | huv
      · exact hb
      obtain ⟨q, hq, hqb⟩ := C.mono u v i (by omega) huv hvn (by omega) hb
      have : ¬ q < i := fun hqi => by
        have := (hfr u (by omega) (by omega)).mpr ⟨q, hqi, hqb⟩; omega
      obtain rfl : q = i := by omega
      exact hqb
    set nw := ((Finset.Ico nxt n).filter fun v => bit G0 i v).card
    have hnw : nxt + nw ≤ n := by
      have := Finset.card_filter_le (Finset.Ico nxt n) (fun v => bit G0 i v)
      simp only [Nat.card_Ico] at this; omega
    have hblk : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ v < nxt + nw) := by
      intro v hv hvn
      constructor
      · intro hb
        have hs : Finset.Ico nxt (v + 1) ⊆ (Finset.Ico nxt n).filter fun v => bit G0 i v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          exact ⟨⟨hu.1, by omega⟩, (hnew v hv hvn).mp hb u hu.1 (by omega)⟩
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
      · intro hv'
        by_contra hb
        have hs : ((Finset.Ico nxt n).filter fun v => bit G0 i v) ⊆ Finset.Ico nxt v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          refine ⟨hu.1.1, ?_⟩
          by_contra hle
          exact hb ((hnew u hu.1.1 hu.1.2).mp hu.2 v hv (by omega))
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
    have hgold : ∀ j, j < 10 → (bit g i j ↔ bit G0 i j ∧ (j < i ∨ bit init i j)) := by
      intro j hj
      rw [hg i j (by omega) hj]
      constructor
      · intro hb
        refine ⟨inv_sub C I (by omega) hj (by rw [hg i j (by omega) hj]; exact hb), ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | ⟨_, hb | hb⟩
        · exact Or.inr hb
        · omega
        · exact Or.inl hb
      · rintro ⟨hb, hb' | hb'⟩ <;> simp [hb, hb']
    have hinit : ∀ j, j < 10 → bit init i j → j < 4 := by
      intro j hj hb
      rw [init_bit i j hj] at hb; simp at hb; omega
    have hcnd : c.Nodup := ((List.nodup_range').filter _).filter _
    have hcmem : ∀ j, j ∈ c ↔ i < j ∧ j < nxt ∧ bit G0 i j ∧ ¬ bit g i j := by
      intro j
      simp only [c, old, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, _⟩, h4⟩; exact ⟨by omega, by omega, h4, by simp [h3]⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨⟨by omega, by omega⟩, by simpa using h4, ?_⟩, h3⟩
        have : deg g j < deg G0 j := by
          rw [deg_eq, deg_eq]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, (C.sym i j (by omega) (by omega)) ▸ h3⟩
            · simp only [Finset.mem_filter, Finset.mem_range, not_and]
              intro _ hb
              apply h4
              rw [hg i j (by omega) (by omega)]
              rw [hg j i (by omega) (by omega)] at hb
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
              rcases hb with hb | ⟨hb, hb'⟩
              · left; rw [init_bit j i (by omega)] at hb; rw [init_bit i j (by omega)]
                simp at hb ⊢; omega
              · right; exact ⟨(C.sym j i (by omega) (by omega)) ▸ hb, hb'.symm⟩
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
            exact ⟨hy.1, inv_sub C I (by omega) hy.1 hy.2⟩
        rw [C.deg3 j (by omega)] at this; exact this
    have hcount : deg g i + c.length + nw = 3 := by
      rw [← C.deg3 i (by omega), deg_eq, deg_eq, ← List.toFinset_card_of_nodup hcnd]
      have e : ((Finset.range 10).filter fun j => bit G0 i j) =
          ((Finset.range 10).filter fun j => bit g i j) ∪ c.toFinset ∪ Finset.Ico nxt (nxt + nw) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, List.mem_toFinset, hcmem,
          Finset.mem_Ico]
        constructor
        · rintro ⟨hj, hb⟩
          by_cases hgj : bit g i j
          · exact Or.inl (Or.inl ⟨hj, hgj⟩)
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inl (Or.inr ⟨hij, hjn, hb, hgj⟩)
          · exact Or.inr ⟨by omega, (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb⟩
        · rintro ((⟨hj, hb⟩ | ⟨_, h2, hb, _⟩) | ⟨h1, h2⟩)
          · exact ⟨hj, inv_sub C I (by omega) hj hb⟩
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, (hblk j h1 (by omega)).mpr h2⟩
      rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, List.mem_toFinset, hcmem] at h1 h2
        exact h2.2.2.2 h1.2
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, hcmem,
          Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨hj, hb⟩ | h1
        · rcases ((hgold j hj).mp hb).2 with h3 | h3
          · omega
          · have := hinit j hj h3; omega
        · omega
    have hcm : c ∈ subs old := mem_subs List.filter_sublist
    rw [List.all_eq_true] at h
    have h := h c hcm
    have hcond : (decide (c.length ≤ need) && decide (nxt + (need - c.length) ≤ n)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hcond] at h
    have hnw' : need - c.length = nw := by omega
    simp only [hnw'] at h
    apply ih (i + 1) (nxt + nw) _ _ h
    refine ⟨by omega, by omega, by omega, hnw, ?_, ?_⟩
    · intro v hv hvn
      constructor
      · intro hlt'
        by_cases hvx : v < nxt
        · obtain ⟨p, hp, hb⟩ := (hfr v hv hvn).mp hvx; exact ⟨p, by omega, hb⟩
        · exact ⟨i, by omega, (hblk v (by omega) hvn).mpr hlt'⟩
      · rintro ⟨p, hp, hb⟩
        by_cases hvx : v < nxt
        · omega
        by_cases hpi : p < i
        · exact absurd ((hfr v hv hvn).mpr ⟨p, hpi, hb⟩) hvx
        obtain rfl : p = i := by omega
        exact (hblk v (by omega) hvn).mp hb
    · intro x y hx hy
      have hl : ∀ j ∈ c ++ List.range' nxt nw, j < 10 := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1] at hj; omega
      rw [addAll_bit i (by omega) _ g x y hl hy]
      have key : ∀ j, j < 10 → ((bit g i j ∨ j ∈ c ++ List.range' nxt nw) ↔ bit G0 i j) := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1]
        constructor
        · rintro (hb | ⟨_, _, hb, _⟩ | ⟨h1, h2⟩)
          · exact inv_sub C I (by omega) hj hb
          · exact hb
          · exact (hblk j h1 (by omega)).mpr (by omega)
        · intro hb
          by_cases hgj : bit g i j
          · exact Or.inl hgj
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inr (Or.inl ⟨hij, hjn, hb, hgj⟩)
          · have := (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      have gsym : bit g x y = bit g y x := by
        rw [hg x y hx hy, hg y x hy hx, C.sym x y hx hy, init_bit x y hy, init_bit y x hx]
        congr 1
        · rw [decide_eq_decide]; omega
        · congr 1; rw [decide_eq_decide]; tauto
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq]
      by_cases hxi : x = i
      · subst hxi
        have hk := key y hy
        constructor
        · rintro ((hb | ⟨_, hb⟩) | ⟨rfl, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
        · intro hb
          have hb' : bit G0 x y := by
            rcases hb with hb | hb
            · exact inv_sub C I hx hy (by rw [hg x y hx hy, hb]; rfl)
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      by_cases hyi : y = i
      · subst hyi
        have hk := key x hx
        rw [gsym, C.sym x y hx hy]
        constructor
        · rintro ((hb | ⟨h1, _⟩) | ⟨_, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inr (by omega)⟩
          · exact absurd h1 hxi
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inr (by omega)⟩
        · intro hb
          have hb' : bit G0 y x := by
            rcases hb with hb | hb
            · apply inv_sub C I hy hx
              rw [hg y x hy hx, init_bit y x hx]
              rw [init_bit x y hy] at hb
              simp at hb; simp; omega
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨rfl, h1⟩
      rw [hg x y hx hy]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hxi, hyi, false_and, or_false]
      have : (x < i ∨ y < i) ↔ (x < i + 1 ∨ y < i + 1) := by omega
      rw [this]

def encRow (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) 0

lemma encRow_bit (f : ℕ → ℕ → Bool) (x : ℕ) (a b : ℕ) (hb : b < 10) :
    bit (encRow f x) a b = (decide (a = x) && f x b) := by
  have H : ∀ (l : List ℕ) (acc : ℕ), (∀ y ∈ l, y < 10) →
      bit (l.foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) acc) a b =
        (bit acc a b || (decide (a = x ∧ b ∈ l) && f x b)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons y l ih =>
      intro acc hl
      rw [List.foldl_cons, ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
      have hy := hl y (by simp)
      split_ifs with hf
      · simp only [bit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have : decide (10 * x + y = 10 * a + b) = decide (a = x ∧ b = y) := by
          rw [decide_eq_decide]; omega
        rw [this]
        by_cases hby : b = y
        · subst hby; simp [hf]; tauto
        · simp [hby]
      · by_cases hby : b = y
        · subst hby; simp [hf]
        · simp [hby]
  unfold encRow
  rw [H _ _ (fun y hy => List.mem_range.mp hy)]
  simp [bit, hb]

def enc (f : ℕ → ℕ → Bool) : ℕ := (List.range 10).foldl (fun acc x => acc ||| encRow f x) 0

lemma enc_bit (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a < 10) (hb : b < 10) : bit (enc f) a b = f a b := by
  have H : ∀ (l : List ℕ) (acc : ℕ),
      bit (l.foldl (fun acc x => acc ||| encRow f x) acc) a b = (bit acc a b || (decide (a ∈ l) && f a b)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have : bit (acc ||| encRow f x) a b = (bit acc a b || bit (encRow f x) a b) := by
        simp [bit, Nat.testBit_or]
      rw [this, encRow_bit f x a b hb]
      by_cases hax : a = x
      · subst hax; simp; tauto
      · simp [hax]
  unfold enc
  rw [H]
  simp [bit, ha]

lemma inv0 {n G0 : ℕ} (C : Canon n G0) : Inv n G0 1 4 init := by
  have hn6 := C.hn6
  have h0 : ∀ j, j < 10 → bit G0 0 j → j = 1 ∨ j = 2 ∨ j = 3 := by
    intro j hj hb
    have hd := C.deg3 0 (by omega)
    rw [deg_eq] at hd
    have hs : ({1, 2, 3} : Finset ℕ) ⊆ (Finset.range 10).filter fun j => bit G0 0 j := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [C.e01, C.e02, C.e03]
    have he := Finset.eq_of_subset_of_card_le hs (by rw [hd]; decide)
    have : j ∈ ({1, 2, 3} : Finset ℕ) := by rw [he]; simp [hj, hb]
    simpa using this
  refine ⟨le_rfl, by omega, le_rfl, by omega, ?_, ?_⟩
  · intro v hv hvn
    constructor
    · intro h; omega
    · rintro ⟨p, hp, hb⟩
      obtain rfl : p = 0 := by omega
      have := h0 v (by have := C.hn; omega) hb; omega
  · intro x y hx hy
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨hb, h | h⟩)
    · exact h
    · obtain rfl : x = 0 := by omega
      rw [init_bit 0 y hy]; simp; exact h0 y hy hb
    · obtain rfl : y = 0 := by omega
      rw [C.sym x 0 hx hy] at hb
      rw [init_bit x 0 hy]; simp; exact h0 x hx hb

lemma all4 : all 4 = true := by decide +kernel
lemma all6 : all 6 = true := by decide +kernel
lemma all8 : all 8 = true := by decide +kernel
lemma all10 : all 10 = true := by decide +kernel
lemma all_ok (n : ℕ) (h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10) : all n = true := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [all4, all6, all8, all10]


def cov (m : List (ℕ × ℕ)) (v : ℕ) : ℕ := (m.filter fun e => e.1 = v ∨ e.2 = v).length

lemma testBit_mask (u i j v : ℕ) : (u ||| (1 <<< i) ||| (1 <<< j)).testBit v = (u.testBit v || decide (v = i) || decide (v = j)) := by
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  congr 2 <;> simp [eq_comm]

lemma pms_sound {g n : ℕ} : ∀ fuel i u m, i ≤ n → m ∈ pms g n fuel i u →
    (∀ e ∈ m, i ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < n ∧ bit g e.1 e.2 ∧ u.testBit e.1 = false ∧ u.testBit e.2 = false) ∧
    ∀ v, i ≤ v → v < n → u.testBit v = false → cov m v = 1 := by
  intro fuel
  induction fuel with
  | zero => intro i u m _ h; simp [pms] at h
  | succ fuel ih =>
    intro i u m hin h
    unfold pms at h
    by_cases hi : i = n
    · rw [if_pos hi] at h; simp at h; subst h
      exact ⟨by simp, fun v h1 h2 => by omega⟩
    rw [if_neg hi] at h
    cases hu : u.testBit i
    · rw [hu] at h; simp only [Bool.false_eq_true, if_false] at h
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Bool.not_eq_true',
        List.mem_map] at h
      obtain ⟨j, ⟨⟨hj1, hj2⟩, hb, huj⟩, m0, hm0, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih (i + 1) _ m0 (by omega) hm0
      refine ⟨?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨le_rfl, by simp; omega, by simp; omega, hb, hu, huj⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 e he
          rw [testBit_mask] at a5 a6
          simp only [Bool.or_eq_false_iff] at a5 a6
          exact ⟨by omega, a2, a3, a4, a5.1.1, a6.1.1⟩
      · intro v hv1 hv2 hv3
        have hnot : ∀ w, (w = i ∨ w = j) → cov m0 w = 0 := by
          intro w hw
          unfold cov
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 e he
          rw [testBit_mask] at a5 a6
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at a5 a6
          simp; omega
        by_cases hw : v = i ∨ v = j
        · have := hnot v hw
          unfold cov at this ⊢
          rw [List.filter_cons_of_pos (by simpa using hw.imp Eq.symm Eq.symm), List.length_cons, this]
        · push Not at hw
          have := h2 v (by omega) hv2 (by rw [testBit_mask]; simp [hv3, hw.1, hw.2])
          unfold cov at this ⊢
          rw [List.filter_cons_of_neg (by simp; omega), this]
    · rw [hu] at h; simp only [if_true] at h
      obtain ⟨h1, h2⟩ := ih (i + 1) u m (by omega) h
      refine ⟨fun e he => ?_, fun v hv1 hv2 hv3 => ?_⟩
      · obtain ⟨a1, a⟩ := h1 e he; exact ⟨by omega, a⟩
      · have : v ≠ i := by rintro rfl; simp [hu] at hv3
        exact h2 v (by omega) hv2 hv3

def ml (n : ℕ) (μ : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  ((List.range' i (n - i)).filter fun a => a < μ a).map fun a => (a, μ a)

lemma ml_succ {n i : ℕ} (μ : ℕ → ℕ) (hi : i < n) :
    ml n μ i = if i < μ i then (i, μ i) :: ml n μ (i + 1) else ml n μ (i + 1) := by
  unfold ml
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]
  split_ifs with h
  · rw [List.filter_cons_of_pos (by simpa)]; rfl
  · rw [List.filter_cons_of_neg (by simpa using h)]

lemma pms_complete {g n : ℕ} (μ : ℕ → ℕ) (hμ : ∀ v, v < n → μ v < n ∧ μ (μ v) = v ∧ μ v ≠ v ∧ bit g v (μ v)) :
    ∀ fuel i u, i ≤ n → n < i + fuel → (∀ v, v < n → (u.testBit v ↔ v < i ∨ μ v < i)) →
    ml n μ i ∈ pms g n fuel i u := by
  intro fuel
  induction fuel with
  | zero => intro i u _ h; omega
  | succ fuel ih =>
    intro i u hin hf hu
    unfold pms
    by_cases hi : i = n
    · subst hi; simp [ml]
    rw [if_neg hi, ml_succ μ (by omega)]
    obtain ⟨m1, m2, m3, m4⟩ := hμ i (by omega)
    by_cases hlt : i < μ i
    · have hui : u.testBit i = false := by
        rw [Bool.eq_false_iff]; intro h; have := (hu i (by omega)).mp h; omega
      rw [if_pos hlt, hui]
      simp only [Bool.false_eq_true, if_false, List.mem_flatMap, List.mem_filter, List.mem_range'_1,
        Bool.and_eq_true, Bool.not_eq_true', List.mem_map]
      have huj : u.testBit (μ i) = false := by
        rw [Bool.eq_false_iff]; intro h; have := (hu _ m1).mp h; omega
      refine ⟨μ i, ⟨⟨by omega, by omega⟩, m4, huj⟩, ml n μ (i + 1), ?_, rfl⟩
      apply ih (i + 1) _ (by omega) (by omega)
      intro v hv
      rw [testBit_mask]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hu v hv]
      obtain ⟨n1, n2, n3, n4⟩ := hμ v hv
      constructor
      · rintro ((h | h) | rfl)
        · omega
        · omega
        · omega
      · intro h
        by_cases hvi : v = i
        · exact Or.inl (Or.inr hvi)
        by_cases hμi : μ v = i
        · right; rw [← hμi, n2]
        · left; left; omega
    · have hui : u.testBit i = true := (hu i (by omega)).mpr (Or.inr (by omega))
      rw [if_neg hlt, hui]
      simp only [if_true]
      apply ih (i + 1) _ (by omega) (by omega)
      intro v hv
      rw [hu v hv]
      obtain ⟨n1, n2, n3, n4⟩ := hμ v hv
      constructor
      · omega
      · intro h
        by_cases hvi : v = i
        · subst hvi; omega
        by_cases hμi : μ v = i
        · rw [hμi] at n2; omega
        · omega

lemma pms_eq {g g' n : ℕ} (hn : n ≤ 10) (h : ∀ x y, x < 10 → y < 10 → bit g x y = bit g' x y) :
    ∀ fuel i u, i ≤ n → pms g n fuel i u = pms g' n fuel i u := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro i u hi
    simp only [pms]
    by_cases hin : i = n
    · simp [hin]
    rw [if_neg hin, if_neg hin, ih (i + 1) u (by omega)]
    congr 1
    rw [List.filter_congr (q := fun j => bit g' i j && !u.testBit j)]
    · apply List.flatMap_congr
      intro j _
      rw [ih (i + 1) _ (by omega)]
    · intro j hj
      rw [List.mem_range'_1] at hj
      rw [h i j (by omega) (by omega)]

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def at' (L : List V) (d : V) (i : ℕ) : V := L.getD i d

def Good (L : List V) (d : V) : Prop :=
  L.Nodup ∧ 4 ≤ L.length ∧
  (∀ v, 4 ≤ v → v < L.length → ∃ q, q < v ∧ G.Adj (at' L d q) (at' L d v) ∧
      ∀ j < q, ∀ z, G.Adj (at' L d j) z → z ∈ L) ∧
  ∀ u v p, 4 ≤ u → u < v → v < L.length → p < L.length →
    G.Adj (at' L d p) (at' L d v) → ∃ q, q ≤ p ∧ G.Adj (at' L d q) (at' L d u)

omit [Fintype V] in
lemma at'_app (L : List V) (d w : V) (i : ℕ) (hi : i < L.length) : at' (L ++ [w]) d i = at' L d i := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [Fintype V] in
lemma at'_last (L : List V) (d w : V) : at' (L ++ [w]) d L.length = w := by
  simp [at']

omit [Fintype V] in
lemma at'_mem (L : List V) (d : V) (i : ℕ) (hi : i < L.length) : at' L d i ∈ L := by
  simp [at', List.getD_eq_getElem?_getD, hi]

omit [Fintype V] in
lemma mem_at' (L : List V) (d x : V) (hx : x ∈ L) : ∃ i < L.length, at' L d i = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by simp [at', List.getD_eq_getElem?_getD, hi]⟩

lemma extend (hconn : G.Connected) (d : V) : ∀ k (L : List V), L.length + k = Fintype.card V → Good G L d →
    ∃ M : List V, L <+: M ∧ M.length = Fintype.card V ∧ Good G M d := by
  intro k
  induction k with
  | zero => intro L hL hG; exact ⟨L, List.prefix_rfl, by omega, hG⟩
  | succ k ih =>
    intro L hL hG
    classical
    obtain ⟨hnd, h4, hpar, hmono⟩ := hG
    obtain ⟨w0, hw0⟩ : ∃ w, w ∉ L := by
      by_contra h
      push Not at h
      have : (Finset.univ : Finset V) ⊆ L.toFinset := fun w _ => List.mem_toFinset.mpr (h w)
      have := Finset.card_le_card this
      rw [Finset.card_univ, List.toFinset_card_of_nodup hnd] at this
      omega
    have hex : ∃ i, i < L.length ∧ ∃ w, w ∉ L ∧ G.Adj (at' L d i) w := by
      obtain ⟨P⟩ := hconn.preconnected (at' L d 0) w0
      obtain ⟨e, _, hd1, hd2⟩ := P.exists_boundary_dart {x | x ∈ L} (at'_mem L d 0 (by omega)) hw0
      obtain ⟨i, hi, he⟩ := mem_at' L d e.fst hd1
      exact ⟨i, hi, e.snd, hd2, he ▸ e.adj⟩
    obtain ⟨hi, w, hw, hadj⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ∀ z, G.Adj (at' L d j) z → z ∈ L := by
      intro j hj z hz
      by_contra hzL
      exact Nat.find_min hex hj ⟨by omega, z, hzL, hz⟩
    set i := Nat.find hex
    have hG' : Good G (L ++ [w]) d := by
      refine ⟨?_, by simp; omega, ?_, ?_⟩
      · rw [List.nodup_append]; exact ⟨hnd, by simp, by simp; exact fun a ha e => hw (e ▸ ha)⟩
      · intro v hv4 hv
        simp at hv
        by_cases hvl : v < L.length
        · obtain ⟨q, hq, h, hcl⟩ := hpar v hv4 hvl
          refine ⟨q, hq, ?_, ?_⟩
          · rwa [at'_app L d w q (by omega), at'_app L d w v hvl]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hcl j hj z hz)
        · obtain rfl : v = L.length := by omega
          refine ⟨i, hi, ?_, ?_⟩
          · rwa [at'_app L d w i hi, at'_last]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hmin j hj z hz)
      · intro u v p hu4 huv hv hp h
        simp at hv hp
        rw [at'_app L d w u (by omega)]
        by_cases hvl : v < L.length
        · rw [at'_app L d w v hvl] at h
          by_cases hpl : p < L.length
          · rw [at'_app L d w p hpl] at h
            obtain ⟨q, hq, h'⟩ := hmono u v p hu4 huv hvl hpl h
            exact ⟨q, hq, by rwa [at'_app L d w q (by omega)]⟩
          · obtain ⟨q, hq, h', _⟩ := hpar u hu4 (by omega)
            exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
        · obtain rfl : v = L.length := by omega
          rw [at'_last] at h
          have hpl : p < L.length := by
            by_contra hpl
            obtain rfl : p = L.length := by omega
            rw [at'_last] at h; exact G.irrefl h
          rw [at'_app L d w p hpl] at h
          have hip : i ≤ p := by
            by_contra hle; exact hw (hmin p (by omega) w h)
          obtain ⟨q, hq, h', hcl⟩ := hpar u hu4 (by omega)
          have hqi : q ≤ i := by
            by_contra hle; exact hw (hcl i (by omega) w hadj)
          exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
    obtain ⟨M, hM, hl, hGM⟩ := ih (L ++ [w]) (by simp; omega) hG'
    exact ⟨M, (List.prefix_append L [w]).trans hM, hl, hGM⟩


def IsMate (μ : V → V) : Prop := ∀ v, G.Adj v (μ v) ∧ μ (μ v) = v

def Near (μ ν : V → V) : Prop := ∀ u v, μ u = ν u → μ v = ν v → u = v ∨ u = μ v

lemma cov_one {m : List (ℕ × ℕ)} {v : ℕ} (h : cov m v = 1) :
    ∃ e ∈ m, (e.1 = v ∨ e.2 = v) ∧ ∀ e' ∈ m, (e'.1 = v ∨ e'.2 = v) → e' = e := by
  unfold cov at h
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp h
  have hm : e ∈ m.filter fun e => e.1 = v ∨ e.2 = v := by rw [he]; simp
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  refine ⟨e, hm.1, hm.2, fun e' h1 h2 => ?_⟩
  have : e' ∈ m.filter fun e => e.1 = v ∨ e.2 = v := by simp [h1, h2]
  rw [he] at this; simpa using this

lemma solve (hn10 : Fintype.card V ≤ 10) (hev : Even (Fintype.card V)) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (μ : V → V) (hμ : IsMate G μ) :
    ∃ ν : V → V, IsMate G ν ∧ Near μ ν := by
  classical
  set n := Fintype.card V with hndef
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ : ∃ b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    obtain ⟨b, c, d, h1, h2, h3, h4⟩ := Finset.card_eq_three.mp (show (G.neighborFinset a).card = 3 from hreg a)
    have hb : b ∈ G.neighborFinset a := by rw [h4]; simp
    have hc : c ∈ G.neighborFinset a := by rw [h4]; simp
    have hd : d ∈ G.neighborFinset a := by rw [h4]; simp
    exact ⟨b, c, d, by simpa using hb, by simpa using hc, by simpa using hd, h1, h2, h3⟩
  have hab := hb
  have hac := hc
  have had := hd
  have hdb := hbd.symm
  have hdc := hcd.symm
  have hn6 : 4 ≤ n := by
    have : G.degree a < n := G.degree_lt_card_verts a
    rw [hreg a] at this; omega
  let L0 : List V := [a, b, c, d]
  have hL0 : Good G L0 a := by
    refine ⟨?_, by simp [L0], fun v h1 h2 => by simp [L0] at h2; omega,
      fun u v p h1 h2 h3 => by simp [L0] at h3; omega⟩
    simp [L0, hab.ne, hac.ne, had.ne, hbc, hdb.symm, hdc.symm]
  obtain ⟨M, hpre, hMl, hnd, _, hpar, hmono⟩ := extend G hconn a (n - 4) L0 (by simp [L0]; omega) hL0
  let f := at' M a
  have hf0 : ∀ i < 4, f i = at' L0 a i := by
    intro i hi
    obtain ⟨t, rfl⟩ := hpre
    simp [f, at', List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < L0.length by simpa [L0])]
  have finj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    simp only [f, at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < M.length by omega),
      List.getElem?_eq_getElem (show j < M.length by omega), Option.getD_some] at e
    exact (List.Nodup.getElem_inj_iff hnd).mp e
  have fsurj : ∀ x : V, ∃ i < n, f i = x := by
    intro x
    have : M.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hMl])
    have hx : x ∈ M := List.mem_toFinset.mp (this ▸ Finset.mem_univ x)
    obtain ⟨i, hi, e⟩ := mem_at' M a x hx
    exact ⟨i, by omega, e⟩
  let G0 := enc fun i j => decide (i < n ∧ j < n ∧ G.Adj (f i) (f j))
  have hG0 : ∀ i j, i < 10 → j < 10 → (bit G0 i j ↔ i < n ∧ j < n ∧ G.Adj (f i) (f j)) := by
    intro i j hi hj; simp [G0, enc_bit _ i j hi hj]
  have hA : ∀ i j, i < n → j < n → (bit G0 i j ↔ G.Adj (f i) (f j)) := by
    intro i j hi hj; rw [hG0 i j (by omega) (by omega)]; simp [hi, hj]
  have C : Canon n G0 := by
    refine ⟨hn10, hn6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      apply Bool.eq_iff_iff.mpr
      rw [hG0 x y hx hy, hG0 y x hy hx, G.adj_comm]; tauto
    · intro x y hx hy h
      obtain ⟨h1, h2, h3⟩ := (hG0 x y hx hy).mp h
      exact ⟨h1, h2, fun e => h3.ne (e ▸ rfl)⟩
    · intro x hx
      rw [deg_eq, ← hreg (f x), ← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simpa using ((hG0 x j (by omega) hj.1).mp hj.2).2.2
      · intro i hi j hj e
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact finj i j ((hG0 x i (by omega) hi.1).mp hi.2).2.1 ((hG0 x j (by omega) hj.1).mp hj.2).2.1 e
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := fsurj y
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (hA x j hx hj).mpr (by simpa using hy)⟩
    · rw [hA 0 1 (by omega) (by omega), hf0 0 (by omega), hf0 1 (by omega)]; exact hab
    · rw [hA 0 2 (by omega) (by omega), hf0 0 (by omega), hf0 2 (by omega)]; exact hac
    · rw [hA 0 3 (by omega) (by omega), hf0 0 (by omega), hf0 3 (by omega)]; exact had
    · intro v hv hvn
      obtain ⟨q, hq, h, _⟩ := hpar v hv (by omega)
      exact ⟨q, hq, (hA q v (by omega) hvn).mpr h⟩
    · intro u v p hu huv hvn hp10 h
      have hp : p < n := ((hG0 p v hp10 (by omega)).mp h).1
      obtain ⟨q, hq, h'⟩ := hmono u v p hu huv (by omega) (by omega) ((hA p v hp hvn).mp h)
      exact ⟨q, hq, (hA q u (by omega) (by omega)).mpr h'⟩

  have hcases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by
    obtain ⟨m, hm⟩ := hev; omega
  obtain ⟨g', hg', hleaf⟩ := go_spec C (n + 1) 1 4 init (inv0 C) (all_ok n hcases)
  unfold leaf at hleaf
  simp only at hleaf
  rw [pms_eq hn10 hg' _ 0 0 (by omega)] at hleaf
  let idx : V → ℕ := fun v => (fsurj v).choose
  have hidx : ∀ v, idx v < n ∧ f (idx v) = v := fun v => (fsurj v).choose_spec
  have hfi : ∀ i, i < n → idx (f i) = i := fun i hi => finj _ _ (hidx _).1 hi (hidx _).2
  let μ' : ℕ → ℕ := fun i => idx (μ (f i))
  have hμ' : ∀ v, v < n → μ' v < n ∧ μ' (μ' v) = v ∧ μ' v ≠ v ∧ bit G0 v (μ' v) := by
    intro v hv
    have h1 := (hidx (μ (f v))).1
    refine ⟨h1, ?_, ?_, ?_⟩
    · simp only [μ', (hidx _).2, (hμ _).2, hfi v hv]
    · intro e
      have := (hidx (μ (f v))).2
      change f (μ' v) = _ at this
      rw [e] at this
      exact (hμ (f v)).1.ne this
    · rw [hA v _ hv h1]; simp only [(hidx _).2]; exact (hμ _).1
  have hmem := pms_complete μ' hμ' (n + 1) 0 0 (by omega) (by omega) (by simp)
  rw [List.all_eq_true] at hleaf
  have hl2 := hleaf _ hmem
  rw [List.any_eq_true] at hl2
  obtain ⟨m, hmP, hsh⟩ := hl2
  simp only [decide_eq_true_eq] at hsh
  obtain ⟨hs1, hs2⟩ := pms_sound (n + 1) 0 0 m (by omega) hmP
  have hcv : ∀ v, v < n → ∃ e ∈ m, (e.1 = v ∨ e.2 = v) ∧ ∀ e' ∈ m, (e'.1 = v ∨ e'.2 = v) → e' = e :=
    fun v hv => cov_one (hs2 v (by omega) hv (by simp))
  let ν' : ℕ → ℕ := fun v => if hv : v < n then
      (let e := (hcv v hv).choose; if e.1 = v then e.2 else e.1) else v
  have hν' : ∀ v (hv : v < n), ∃ e ∈ m, (e = (v, ν' v) ∨ e = (ν' v, v)) ∧ ν' v < n ∧
      (∀ e' ∈ m, (e'.1 = v ∨ e'.2 = v) → e' = e) := by
    intro v hv
    obtain ⟨he, hv', hu⟩ := (hcv v hv).choose_spec
    set e := (hcv v hv).choose
    obtain ⟨_, h12, h2n, _⟩ := hs1 e he
    have hval : ν' v = if e.1 = v then e.2 else e.1 := by simp only [ν', dif_pos hv]; rfl
    refine ⟨e, he, ?_, ?_, hu⟩
    · rw [hval]
      rcases hv' with h | h
      · left; rw [if_pos h]; exact Prod.ext h rfl
      · right; rw [if_neg (by omega)]; exact Prod.ext rfl h
    · rw [hval]; split_ifs <;> omega
  have hν'' : ∀ v, v < n → ν' v < n ∧ ν' (ν' v) = v ∧ G.Adj (f v) (f (ν' v)) := by
    intro v hv
    obtain ⟨e, he, hor, hw, _⟩ := hν' v hv
    obtain ⟨_, h12, h2n, hb, _⟩ := hs1 e he
    obtain ⟨e2, _, hor2, _, hu2⟩ := hν' (ν' v) hw
    have heq : e = e2 := hu2 e he (by rcases hor with rfl | rfl <;> simp)
    subst heq
    refine ⟨hw, ?_, ?_⟩
    · rcases hor with h1 | h1 <;> rcases hor2 with h2 | h2 <;> rw [h1] at h2 h12 <;> simp at h2 h12 <;> omega
    · rw [hA _ _ (by omega) h2n] at hb
      rcases hor with rfl | rfl
      · exact hb
      · exact hb.symm
  let ν : V → V := fun x => f (ν' (idx x))
  refine ⟨ν, fun x => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hν'' (idx x) (hidx x).1
    refine ⟨?_, ?_⟩
    · rw [(hidx x).2] at h3; exact h3
    · simp only [ν, hfi _ h1, h2, (hidx x).2]
  · intro x y hx hy
    have key : ∀ z, μ z = ν z → (min (idx z) (μ' (idx z)), max (idx z) (μ' (idx z))) ∈
        (ml n μ' 0).filter fun e => m.contains e := by
      intro z hz
      have hz' : μ' (idx z) = ν' (idx z) := by
        simp only [μ', (hidx z).2, hz, ν]
        exact hfi _ (hν'' _ (hidx z).1).1
      obtain ⟨e, he, hor, _, _⟩ := hν' (idx z) (hidx z).1
      obtain ⟨_, h12, h2n, _⟩ := hs1 e he
      obtain ⟨k1, k2, k3, _⟩ := hμ' (idx z) (hidx z).1
      rw [← hz'] at hor
      rw [List.mem_filter, List.contains_iff_mem]
      rcases hor with rfl | rfl
      · simp only at h12
        rw [min_eq_left h12.le, max_eq_right h12.le]
        refine ⟨?_, he⟩
        simp only [ml, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        exact ⟨idx z, ⟨⟨by omega, by have := (hidx z).1; omega⟩, h12⟩, rfl⟩
      · simp only at h12
        rw [min_eq_right h12.le, max_eq_left h12.le]
        refine ⟨?_, he⟩
        simp only [ml, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        exact ⟨μ' (idx z), ⟨⟨by omega, by omega⟩, by rw [k2]; exact h12⟩, by rw [k2]⟩
    have hx' := key x hx
    have hy' := key y hy
    unfold sh at hsh
    have hlen : ((ml n μ' 0).filter fun e => m.contains e).length = 1 := by
      have := List.length_pos_of_mem hx'; omega
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlen
    rw [he, List.mem_singleton] at hx' hy'
    have hxy := hx'.trans hy'.symm
    simp only [Prod.mk.injEq] at hxy
    have hmx : μ' (idx x) = idx (μ x) := by simp only [μ', (hidx x).2]
    have hmy : μ' (idx y) = idx (μ y) := by simp only [μ', (hidx y).2]
    rw [hmx, hmy] at hxy
    have hidxinj : ∀ z w, idx z = idx w → z = w := fun z w e => by rw [← (hidx z).2, ← (hidx w).2, e]
    by_cases h : idx x = idx y
    · exact Or.inl (hidxinj _ _ h)
    · right; apply hidxinj; omega


open Classical

omit [DecidableRel G.Adj] in
lemma even_of_mate (μ : V → V) (hμ : IsMate G μ) : Even (Fintype.card V) := by
  let M : G.Subgraph := ⟨Set.univ, fun x y => μ x = y, fun {x y} h => h ▸ (hμ x).1, fun _ => trivial,
    ⟨fun x y h => by subst h; exact (hμ x).2⟩⟩
  have : M.IsPerfectMatching := Subgraph.isPerfectMatching_iff.mpr fun v => ⟨μ v, rfl, fun w hw => Eq.symm hw⟩
  exact this.even_card

lemma four_le (hreg : G.IsRegularOfDegree 3) (a : V) : 4 ≤ Fintype.card V := by
  have := G.degree_lt_card_verts a
  rw [hreg a] at this; omega

lemma k4 (h4 : Fintype.card V = 4) (hreg : G.IsRegularOfDegree 3) (μ : V → V) (hμ : IsMate G μ) :
    ∃ ν : V → V, IsMate G ν ∧ ∀ v, μ v ≠ ν v := by
  have hall : ∀ x y : V, x ≠ y → G.Adj x y := by
    intro x y hxy
    have hs : G.neighborFinset x ⊆ Finset.univ.erase x := by
      intro z hz; simp at hz; simp [hz.ne']
    have he := Finset.eq_of_subset_of_card_le hs (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, h4, card_neighborFinset_eq_degree, hreg x])
    have : y ∈ G.neighborFinset x := by rw [he]; simp [hxy.symm]
    simpa using this
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let b := μ a
  have hab : a ≠ b := (hμ a).1.ne
  obtain ⟨c, hc⟩ : (((Finset.univ : Finset V).erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, h4]; omega
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
  obtain ⟨hcb, hca⟩ := hc
  let d := μ c
  have hcd : c ≠ d := (hμ c).1.ne
  have hda : d ≠ a := fun e => hcb (by rw [← (hμ c).2]; change μ d = b; rw [e])
  have hdb : d ≠ b := fun e => hca (by rw [← (hμ c).2]; change μ d = a; rw [e]; exact (hμ a).2)
  have hcov : ∀ x : V, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    have : ({a, b, c, d} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [h4]
      simp [hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
    have hx : x ∈ ({a, b, c, d} : Finset V) := this ▸ Finset.mem_univ x
    simpa using hx
  let ν : V → V := fun x => if x = a then c else if x = c then a else if x = b then d else b
  have hba : μ b = a := (hμ a).2
  have hdc : μ d = c := (hμ c).2
  refine ⟨ν, fun x => ?_, fun x => ?_⟩
  · rcases hcov x with rfl | rfl | rfl | rfl
    · simp [ν, hca]; exact hall _ _ hca.symm
    · simp [ν, hab.symm, hcb.symm, hda, hcd.symm, hdb]; exact hall _ _ hdb.symm
    · simp [ν, hca]; exact hall _ _ hca
    · simp [ν, hda, hcd.symm, hdb, hab.symm, hcb.symm]; exact hall _ _ hdb
  · rcases hcov x with rfl | rfl | rfl | rfl
    · simp [ν]; exact hcb.symm
    · simp [ν, hba, hab.symm, hcb.symm]; exact hda.symm
    · simp [ν, hca]; exact hda
    · simp [ν, hdc, hda, hcd.symm, hdb]; exact hcb

lemma onComp (hreg : G.IsRegularOfDegree 3) (μ : V → V) (hμ : IsMate G μ)
    (C : G.ConnectedComponent) :
    let H := G.induce C.supp
    let μC : C.supp → C.supp := fun x => ⟨μ x.1, C.mem_supp_of_adj_mem_supp x.2 (hμ x.1).1⟩
    H.IsRegularOfDegree 3 ∧ IsMate H μC ∧ Even (Fintype.card C.supp) ∧ 4 ≤ Fintype.card C.supp ∧
      Fintype.card C.supp ≤ Fintype.card V := by
  intro H μC
  have hR : H.IsRegularOfDegree 3 := fun x => by
    rw [degree_induce_of_neighborSet_subset (fun y hy => C.mem_supp_of_adj_mem_supp x.2 hy)]; exact hreg x.1
  have hM : IsMate H μC := fun x => ⟨(hμ x.1).1, Subtype.ext (hμ x.1).2⟩
  exact ⟨hR, hM, even_of_mate H μC hM, four_le H hR ⟨C.out, C.out_eq⟩, Fintype.card_subtype_le _⟩

lemma solveAll (hn10 : Fintype.card V ≤ 10) (hreg : G.IsRegularOfDegree 3) (μ : V → V) (hμ : IsMate G μ) :
    ∃ ν : V → V, IsMate G ν ∧ Near μ ν := by
  by_cases hV : IsEmpty V
  · exact ⟨μ, hμ, fun u => isEmptyElim u⟩
  rw [not_isEmpty_iff] at hV
  by_cases hconn : G.Connected
  · exact solve G hn10 (even_of_mate G μ hμ) hconn hreg μ hμ
  obtain ⟨a⟩ := hV
  obtain ⟨b, hb⟩ : ∃ b, ¬ G.Reachable a b := by
    by_contra h; push Not at h
    exact hconn (@Connected.mk _ _ (fun x y => (h x).symm.trans (h y)) ⟨a⟩)
  let C := G.connectedComponentMk a
  let D := G.connectedComponentMk b
  have hCD : C ≠ D := fun e => hb (ConnectedComponent.exact e)
  have dj : ∀ {X Y : G.ConnectedComponent}, X ≠ Y → Disjoint X.supp Y.supp := fun hXY => Set.disjoint_left.mpr fun x hx hy => hXY (hx.symm.trans hy)
  have hdisj : Disjoint C.supp D.supp := dj hCD
  obtain ⟨rC, mC, eC, fC, _⟩ := onComp G hreg μ hμ C
  obtain ⟨rD, mD, eD, fD, _⟩ := onComp G hreg μ hμ D
  have hsum : Fintype.card C.supp + Fintype.card D.supp ≤ Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) (by
      rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [Subtype.ext h]
      · exact absurd (h ▸ y.2) (Set.disjoint_left.mp hdisj x.2)
      · exact absurd (h ▸ x.2) (Set.disjoint_left.mp hdisj y.2)
      · rw [Subtype.ext h])
  have hcover : ∀ x, x ∈ C.supp ∨ x ∈ D.supp := by
    intro x
    by_contra hx
    push Not at hx
    let E := G.connectedComponentMk x
    obtain ⟨_, _, _, fE, _⟩ := onComp G hreg μ hμ E
    have hEC : E ≠ C := fun e => hx.1 (by rw [← e]; rfl)
    have hED : E ≠ D := fun e => hx.2 (by rw [← e]; rfl)
    have d1 := dj hEC
    have d2 := dj hED
    have : Fintype.card (C.supp ⊕ D.supp ⊕ E.supp) ≤ Fintype.card V :=
      Fintype.card_le_of_injective (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)) (by
        rintro (p | p | p) (q | q | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · rw [Subtype.ext h]
        · exact absurd (h ▸ q.2) (Set.disjoint_left.mp hdisj p.2)
        · exact absurd (h ▸ p.2) (Set.disjoint_left.mp d1 q.2)
        · exact absurd (h ▸ p.2) (Set.disjoint_left.mp hdisj q.2)
        · rw [Subtype.ext h]
        · exact absurd (h ▸ p.2) (Set.disjoint_left.mp d2 q.2)
        · exact absurd (h ▸ q.2) (Set.disjoint_left.mp d1 p.2)
        · exact absurd (h ▸ q.2) (Set.disjoint_left.mp d2 p.2)
        · rw [Subtype.ext h])
    simp only [Fintype.card_sum] at this
    omega
  -- glue
  have glue : ∀ (νC : C.supp → C.supp) (νD : D.supp → D.supp),
      IsMate (G.induce C.supp) νC → IsMate (G.induce D.supp) νD →
      ((∀ x : C.supp, μ x.1 ≠ (νC x).1) ∨ (∀ x : D.supp, μ x.1 ≠ (νD x).1)) →
      Near (fun x : C.supp => (⟨μ x.1, C.mem_supp_of_adj_mem_supp x.2 (hμ x.1).1⟩ : C.supp)) νC →
      Near (fun x : D.supp => (⟨μ x.1, D.mem_supp_of_adj_mem_supp x.2 (hμ x.1).1⟩ : D.supp)) νD →
      ∃ ν : V → V, IsMate G ν ∧ Near μ ν := by
    intro νC νD hC hD hdis nC nD
    let ν : V → V := fun x => if h : x ∈ C.supp then (νC ⟨x, h⟩).1 else (νD ⟨x, (hcover x).resolve_left h⟩).1
    have vC : ∀ x (h : x ∈ C.supp), ν x = (νC ⟨x, h⟩).1 := fun x h => dif_pos h
    have vD : ∀ x (h : x ∈ D.supp), ν x = (νD ⟨x, h⟩).1 := fun x h => dif_neg (Set.disjoint_right.mp hdisj h)
    refine ⟨ν, fun x => ?_, fun x y hx hy => ?_⟩
    · rcases hcover x with h | h
      · rw [vC x h]
        refine ⟨(hC ⟨x, h⟩).1, ?_⟩
        rw [vC _ (νC ⟨x, h⟩).2]
        exact congrArg Subtype.val (hC ⟨x, h⟩).2
      · rw [vD x h]
        refine ⟨(hD ⟨x, h⟩).1, ?_⟩
        rw [vD _ (νD ⟨x, h⟩).2]
        exact congrArg Subtype.val (hD ⟨x, h⟩).2
    · rcases hdis with hd | hd
      · have side : ∀ z, μ z = ν z → z ∈ D.supp := by
          intro z hz
          rcases hcover z with h | h
          · exact absurd (hz.trans (vC z h)) (hd ⟨z, h⟩)
          · exact h
        have h1 := side x hx
        have h2 := side y hy
        rcases nD ⟨x, h1⟩ ⟨y, h2⟩ (Subtype.ext (hx.trans (vD x h1))) (Subtype.ext (hy.trans (vD y h2))) with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
      · have side : ∀ z, μ z = ν z → z ∈ C.supp := by
          intro z hz
          rcases hcover z with h | h
          · exact h
          · exact absurd (hz.trans (vD z h)) (hd ⟨z, h⟩)
        have h1 := side x hx
        have h2 := side y hy
        rcases nC ⟨x, h1⟩ ⟨y, h2⟩ (Subtype.ext (hx.trans (vC x h1))) (Subtype.ext (hy.trans (vC y h2))) with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
  by_cases h4 : Fintype.card C.supp = 4
  · obtain ⟨νC, hC, hdC⟩ := k4 _ h4 rC _ mC
    obtain ⟨νD, hD, nD⟩ := solve (G.induce D.supp) (by omega) eD D.connected_toSimpleGraph rD _ mD
    exact glue νC νD hC hD (Or.inl fun x e => hdC x (Subtype.ext e)) (fun x _ hx => absurd hx (hdC x)) nD
  · have h4D : Fintype.card D.supp = 4 := by
      obtain ⟨k, hk⟩ := eC; obtain ⟨l, hl⟩ := eD; omega
    obtain ⟨νD, hD, hdD⟩ := k4 _ h4D rD _ mD
    obtain ⟨νC, hC, nC⟩ := solve (G.induce C.supp) (by omega) eC C.connected_toSimpleGraph rC _ mC
    exact glue νC νD hC hD (Or.inr fun x e => hdD x (Subtype.ext e)) nC (fun x _ hx => absurd hx (hdD x))

end Cub

open SimpleGraph OMA.S_opg_intersecting_two_perfect_matchings Cub

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hn10 hreg hbr M₁ hM₁ _
  classical
  have hP := Subgraph.isPerfectMatching_iff.mp hM₁
  let μ : V → V := fun v => (hP v).choose
  have hμa : ∀ v, M₁.Adj v (μ v) := fun v => (hP v).choose_spec.1
  have hμu : ∀ v w, M₁.Adj v w → w = μ v := fun v w h => (hP v).choose_spec.2 w h
  have hμ : IsMate G μ := fun v => ⟨M₁.adj_sub (hμa v), (hμu _ _ (hμa v).symm).symm⟩
  obtain ⟨ν, hν, hnear⟩ := solveAll G hn10 hreg μ hμ
  let M₂ : G.Subgraph := ⟨Set.univ, fun x y => ν x = y, fun {x y} h => h ▸ (hν x).1, fun _ => trivial,
    ⟨fun x y h => by subst h; exact (hν x).2⟩⟩
  refine ⟨M₂, Subgraph.isPerfectMatching_iff.mpr fun v => ⟨ν v, rfl, fun w hw => Eq.symm hw⟩, ?_⟩
  rintro ⟨S, hsub, hodd⟩
  have hsing : (edgeCut G S).Subsingleton := by
    have key : ∀ e ∈ edgeCut G S, ∃ x, e = s(x, μ x) ∧ μ x = ν x := by
      intro e he
      obtain ⟨h1, h2⟩ := hsub he
      induction e using Sym2.ind with
      | h x y =>
        have hx := hμu x y h1
        exact ⟨x, by rw [hx], hx.symm.trans (Eq.symm h2)⟩
    intro e he e' he'
    obtain ⟨x, rfl, hx⟩ := key e he
    obtain ⟨y, rfl, hy⟩ := key e' he'
    rcases hnear x y hx hy with rfl | rfl
    · rfl
    · rw [(hμ y).2, Sym2.eq_swap]
  obtain ⟨e, he⟩ : (edgeCut G S).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    intro h; rw [h] at hodd; simp at hodd)
  obtain ⟨heG, u, v, rfl, hu, hv⟩ := id he
  apply hbr _ heG
  rw [isBridge_iff]
  rintro ⟨P⟩
  obtain ⟨d, _, hd1, hd2⟩ := P.exists_boundary_dart S hu hv
  have hadj := d.adj
  rw [deleteEdges_adj] at hadj
  have hd : s(d.fst, d.snd) ∈ edgeCut G S := ⟨hadj.1, d.fst, d.snd, rfl, hd1, hd2⟩
  exact hadj.2 (hsing hd he)
