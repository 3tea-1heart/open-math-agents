import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H2_R1

/-! Every bridgeless cubic graph on at most 10 vertices is 3-edge-colorable or is the Petersen graph. -/

namespace CubT

def bit (g i j : ℕ) : Bool := g.testBit (10 * i + j)
def setb (g i j : ℕ) : ℕ := g ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))
def row (g i : ℕ) : ℕ := (g >>> (10 * i)) % 1024
def pop (x : ℕ) : ℕ := (List.range 10).countP (fun j => x.testBit j)
def deg (g i : ℕ) : ℕ := pop (row g i)

def edges (g n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j && bit g i j).map fun j => (i, j)

-- coloring: used masks for colors 0,1,2
def tryc (c u m : ℕ) (k : ℕ → Option (List ℕ)) (rest : Option (List ℕ)) : Option (List ℕ) :=
  if u &&& m = 0 then
    match k (u ||| m) with
    | some cs => some (c :: cs)
    | none => rest
  else rest

def colr : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Option (List ℕ)
  | [], _, _, _ => some []
  | (a, b) :: es, u0, u1, u2 =>
    let m := (1 <<< a) ||| (1 <<< b)
    tryc 0 u0 m (fun v => colr es v u1 u2)
      (tryc 1 u1 m (fun v => colr es u0 v u2)
        (tryc 2 u2 m (fun v => colr es u0 u1 v) none))

-- prefix cut of size 1
def cross (g n k : ℕ) : ℕ := ((edges g n).filter fun e => e.1 < k && k ≤ e.2).length
def bridge (g n : ℕ) : Bool := (List.range n).any fun k => 2 ≤ k && k + 2 ≤ n && cross g n k == 1

def leaf (g n : ℕ) : Bool := (colr (edges g n) 0 0 0).isSome || (decide (8 ≤ n) && bridge g n)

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

def init : ℕ := setb (setb (setb (setb 0 0 1) 0 2) 1 2) 0 3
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

lemma deg_eq (g i : ℕ) : deg g i = ((Finset.range 10).filter fun j => bit g i j).card := by
  simp only [deg, pop]
  rw [List.countP_eq_length_filter]
  have : ((Finset.range 10).filter fun j => bit g i j) = ((List.range 10).filter fun j => (row g i).testBit j).toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor <;> rintro ⟨h1,h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [row_testBit _ _ _ h1]
    · rwa [row_testBit _ _ _ h1] at h2
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

def used (u0 u1 u2 : ℕ) : ℕ → ℕ
  | 0 => u0 | 1 => u1 | _ => u2

lemma colr_spec : ∀ (es : List (ℕ × ℕ)) (u0 u1 u2 : ℕ) (cs : List ℕ), colr es u0 u1 u2 = some cs →
    cs.length = es.length ∧
    (∀ t (ht : t < es.length), cs.getD t 0 < 3 ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].1 = false ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].2 = false) ∧
    ∀ s t (hs : s < es.length) (ht : t < es.length), s < t → cs.getD s 0 = cs.getD t 0 →
      es[s].1 ≠ es[t].1 ∧ es[s].1 ≠ es[t].2 ∧ es[s].2 ≠ es[t].1 ∧ es[s].2 ≠ es[t].2 := by
  intro es
  induction es with
  | nil => intro u0 u1 u2 cs h; simp [colr] at h; subst h; simp
  | cons e es ih =>
    intro u0 u1 u2 cs h
    obtain ⟨a, b⟩ := e
    have step : ∀ c v0 v1 v2, c < 3 → (used u0 u1 u2 c &&& ((1 <<< a) ||| (1 <<< b))) = 0 →
        (∀ d, d < 3 → used v0 v1 v2 d = if d = c then used u0 u1 u2 d ||| ((1 <<< a) ||| (1 <<< b)) else used u0 u1 u2 d) →
        (colr es v0 v1 v2).map (c :: ·) = some cs →
        cs.length = ((a, b) :: es).length ∧
        (∀ t (ht : t < ((a, b) :: es).length), cs.getD t 0 < 3 ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].1 = false ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].2 = false) ∧
        ∀ s t (hs : s < ((a, b) :: es).length) (ht : t < ((a, b) :: es).length), s < t → cs.getD s 0 = cs.getD t 0 →
          ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].2 ∧
          ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].2 := by
      intro c v0 v1 v2 hc hfree hv hm
      obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨hl, h1, h2⟩ := ih v0 v1 v2 cs' hcs'
      have fa : (used u0 u1 u2 c).testBit a = false := by
        have := congrArg (fun z => Nat.testBit z a) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      have fb : (used u0 u1 u2 c).testBit b = false := by
        have := congrArg (fun z => Nat.testBit z b) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨hc, fa, fb⟩
        | succ t =>
          obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          rw [hv _ hd] at ha hb
          split_ifs at ha hb
          · simp only [Nat.testBit_or, Bool.or_eq_false_iff] at ha hb
            exact ⟨hd, ha.1, hb.1⟩
          · exact ⟨hd, ha, hb⟩
      · intro s t hs ht hst heq
        cases s with
        | zero =>
          cases t with
          | zero => omega
          | succ t =>
            obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hv _ hd, if_pos heq.symm] at ha hb
            simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at ha hb
            omega
        | succ s =>
          cases t with
          | zero => omega
          | succ t =>
            exact h2 s t (by simpa using hs) (by simpa using ht) (by omega) heq
    have tc : ∀ c u m k rest, tryc c u m k rest = some cs →
        (u &&& m = 0 ∧ (k (u ||| m)).map (c :: ·) = some cs) ∨ rest = some cs := by
      intro c u m k rest h
      unfold tryc at h
      split_ifs at h with hu
      · split at h
        · rename_i cs' hk; exact Or.inl ⟨hu, by rw [hk]; exact h⟩
        · exact Or.inr h
      · exact Or.inr h
    simp only [colr] at h
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 0 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 1 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 2 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    simp at h

lemma mem_edges {g n a b : ℕ} : (a, b) ∈ edges g n ↔ a < b ∧ b < n ∧ bit g a b := by
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hb⟩, rfl, rfl⟩; exact ⟨hij, hj, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, by omega, b, ⟨h2, h1, h3⟩, rfl, rfl⟩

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
  e12 : bit G0 1 2
  e03 : bit G0 0 3
  par : ∀ v, 4 ≤ v → v < n → ∃ p, p < v ∧ bit G0 p v
  mono : ∀ u v p, 4 ≤ u → u < v → v < n → p < 10 → bit G0 p v → ∃ q, q ≤ p ∧ bit G0 q u

lemma init_bit (x y : ℕ) (hy : y < 10) : bit init x y = decide
    ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) := by
  simp only [init]
  rw [testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy,
    testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy]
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
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.e01, C.e02, C.e03, (C.sym 0 1 (by omega) (by omega)) ▸ C.e01,
      (C.sym 0 2 (by omega) (by omega)) ▸ C.e02, (C.sym 0 3 (by omega) (by omega)) ▸ C.e03,
      C.e12, (C.sym 1 2 (by omega) (by omega)) ▸ C.e12]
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

lemma all_ok (n : ℕ) (h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10) : all n = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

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

lemma edges_eq {g g' n : ℕ} (hn : n ≤ 10) (h : ∀ x y, x < 10 → y < 10 → bit g x y = bit g' x y) :
    edges g n = edges g' n := by
  unfold edges
  apply List.flatMap_congr
  intro i hi
  have hi := List.mem_range.mp hi
  congr 1
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  rw [h i j (by omega) (by omega)]

lemma third [DecidableEq V] {a b c : V} (hreg : G.IsRegularOfDegree 3) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ d, G.Adj a d ∧ d ≠ b ∧ d ≠ c := by
  have h3 : (G.neighborFinset a).card = 3 := hreg a
  obtain ⟨d, hd⟩ : (((G.neighborFinset a).erase b).erase c).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem, Finset.card_erase_of_mem, h3]
    · omega
    · simpa using hab
    · simp [hac, hbc.symm]
  simp only [Finset.mem_erase, mem_neighborFinset] at hd
  exact ⟨d, hd.2.2, hd.2.1, hd.1⟩

lemma solve (hn10 : Fintype.card V ≤ 10) (hn6 : 4 ≤ Fintype.card V) (hev : Even (Fintype.card V))
    (hconn : G.Connected) (hbr : 8 ≤ Fintype.card V → G.IsBridgeless)
    (hreg : G.IsRegularOfDegree 3) (htri : ¬ G.CliqueFree 3) :
    ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  set n := Fintype.card V with hndef
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    unfold CliqueFree at htri
    push Not at htri
    obtain ⟨t, ht⟩ := htri
    obtain ⟨a, b, c, h1, h2, h3, _⟩ := is3Clique_iff.mp ht
    exact ⟨a, b, c, h1, h2, h3⟩
  obtain ⟨d, had, hdb, hdc⟩ := third G hreg hab hac hbc.ne
  let L0 : List V := [a, b, c, d]
  have hL0 : Good G L0 a := by
    refine ⟨?_, by simp [L0], fun v h1 h2 => by simp [L0] at h2; omega,
      fun u v p h1 h2 h3 => by simp [L0] at h3; omega⟩
    simp [L0, hab.ne, hac.ne, had.ne, hbc.ne, hdb.symm, hdc.symm]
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
    refine ⟨hn10, hn6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · rw [hA 1 2 (by omega) (by omega), hf0 1 (by omega), hf0 2 (by omega)]; exact hbc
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
  have hee := edges_eq hn10 hg'
  unfold leaf at hleaf
  rw [hee] at hleaf
  set E := edges G0 n with hE
  have hEm : ∀ i j, (i, j) ∈ E ↔ i < j ∧ j < n ∧ G.Adj (f i) (f j) := by
    intro i j; rw [hE, mem_edges]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mpr h3⟩
  cases hcol : colr E 0 0 0 with
  | none =>
    rw [hcol] at hleaf
    simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    obtain ⟨h8, hleaf⟩ := hleaf
    simp only [bridge, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    obtain ⟨k, hkn, ⟨hk2, hkn2⟩, hcr⟩ := hleaf
    unfold cross at hcr
    rw [hee] at hcr
    obtain ⟨⟨x, y⟩, hxy⟩ := List.length_eq_one_iff.mp hcr
    have hxm : (x, y) ∈ E.filter fun e => e.1 < k && k ≤ e.2 := by rw [hxy]; simp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hxm
    obtain ⟨hxE, hxk, hyk⟩ := hxm
    obtain ⟨_, hyn, hxyA⟩ := (hEm x y).mp hxE
    exfalso
    apply hbr h8 s(f x, f y) hxyA
    rw [isBridge_iff]
    rintro ⟨P⟩
    let T : Set V := {w | ∃ i < k, f i = w}
    obtain ⟨e, _, h1, h2⟩ := P.exists_boundary_dart T ⟨x, hxk, rfl⟩ (by
      rintro ⟨i, hi, e⟩; have := finj i y (by omega) hyn e; omega)
    obtain ⟨i, hi, hie⟩ := h1
    obtain ⟨j, hj, hje⟩ := fsurj e.snd
    have hjk : k ≤ j := by by_contra h; exact h2 ⟨j, by omega, hje⟩
    have hd : (G.deleteEdges {s(f x, f y)}).Adj (f i) (f j) := by rw [hie, hje]; exact e.adj
    rw [deleteEdges_adj] at hd
    have : (i, j) ∈ E.filter fun e => e.1 < k && k ≤ e.2 := by
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hEm i j).mpr ⟨by omega, hj, hd.1⟩, hi, hjk⟩
    rw [hxy] at this; simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact hd.2 rfl
  | some cs =>
    obtain ⟨hl, hcs, hdis⟩ := colr_spec E 0 0 0 cs hcol
    let idx : V → ℕ := fun v => (fsurj v).choose
    have hidx : ∀ v, idx v < n ∧ f (idx v) = v := fun v => (fsurj v).choose_spec
    let col : ℕ → ℕ → ℕ := fun i j => cs.getD (E.idxOf (min i j, max i j)) 0
    let cf : Sym2 V → Fin 3 := Sym2.lift ⟨fun u v => ⟨col (idx u) (idx v) % 3, Nat.mod_lt _ (by omega)⟩,
      fun u v => by simp only [col, min_comm (idx u), max_comm (idx u)]⟩
    have hpos : ∀ u v, G.Adj u v → ∃ t, ∃ ht : t < E.length,
        (E[t] = (idx u, idx v) ∨ E[t] = (idx v, idx u)) ∧ col (idx u) (idx v) = cs.getD t 0 := by
      intro u v huv
      have hne : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
      have hmem : (min (idx u) (idx v), max (idx u) (idx v)) ∈ E := by
        rw [hEm]
        refine ⟨by omega, max_lt (hidx u).1 (hidx v).1, ?_⟩
        rcases le_total (idx u) (idx v) with h | h
        · rw [min_eq_left h, max_eq_right h, (hidx u).2, (hidx v).2]; exact huv
        · rw [min_eq_right h, max_eq_left h, (hidx u).2, (hidx v).2]; exact huv.symm
      refine ⟨E.idxOf _, List.idxOf_lt_length_of_mem hmem, ?_, rfl⟩
      rw [List.getElem_idxOf]
      rcases le_total (idx u) (idx v) with h | h
      · left; rw [min_eq_left h, max_eq_right h]
      · right; rw [min_eq_right h, max_eq_left h]
    refine ⟨cf, fun u v w huv huw hvw heq => ?_⟩
    obtain ⟨s, hs, hse, hsc⟩ := hpos u v huv
    obtain ⟨t, ht, hte, htc⟩ := hpos u w huw
    have heq' : col (idx u) (idx v) % 3 = col (idx u) (idx w) % 3 := congrArg Fin.val heq
    rw [hsc, htc, Nat.mod_eq_of_lt (hcs s hs).1, Nat.mod_eq_of_lt (hcs t ht).1] at heq'
    have hvw' : idx v ≠ idx w := fun e => hvw (by rw [← (hidx v).2, ← (hidx w).2, e])
    have huv' : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
    have huw' : idx u ≠ idx w := fun e => huw.ne (by rw [← (hidx u).2, ← (hidx w).2, e])
    rcases lt_trichotomy s t with hst | rfl | hst
    · have := hdis s t hs ht hst heq'
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this
    · rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1] at e2 <;> simp at e2 <;> omega
    · have := hdis t s ht hs hst heq'.symm
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this

end CubT

namespace Cub

def bit (g i j : ℕ) : Bool := g.testBit (10 * i + j)
def setb (g i j : ℕ) : ℕ := g ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))
def row (g i : ℕ) : ℕ := (g >>> (10 * i)) % 1024
def pop (x : ℕ) : ℕ :=
  let x := (x &&& 0x155) + ((x >>> 1) &&& 0x155)
  let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33) + (x >>> 8)
  (x &&& 0xf) + (x >>> 4)
def deg (g i : ℕ) : ℕ := pop (row g i)

def edges (g n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j && bit g i j).map fun j => (i, j)

-- coloring: used masks for colors 0,1,2
def tryc (c u m : ℕ) (k : ℕ → Option (List ℕ)) (rest : Option (List ℕ)) : Option (List ℕ) :=
  if u &&& m = 0 then
    match k (u ||| m) with
    | some cs => some (c :: cs)
    | none => rest
  else rest

def colr : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Option (List ℕ)
  | [], _, _, _ => some []
  | (a, b) :: es, u0, u1, u2 =>
    let m := (1 <<< a) ||| (1 <<< b)
    tryc 0 u0 m (fun v => colr es v u1 u2)
      (tryc 1 u1 m (fun v => colr es u0 v u2)
        (tryc 2 u2 m (fun v => colr es u0 u1 v) none))


def PE : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)]
def pet : ℕ := 128929866157091644767854445582
def petL : List (List (ℕ × ℕ)) := [[(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 9), (5, 7), (5, 8), (6, 8), (7, 9)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 6), (5, 9), (6, 8), (7, 9)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 6), (5, 8), (6, 9), (7, 8)]]

def hasTri (g n : ℕ) : Bool := (edges g n).any fun e => (row g e.1 &&& row g e.2) != 0

def leaf (g n : ℕ) : Bool := hasTri g n || (colr (edges g n) 0 0 0).isSome || (n == 10 && petL.contains (edges g n))

def sw (b : Bool) (u v x : ℕ) : ℕ := if b then (if x = u then v else if x = v then u else x) else x
def rl (g x : ℕ) : ℕ := sw (!bit g 4 6) 6 7 (sw (!bit g 4 8) 8 9 x)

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

def used (u0 u1 u2 : ℕ) : ℕ → ℕ
  | 0 => u0 | 1 => u1 | _ => u2

lemma colr_spec : ∀ (es : List (ℕ × ℕ)) (u0 u1 u2 : ℕ) (cs : List ℕ), colr es u0 u1 u2 = some cs →
    cs.length = es.length ∧
    (∀ t (ht : t < es.length), cs.getD t 0 < 3 ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].1 = false ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].2 = false) ∧
    ∀ s t (hs : s < es.length) (ht : t < es.length), s < t → cs.getD s 0 = cs.getD t 0 →
      es[s].1 ≠ es[t].1 ∧ es[s].1 ≠ es[t].2 ∧ es[s].2 ≠ es[t].1 ∧ es[s].2 ≠ es[t].2 := by
  intro es
  induction es with
  | nil => intro u0 u1 u2 cs h; simp [colr] at h; subst h; simp
  | cons e es ih =>
    intro u0 u1 u2 cs h
    obtain ⟨a, b⟩ := e
    have step : ∀ c v0 v1 v2, c < 3 → (used u0 u1 u2 c &&& ((1 <<< a) ||| (1 <<< b))) = 0 →
        (∀ d, d < 3 → used v0 v1 v2 d = if d = c then used u0 u1 u2 d ||| ((1 <<< a) ||| (1 <<< b)) else used u0 u1 u2 d) →
        (colr es v0 v1 v2).map (c :: ·) = some cs →
        cs.length = ((a, b) :: es).length ∧
        (∀ t (ht : t < ((a, b) :: es).length), cs.getD t 0 < 3 ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].1 = false ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].2 = false) ∧
        ∀ s t (hs : s < ((a, b) :: es).length) (ht : t < ((a, b) :: es).length), s < t → cs.getD s 0 = cs.getD t 0 →
          ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].2 ∧
          ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].2 := by
      intro c v0 v1 v2 hc hfree hv hm
      obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨hl, h1, h2⟩ := ih v0 v1 v2 cs' hcs'
      have fa : (used u0 u1 u2 c).testBit a = false := by
        have := congrArg (fun z => Nat.testBit z a) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      have fb : (used u0 u1 u2 c).testBit b = false := by
        have := congrArg (fun z => Nat.testBit z b) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨hc, fa, fb⟩
        | succ t =>
          obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          rw [hv _ hd] at ha hb
          split_ifs at ha hb
          · simp only [Nat.testBit_or, Bool.or_eq_false_iff] at ha hb
            exact ⟨hd, ha.1, hb.1⟩
          · exact ⟨hd, ha, hb⟩
      · intro s t hs ht hst heq
        cases s with
        | zero =>
          cases t with
          | zero => omega
          | succ t =>
            obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hv _ hd, if_pos heq.symm] at ha hb
            simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at ha hb
            omega
        | succ s =>
          cases t with
          | zero => omega
          | succ t =>
            exact h2 s t (by simpa using hs) (by simpa using ht) (by omega) heq
    have tc : ∀ c u m k rest, tryc c u m k rest = some cs →
        (u &&& m = 0 ∧ (k (u ||| m)).map (c :: ·) = some cs) ∨ rest = some cs := by
      intro c u m k rest h
      unfold tryc at h
      split_ifs at h with hu
      · split at h
        · rename_i cs' hk; exact Or.inl ⟨hu, by rw [hk]; exact h⟩
        · exact Or.inr h
      · exact Or.inr h
    simp only [colr] at h
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 0 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 1 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 2 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    simp at h

lemma mem_edges {g n a b : ℕ} : (a, b) ∈ edges g n ↔ a < b ∧ b < n ∧ bit g a b := by
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hb⟩, rfl, rfl⟩; exact ⟨hij, hj, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, by omega, b, ⟨h2, h1, h3⟩, rfl, rfl⟩


def mkG (es : List (ℕ × ℕ)) : ℕ := es.foldl (fun g e => setb g e.1 e.2) 0

lemma all6 : all 6 = true := by decide +kernel
lemma all8 : all 8 = true := by decide +kernel
lemma all10 : all 10 = true := by decide +kernel
lemma all_ok (n : ℕ) (h : n = 6 ∨ n = 8 ∨ n = 10) : all n = true := by
  rcases h with rfl | rfl | rfl
  exacts [all6, all8, all10]

lemma PE_spec : ∀ i < 10, ∀ j < 10, (bit pet i j = true ↔ (min i j, max i j) ∈ PE) := by decide +kernel
lemma PE_lt : ∀ e ∈ PE, e.1 < e.2 ∧ e.2 < 10 := by decide +kernel

def rlOK (es : List (ℕ × ℕ)) : Bool :=
  let g := mkG es
  (List.range 10).all fun i => rl g i < 10 && rl g (rl g i) == i &&
    (List.range 10).all fun j => bit pet i j == bit g (rl g i) (rl g j)

lemma rl_ok : petL.all rlOK = true := by decide +kernel

lemma mkG_aux (x y : ℕ) (hy : y < 10) : ∀ (es : List (ℕ × ℕ)) (g : ℕ), (∀ e ∈ es, e.1 < 10 ∧ e.2 < 10) →
    (bit (es.foldl (fun g e => setb g e.1 e.2) g) x y = true ↔ bit g x y = true ∨ (x, y) ∈ es ∨ (y, x) ∈ es) := by
  intro es
  induction es with
  | nil => intro g _; simp
  | cons e es ih =>
    intro g hes
    obtain ⟨a, b⟩ := e
    have hab := hes (a, b) (by simp)
    rw [List.foldl_cons, ih _ (fun e he => hes e (List.mem_cons_of_mem _ he)),
      testBit_setb g a b x y hab.2 hab.1 hy]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq]
    tauto

lemma mkG_bit (es : List (ℕ × ℕ)) (hes : ∀ e ∈ es, e.1 < 10 ∧ e.2 < 10) (x y : ℕ) (hy : y < 10) :
    bit (mkG es) x y = true ↔ (x, y) ∈ es ∨ (y, x) ∈ es := by
  unfold mkG
  rw [mkG_aux x y hy es 0 hes]
  simp [bit]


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

lemma edges_eq {g g' n : ℕ} (hn : n ≤ 10) (h : ∀ x y, x < 10 → y < 10 → bit g x y = bit g' x y) :
    edges g n = edges g' n := by
  unfold edges
  apply List.flatMap_congr
  intro i hi
  have hi := List.mem_range.mp hi
  congr 1
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  rw [h i j (by omega) (by omega)]


structure Lab where
  f : ℕ → V
  idx : V → ℕ
  hidx : ∀ v, idx v < 10 ∧ f (idx v) = v
  hf : ∀ i, i < 10 → idx (f i) = i
  adj : ∀ i j, i < 10 → j < 10 → (bit pet i j = true ↔ G.Adj (f i) (f j))

omit [Fintype V] [DecidableRel G.Adj] in
lemma Lab.adj' (L : Lab G) (u v : V) : bit pet (L.idx u) (L.idx v) = true ↔ G.Adj u v := by
  have := L.adj _ _ (L.hidx u).1 (L.hidx v).1
  rwa [(L.hidx u).2, (L.hidx v).2] at this

def PC : List (List (ℕ × ℕ)) := [[(0, 1), (0, 2), (1, 4), (2, 6), (4, 6)],
  [(0, 1), (0, 3), (1, 5), (3, 9), (5, 9)],
  [(0, 2), (0, 3), (2, 7), (3, 8), (7, 8)],
  [(4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)]]

def pcOK (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun e => PE.contains e) && decide es.Nodup &&
    (List.range 10).all fun x => deg (mkG es) x % 2 == 0

lemma pc_ok : PC.all pcOK = true ∧ (PC.map List.length).sum = 21 ∧
    PE.all (fun e => PC.any (fun es => es.contains e)) = true := by decide +kernel

omit [Fintype V] [DecidableRel G.Adj] in
lemma Lab.finj (L : Lab G) {i j : ℕ} (hi : i < 10) (hj : j < 10) (h : L.f i = L.f j) : i = j := by
  rw [← L.hf i hi, ← L.hf j hj, h]

omit [Fintype V] [DecidableRel G.Adj] in
def Lab.es [DecidableEq V] (L : Lab G) (es : List (ℕ × ℕ)) : Finset (Sym2 V) :=
  (es.map fun e => s(L.f e.1, L.f e.2)).toFinset

omit [Fintype V] [DecidableRel G.Adj] in
lemma Lab.mem_es [DecidableEq V] (L : Lab G) (es : List (ℕ × ℕ)) (e : Sym2 V) :
    e ∈ L.es G es ↔ ∃ p ∈ es, s(L.f p.1, L.f p.2) = e := by
  simp [Lab.es]

lemma pc_cover [DecidableEq V] (L : Lab G) (es : List (ℕ × ℕ)) (hes : pcOK es = true) :
    ∃ C : Multiset (Cycle G), (∀ p ∈ es, ∃ c ∈ C, s(L.f p.1, L.f p.2) ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ es.length := by
  simp only [pcOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    List.mem_range, beq_iff_eq] at hes
  obtain ⟨⟨hPE, hnd⟩, hev⟩ := hes
  have hlt : ∀ e ∈ es, e.1 < 10 ∧ e.2 < 10 := fun e he => by
    have := PE_lt e (hPE e he); omega
  have hadj : ∀ p ∈ es, G.Adj (L.f p.1) (L.f p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := PE_lt p (hPE p hp)
    rw [← L.adj _ _ (by omega) h2, PE_spec _ (by omega) _ h2, min_eq_left h1.le, max_eq_right h1.le]
    exact hPE p hp
  obtain ⟨C, hC, hl⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1.even_set_cover G
    (L.es G es) (by
      intro e he
      obtain ⟨p, hp, rfl⟩ := (L.mem_es G es e).mp he
      exact mem_edgeFinset.mpr (hadj p hp)) (by
      intro v
      obtain ⟨hv, hfv⟩ := L.hidx v
      have hset : (L.es G es).filter (v ∈ ·) =
          ((Finset.range 10).filter fun j => bit (mkG es) (L.idx v) j).image fun j => s(v, L.f j) := by
        ext e
        simp only [Finset.mem_filter, Lab.mem_es, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨a, b⟩, hp, rfl⟩, hve⟩
          obtain ⟨ha, hb⟩ := hlt _ hp
          simp only at ha hb
          rcases Sym2.mem_iff.mp hve with h | h
          · have : L.idx v = a := by rw [h, L.hf a ha]
            refine ⟨b, ⟨hb, ?_⟩, by rw [h]⟩
            rw [this, mkG_bit es hlt _ _ hb]; exact Or.inl hp
          · have : L.idx v = b := by rw [h, L.hf b hb]
            refine ⟨a, ⟨ha, ?_⟩, by rw [h, Sym2.eq_swap]⟩
            rw [this, mkG_bit es hlt _ _ ha]; exact Or.inr hp
        · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
          refine ⟨?_, Sym2.mem_mk_left _ _⟩
          rw [mkG_bit es hlt _ _ hj] at hb
          rcases hb with h | h
          · exact ⟨_, h, by simp only; rw [hfv]⟩
          · exact ⟨_, h, by simp only; rw [hfv, Sym2.eq_swap]⟩
      rw [hset, Finset.card_image_of_injOn, ← deg_eq]
      · exact Nat.even_iff.mpr (hev _ hv)
      · intro i hi j hj e
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
        exact L.finj G hi.1 hj.1 (Sym2.congr_right.mp e))
  refine ⟨C, fun p hp => hC _ ((L.mem_es G es _).mpr ⟨p, hp, rfl⟩), hl.trans ?_⟩
  exact (List.toFinset_card_le _).trans (by simp)

lemma pcs_cover [DecidableEq V] (L : Lab G) : ∀ l : List (List (ℕ × ℕ)), (∀ es ∈ l, pcOK es = true) →
    ∃ C : Multiset (Cycle G), (∀ es ∈ l, ∀ p ∈ es, ∃ c ∈ C, s(L.f p.1, L.f p.2) ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ (l.map List.length).sum := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp, by simp⟩
  | cons es l ih =>
    intro h
    obtain ⟨C1, h1, l1⟩ := pc_cover G L es (h es (by simp))
    obtain ⟨C2, h2, l2⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨C1 + C2, ?_, ?_⟩
    · intro e he p hp
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨c, hc, hpc⟩ := h1 p hp
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hpc⟩
      · obtain ⟨c, hc, hpc⟩ := h2 e he p hp
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hpc⟩
    · rw [Arxiv.«2607.06396».totalLength_add]; simp only [List.map_cons, List.sum_cons]; omega

lemma pet_cover [DecidableEq V] (L : Lab G) (hreg : G.IsRegularOfDegree 3) (h10 : Fintype.card V = 10) :
    ∃ C : Multiset (SimpleGraph.Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  obtain ⟨hok, hsum, hall⟩ := pc_ok
  obtain ⟨C, hC, hl⟩ := pcs_cover G L PC (List.all_eq_true.mp hok)
  refine ⟨C, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    obtain ⟨hu, hfu⟩ := L.hidx u
    obtain ⟨hv, hfv⟩ := L.hidx v
    have hm := (PE_spec _ hu _ hv).mp ((L.adj' G u v).mpr huv)
    obtain ⟨es, hes, hin⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ hm)
    obtain ⟨c, hc, hce⟩ := hC es hes _ (List.contains_iff_mem.mp hin)
    refine ⟨c, hc, ?_⟩
    simp only at hce
    rcases le_total (L.idx u) (L.idx v) with h | h
    · rwa [min_eq_left h, max_eq_right h, hfu, hfv] at hce
    · rwa [min_eq_right h, max_eq_left h, hfu, hfv, Sym2.eq_swap] at hce
  · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff]
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, h10, smul_eq_mul] at hs
    omega

lemma solve (hn10 : Fintype.card V ≤ 10) (hn6 : 6 ≤ Fintype.card V) (hev : Even (Fintype.card V))
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hno : ¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (htri : G.CliqueFree 3) :
    Fintype.card V = 10 ∧ Nonempty (Lab G) := by
  classical
  set n := Fintype.card V with hndef
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b, c, d, hbc, hbd, hcd, hN⟩ := Finset.card_eq_three.mp (show (G.neighborFinset a).card = 3 from hreg a)
  have hab : G.Adj a b := by rw [← mem_neighborFinset, hN]; simp
  have hac : G.Adj a c := by rw [← mem_neighborFinset, hN]; simp
  have had : G.Adj a d := by rw [← mem_neighborFinset, hN]; simp
  have hdb := hbd.symm
  have hdc := hcd.symm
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
    refine ⟨hn10, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  have hcases : n = 6 ∨ n = 8 ∨ n = 10 := by
    obtain ⟨m, hm⟩ := hev; omega
  obtain ⟨g', hg', hleaf⟩ := go_spec C (n + 1) 1 4 init (inv0 C) (all_ok n hcases)
  have hee := edges_eq hn10 hg'
  have hnt : hasTri g' n = false := by
    unfold hasTri
    rw [hee, List.any_eq_false]
    rintro ⟨i, j⟩ hij h
    obtain ⟨hij1, hjn, hb⟩ := mem_edges.mp hij
    simp only [bne_iff_ne, ne_eq] at h
    obtain ⟨k, hk'⟩ := Nat.exists_testBit_of_ne_zero h
    have hk10 : k < 10 := by
      by_contra hkk
      have hr : row g' i < 2 ^ 10 := Nat.mod_lt _ (by omega)
      have := Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by omega) (show 10 ≤ k by omega)))
      rw [Nat.testBit_and, this] at hk'; simp at hk'
    rw [Nat.testBit_and, row_testBit _ _ _ hk10, row_testBit _ _ _ hk10, hg' i k (by omega) hk10,
      hg' j k (by omega) hk10, Bool.and_eq_true] at hk'
    have h1 := (hA i j (by omega) hjn).mp hb
    have h2 := ((hG0 i k (by omega) hk10).mp hk'.1).2.2
    have h3 := ((hG0 j k (by omega) hk10).mp hk'.2).2.2
    exact htri _ (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  unfold leaf at hleaf
  rw [hnt, hee] at hleaf
  set E := edges G0 n with hE
  have hEm : ∀ i j, (i, j) ∈ E ↔ i < j ∧ j < n ∧ G.Adj (f i) (f j) := by
    intro i j; rw [hE, mem_edges]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mpr h3⟩
  cases hcol : colr E 0 0 0 with
  | some cs =>
    exfalso
    apply hno
    obtain ⟨hl, hcs, hdis⟩ := colr_spec E 0 0 0 cs hcol
    let idx : V → ℕ := fun v => (fsurj v).choose
    have hidx : ∀ v, idx v < n ∧ f (idx v) = v := fun v => (fsurj v).choose_spec
    let col : ℕ → ℕ → ℕ := fun i j => cs.getD (E.idxOf (min i j, max i j)) 0
    let cf : Sym2 V → Fin 3 := Sym2.lift ⟨fun u v => ⟨col (idx u) (idx v) % 3, Nat.mod_lt _ (by omega)⟩,
      fun u v => by simp only [col, min_comm (idx u), max_comm (idx u)]⟩
    have hpos : ∀ u v, G.Adj u v → ∃ t, ∃ ht : t < E.length,
        (E[t] = (idx u, idx v) ∨ E[t] = (idx v, idx u)) ∧ col (idx u) (idx v) = cs.getD t 0 := by
      intro u v huv
      have hne : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
      have hmem : (min (idx u) (idx v), max (idx u) (idx v)) ∈ E := by
        rw [hEm]
        refine ⟨by omega, max_lt (hidx u).1 (hidx v).1, ?_⟩
        rcases le_total (idx u) (idx v) with h | h
        · rw [min_eq_left h, max_eq_right h, (hidx u).2, (hidx v).2]; exact huv
        · rw [min_eq_right h, max_eq_left h, (hidx u).2, (hidx v).2]; exact huv.symm
      refine ⟨E.idxOf _, List.idxOf_lt_length_of_mem hmem, ?_, rfl⟩
      rw [List.getElem_idxOf]
      rcases le_total (idx u) (idx v) with h | h
      · left; rw [min_eq_left h, max_eq_right h]
      · right; rw [min_eq_right h, max_eq_left h]
    refine ⟨cf, fun u v w huv huw hvw heq => ?_⟩
    obtain ⟨s, hs, hse, hsc⟩ := hpos u v huv
    obtain ⟨t, ht, hte, htc⟩ := hpos u w huw
    have heq' : col (idx u) (idx v) % 3 = col (idx u) (idx w) % 3 := congrArg Fin.val heq
    rw [hsc, htc, Nat.mod_eq_of_lt (hcs s hs).1, Nat.mod_eq_of_lt (hcs t ht).1] at heq'
    have hvw' : idx v ≠ idx w := fun e => hvw (by rw [← (hidx v).2, ← (hidx w).2, e])
    have huv' : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
    have huw' : idx u ≠ idx w := fun e => huw.ne (by rw [← (hidx u).2, ← (hidx w).2, e])
    rcases lt_trichotomy s t with hst | rfl | hst
    · have := hdis s t hs ht hst heq'
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this
    · rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1] at e2 <;> simp at e2 <;> omega
    · have := hdis t s ht hs hst heq'.symm
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this

  | none =>
    rw [hcol] at hleaf
    simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hleaf
    obtain ⟨h10, hP⟩ := hleaf
    have hr := List.all_eq_true.mp rl_ok E hP
    have hElt : ∀ e ∈ E, e.1 < 10 ∧ e.2 < 10 := by
      rintro ⟨i, j⟩ h
      obtain ⟨h1, h2, _⟩ := mem_edges.mp h
      simp only; omega
    have hmk : ∀ i j, i < 10 → j < 10 → bit (mkG E) i j = bit G0 i j := by
      intro i j hi hj
      apply Bool.eq_iff_iff.mpr
      rw [mkG_bit E hElt i j hj, hE, mem_edges, mem_edges]
      constructor
      · rintro (h | h)
        · exact h.2.2
        · rw [C.sym i j hi hj]; exact h.2.2
      · intro h
        obtain ⟨h1, h2, h3⟩ := C.out i j hi hj h
        rcases Nat.lt_or_gt_of_ne h3 with q | q
        · exact Or.inl ⟨q, h2, h⟩
        · exact Or.inr ⟨q, h1, (C.sym i j hi hj) ▸ h⟩
    simp only [rlOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    let R := rl (mkG E)
    let idx0 : V → ℕ := fun v => (fsurj v).choose
    have hidx0 : ∀ v, idx0 v < 10 ∧ f (idx0 v) = v := fun v => by
      obtain ⟨h1, h2⟩ := (fsurj v).choose_spec
      exact ⟨by show (fsurj v).choose < 10; omega, h2⟩
    let L : Lab G :=
      { f := fun i => f (R i)
        idx := fun v => R (idx0 v)
        hidx := fun v => ⟨(hr _ (hidx0 v).1).1.1, by
          show f (rl (mkG E) (rl (mkG E) (idx0 v))) = v
          rw [(hr _ (hidx0 v).1).1.2]; exact (hidx0 v).2⟩
        hf := fun i hi => by
          show R (idx0 (f (R i))) = i
          have hRi : R i < 10 := (hr i hi).1.1
          have : idx0 (f (R i)) = R i := finj _ _ (by have := (hidx0 (f (R i))).1; omega) (by omega) (hidx0 _).2
          rw [this]; exact (hr i hi).1.2
        adj := fun i j hi hj => by
          rw [(hr i hi).2 j hj, hmk _ _ (hr i hi).1.1 (hr j hj).1.1]
          exact hA _ _ (by have := (hr i hi).1.1; show R i < n; unfold R; omega)
            (by have := (hr j hj).1.1; show R j < n; unfold R; omega) }
    exact ⟨h10, ⟨L⟩⟩

end Cub

namespace AT
open SimpleGraph Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Col : Prop := ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

lemma even_card (hreg : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, sum_const, card_univ, smul_eq_mul] at h
  rw [Nat.even_iff]; omega

lemma four_le (hreg : G.IsRegularOfDegree 3) (v : V) : 4 ≤ Fintype.card V := by
  have := G.degree_lt_card_verts v
  rw [hreg v] at this; omega

lemma six_le (hreg : G.IsRegularOfDegree 3) (v : V) (htri : G.CliqueFree 3) : 6 ≤ Fintype.card V := by
  have h4 := four_le G hreg v
  obtain ⟨m, hm⟩ := even_card G hreg
  by_contra hlt
  have hc : Fintype.card V = 4 := by omega
  classical
  have htop : ∀ a b : V, a ≠ b → G.Adj a b := by
    intro a b hab
    have hs : G.neighborFinset a ⊆ univ.erase a := by
      intro x hx
      simp only [mem_neighborFinset] at hx
      simp [hx.ne.symm]
    have he := eq_of_subset_of_card_le hs (by rw [card_erase_of_mem (mem_univ a), card_univ, hc,
      card_neighborFinset_eq_degree, hreg a])
    rw [← mem_neighborFinset, he]; simp [hab.symm]
  obtain ⟨b, c, d, hbc, _, _, hN⟩ := card_eq_three.mp (show (G.neighborFinset v).card = 3 from hreg v)
  have hb : G.Adj v b := by rw [← mem_neighborFinset, hN]; simp
  have hc' : G.Adj v c := by rw [← mem_neighborFinset, hN]; simp
  exact htri _ (is3Clique_triple_iff.mpr ⟨hb, hc', htop b c hbc⟩)

lemma conn_case (h10 : Fintype.card V ≤ 10) (hconn : G.Connected)
    (hbr : 8 ≤ Fintype.card V → G.IsBridgeless) (hreg : G.IsRegularOfDegree 3) :
    Col G ∨ (Fintype.card V = 10 ∧ Nonempty (Cub.Lab G)) := by
  obtain ⟨a⟩ := hconn.nonempty
  by_cases hcol : Col G
  · exact Or.inl hcol
  by_cases htri : G.CliqueFree 3
  · exact Or.inr (Cub.solve G h10 (six_le G hreg a htri) (even_card G hreg) hconn hreg hcol htri)
  · exact Or.inl (CubT.solve G h10 (four_le G hreg a) (even_card G hreg) hconn hbr hreg htri)

open Classical in
lemma comp_reg (hreg : G.IsRegularOfDegree 3) (K : G.ConnectedComponent) :
    K.toSimpleGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree, ← hreg v.val, ← card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    exact (G.mem_neighborFinset _ _).mpr ((K.toSimpleGraph.mem_neighborFinset _ _).mp hw)
  · intro w _ w' _ h; exact Subtype.ext h
  · intro w hw
    have hw' := (G.mem_neighborFinset _ _).mp hw
    exact ⟨⟨w, K.mem_supp_of_adj_mem_supp v.property hw'⟩, (K.toSimpleGraph.mem_neighborFinset _ _).mpr hw', rfl⟩

omit [DecidableRel G.Adj] in
open Classical in
lemma comp_card (K : G.ConnectedComponent) :
    Fintype.card K = (univ.filter fun v => G.connectedComponentMk v = K).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => K.mem_supp_iff v)

open Classical in
lemma disc_col (h10 : Fintype.card V ≤ 10) (hreg : G.IsRegularOfDegree 3) {a b : V}
    (hab : ¬ G.Reachable a b) : Col G := by
  have hK : ∀ K : G.ConnectedComponent, Col K.toSimpleGraph := by
    intro K
    obtain ⟨x⟩ := (K.connected_toSimpleGraph).nonempty
    obtain ⟨y, hy⟩ : ∃ y : V, G.connectedComponentMk y ≠ K := by
      by_cases h : G.connectedComponentMk a = K
      · exact ⟨b, fun hb => hab (ConnectedComponent.exact (h.trans hb.symm))⟩
      · exact ⟨a, h⟩
    let K' := G.connectedComponentMk y
    have h4 := four_le K'.toSimpleGraph (comp_reg G hreg K') ⟨y, rfl⟩
    rw [comp_card] at h4
    have hsum : (univ.filter fun v => G.connectedComponentMk v = K).card +
        (univ.filter fun v => G.connectedComponentMk v = K').card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint]
      · exact card_le_univ _
      · rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hy (h2.symm.trans h1)
    have h6 : Fintype.card K ≤ 6 := by rw [comp_card]; omega
    rcases conn_case K.toSimpleGraph (by omega) K.connected_toSimpleGraph (fun h => by omega)
      (comp_reg G hreg K) with h | ⟨h, _⟩
    · exact h
    · omega
  choose c hc using hK
  let g : V → V → Fin 3 := fun u v =>
    if h : G.connectedComponentMk v = G.connectedComponentMk u then
      c (G.connectedComponentMk u) s(⟨u, rfl⟩, ⟨v, h⟩)
    else 0
  have key : ∀ (K : G.ConnectedComponent) (u v : V) (hu : G.connectedComponentMk u = K)
      (hv : G.connectedComponentMk v = K), g u v = c K s(⟨u, hu⟩, ⟨v, hv⟩) := by
    rintro K u v rfl hv
    simp only [g, dif_pos hv]
  have hsym : ∀ u v, g u v = g v u := by
    intro u v
    by_cases h : G.connectedComponentMk v = G.connectedComponentMk u
    · rw [key _ u v rfl h, key _ v u h rfl, Sym2.eq_swap]
    · have h' : ¬ G.connectedComponentMk u = G.connectedComponentMk v := fun e => h e.symm
      simp only [g, dif_neg h, dif_neg h']
  refine ⟨Sym2.lift ⟨g, hsym⟩, fun u v w huv huw hvw => ?_⟩
  have hv := ConnectedComponent.sound huv.reachable
  have hw := ConnectedComponent.sound huw.reachable
  show g u v ≠ g u w
  rw [key _ u v rfl hv.symm, key _ u w rfl hw.symm]
  exact hc _ ⟨u, rfl⟩ ⟨v, hv.symm⟩ ⟨w, hw.symm⟩ huv huw (fun e => hvw (congrArg Subtype.val e))

lemma tait [DecidableEq V] (hreg : G.IsRegularOfDegree 3) (h : Col G) :
    ∃ A B D : Finset (Sym2 V), A ∪ B ∪ D = G.edgeFinset ∧
    Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (∀ v, Even ((A ∪ B).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((A ∪ D).filter (v ∈ ·)).card) ∧
    (∀ v, Even ((B ∪ D).filter (v ∈ ·)).card) := by
  obtain ⟨c, hc⟩ := h
  let P : Fin 3 → Finset (Sym2 V) := fun i => G.edgeFinset.filter fun e => c e = i
  have one : ∀ i v, ((P i).filter (v ∈ ·)).card = 1 := by
    intro i v
    have hsurj := surj_on_of_inj_on_of_card_le (s := G.neighborFinset v)
      (t := (univ : Finset (Fin 3))) (fun a _ => c s(v, a))
      (fun _ _ => mem_univ _)
      (by
        intro a₁ a₂ ha₁ ha₂ heq
        by_contra hne
        exact hc v a₁ a₂ ((G.mem_neighborFinset v a₁).mp ha₁)
          ((G.mem_neighborFinset v a₂).mp ha₂) hne heq)
      (by rw [G.card_neighborFinset_eq_degree, hreg v]; simp)
    obtain ⟨y, hy, hyc⟩ := hsurj i (mem_univ _)
    have hy' := (G.mem_neighborFinset v y).mp hy
    rw [card_eq_one]
    refine ⟨s(v, y), ?_⟩
    ext e
    simp only [P, mem_filter, mem_edgeFinset, mem_singleton]
    constructor
    · rintro ⟨⟨he, hce⟩, hve⟩
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hve
      by_cases hz : z = y
      · rw [hz]
      · exact absurd (hce.trans hyc) (hc v z y he hy' hz)
    · rintro rfl
      exact ⟨⟨hy', hyc.symm⟩, Sym2.mem_mk_left _ _⟩
  have dis : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    simp only [P, Finset.disjoint_filter]
    intro e _ h1 h2; exact hij (h1.symm.trans h2)
  have two : ∀ i j, i ≠ j → ∀ v, Even ((P i ∪ P j).filter (v ∈ ·)).card := by
    intro i j hij v
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (dis i j hij)), one, one]
    decide
  refine ⟨P 0, P 1, P 2, ?_, dis 0 1 (by decide), dis 0 2 (by decide), dis 1 2 (by decide),
    two 0 1 (by decide), two 0 2 (by decide), two 1 2 (by decide)⟩
  ext e
  simp only [P, mem_union, mem_filter]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro he
    have : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases this (c e) with h | h | h <;> simp [he, h]

end AT

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ h10 hbr hreg _ hnt _ _
  have hr : G.IsRegularOfDegree 3 := hreg
  by_cases hc : ∀ a b : V, G.Reachable a b
  · rcases isEmpty_or_nonempty V with hV | hV
    · exact Arxiv.«2607.06396».exists_cover_of_edgeFinset_eq_empty G (by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e; induction e using Sym2.ind with | _ a b => exact hV.elim a)
    · rcases AT.conn_case G h10 ⟨hc⟩ (fun _ => hbr) hr with h | ⟨hn, ⟨L⟩⟩
      · exact absurd (AT.tait G hr h) hnt
      · exact Cub.pet_cover G L hr hn
  · push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    exact absurd (AT.tait G hr (AT.disc_col G h10 hr hab)) hnt
