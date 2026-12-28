import OMAStatements.S_arxiv_2006_10183
open OMA.S_arxiv_2006_10183
open Filter (Tendsto atTop)
open Finset
open scoped Topology
noncomputable section

namespace Boundary

/- The occupied sites encode the steps of a diagram boundary. Each preceding
gap gives one hook whose length is the distance between the gap and the site.
For a strict shape move the sites n-a to n+a. The identity double_cost
recovers the strict formula together with a correction for the number of parts. -/
def cost (p : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ p, ∑ b ∈ range a \ p, w (a - b)

def mass (p : Finset ℕ) : ℕ :=
  ∑ a ∈ p, (range a \ p).card

def Young (n : ℕ) (p : Finset ℕ) : Prop :=
  p.card = n ∧ mass p = n

def Strict (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∑ a ∈ s, a = n

def double (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range n \ s.image (fun a => n - a)) ∪ s.image (fun a => n + a)

def energy (n : ℕ) (p : Finset ℕ) : ℝ :=
  cost p (fun k => Real.log k) - Real.log n.factorial / 2

def shifted (n : ℕ) (s : Finset ℕ) : ℝ :=
  (energy (2 * n) (double n s) - s.card * Real.log 2) / 2 +
  (Real.log ((2 * n).factorial) / 4 - Real.log n.factorial / 2 - n * Real.log 2 / 2)

def best (P : Finset ℕ → Prop) (E : Finset ℕ → ℝ) : ℝ :=
  sInf {r | ∃ p, P p ∧ r = E p}

def Y (n : ℕ) := best (Young n) (energy n)
def S (n : ℕ) := best (Strict n) (shifted n)

def HasLimit (v : ℕ → ℝ) := ∃ c : ℝ, Tendsto (fun n : ℕ => v n / Real.sqrt n) atTop (𝓝 c)

variable {n : ℕ}

def pos (h : Fin n → Fin (n+1)) (i : Fin n) := (h i : ℕ) + (n - 1 - i.val)

def particles (h : Fin n → Fin (n+1)) := univ.image (pos h)

lemma pos_dec {h : Fin n → Fin (n+1)} (hm : Antitone h) : StrictAnti (pos h) := by
  intro i k hik
  have hk : (h k : ℕ) ≤ (h i : ℕ) := hm hik.le
  unfold pos
  omega

lemma holes_count {f : Fin n → ℕ} (hf : StrictAnti f) (i : Fin n) :
    (range (f i) \ univ.image f).card + (n - 1 - i.val) = f i := by
  have iden : range (f i) ∩ univ.image f = (Ioi i).image f := by
    ext x
    simp only [mem_inter, mem_range, mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, lt_of_not_ge fun e => hx.not_ge (hf.antitone e), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hf hk, k, rfl⟩
  have e := card_sdiff_add_card_inter (range (f i)) (univ.image f)
  rw [iden, card_image_of_injective _ hf.injective, Fin.card_Ioi, card_range] at e
  exact e

lemma particles_young {h : Fin n → Fin (n+1)} (hm : Antitone h) :
    (particles h).card = n ∧ mass (particles h) = ∑ i, (h i : ℕ) := by
  have hf := pos_dec hm
  constructor
  · simp [particles, card_image_of_injective _ hf.injective]
  · unfold mass particles
    rw [sum_image hf.injective.injOn]
    refine sum_congr rfl fun i _ => ?_
    exact Nat.add_right_cancel (holes_count hf i : (range (pos h i) \ univ.image (pos h)).card + (n - 1 - i.val) = (h i : ℕ) + (n - 1 - i.val))

lemma young_particles {p : Finset ℕ} (hp : Young n p) :
    ∃ h : Fin n → Fin (n+1), IsShape h ∧ particles h = p := by
  let f (i : Fin n) := p.orderEmbOfFin hp.1 i.rev
  have hf : StrictAnti f := by
    intro i j hij
    exact (p.orderEmbOfFin hp.1).strictMono (by simp [hij])
  have he : univ.image f = p := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact orderEmbOfFin_mem _ _ _
    · intro hx
      rw [← p.image_orderEmbOfFin_univ hp.1] at hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i.rev, mem_univ _, by simp [f]⟩
  have hb (i : Fin n) : (range (f i) \ p).card ≤ n := by
    have ha : f i ∈ p := orderEmbOfFin_mem _ _ _
    exact (single_le_sum (f := fun a => (range a \ p).card)
      (fun _ _ => Nat.zero_le _) ha).trans_eq hp.2
  let h (i : Fin n) : Fin (n+1) := ⟨_, Nat.lt_succ_of_le (hb i)⟩
  have hh : Antitone h := by
    intro i j hij
    change (range (f j) \ p).card ≤ (range (f i) \ p).card
    exact card_le_card (sdiff_subset_sdiff (range_mono (hf.antitone hij)) (Subset.refl _))
  have hpos : pos h = f := by
    funext i
    have e := holes_count hf i
    rw [he] at e
    exact e
  have eqp : particles h = p := by rw [particles, hpos, he]
  refine ⟨h, ⟨hh, ?_⟩, eqp⟩
  rw [← (particles_young hh).2, eqp, hp.2]

def gap (h : Fin n → Fin (n+1)) (j : ℕ) :=
  n + j - (univ.filter (fun k => j < (h k : ℕ))).card

lemma gap_inc (h : Fin n → Fin (n+1)) : StrictMono (gap h) := by
  intro i j hij
  have ha : (univ.filter (fun k => j < (h k : ℕ))).card ≤
      (univ.filter (fun k => i < (h k : ℕ))).card :=
    card_le_card (fun _ hk => mem_filter.mpr ⟨mem_univ _, hij.trans (mem_filter.mp hk).2⟩)
  have hb := card_filter_le univ (fun k => i < (h k : ℕ))
  rw [card_univ, Fintype.card_fin] at hb
  unfold gap
  omega

lemma gap_eq {h : Fin n → Fin (n+1)} (hm : Antitone h) (i : Fin n) (j : ℕ)
    (hj : j < (h i : ℕ)) : gap h j + hook h i j = pos h i := by
  have e : univ.filter (fun k => j < (h k : ℕ)) =
      Iic i ∪ univ.filter (fun k => i < k ∧ j < (h k : ℕ)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_Iic]
    rcases le_or_gt k i with hk|hk
    · have hk' : j < (h k : ℕ) := hj.trans_le (hm hk)
      simp [hk, hk']
    · simp [hk, hk.not_ge]
  have hd : Disjoint (Iic i) (univ.filter (fun k => i < k ∧ j < (h k : ℕ))) := by
    exact disjoint_left.mpr fun k hk hk' => (mem_filter.mp hk').2.1.not_ge (mem_Iic.mp hk)
  have hb := card_filter_le univ (fun k => j < (h k : ℕ))
  rw [card_univ, Fintype.card_fin, e, card_union_of_disjoint hd, Fin.card_Iic] at hb
  unfold gap hook pos
  rw [e, card_union_of_disjoint hd, Fin.card_Iic]
  omega

lemma gap_free {h : Fin n → Fin (n+1)} (hm : Antitone h) (j : ℕ) :
    gap h j ∉ particles h := by
  intro hmem
  obtain ⟨i, _, he⟩ := mem_image.mp hmem
  by_cases hj : j < (h i : ℕ)
  · have hg := gap_eq hm i j hj
    unfold hook at hg
    omega
  · have hb : univ.filter (fun k => j < (h k : ℕ)) ⊆ Iio i := by
      intro k hk
      apply mem_Iio.mpr
      by_contra! hle
      exact hj ((mem_filter.mp hk).2.trans_le (hm hle))
    have hc := card_le_card hb
    rw [Fin.card_Iio] at hc
    unfold pos gap at he
    omega

lemma holes_eq {h : Fin n → Fin (n+1)} (hm : Antitone h) (i : Fin n) :
    range (pos h i) \ particles h = (range (h i : ℕ)).image (gap h) := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have hlt := mem_range.mp hj
    have hg := gap_eq hm i j hlt
    unfold hook at hg
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega), gap_free hm j⟩
  · rw [card_image_of_injective _ (gap_inc h).injective, card_range]
    have e := holes_count (pos_dec hm) i
    unfold pos at e
    exact (Nat.add_right_cancel e).le

lemma cost_particles {h : Fin n → Fin (n+1)} (hm : Antitone h) (w : ℕ → ℝ) :
    cost (particles h) w = ∑ i, ∑ j ∈ range (h i : ℕ), w (hook h i j) := by
  unfold cost
  conv_lhs => arg 1; unfold particles
  rw [sum_image (pos_dec hm).injective.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [holes_eq hm, sum_image (gap_inc h).injective.injOn]
  refine sum_congr rfl fun j hj => ?_
  rw [← gap_eq hm i j (mem_range.mp hj), Nat.add_sub_cancel_left]

lemma log_max {α : Type} (A : α → Prop) (D : α → ℝ) (P : Finset ℕ → Prop) (E : Finset ℕ → ℝ)
    (f : α → Finset ℕ) (c : ℝ) (hfin : {a | A a}.Finite) (hne : ∃ a, A a)
    (hmap : ∀ a, A a → P (f a)) (hsur : ∀ p, P p → ∃ a, A a ∧ f a = p)
    (he : ∀ a, A a → 0 < D a ∧ c - Real.log (D a) = E (f a)) :
    c - Real.log (sSup {d | ∃ a, A a ∧ d = D a}) = best P E := by
  let T := {d | ∃ a, A a ∧ d = D a}
  have ht : T.Finite := (hfin.image D).subset (by
    rintro d ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩)
  obtain ⟨a₀, ha₀⟩ := hne
  have htne : T.Nonempty := ⟨D a₀, a₀, ha₀, rfl⟩
  obtain ⟨a, ha, ha'⟩ := htne.csSup_mem ht
  change c - Real.log (sSup T) = _
  rw [ha', (he a ha).2]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨f a, hmap _ ha, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, hb, rfl⟩ := hsur p hp
  rw [← (he a ha).2, ← (he b hb).2, ← ha']
  exact sub_le_sub_left (Real.log_le_log (he b hb).1
    (le_csSup ht.bddAbove ⟨b, hb, rfl⟩)) _

def ordinaryD (h : Fin n → Fin (n+1)) : ℝ := (n.factorial : ℝ) /
    (∏ i : Fin n, ∏ j ∈ range (h i : ℕ), (hook h i j : ℝ))

lemma ordinary_energy {h : Fin n → Fin (n+1)} (hh : IsShape h) :
    0 < ordinaryD h ∧ Real.log n.factorial / 2 - Real.log (ordinaryD h) =
      energy n (particles h) := by
  have hp (i : Fin n) (j : ℕ) (hj : j ∈ range (h i : ℕ)) : 0 < (hook h i j : ℝ) := by
    have hlt := mem_range.mp hj
    exact_mod_cast (show 0 < hook h i j by unfold hook; omega)
  have hq (i : Fin n) : 0 < ∏ j ∈ range (h i : ℕ), (hook h i j : ℝ) := prod_pos (hp i)
  have hprod := prod_pos (s := univ) (fun i _ => hq i)
  have hn : 0 < (n.factorial : ℝ) := by positivity
  unfold ordinaryD energy
  refine ⟨div_pos hn hprod, ?_⟩
  rw [Real.log_div hn.ne' hprod.ne', Real.log_prod (fun i _ => (hq i).ne'),
    cost_particles hh.1]
  simp_rw [Real.log_prod (fun j hj => (hp _ j hj).ne')]
  ring

lemma ordinary_eq (n : ℕ) : Real.log n.factorial / 2 - Real.log (ordinaryMax n) = Y n := by
  apply log_max (IsShape (n := n)) ordinaryD (Young n) (energy n) particles _
    (Set.toFinite _) _ _ (fun _ => young_particles) (fun _ => ordinary_energy)
  · exact ⟨fun i => ⟨1, by have := i.isLt; omega⟩, fun _ _ _ => le_rfl, by simp⟩
  · intro h hh
    exact ⟨(particles_young hh.1).1, (particles_young hh.1).2.trans hh.2⟩

variable {s : Finset ℕ}

lemma Strict.le (hs : Strict n s) {a : ℕ} (ha : a ∈ s) : a ≤ n :=
  (single_le_sum (f := id) (fun x _ => Nat.zero_le x) ha).trans_eq hs.2

lemma Strict.finite (n : ℕ) : {s | Strict n s}.Finite := by
  apply (finite_toSet ((range (n+1)).powerset)).subset
  intro s hs
  change Strict n s at hs
  exact mem_powerset.mpr (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (hs.le ha)))

lemma Strict.exists_set (n : ℕ) : ∃ s, Strict n s := by
  by_cases h : n = 0
  · exact ⟨∅, by simp [Strict,h]⟩
  · exact ⟨{n}, by simp [Strict, Nat.pos_of_ne_zero h]⟩

def low (n : ℕ) (s : Finset ℕ) := range n \ s.image (fun a => n - a)

lemma Strict.inj (hs : Strict n s) : Set.InjOn (fun a => n - a) ↑s := by
  intro a ha b hb e
  dsimp at e
  have := hs.le ha
  have := hs.le hb
  omega

lemma high_inj (n : ℕ) : Function.Injective (fun a : ℕ => n + a) :=
  fun _ _ h => Nat.add_left_cancel h

lemma low_disjoint (n : ℕ) (s : Finset ℕ) :
    Disjoint (low n s) (s.image (fun a => n + a)) := by
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx'
  have := mem_range.mp (mem_sdiff.mp hx).1
  omega

lemma mem_double_lt {x : ℕ} (hx : x < n) :
    x ∈ double n s ↔ x ∉ s.image (fun a => n - a) := by
  have h : x ∉ s.image (fun a => n + a) := by
    rintro he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    omega
  simp [double, hx, h]

lemma mem_double_high (b : ℕ) : n + b ∈ double n s ↔ b ∈ s := by
  simp [double]

lemma high_holes (hs : Strict n s) (a : ℕ) :
    range (n+a) \ double n s =
      s.image (fun b => n-b) ∪ (range a \ s).image (fun b => n+b) := by
  ext x
  by_cases hx : x < n
  · have hx' : x ∉ (range a \ s).image (fun b => n+b) := by
      intro h
      obtain ⟨b, _, rfl⟩ := mem_image.mp h
      omega
    rw [mem_sdiff, mem_range, mem_double_lt hx, mem_union]
    simp [show x < n + a by omega, hx']
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hx)
    have hh : n+b ∉ s.image (fun c => n-c) := by
      intro h
      obtain ⟨c, hc, e⟩ := mem_image.mp h
      have := hs.1 c hc
      have := hs.le hc
      omega
    rw [mem_sdiff, mem_range, mem_double_high, mem_union]
    simp [hh]

lemma high_cost (hs : Strict n s) (w : ℕ → ℝ) (a : ℕ) :
    (∑ x ∈ range (n+a) \ double n s, w (n+a-x)) =
    (∑ b ∈ s, w (a+b)) + ∑ b ∈ range a \ s, w (a-b) := by
  have hd : Disjoint (s.image (fun b => n-b)) ((range a \ s).image (fun b => n+b)) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨c, _, he⟩ := mem_image.mp hx'
    have := hs.1 b hb
    have := hs.le hb
    omega
  rw [high_holes hs, sum_union hd, sum_image hs.inj, sum_image (high_inj n).injOn]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have := hs.le hb
    rw [show n+a-(n-b) = a+b by omega]
  · refine sum_congr rfl fun b _ => ?_
    rw [show n+a-(n+b) = a-b by omega]

lemma low_holes (_hs : Strict n s) {x : ℕ} (hx : x ∈ low n s) :
    range x \ double n s = (s.filter (fun a => n-a < x)).image (fun a => n-a) := by
  have hl := mem_range.mp (mem_sdiff.mp hx).1
  ext y
  simp only [mem_sdiff, mem_range, mem_image, mem_filter]
  constructor
  · rintro ⟨hy, hy'⟩
    rw [mem_double_lt (hy.trans hl), not_not] at hy'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy'
    exact ⟨a, ⟨ha, hy⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hy⟩, rfl⟩
    rw [mem_double_lt (hy.trans hl), not_not]
    exact ⟨hy, mem_image.mpr ⟨a,ha,rfl⟩⟩

lemma low_cross (hs : Strict n s) (w : ℕ → ℝ) {a : ℕ} (ha : a ∈ s) :
    (∑ x ∈ (low n s).filter (fun x => n - a < x), w (x - (n-a))) =
      (∑ b ∈ range a \ s, w (a-b)) - w a := by
  have ha' := hs.1 a ha
  have hb := hs.le ha
  have h0 : 0 ∈ range a \ s := mem_sdiff.mpr ⟨mem_range.mpr ha',
    fun h => (lt_irrefl 0) (hs.1 0 h)⟩
  have er := sum_erase_eq_sub (f := fun b => w (a-b)) h0
  rw [Nat.sub_zero] at er
  rw [← er]
  refine sum_nbij' (fun x => n-x) (fun b => n-b) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨hx, hnx⟩ := mem_sdiff.mp hx
    have hx' := mem_range.mp hx
    refine mem_erase.mpr ⟨by omega, mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    exact fun h => hnx (mem_image.mpr ⟨n-x, h, by omega⟩)
  · intro b hb'
    obtain ⟨hb0,hb'⟩ := mem_erase.mp hb'
    obtain ⟨hb', hns⟩ := mem_sdiff.mp hb'
    have hlt := mem_range.mp hb'
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    intro he
    obtain ⟨c,hc,hce⟩ := mem_image.mp he
    have := hs.le hc
    exact hns ((show c = b by omega) ▸ hc)
  · intro x hx
    have := mem_range.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
    omega
  · intro b hb'
    have := mem_range.mp (mem_sdiff.mp (mem_erase.mp hb').2).1
    omega
  · intro x hx
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    have := mem_range.mp (mem_sdiff.mp hx).1
    congr 1
    omega

lemma low_cost (hs : Strict n s) (w : ℕ → ℝ) :
    (∑ x ∈ low n s, ∑ y ∈ range x \ double n s, w (x-y)) =
    ∑ a ∈ s, ((∑ b ∈ range a \ s, w (a-b)) - w a) := by
  calc
    _ = ∑ x ∈ low n s, ∑ a ∈ s, if n-a < x then w (x-(n-a)) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [low_holes hs hx, sum_image (hs.inj.mono (filter_subset _ _)), sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter, low_cross hs w ha]

lemma double_cost_raw (hs : Strict n s) (w : ℕ → ℝ) :
    cost (double n s) w =
    (2 * cost s w + ∑ a ∈ s, ∑ b ∈ s, w (a+b)) - ∑ a ∈ s, w a := by
  unfold cost
  change (∑ x ∈ low n s ∪ s.image (fun a => n+a), ∑ y ∈ range x \ double n s,
    w (x-y)) = _
  rw [sum_union (low_disjoint n s), low_cost hs, sum_image (high_inj n).injOn]
  simp_rw [high_cost hs w]
  rw [sum_sub_distrib, sum_add_distrib]
  ring

lemma cost_split (s : Finset ℕ) (w : ℕ → ℝ) :
    cost s w =
      (∑ a ∈ s, ∑ b ∈ range a, w (a-b)) -
      ∑ a ∈ s, ∑ b ∈ s.filter (· < a), w (a-b) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he : range a \ s = range a \ s.filter (· < a) := by
    ext b
    simp only [mem_sdiff, mem_range, mem_filter]
    tauto
  rw [he, sum_sdiff_eq_sub (show s.filter (· < a) ⊆ range a from
    fun _ hb => mem_range.mpr (mem_filter.mp hb).2)]

lemma pair_sum (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, w (a+b)) =
      (∑ a ∈ s, w (a+a)) + 2 * ∑ a ∈ s, ∑ b ∈ s.filter (· < a), w (a+b) := by
  have e (a : ℕ) (ha : a ∈ s) : (∑ b ∈ s, w (a+b)) =
      w (a+a) + (∑ b ∈ s.filter (· < a), w (a+b)) +
      ∑ b ∈ s.filter (a < ·), w (a+b) := by
    rw [← add_sum_erase _ (fun b => w (a+b)) ha, add_assoc]
    have hu : s.erase a = (s.filter (· < a)) ∪ (s.filter (a < ·)) := by
      ext b
      simp only [mem_erase, mem_union, mem_filter]
      grind
    have hd : Disjoint (s.filter (· < a)) (s.filter (a < ·)) :=
      disjoint_left.mpr fun b hb hb' => (mem_filter.mp hb).2.not_gt (mem_filter.mp hb').2
    rw [hu, sum_union hd]
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, two_mul, add_assoc]
  congr 2
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by rw [add_comm b a]))

lemma double_cost (hs : Strict n s) (w : ℕ → ℝ) :
    cost (double n s) w =
      2 * ((∑ a ∈ s, ∑ b ∈ range a, w (a-b)) +
        ∑ a ∈ s, ∑ b ∈ s.filter (· < a), (w (a+b) - w (a-b))) +
      ∑ a ∈ s, (w (a+a) - w a) := by
  rw [double_cost_raw hs, cost_split, pair_sum]
  simp_rw [sum_sub_distrib]
  ring

lemma cost_one (p : Finset ℕ) : cost p (fun _ => 1) = (mass p : ℝ) := by
  simp [cost, mass]

lemma double_mass (hs : Strict n s) : mass (double n s) = 2*n := by
  have e := double_cost hs (fun _ => 1)
  rw [cost_one] at e
  have hsn : (∑ x ∈ s, (x : ℝ)) = n := by rw [← Nat.cast_sum, hs.2]
  simp [hsn] at e
  exact_mod_cast e

lemma double_card (hs : Strict n s) : (double n s).card = n := by
  have hsub : s.image (fun b => n-b) ⊆ range n := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have := hs.le ha
    have := hs.1 a ha
    exact mem_range.mpr (by omega)
  have hl := card_le_card hsub
  change (low n s ∪ s.image (fun a => n+a)).card = n
  rw [card_union_of_disjoint (low_disjoint n s), low, card_sdiff_of_subset hsub,
    card_image_of_injective _ (high_inj n), ← card_image_of_injOn hs.inj, Nat.sub_add_cancel hl,
    card_range]

lemma log_fact (a : ℕ) : (∑ b ∈ range a, Real.log (a-b : ℕ)) = Real.log a.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    Real.log_prod (fun i _ => by positivity),
    ← sum_range_reflect (fun i => Real.log (↑(i+1) : ℝ)) a]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show a - 1 - i + 1 = a-i by omega]

def strictD (n : ℕ) (s : Finset ℕ) : ℝ :=
  (n.factorial : ℝ) / (∏ a ∈ s, (a.factorial : ℝ)) *
    (∏ a ∈ s, ∏ b ∈ s.filter (· < a), ((a : ℝ) - b) / ((a : ℝ) + b))

def logH (s : Finset ℕ) : ℝ :=
  (∑ a ∈ s, Real.log a.factorial) +
  ∑ a ∈ s, ∑ b ∈ s.filter (· < a), (Real.log (a+b : ℕ) - Real.log (a-b : ℕ))

lemma double_log (hs : Strict n s) :
    cost (double n s) (fun a => Real.log a) = 2 * logH s + s.card * Real.log 2 := by
  rw [double_cost hs]
  unfold logH
  simp_rw [log_fact]
  congr 1
  calc
    _ = ∑ _ ∈ s, Real.log 2 := by
      refine sum_congr rfl fun a ha => ?_
      have hp : (a : ℝ) ≠ 0 := by exact_mod_cast (hs.1 a ha).ne'
      rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp]
      ring
    _ = _ := by simp

lemma strict_log (hs : Strict n s) : 0 < strictD n s ∧
    Real.log (strictD n s) = Real.log n.factorial - logH s := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hfact (a : ℕ) (_ : a ∈ s) : 0 < (a.factorial : ℝ) := by positivity
  have hpair (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s.filter (· < a)) :
      0 < ((a : ℝ) - b) / ((a : ℝ) + b) := by
    have ha' := hs.1 a ha
    have hb' : (b : ℝ) < a := by exact_mod_cast (mem_filter.mp hb).2
    exact div_pos (sub_pos.mpr hb') (by positivity)
  have hrow (a : ℕ) (ha : a ∈ s) := prod_pos (hpair a ha)
  have hpos := div_pos hn (prod_pos hfact)
  have hpos' := prod_pos hrow
  unfold strictD logH
  refine ⟨mul_pos hpos hpos', ?_⟩
  rw [Real.log_mul hpos.ne' hpos'.ne', Real.log_div hn.ne' (prod_pos hfact).ne',
    Real.log_prod (fun a ha => (hfact a ha).ne'), Real.log_prod (fun a ha => (hrow a ha).ne'),
    ← sub_sub, sub_eq_add_neg _ (∑ a ∈ s, ∑ b ∈ s.filter (· < a),
      (Real.log (a+b : ℕ) - Real.log (a-b : ℕ))), ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [Real.log_prod (fun b hb => (hpair a ha b hb).ne'), ← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hab : b < a := (mem_filter.mp hb).2
  have hlt : (b : ℝ) < a := by exact_mod_cast hab
  have ha' := hs.1 a ha
  rw [Real.log_div (sub_pos.mpr hlt).ne' (by positivity), Nat.cast_add, Nat.cast_sub hab.le]
  ring

lemma strict_energy (hs : Strict n s) :
    0 < strictD n s ∧ Real.log n.factorial / 2 - (n : ℝ) * Real.log 2 / 2 -
      Real.log (strictD n s) = shifted n s := by
  refine ⟨(strict_log hs).1, ?_⟩
  unfold shifted energy
  rw [(strict_log hs).2, double_log hs]
  ring

lemma strict_eq (n : ℕ) : Real.log n.factorial / 2 - (n : ℝ) * Real.log 2 / 2 -
    Real.log (strictMax n) = S n := by
  have e := log_max (Strict n) (strictD n) (Strict n) (shifted n) id (Real.log n.factorial / 2 - (n : ℝ) * Real.log 2 / 2)
    (Strict.finite n) (Strict.exists_set n) (fun _ h => h) (fun p h => ⟨p,h,rfl⟩)
    (fun _ => strict_energy)
  simpa only [Strict, and_assoc, strictD, strictMax, S] using e

/- A discrete quadratic form for logarithmic costs. The coefficient at separation
zero is free because particles are binary. Index k denotes a window of size k+1. -/

def slope (L : ℕ → ℝ) (k : ℕ) := L (k+1) - L k

def weight (L : ℕ → ℝ) (k : ℕ) := slope L k - slope L (k+1)

def kern (i j : ℕ) := Nat.dist i j

lemma decompose (L : ℕ → ℝ) (m d : ℕ) (hd : d ≤ m) :
    (∑ k ∈ range m, weight L k * ((k+1-d : ℕ) : ℝ)) +
      slope L m * ((m-d : ℕ) : ℝ) = L m - L d := by
  induction m with
  | zero =>
    have : d = 0 := by omega
    simp [this]
  | succ m ih =>
    by_cases h : d = m+1
    · subst d
      rw [sum_eq_zero (fun k hk => by
        rw [Nat.sub_eq_zero_of_le (show k+1 ≤ m+1 by have := mem_range.mp hk; omega)]
        simp)]
      simp
    · have hd' : d ≤ m := by omega
      rw [sum_range_succ, show m+1-d = m-d+1 by omega, Nat.cast_add, Nat.cast_one]
      rw [eq_sub_iff_add_eq.mpr (ih hd')]
      unfold weight slope
      ring

def window (m k x : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, if x ∈ Ico i (i+k) then v i else 0

def squareSum (m k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (m+k), (window m k x v)^2

lemma overlap (m k i j : ℕ) (hi : i < m) (_hj : j < m) (u v : ℝ) :
    (∑ x ∈ range (m+k), (if x ∈ Ico i (i+k) then u else 0) *
      (if x ∈ Ico j (j+k) then v else 0)) =
    ((k-kern i j : ℕ) : ℝ) * (u * v) := by
  have eq : (range (m+k)).filter (fun x => x ∈ Ico i (i+k) ∧ x ∈ Ico j (j+k)) =
      Ico (max i j) (min (i+k) (j+k)) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ∑ _x ∈ (range (m+k)).filter (fun x => x ∈ Ico i (i+k) ∧ x ∈ Ico j (j+k)), u*v := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hi' : x ∈ Ico i (i+k) <;> by_cases hj' : x ∈ Ico j (j+k) <;> simp [hi', hj']
    _ = _ := by
      rw [eq, sum_const, nsmul_eq_mul, Nat.card_Ico]
      have e : min (i+k) (j+k) - max i j = k - kern i j := by
        unfold kern Nat.dist
        omega
      rw [e]

lemma squareSum_eq (m k : ℕ) (v : ℕ → ℝ) :
    squareSum m k v =
      ∑ i ∈ range m, ∑ j ∈ range m, ((k-kern i j : ℕ) : ℝ) * (v i * v j) := by
  unfold squareSum window
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj => overlap m k i j (mem_range.mp hi) (mem_range.mp hj) _ _

def quad (m : ℕ) (L : ℕ → ℝ) (v : ℕ → ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (v i * v j)

def penalty (m : ℕ) (L v : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range m, weight L k * squareSum m (k+1) v) + slope L m * squareSum m m v

lemma penalty_eq (m : ℕ) (L v : ℕ → ℝ) :
    penalty m L v = L m * (∑ i ∈ range m, v i)^2 - quad m L v := by
  have eq (i j : ℕ) (hi : i ∈ range m) (hj : j ∈ range m) : kern i j ≤ m := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold kern Nat.dist
    omega
  unfold penalty quad
  simp_rw [squareSum_eq, sq, sum_mul, mul_sum]
  rw [sum_comm (s := range m) (t := range m) (f := fun k i =>
    ∑ j ∈ range m, weight L k * (((k+1-kern i j : ℕ) : ℝ) * (v i * v j)))]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have e := congrArg (fun x => x * (v i * v j)) (decompose L m (kern i j) (eq i j hi hj))
  simpa only [add_mul, sum_mul, sub_mul, mul_assoc] using e

def logK (k : ℕ) : ℝ := if k = 0 then -Real.log (2 * Real.pi) else Real.log k

lemma logK_inc (k : ℕ) : 0 ≤ slope logK k := by
  unfold slope logK
  cases k with
  | zero =>
    simp only [zero_add, one_ne_zero, if_false, Nat.cast_one, Real.log_one,
      if_true, sub_neg_eq_add]
    have hp := Real.pi_gt_three
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith)]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, sub_nonneg]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_succ _

lemma logK_weight (k : ℕ) : 0 ≤ weight logK k := by
  unfold weight slope logK
  cases k with
  | zero =>
    norm_num
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false]
    have e : ((↑(k+1) : ℝ) * ↑(k+1+1+1)) ≤ (↑(k+1+1) : ℝ) * ↑(k+1+1) := by
      push_cast
      nlinarith
    have hl := Real.log_le_log (by positivity) e
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hl
    linarith

lemma squareSum_nonneg (m k : ℕ) (v : ℕ → ℝ) : 0 ≤ squareSum m k v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma penalty_lower (m r : ℕ) (hr : r ≤ m) (v : ℕ → ℝ) :
    (∑ k ∈ range r, weight logK k * squareSum m (k+1) v) ≤ penalty m logK v := by
  have h := sum_le_sum_of_subset_of_nonneg (range_mono hr)
    (f := fun k => weight logK k * squareSum m (k+1) v)
    (fun k _ _ => mul_nonneg (logK_weight k) (squareSum_nonneg _ _ _))
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (logK_inc m) (squareSum_nonneg _ _ _)))

def occ (p : Finset ℕ) (x : ℕ) : ℝ := if x ∈ p then 1 else 0

lemma occ_sum {p : Finset ℕ} {m : ℕ} (hp : p ⊆ range m) (f : ℕ → ℝ) :
    (∑ i ∈ range m, occ p i * f i) = ∑ i ∈ p, f i := by
  simp only [occ, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [filter_mem_eq_inter, inter_eq_right.mpr hp]

lemma sum_occ {p : Finset ℕ} {m : ℕ} (hp : p ⊆ range m) :
    ∑ i ∈ range m, occ p i = (p.card : ℝ) := by
  simpa using occ_sum hp (fun _ => 1)

lemma quad_occ {p : Finset ℕ} {m : ℕ} (hp : p ⊆ range m) (L : ℕ → ℝ) :
    quad m L (occ p) = ∑ i ∈ p, ∑ j ∈ p, L (kern i j) := by
  unfold quad
  rw [← occ_sum hp (fun i => ∑ j ∈ p, L (kern i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [← occ_sum hp (fun j => L (kern i j)), mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma symm_sum (s : Finset ℕ) (L : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, L (kern i j)) =
      s.card * L 0 + 2 * ∑ i ∈ s, ∑ j ∈ s.filter (· < i), L (i-j) := by
  have e (i : ℕ) (hi : i ∈ s) : (∑ j ∈ s, L (kern i j)) =
      L 0 + (∑ j ∈ s.filter (· < i), L (i-j)) +
      ∑ j ∈ s.filter (i < ·), L (j-i) := by
    rw [← add_sum_erase _ (fun j => L (kern i j)) hi, add_assoc]
    have hu : s.erase i = (s.filter (· < i)) ∪ (s.filter (i < ·)) := by
      ext b
      simp only [mem_erase, mem_union, mem_filter]
      grind
    have hd : Disjoint (s.filter (· < i)) (s.filter (i < ·)) :=
      disjoint_left.mpr fun b hb hb' => (mem_filter.mp hb).2.not_gt (mem_filter.mp hb').2
    rw [hu, sum_union hd, show kern i i = 0 by simp [kern, Nat.dist]]
    congr 2
    · exact sum_congr rfl fun j hj => congrArg L
        (Nat.dist_eq_sub_of_le_right (mem_filter.mp hj).2.le)
    · exact sum_congr rfl fun j hj => congrArg L
        (Nat.dist_eq_sub_of_le (mem_filter.mp hj).2.le)
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    two_mul, add_assoc]
  congr 2
  simp_rw [sum_filter]
  rw [sum_comm]

def base (L : ℕ → ℝ) (i : ℕ) : ℝ := (∑ j ∈ range i, L (i-j)) + L 0 / 2

def action (m : ℕ) (L v : ℕ → ℝ) :=
  (∑ i ∈ range m, v i * base L i) - quad m L v / 2

lemma cost_action {p : Finset ℕ} {m : ℕ} (hp : p ⊆ range m) (L : ℕ → ℝ) :
    cost p L = action m L (occ p) := by
  unfold action
  rw [occ_sum hp, quad_occ hp, symm_sum, cost_split]
  unfold base
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

lemma cost_logK (p : Finset ℕ) : cost p logK = cost p (fun k => Real.log k) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have h : j < i := mem_range.mp (mem_sdiff.mp hj).1
  simp [logK, Nat.sub_ne_zero_of_lt h]

def fieldAt (m : ℕ) (L q : ℕ → ℝ) (i : ℕ) :=
  base L i - ∑ j ∈ range m, L (kern i j) * q j

lemma action_expand (m : ℕ) (L v q : ℕ → ℝ) :
    action m L v = action m L q +
      (∑ i ∈ range m, (v i - q i) * fieldAt m L q i) -
      quad m L (fun i => v i - q i) / 2 := by
  have cross :
      (∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (q i * v j)) =
        ∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (v i * q j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show kern j i = kern i j from Nat.dist_comm _ _, mul_comm (q j)]
  have sqe : quad m L (fun i => v i - q i) =
      quad m L v - (∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (v i * q j)) -
      (∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (q i * v j)) + quad m L q := by
    unfold quad
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have fe : (∑ i ∈ range m, (v i - q i) * fieldAt m L q i) =
      (∑ i ∈ range m, v i * base L i) - (∑ i ∈ range m, q i * base L i) -
      (∑ i ∈ range m, ∑ j ∈ range m, L (kern i j) * (v i * q j)) + quad m L q := by
    unfold quad fieldAt
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub, sub_mul, sub_mul, mul_sum, mul_sum]
    have ev : (∑ j ∈ range m, v i * (L (kern i j) * q j)) =
        ∑ j ∈ range m, L (kern i j) * (v i * q j) :=
      sum_congr rfl fun j _ => by ring
    have eq : (∑ j ∈ range m, q i * (L (kern i j) * q j)) =
        ∑ j ∈ range m, L (kern i j) * (q i * q j) :=
      sum_congr rfl fun j _ => by ring
    rw [ev, eq]
    ring
  rw [sqe, cross, fe]
  unfold action
  ring

lemma exact_energy {p : Finset ℕ} {m : ℕ} (hp : p ⊆ range m) (q : ℕ → ℝ)
    (hq : ∑ i ∈ range m, q i = (p.card : ℝ)) :
    cost p (fun k => Real.log k) =
       action m logK q + (∑ i ∈ range m, (occ p i - q i) * fieldAt m logK q i) +
       penalty m logK (fun i => occ p i - q i) / 2 := by
  rw [← cost_logK, cost_action hp, action_expand m logK (occ p) q,
    penalty_eq, sum_sub_distrib, hq, sum_occ hp, sub_self]
  ring

/- The cost of the integer constraint on a window is the variance of the
two nearest integers. The affine term telescopes on intervals of fixed slope. -/

def residue (u : ℝ) := Int.fract u * (1 - Int.fract u)
def tilt (u : ℝ) := 1 - 2 * Int.fract u

lemma residue_bounds (u : ℝ) : 0 ≤ residue u ∧ residue u ≤ 1 / 4 := by
  unfold residue
  exact ⟨mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le),
    by nlinarith [sq_nonneg (Int.fract u - 1/2)]⟩

lemma tilt_abs (u : ℝ) : |tilt u| ≤ 1 := by
  unfold tilt
  apply abs_le.mpr
  constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u]

lemma residue_sub (u v : ℝ) :
    (v-u)^2 - (residue u + tilt u * (v-u)) =
    (v - ⌊u⌋) * (v - ⌊u⌋ - 1) := by
  unfold residue tilt Int.fract
  ring

lemma residue_le (u : ℝ) (a : ℤ) :
    residue u + tilt u * (a-u) ≤ (a-u)^2 := by
  rw [← sub_nonneg, residue_sub]
  rcases le_or_gt a ⌊u⌋ with h|h
  · have e : (a : ℝ) ≤ ⌊u⌋ := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have e : (⌊u⌋ : ℝ) + 1 ≤ a := by exact_mod_cast (show ⌊u⌋ + 1 ≤ a by omega)
    exact mul_nonneg (by linarith) (by linarith)

lemma residue_eq (u : ℝ) (a : ℤ) (ha : |(a : ℝ) - u| < 1) :
    (a-u)^2 = residue u + tilt u * (a-u) := by
  rw [← sub_eq_zero, residue_sub]
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  have h₁ : (⌊u⌋ : ℝ) < (a : ℝ) + 1 := by linarith [Int.floor_le u]
  have h₂ : (a : ℝ) < (⌊u⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one u]
  have h₃ : ⌊u⌋ < a + 1 := by exact_mod_cast h₁
  have h₄ : a < ⌊u⌋ + 2 := by exact_mod_cast h₂
  rcases (show a = ⌊u⌋ ∨ a = ⌊u⌋ + 1 by omega) with rfl|rfl <;> push_cast <;> ring

lemma residue_lipschitz (u v : ℝ) : |residue u - residue v| ≤ |u-v| := by
  have h (a b : ℝ) (hab : b ≤ a) : |residue a - residue b| ≤ a-b := by
    by_cases he : ⌊a⌋ = ⌊b⌋
    · have eq : residue a - residue b = (a-b)*(1-Int.fract a-Int.fract b) := by
        unfold residue Int.fract
        rw [he]
        ring
      rw [eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hab) (abs_le.mpr (by
        constructor <;> linarith [Int.fract_lt_one a, Int.fract_lt_one b,
          Int.fract_nonneg a, Int.fract_nonneg b]))
    · have hlt := lt_of_le_of_ne (Int.floor_le_floor hab) (Ne.symm he)
      have he' : (⌊b⌋ : ℝ) + 1 ≤ ⌊a⌋ := by exact_mod_cast (show ⌊b⌋ + 1 ≤ ⌊a⌋ by omega)
      have ha : residue a ≤ a-b := by
        have h₁ : residue a ≤ Int.fract a := by
          unfold residue
          nlinarith [sq_nonneg (Int.fract a)]
        unfold Int.fract at h₁
        linarith [Int.lt_floor_add_one b]
      have hb : residue b ≤ a-b := by
        have h₁ : residue b ≤ 1 - Int.fract b := by
          unfold residue
          nlinarith [sq_nonneg (1-Int.fract b)]
        unfold Int.fract at h₁
        linarith [Int.floor_le a]
      exact abs_le.mpr (by constructor <;> linarith [(residue_bounds a).1, (residue_bounds b).1])
  rcases le_total u v with h'|h'
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h')]
    exact h v u h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact h u v h'

def accum (v : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, v j

lemma window_accum (m k x : ℕ) (v : ℕ → ℝ) :
    window m k x v = accum v (min m (x+1)) - accum v (min m (x+1-k)) := by
  unfold window accum
  have hh : (range m).filter (fun i => x ∈ Ico i (i+k)) =
      range (min m (x+1)) \ range (min m (x+1-k)) := by
    ext i
    simp only [mem_filter, mem_Ico, mem_range, mem_sdiff]
    omega
  rw [← sum_filter, hh, sum_sdiff_eq_sub (range_mono (by omega))]

lemma window_sub (m k x : ℕ) (v q : ℕ → ℝ) :
    window m k x (fun i => v i - q i) = window m k x v - window m k x q := by
  simp only [window_accum, accum, sum_sub_distrib]
  ring

lemma window_occ (m k x : ℕ) (p : Finset ℕ) :
    ∃ a : ℤ, window m k x (occ p) = (a : ℝ) := by
  unfold window occ
  refine ⟨∑ i ∈ range m, if x ∈ Ico i (i+k) then (if i ∈ p then 1 else 0) else 0, ?_⟩
  push_cast
  try rfl

def floorInc (q : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  (⌊accum q (i+1) + r⌋ : ℝ) - ⌊accum q i + r⌋

lemma floorInc_binary (q : ℕ → ℝ) (r : ℝ) (i : ℕ) (hi : q i ∈ Set.Icc (0:ℝ) 1) :
    floorInc q r i = 0 ∨ floorInc q r i = 1 := by
  have e : accum q (i+1) = accum q i + q i := sum_range_succ _ _
  have hlo := Int.floor_le_floor (show accum q i + r ≤ accum q (i+1) + r by
    linarith [hi.1])
  have hhi := Int.floor_le_floor (show accum q (i+1) + r ≤ accum q i + r + 1 by
    linarith [hi.2])
  rw [Int.floor_add_one] at hhi
  unfold floorInc
  rcases (show ⌊accum q (i+1) + r⌋ = ⌊accum q i + r⌋ ∨
      ⌊accum q (i+1) + r⌋ = ⌊accum q i + r⌋ + 1 by omega) with h|h
  · left
    rw [h, sub_self]
  · right
    rw [h, Int.cast_add, Int.cast_one]
    ring

lemma floorInc_accum (q : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    accum (floorInc q r) i = (⌊accum q i + r⌋ : ℝ) - ⌊r⌋ := by
  change (∑ j ∈ range i, ((⌊accum q (j+1) + r⌋ : ℝ) - ⌊accum q j + r⌋)) = _
  rw [sum_range_sub (fun j => (⌊accum q j + r⌋ : ℝ))]
  simp [accum]

lemma floorInc_window (m k x : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    |window m k x (floorInc q r) - window m k x q| < 1 := by
  rw [window_accum, window_accum, floorInc_accum, floorInc_accum]
  apply abs_lt.mpr
  constructor <;> linarith [Int.floor_le (accum q (min m (x+1)) + r),
    Int.lt_floor_add_one (accum q (min m (x+1)) + r),
    Int.floor_le (accum q (min m (x+1-k)) + r),
    Int.lt_floor_add_one (accum q (min m (x+1-k)) + r)]

def pv (m : ℕ) (v : ℕ → ℝ) (i : ℕ) := accum v (min m (i+1))

lemma win_pairing (m k : ℕ) (v z : ℕ → ℝ) (ht : accum v m = 0) :
    (∑ x ∈ range (m+k), z x * window m k x v) =
    ∑ i ∈ range m, (z i - z (i+k)) * pv m v i := by
  simp only [window_accum, mul_sub, sum_sub_distrib, sub_mul]
  congr 1
  · rw [sum_range_add]
    have h : (∑ x ∈ range k, z (m+x) * accum v (min m (m+x+1))) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [min_eq_left (by omega), ht, mul_zero]
    rw [h, add_zero]
    rfl
  · rw [Nat.add_comm m k, sum_range_add]
    have h : (∑ x ∈ range k, z x * accum v (min m (x+1-k))) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have := mem_range.mp hx
      simp [show x+1-k = 0 by omega, accum]
    rw [h, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [show k+i+1-k = i+1 by omega, Nat.add_comm k i]
    rfl

lemma window_bounds (m k x : ℕ) {q : ℕ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ window m k x q ∧ window m k x q ≤ k := by
  rw [window_accum]
  unfold accum
  rw [← sum_sdiff_eq_sub (range_mono (by omega))]
  constructor
  · exact sum_nonneg fun i _ => (hq i).1
  · refine (sum_le_sum (fun i (_ : i ∈ range (min m (x+1)) \ range (min m (x+1-k))) =>
      (hq i).2)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (range_mono (by omega)),
      card_range, card_range]
    exact_mod_cast (show min m (x+1) - min m (x+1-k) ≤ k by omega)

lemma window_shift (m k i : ℕ) {q : ℕ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hm : Antitone q) (hi : i < m) (hki : k ≤ i) :
    window m k (i+k) q ≤ window m k i q := by
  have e : min m (i+1) = i+1 := min_eq_right hi
  rw [window_accum, window_accum, show i+k+1-k = i+1 by omega, e,
    min_eq_right (show i+1-k ≤ m by omega)]
  have hle : accum q (min m (i+k+1)) ≤ accum q (i+1+k) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun a _ _ => (hq a).1)
  unfold accum at *
  have eq := sum_range_add q (i+1-k) k
  rw [show i+1-k+k = i+1 by omega] at eq
  rw [sum_range_add] at hle
  have hsum : (∑ j ∈ range k, q (i+1+j)) ≤ ∑ j ∈ range k, q (i+1-k+j) :=
    sum_le_sum fun j _ => hm (by omega)
  linarith

def variation (u : ℝ) := 2*u + 2*⌊u⌋

lemma variation_bound (u : ℝ) (hu : 0 ≤ u) : 0 ≤ variation u ∧ variation u ≤ 4*u := by
  have hp : (0 : ℝ) ≤ ⌊u⌋ := by exact_mod_cast Int.floor_nonneg.mpr hu
  unfold variation
  constructor <;> linarith [Int.floor_le u]

lemma tilt_variation {u v : ℝ} (h : v ≤ u) :
    |tilt u - tilt v| ≤ variation u - variation v := by
  have h' : (⌊v⌋ : ℝ) ≤ ⌊u⌋ := by exact_mod_cast Int.floor_le_floor h
  unfold tilt variation Int.fract
  exact abs_le.mpr (by constructor <;> linarith)

lemma shift_sum (f : ℕ → ℝ) (m k : ℕ) :
    (∑ i ∈ range m, (f i - f (i+k))) = ∑ i ∈ range k, (f i - f (m+i)) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  have he := sum_range_add f k m
  rw [Nat.add_comm k m, sum_range_add] at he
  simp_rw [Nat.add_comm k] at he
  linarith

lemma tilt_total (m k : ℕ) (hkm : k ≤ m) {q : ℕ → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone q) :
    (∑ i ∈ range m, |tilt (window m k i q) - tilt (window m k (i+k) q)|) ≤
    10 * ((k : ℝ)+1)^2 := by
  let g (i : ℕ) := variation (window m k i q)
  have hb (i : ℕ) : 0 ≤ g i ∧ g i ≤ 4*k := by
    have e := window_bounds m k i hq
    have e' := variation_bound _ e.1
    exact ⟨e'.1, e'.2.trans (by linarith [e.2])⟩
  have h : (∑ i ∈ range m, (g i - g (i+k))) ≤ (k : ℝ) * (4*k) := by
    rw [shift_sum]
    refine (sum_le_sum (s := range k) (fun i _ =>
      show g i - g (m+i) ≤ 4*k by linarith [(hb i).2, (hb (m+i)).1])).trans ?_
    simp
  have hc : (∑ i ∈ range m, if i < k then 2 + 4*(k : ℝ) else 0) = k * (2 + 4*(k : ℝ)) := by
    have e : (range m).filter (· < k) = range k := by
      ext i
      simp only [mem_range, mem_filter]
      omega
    rw [← sum_filter, e, sum_const, card_range, nsmul_eq_mul]
  calc
    _ ≤ ∑ i ∈ range m, ((g i - g (i+k)) + if i < k then 2 + 4*(k : ℝ) else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · have hh := abs_sub (tilt (window m k i q)) (tilt (window m k (i+k) q))
        linarith [(hb i).1, (hb (i+k)).2, tilt_abs (window m k i q),
          tilt_abs (window m k (i+k) q)]
      · rw [add_zero]
        exact tilt_variation (window_shift m k i hq hm (mem_range.mp hi) (by omega))
    _ ≤ _ := by
      rw [sum_add_distrib, hc]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

def surface (m k : ℕ) (q : ℕ → ℝ) :=
  ∑ x ∈ range (m+k), residue (window m k x q)

def drift (m k : ℕ) (v q : ℕ → ℝ) :=
  ∑ x ∈ range (m+k), tilt (window m k x q) * window m k x v

lemma drift_bound (m k : ℕ) (hkm : k ≤ m) {q v : ℕ → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone q) (ht : accum v m = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |pv m v i| ≤ B) :
    |drift m k v q| ≤ 10 * ((k : ℝ)+1)^2 * B := by
  unfold drift
  rw [win_pairing m k v (fun x => tilt (window m k x q)) ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (tilt_total m k hkm hq hm) hB)
  rw [sum_mul]
  exact sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact hb i

lemma integer_window_lower (p : Finset ℕ) (m k : ℕ) (q : ℕ → ℝ) :
    surface m k q + drift m k (fun i => occ p i - q i) q ≤
      squareSum m k (fun i => occ p i - q i) := by
  unfold surface drift squareSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a, ha⟩ := window_occ m k i p
  rw [window_sub, ha]
  exact residue_le _ _

lemma integer_window_upper (p : Finset ℕ) (m k : ℕ) (q : ℕ → ℝ)
    (h : ∀ x ∈ range (m+k), |window m k x (occ p) - window m k x q| < 1) :
    squareSum m k (fun i => occ p i - q i) =
      surface m k q + drift m k (fun i => occ p i - q i) q := by
  unfold surface drift squareSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨a, ha⟩ := window_occ m k i p
  have he := h i hi
  rw [ha] at he
  rw [window_sub, ha]
  exact residue_eq _ _ he

/- The large windows force the cumulative discrepancy to be small. -/

lemma slopes_bounds {r : ℕ} (hr : 0 < r) :
    1 / ((r : ℝ) + 1) ≤ slope logK r ∧ slope logK r ≤ 1 / (r : ℝ) := by
  have hp : 0 < (r : ℝ) := by positivity
  simp only [slope, logK, Nat.succ_ne_zero, hr.ne', if_false, Nat.cast_add, Nat.cast_one]
  rw [← Real.log_div (by positivity) hp.ne']
  have ht : 0 < ((r : ℝ) + 1) / r := by positivity
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos ht)
    rw [inv_div]
    field_simp
    linarith
  · apply le_trans (Real.log_le_sub_one_of_pos ht)
    field_simp
    linarith

lemma penalty_tail {m r : ℕ} (hr : r ≤ m) (v : ℕ → ℝ) :
    penalty m logK v = (∑ k ∈ range r, weight logK k * squareSum m (k+1) v) +
      ((∑ k ∈ range m \ range r, weight logK k * squareSum m (k+1) v) +
        slope logK m * squareSum m m v) := by
  rw [sum_sdiff_eq_sub (range_mono hr)]
  unfold penalty
  ring

lemma weights_sum {m r : ℕ} (hr : r ≤ m) :
    (∑ k ∈ range m \ range r, weight logK k) + slope logK m = slope logK r := by
  have e (n : ℕ) : ∑ k ∈ range n, weight logK k = slope logK 0 - slope logK n := by
    unfold weight
    rw [← neg_sub, ← sum_range_sub, ← sum_neg_distrib]
    simp only [neg_sub]
  rw [sum_sdiff_eq_sub (range_mono hr), e, e]
  ring

lemma penalty_sandwich {m r : ℕ} (hr : r ≤ m) (v : ℕ → ℝ) (a b : ℝ)
    (hlo : ∀ k, r ≤ k → k ≤ m → a ≤ squareSum m k v)
    (hhi : ∀ k, r ≤ k → k ≤ m → squareSum m k v ≤ b) :
    let f := ∑ k ∈ range r, weight logK k * squareSum m (k+1) v
    f + slope logK r * a ≤ penalty m logK v ∧
    penalty m logK v ≤ f + slope logK r * b := by
  dsimp only
  rw [penalty_tail hr, ← weights_sum hr, add_mul, add_mul, sum_mul, sum_mul]
  have h (k : ℕ) (hk : k ∈ range m \ range r) : r ≤ k+1 ∧ k+1 ≤ m := by
    simp only [Finset.mem_sdiff, mem_range] at hk
    omega
  constructor
  · exact add_le_add le_rfl (add_le_add (sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hlo _ (h k hk).1 (h k hk).2) (logK_weight _)))
      (mul_le_mul_of_nonneg_left (hlo _ hr le_rfl) (logK_inc _)))
  · exact add_le_add le_rfl (add_le_add (sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hhi _ (h k hk).1 (h k hk).2) (logK_weight _)))
      (mul_le_mul_of_nonneg_left (hhi _ hr le_rfl) (logK_inc _)))

lemma penalty_nonneg (m : ℕ) (v : ℕ → ℝ) : 0 ≤ penalty m logK v := by
  simpa using penalty_lower m 0 (Nat.zero_le _) v

lemma penalty_large {m r : ℕ} (hr : r ≤ m) (v : ℕ → ℝ) (a : ℝ)
    (hlo : ∀ k, r ≤ k → k ≤ m → a ≤ squareSum m k v) :
    slope logK r * a ≤ penalty m logK v := by
  rw [penalty_tail hr]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun k _ => mul_nonneg (logK_weight k) (squareSum_nonneg _ _ _)
  rw [← weights_sum hr, add_mul, sum_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hlo m hr le_rfl) (logK_inc m))
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hlo _ ?_ ?_) (logK_weight _)
  all_goals simp only [Finset.mem_sdiff, mem_range] at hk; omega

lemma accum_le {v : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) (hv : ∀ x, v x ≤ 1) :
    accum v j - accum v i ≤ ((j-i : ℕ) : ℝ) := by
  unfold accum
  rw [← sum_sdiff_eq_sub (range_mono hij)]
  apply le_trans (sum_le_sum (fun x _ => hv x))
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (range_mono hij),
    card_range, card_range]

structure Edge (m l r : ℕ) (v : ℕ → ℝ) : Prop where
  lr : l < r
  rm : r ≤ m
  tot : accum v m = 0
  one : ∀ i, v i ≤ 1
  left : ∀ i, i < l → v i ≤ 0
  right : ∀ i, r ≤ i → i < m → 0 ≤ v i

variable {m l r : ℕ} {v : ℕ → ℝ}

lemma Edge.before (e : Edge m l r v) {i : ℕ} (hi : i ≤ l) : accum v i ≤ 0 :=
  sum_nonpos fun j hj => e.left j ((mem_range.mp hj).trans_le hi)

lemma Edge.after (e : Edge m l r v) {i : ℕ} (hi : r ≤ i) (him : i ≤ m) :
    accum v i ≤ 0 := by
  rw [← e.tot, ← sub_nonneg]
  unfold accum
  rw [← sum_sdiff_eq_sub (range_mono him)]
  refine sum_nonneg fun x hx => e.right x ?_ ?_
  all_goals simp only [Finset.mem_sdiff, mem_range] at hx; omega

lemma Edge.clamp (e : Edge m l r v) (i : ℕ) (hi : i ≤ m) :
    ∃ j : ℕ, l ≤ j ∧ j ≤ r ∧ |accum v i| ≤ |accum v j| := by
  have hl := e.lr
  have hr := e.rm
  by_cases h : i ≤ l
  · refine ⟨l, le_rfl, hl.le, ?_⟩
    rw [abs_of_nonpos (e.before h), abs_of_nonpos (e.before le_rfl), neg_le_neg_iff]
    unfold accum
    rw [← sub_nonpos, ← sum_sdiff_eq_sub (range_mono h)]
    exact sum_nonpos fun x hx => e.left x (mem_range.mp (mem_sdiff.mp hx).1)
  by_cases h' : r ≤ i
  · refine ⟨r, hl.le, le_rfl, ?_⟩
    rw [abs_of_nonpos (e.after h' hi), abs_of_nonpos (e.after le_rfl hr), neg_le_neg_iff]
    unfold accum
    rw [← sub_nonneg, ← sum_sdiff_eq_sub (range_mono h')]
    refine sum_nonneg fun x hx => e.right x ?_ ?_
    all_goals simp only [Finset.mem_sdiff, mem_range] at hx; omega
  exact ⟨i, by omega, by omega, le_rfl⟩

lemma Edge.many (e : Edge m l r v) (i k B : ℕ) (hi : l ≤ i) (hi' : i ≤ r)
    (hk : r-l ≤ k) (_hk' : k ≤ m) (hB : 0 < B)
    (hfar : ∀ x, l+k ≤ x → x ≤ m → -(B:ℝ) ≤ accum v x) :
    (B : ℝ)^2 * (|accum v i| - 3*B) ≤ squareSum m k v := by
  have lr := e.lr
  have rm := e.rm
  by_cases small : |accum v i| ≤ 3*(B : ℝ)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr small)).trans
      (squareSum_nonneg _ _ _)
  have hpos : (0:ℝ) < B := by positivity
  have hcore (x : ℝ) (hx : |accum v i| - 2*B ≤ |x|) :
      (B : ℝ) * (|accum v i| - 3*B) ≤ x^2 := by
    nlinarith [sq_abs x, sq_nonneg (|x| - B), mul_le_mul_of_nonneg_left hx hpos.le]
  suffices h : ∃ A : Finset ℕ, A ⊆ range (m+k) ∧ A.card = B ∧
      ∀ x ∈ A, |accum v i| - 2*B ≤ |window m k x v| by
    obtain ⟨A, hA, hc, ha⟩ := h
    have hsum := sum_le_sum (s := A) fun x hx => hcore _ (ha x hx)
    rw [sum_const, hc, nsmul_eq_mul, ← mul_assoc, ← sq] at hsum
    exact hsum.trans (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _))
  rcases le_total 0 (accum v i) with hp|hp
  · rw [abs_of_nonneg hp] at small ⊢
    have hb : B ≤ i := by
      have he := accum_le (v := v) (Nat.zero_le i) e.one
      simp [accum] at he
      have hh : (B : ℝ) ≤ i := by unfold accum at small; linarith
      exact_mod_cast hh
    refine ⟨Ico (i-B) i, ?_, by rw [Nat.card_Ico]; omega, ?_⟩
    · intro x hx
      simp only [mem_Ico] at hx
      exact mem_range.mpr (by omega)
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    rw [window_accum, min_eq_right (show x+1 ≤ m by omega)]
    have hm := e.before (show min m (x+1-k) ≤ l by omega)
    have ha := accum_le (v := v) (show x+1 ≤ i by omega) e.one
    have hc : ((i-(x+1) : ℕ) : ℝ) ≤ B := by exact_mod_cast (show i-(x+1) ≤ B by omega)
    exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos hp] at small ⊢
    have hb : i+B ≤ m := by
      have he := accum_le (v := v) (hi'.trans rm) e.one
      rw [e.tot, Nat.cast_sub (hi'.trans rm)] at he
      have hh : (i : ℝ) + B ≤ m := by linarith
      exact_mod_cast hh
    refine ⟨Ico (i+k) (i+k+B), ?_, by rw [Nat.card_Ico]; omega, ?_⟩
    · intro x hx
      simp only [mem_Ico] at hx
      exact mem_range.mpr (by omega)
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    rw [window_accum, min_eq_right (show x+1-k ≤ m by omega)]
    have hm : -(B:ℝ) ≤ accum v (min m (x+1)) := by
      by_cases hh : m ≤ x+1
      · rw [min_eq_left hh, e.tot]; linarith
      · exact hfar _ (by omega) (min_le_left _ _)
    have ha := accum_le (v := v) (show i ≤ x+1-k by omega) e.one
    have hc : ((x+1-k-i : ℕ) : ℝ) ≤ B := by exact_mod_cast (show x+1-k-i ≤ B by omega)
    exact le_trans (by linarith) (le_abs_self _)

lemma Edge.control (e : Edge m l r v) (i B K : ℕ) (hB : 0 < B) (hK : r-l ≤ K) (hKm : K ≤ m)
    (hfar : ∀ x, l+K ≤ x → x ≤ m → -(B:ℝ) ≤ accum v x) :
    (B : ℝ)^2 * (|pv m v i| - 3*B) ≤ ((K:ℝ) + 1) * penalty m logK v := by
  have lr := e.lr
  have rm := e.rm
  obtain ⟨j, hj, hj', ha⟩ := e.clamp _ (min_le_left m (i+1))
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_right ha (3*(B:ℝ))) (sq_nonneg (B : ℝ))).trans
  have h := penalty_large hKm v _ (fun k hk hk' =>
    e.many j k B hj hj' (hK.trans hk) hk' hB (fun x hx => hfar x (by omega)))
  have hpos := (slopes_bounds (show 0 < K by omega)).1
  by_cases hs : |accum v j| ≤ 3*(B:ℝ)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hs)).trans
      (mul_nonneg (by positivity) (penalty_nonneg _ _))
  have hh := (mul_le_mul_of_nonneg_right hpos
    (mul_nonneg (sq_nonneg (B:ℝ)) (sub_nonneg.mpr (le_of_not_ge hs)))).trans h
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hh
  exact hh

lemma far_count {p : Finset ℕ} {x : ℕ} :
    (x - p.card) * (p.filter (x ≤ ·)).card ≤ mass p := by
  calc
    _ = ∑ _a ∈ p.filter (x ≤ ·), (x-p.card) := by simp [mul_comm]
    _ ≤ ∑ a ∈ p.filter (x ≤ ·), (range a \ p).card := by
      refine sum_le_sum fun a ha => ?_
      have e := card_sdiff_add_card_inter (range a) p
      rw [card_range] at e
      have hc : (range a ∩ p).card ≤ p.card := card_le_card inter_subset_right
      have := (mem_filter.mp ha).2
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

lemma far_accum {p : Finset ℕ} (hp : p ⊆ range m) {q : ℕ → ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : accum q m = p.card) (x B : ℕ) (hx : x ≤ m)
    (hfar : mass p ≤ (x - p.card) * B) (hxp : p.card < x) :
    -(B : ℝ) ≤ accum (fun i => occ p i - q i) x := by
  have hb : (p.filter (x ≤ ·)).card ≤ B :=
    Nat.le_of_mul_le_mul_left (far_count.trans hfar) (Nat.sub_pos_of_lt hxp)
  have he : ∑ i ∈ range m \ range x, occ p i = ((p.filter (x ≤ ·)).card : ℝ) := by
    have eq : ((range m \ range x).filter (· ∈ p)) = p.filter (x ≤ ·) := by
      ext a
      simp only [mem_filter, mem_sdiff, mem_range]
      have hm : a ∈ p → a < m := fun ha => mem_range.mp (hp ha)
      grind
    unfold occ
    rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
  have hq' : accum q x ≤ accum q m :=
    sum_le_sum_of_subset_of_nonneg (range_mono hx) (fun i _ _ => hq i)
  rw [sum_sdiff_eq_sub (range_mono hx), sum_occ hp] at he
  rw [ht] at hq'
  have hb' : ((p.filter (x ≤ ·)).card : ℝ) ≤ B := by exact_mod_cast hb
  unfold accum at *
  rw [sum_sub_distrib]
  linarith

lemma short_support {q : ℕ → ℝ} (ht : accum q m = 0) (hzero : ∀ i, i ≤ l ∨ r ≤ i →
    i ≤ m → accum q i = 0) {B : ℝ} (hb : ∀ i, |pv m q i| ≤ B) (k : ℕ) :
    squareSum m k q ≤ 8 * ((r-l : ℕ) : ℝ) * B^2 := by
  have e : squareSum m k q =
      (∑ i ∈ range m, (pv m q i - accum q (min m (i+1-k))) * pv m q i) +
      (∑ i ∈ range m, (pv m q i - accum q (min m (i+k+1))) * pv m q i) := by
    unfold squareSum
    simp only [sq]
    rw [win_pairing m k q (fun x => window m k x q) ht, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [window_accum, window_accum, show i+k+1-k = i+1 by omega]
    unfold pv
    ring
  have b (a : ℝ) (h : |a| ≤ B) (i : ℕ) :
      (pv m q i - a) * pv m q i ≤ 2 * B^2 := by
    have hn := (abs_nonneg _).trans h
    have hi := hb i
    calc
      _ ≤ |pv m q i - a| * |pv m q i| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (B + B) * B := mul_le_mul ((abs_sub _ _).trans (add_le_add hi h)) hi
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have aux (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ B) :
      (∑ i ∈ range m, (pv m q i - u i) * pv m q i) ≤ ((r-l : ℕ):ℝ) * (2 * B^2) := by
    apply le_trans (b := ∑ i ∈ range m, if i ∈ Ico l r then 2 * B^2 else 0)
    · refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      split
      · exact b _ (hu i) i
      · rename_i hn
        simp only [mem_Ico] at hn
        unfold pv
        rw [hzero _ (by omega) (min_le_left _ _), mul_zero]
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : ((range m).filter (· ∈ Ico l r)).card ≤ r-l := by
        rw [← Nat.card_Ico l r]
        exact card_le_card (fun i hi => (mem_filter.mp hi).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have general (j : ℕ) : |accum q (min m j)| ≤ B := by
    cases j with
    | zero =>
      have hh := (abs_nonneg _).trans (hb 0)
      simpa [accum] using hh
    | succ j => exact hb j
  rw [e]
  have h₁ := aux (fun i => accum q (min m (i+1-k))) fun i => general _
  have h₂ := aux (fun i => accum q (min m (i+k+1))) fun i => general _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (r-l)) (sq_nonneg B)]

/- Exact-size rounding of finitely many real heights. -/
lemma top_set {F : ℕ → ℝ} {s : Finset ℕ} (b : ℕ) (hb : b ≤ s.card) :
    ∃ a : Finset ℕ, a ⊆ s ∧ a.card = b ∧
      ∀ i ∈ a, ∀ j ∈ s \ a, F j < F i ∨ (F j = F i ∧ j < i) := by
  classical
  induction b with
  | zero => exact ⟨∅, by simp⟩
  | succ b ih =>
    obtain ⟨a,ha,hac,ht⟩ := ih (by omega)
    have hne : (s \ a).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset ha]
      omega
    let f (i : ℕ) := (toLex (F i,i) : ℝ ×ₗ ℕ)
    obtain ⟨k,hk,hmax⟩ := exists_max_image (s \ a) f hne
    obtain ⟨hks,hka⟩ := mem_sdiff.mp hk
    refine ⟨insert k a, insert_subset hks ha, by rw [card_insert_of_notMem hka,hac], ?_⟩
    intro i hi j hj
    simp only [mem_sdiff, mem_insert, not_or] at hj
    have hj' : j ∈ s \ a := mem_sdiff.mpr ⟨hj.1,hj.2.2⟩
    rcases mem_insert.mp hi with rfl|h
    · have hlt : f j < f i := lt_of_le_of_ne (hmax j hj') (by
        intro hh
        exact hj.2.1 (congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) hh))
      exact Prod.Lex.lt_iff.mp hlt
    · exact ht i h j hj'

def BoundedRound (s : Finset ℕ) (F : ℕ → ℝ) (g : ℕ → ℤ) : Prop :=
  (∀ i ∈ s, |(g i : ℝ) - F i| < 1) ∧
  ∀ i ∈ s, ∀ j ∈ s, i < j →
    -1 < ((g j : ℝ) - F j) - ((g i : ℝ) - F i) ∧
    ((g j : ℝ) - F j) - ((g i : ℝ) - F i) ≤ 1

lemma round_total (s : Finset ℕ) (F : ℕ → ℝ) (M : ℤ)
    (hl : (M : ℝ) ≤ ∑ i ∈ s, F i) (hu : ∑ i ∈ s, F i < M+1) :
    ∃ g : ℕ → ℤ, (∑ i ∈ s, g i) = M ∧ BoundedRound s F g := by
  let b := M - ∑ i ∈ s, ⌊F i⌋
  have hlow : 0 ≤ b := by
    have hf : (↑(∑ i ∈ s, ⌊F i⌋) : ℝ) < M+1 := by
      rw [Int.cast_sum]
      exact lt_of_le_of_lt (sum_le_sum fun i _ => Int.floor_le _) hu
    have he : ∑ i ∈ s, ⌊F i⌋ < M+1 := by exact_mod_cast hf
    omega
  let T := s.filter (fun i => 0 < Int.fract (F i))
  have hh : (b : ℝ) ≤ T.card := by
    have h₁ : (∑ i ∈ s, Int.fract (F i)) ≤ ∑ _i ∈ T, (1:ℝ) := by
      unfold T
      rw [sum_filter]
      refine sum_le_sum fun i _ => ?_
      split
      · exact (Int.fract_lt_one _).le
      · exact le_of_not_gt (by assumption)
    rw [sum_const, nsmul_eq_mul, mul_one] at h₁
    unfold Int.fract at h₁
    rw [sum_sub_distrib] at h₁
    unfold b
    rw [Int.cast_sub, Int.cast_sum]
    linarith
  have hb : b.toNat ≤ T.card := by
    have h' : b ≤ (T.card : ℤ) := by exact_mod_cast hh
    omega
  obtain ⟨a, ha, hcard, htop⟩ := top_set (F := fun i => Int.fract (F i)) _ hb
  let g (i : ℕ) := ⌊F i⌋ + if i ∈ a then 1 else 0
  have has : a ⊆ s := ha.trans (filter_subset _ _)
  have he (i : ℕ) : (g i : ℝ) - F i =
      (if i ∈ a then 1 else 0) - Int.fract (F i) := by
    simp only [g, Int.fract, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
    ring
  refine ⟨g, ?_, ?_, ?_⟩
  · unfold g
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr has,
      sum_const, nsmul_eq_mul, mul_one, hcard]
    omega
  · intro i hi
    rw [he, abs_lt]
    split
    · rename_i h
      have h₁ := (mem_filter.mp (ha h)).2
      constructor <;> linarith [Int.fract_lt_one (F i)]
    · constructor <;> linarith [Int.fract_lt_one (F i), Int.fract_nonneg (F i)]
  · intro i hi j hj hij
    rw [he, he]
    have ho (u w : ℕ) (hu : u ∈ a) (hw : w ∈ s) (hw' : w ∉ a) :
        Int.fract (F w) < Int.fract (F u) ∨
        (Int.fract (F w) = Int.fract (F u) ∧ w < u) := by
      by_cases h : 0 < Int.fract (F w)
      · exact htop u hu w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw,h⟩,hw'⟩)
      · exact Or.inl (lt_of_le_of_lt (le_of_not_gt h) (mem_filter.mp (ha hu)).2)
    have h₁ := Int.fract_nonneg (F i)
    have h₂ := Int.fract_lt_one (F i)
    have h₃ := Int.fract_nonneg (F j)
    have h₄ := Int.fract_lt_one (F j)
    by_cases hji : j ∈ a <;> by_cases hii : i ∈ a <;> simp only [hji, hii, if_false, if_true]
    · constructor <;> linarith
    · rcases ho j i hji hi hii with h|h
      · constructor <;> linarith
      · constructor <;> linarith [h.1]
    · rcases ho i j hii hj hji with h|h
      · constructor <;> linarith
      · exact False.elim (hij.not_gt h.2)
    · constructor <;> linarith

lemma precise_round {s : Finset ℕ} {F : ℕ → ℝ} {g : ℕ → ℤ}
    (h : BoundedRound s F g) {i : ℕ} (hi : i ∈ s) (hf : F i = 0) :
    g i = 0 := by
  have e := h.1 i hi
  rw [hf, sub_zero, abs_lt] at e
  have e₁ : -1 < g i := by exact_mod_cast e.1
  have e₂ : g i < 1 := by exact_mod_cast e.2
  omega

lemma drop_binary {s : Finset ℕ} {F : ℕ → ℝ} {g : ℕ → ℤ}
    (h : BoundedRound s F g) {i : ℕ} (hi : i ∈ s) (hj : i+1 ∈ s)
    (hlo : 0 < F i - F (i+1)) (hhi : F i - F (i+1) ≤ 1) :
    g i - g (i+1) = 0 ∨ g i - g (i+1) = 1 := by
  obtain ⟨h₁,h₂⟩ := h.2 i hi _ hj (Nat.lt_succ_self _)
  have ha : (-1 : ℝ) < (g i : ℝ) - g (i+1) := by linarith
  have hb : (g i : ℝ) - g (i+1) < 2 := by linarith
  have ha' : -1 < g i - g (i+1) := by exact_mod_cast ha
  have hb' : g i - g (i+1) < 2 := by exact_mod_cast hb
  omega

lemma accum_zero (f : ℕ → ℝ) : accum f 0 = 0 := by simp [accum]

lemma accum_succ (f : ℕ → ℝ) (i : ℕ) : accum f (i+1) = accum f i + f i :=
  sum_range_succ _ _

lemma accum_diff (f g : ℕ → ℝ) (i : ℕ) :
    accum (fun x => f x - g x) i = accum f i - accum g i := sum_sub_distrib _ _

lemma accum_occ (p : Finset ℕ) (i : ℕ) :
    accum (occ p) i = ((range i ∩ p).card : ℝ) := by
  unfold accum occ
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]

lemma accum_total (m : ℕ) (q : ℕ → ℝ) :
    (∑ i ∈ range (m+1), accum q i) =
      m * accum q m - ∑ i ∈ range m, i * q i := by
  induction m with
  | zero => simp [accum]
  | succ m ih =>
    rw [sum_range_succ, ih, accum_succ, sum_range_succ]
    push_cast
    ring

lemma mass_sum (p : Finset ℕ) :
    mass p + (∑ i ∈ range p.card, i) = ∑ i ∈ p, i := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    by_cases h : p.Nonempty
    · let a := p.max' h
      have ha : a ∈ p := max'_mem p h
      have he : p.erase a ⊆ range a := by
        intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (le_max' p _ hi) hne)
      have he' (i : ℕ) (hi : i ≤ a) : range i \ p = range i \ p.erase a := by
        ext j
        simp only [mem_sdiff, mem_range, mem_erase]
        grind
      have e : mass p = (a - (p.erase a).card) + mass (p.erase a) := by
        unfold mass
        rw [← add_sum_erase p (fun i => (range i \ p).card) ha, he' a le_rfl,
          card_sdiff_of_subset he, card_range]
        congr 1
        exact sum_congr rfl fun i hi => by rw [he' i (mem_range.mp (he hi)).le]
      have ci := card_le_card he
      rw [card_range] at ci
      have ee := ih (p.erase a) (erase_ssubset ha)
      rw [e, ← card_erase_add_one ha, sum_range_succ, ← add_sum_erase p _ ha]
      omega
    · simp [not_nonempty_iff_eq_empty.mp h, mass]

def scaledArea (c m : ℕ) (q : ℕ → ℝ) :=
  (∑ i ∈ range m, i * q i) - ∑ i ∈ range c, (i : ℝ)

lemma area_occ {p : Finset ℕ} (hp : p ⊆ range m) :
    scaledArea p.card m (occ p) = mass p := by
  unfold scaledArea
  simp_rw [mul_comm _ (occ p _)]
  rw [occ_sum hp (fun i => (i : ℝ)), ← Nat.cast_sum, ← Nat.cast_sum, ← mass_sum, Nat.cast_add]
  ring

lemma precise_int {s : Finset ℕ} {F : ℕ → ℝ} {g : ℕ → ℤ}
    (h : BoundedRound s F g) {i : ℕ} (hi : i ∈ s) {a : ℤ} (hf : F i = a) :
    g i = a := by
  have e := h.1 i hi
  rw [hf, abs_lt] at e
  have e₁ : -1 < g i - a := by exact_mod_cast e.1
  have e₂ : g i - a < 1 := by exact_mod_cast e.2
  omega

def steps (m : ℕ) (g : ℕ → ℤ) := (range m).filter (fun i => g i - g (i+1) = 1)

lemma steps_accum {g : ℕ → ℤ}
    (hg : ∀ i < m, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (j : ℕ) (hj : j ≤ m) :
    accum (occ (steps m g)) j = (g 0 : ℝ) - g j := by
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    have hlt : j < m := hj
    rw [accum_succ, ih hlt.le]
    have e : occ (steps m g) j = (g j : ℝ) - g (j+1) := by
      rcases hg j hlt with h|h
      · have hn : (g j : ℝ) - g (j+1) = 0 := by exact_mod_cast h
        simp [occ, steps, h, hn]
      · have hn : (g j : ℝ) - g (j+1) = 1 := by exact_mod_cast h
        simp [occ, steps, h, hlt, hn]
    rw [e]
    ring

lemma round_ordinary {q : ℕ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hm : Antitone q) (ht : accum q m = n) (hl : (n : ℝ) ≤ scaledArea n m q)
    (hu : scaledArea n m q < n+1) :
    ∃ p : Finset ℕ, p ⊆ range m ∧ Young n p ∧
      BoundedRound (range (m+1)) (fun i => -accum q i) (fun i => -((range i ∩ p).card : ℤ)) := by
  let M : ℤ := (n : ℤ) + (∑ i ∈ range n, (i : ℤ)) - (m : ℤ) * n
  let F := fun i => -accum q i
  have hM : (∑ i ∈ range (m+1), F i) = M + (scaledArea n m q - n) := by
    unfold F M scaledArea
    rw [sum_neg_distrib, accum_total, ht]
    push_cast
    ring
  obtain ⟨g,hg,hr⟩ := round_total (range (m+1)) F M (by linarith) (by linarith)
  have h0 : g 0 = 0 := precise_round hr (by simp) (by simp [F,accum])
  have hend : g m = -(n : ℤ) := precise_int hr (by simp) (by simp [F, ht])
  have hstep (i : ℕ) (hi : i < m) : g i - g (i+1) = 0 ∨ g i - g (i+1) = 1 := by
    have hi' : i ∈ range (m+1) := mem_range.mpr (by omega)
    have hj' : i+1 ∈ range (m+1) := mem_range.mpr (by omega)
    have he : F i - F (i+1) = q i := by unfold F; rw [accum_succ]; ring
    rcases (hq i).1.eq_or_lt with h|h
    · have hh : accum q m = accum q i := by
        unfold accum
        rw [← sub_eq_zero, ← sum_sdiff_eq_sub (range_mono hi.le)]
        refine sum_eq_zero fun j hj => ?_
        have hji : i ≤ j := by simp only [Finset.mem_sdiff, mem_range] at hj; omega
        exact le_antisymm ((hm hji).trans h.ge) (hq j).1
      have hf : F i = (-(n:ℤ) : ℝ) := by simp [F, ← hh, ht]
      have hf' : F (i+1) = ((-(n:ℤ)) : ℝ) := by push_cast; push_cast at hf; linarith
      left
      rw [precise_int hr hi' (a := -(n:ℤ)) (by simpa using hf),
        precise_int hr hj' (a := -(n:ℤ)) (by simpa using hf'), sub_self]
    · exact drop_binary hr hi' hj' (by linarith) (he.le.trans (hq i).2)
  let p := steps m g
  have hp : p ⊆ range m := filter_subset _ _
  have he (i : ℕ) (hi : i ≤ m) : accum (occ p) i = -(g i : ℝ) := by
    rw [steps_accum hstep i hi, h0]; simp
  have hc : p.card = n := by
    have e := he m le_rfl
    rw [hend, accum, sum_occ hp] at e
    simpa using e
  have ht' : accum (occ p) m = (n:ℝ) := by rw [accum, sum_occ hp, hc]
  have harea : scaledArea n m (occ p) = n := by
    have e := accum_total m (occ p)
    rw [ht', sum_congr rfl (f := accum (occ p)) (g := fun i => -(g i : ℝ))
      (fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi))), sum_neg_distrib,
      ← Int.cast_sum, hg] at e
    unfold M at e
    push_cast at e
    unfold scaledArea
    linarith
  have hr' (i : ℕ) (hi : i ∈ range (m+1)) : -((range i ∩ p).card : ℤ) = g i := by
    have e := he i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [accum_occ] at e
    exact_mod_cast (show -((range i ∩ p).card : ℝ) = g i by linarith)
  refine ⟨p,hp,⟨hc,?_⟩,?_,?_⟩
  · have e := area_occ hp
    rw [hc,harea] at e
    exact_mod_cast e.symm
  · intro i hi
    dsimp only
    rw [hr' i hi]
    exact hr.1 i hi
  · intro i hi j hj hij
    dsimp only
    rw [hr' i hi,hr' j hj]
    exact hr.2 i hi j hj hij

lemma cut_round {s : Finset ℕ} {F : ℕ → ℝ} {g : ℕ → ℤ} (h : BoundedRound s F g) :
    ∃ z : ℕ, ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j < z ∨ z ≤ i) →
      |((g j : ℝ) - F j) - ((g i : ℝ) - F i)| < 1 := by
  let e (i : ℕ) : ℝ := g i - F i
  have hall (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : e j - e i ≤ 1 := by
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact (h.2 i hi j hj hl).2
    · simp
    · have hx : -1 < e i - e j := (h.2 j hj i hi hl).1
      linarith
  let t := s.filter (fun j => ∃ i ∈ s, e j - e i = 1)
  let z := if ht : t.Nonempty then t.min' ht else 0
  refine ⟨z, ?_⟩
  intro i hi j hj ij hz
  change |e j - e i| < 1
  obtain he|he := ij.eq_or_lt
  · simp [he]
  apply abs_lt.mpr
  refine ⟨(h.2 i hi j hj he).1, lt_of_le_of_ne (hall _ hi _ hj) ?_⟩
  intro hh
  have hjt : j ∈ t := mem_filter.mpr ⟨hj,i,hi,hh⟩
  have ht : t.Nonempty := ⟨j,hjt⟩
  have hz' : z = t.min' ht := dif_pos ht
  rw [hz'] at hz
  rcases hz with hn|hn
  · exact hn.not_ge (min'_le _ _ hjt)
  have hmem := min'_mem t ht
  obtain ⟨hm,a,ha,ha'⟩ := mem_filter.mp hmem
  have hx : e (t.min' ht) - e i = 1 := by linarith [hall i hi _ hm, hall a ha j hj]
  rcases hn.eq_or_lt with ho|ho
  · rw [ho] at hx; linarith
  · have ht' : -1 < e i - e (t.min' ht) := (h.2 _ hm i hi ho).1
    linarith

lemma window_abs {q : ℕ → ℝ} {B : ℝ} (hb : ∀ i, |pv m q i| ≤ B) (k x : ℕ) :
    |window m k x q| ≤ 2*B := by
  rw [window_accum]
  have h (j : ℕ) : |accum q (min m j)| ≤ B := by
    cases j with
    | zero =>
      have hh := (abs_nonneg _).trans (hb 0)
      simpa [accum] using hh
    | succ j => exact hb j
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

def FewExceptions (m : ℕ) (d : ℕ → ℝ) :=
  ∀ k : ℕ, ∃ S : Finset ℕ, S.card ≤ 3 * k ∧
    ∀ x ∈ range (m+k) \ S, |window m k x d| < 1

lemma ordinary_rounding {q : ℕ → ℝ} {p : Finset ℕ}
    (h : BoundedRound (range (m+1)) (fun i => -accum q i)
      (fun i => -((range i ∩ p).card : ℤ))) :
    (∀ i, |pv m (fun i => occ p i - q i) i| ≤ 1) ∧
    FewExceptions m (fun i => occ p i - q i) := by
  have hh (j : ℕ) (hj : j ≤ m) := h.1 j (mem_range.mpr (Nat.lt_succ_of_le hj))
  constructor
  · intro i
    unfold pv
    rw [accum_diff, accum_occ, abs_sub_comm]
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sub_neg] using
      (hh _ (min_le_left m (i+1))).le
  obtain ⟨z,hz⟩ := cut_round h
  intro k
  by_cases hmz : z ≤ m
  · refine ⟨Ico (z-1) (z-1+k), by rw [Nat.card_Ico]; omega, ?_⟩
    intro x hx
    simp only [mem_sdiff, mem_Ico, mem_range] at hx
    rw [window_accum, accum_diff, accum_diff, accum_occ, accum_occ]
    have he := hz (min m (x+1-k)) (mem_range.mpr (by omega))
      (min m (x+1)) (mem_range.mpr (by omega)) (by omega) (by omega)
    push_cast at he
    rw [← abs_neg]
    convert he using 2
    ring
  · refine ⟨∅, by simp, ?_⟩
    intro x hx
    rw [window_accum, accum_diff, accum_diff, accum_occ, accum_occ]
    have he := hz (min m (x+1-k)) (mem_range.mpr (by omega))
      (min m (x+1)) (mem_range.mpr (by omega)) (by omega) (by omega)
    push_cast at he
    rw [← abs_neg]
    convert he using 2
    ring

lemma window_mass (q : ℕ → ℝ) (m k : ℕ) :
    (∑ x ∈ range (m+k), window m k x q) = k * accum q m := by
  unfold window accum
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have e : (range (m+k)).filter (fun x => x ∈ Ico i (i+k)) = Ico i (i+k) := by
    ext x
    simp only [mem_range,mem_filter,mem_Ico]
    omega
  rw [← sum_filter, e, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]

lemma window_l1 (q z : ℕ → ℝ) (m k : ℕ) :
    (∑ x ∈ range (m+k), |window m k x q - window m k x z|) ≤
      k * (∑ i ∈ range m, |q i - z i|) := by
  rw [show (∑ i ∈ range m, |q i - z i|) = accum (fun i => |q i - z i|) m from rfl,
    ← window_mass]
  refine sum_le_sum fun x _ => ?_
  rw [← window_sub]
  unfold window
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by split <;> simp

lemma surface_compare (m k : ℕ) (q : ℕ → ℝ) (hkm : k ≤ m)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone q) :
    |surface m k q - ∑ i ∈ range m, residue (k*q i)| ≤ 2*(k:ℝ)^2 := by
  let f (i : ℕ) : ℝ := if i < m then (k : ℝ)*q i else 0
  have he : (range (m+k)).filter (· < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have he' : (range (m+k)).filter (· < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hs : ∑ i ∈ range (m+k), residue (f i) = ∑ i ∈ range m, residue (k*q i) := by
    rw [← he, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    split <;> simp [residue]
  have ht : ∑ i ∈ range (m+k), f i = k * accum q m := by
    unfold f accum
    rw [← sum_filter, he, ← mul_sum]
  rw [← hs, surface, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (m+k), ((window m k i q - f i) + if i < k then 2*(k:ℝ) else 0) := by
      refine sum_le_sum fun i _ => (residue_lipschitz _ _).trans ?_
      have hn := (window_bounds m k i hq).1
      by_cases hi : i < k
      · have h : f i ≤ k := by
          unfold f
          rw [if_pos (hi.trans_le hkm)]
          exact mul_le_of_le_one_right (by positivity) (hq _).2
        rw [if_pos hi]
        exact abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k])
      · rw [if_neg hi, add_zero, abs_of_nonneg (sub_nonneg.mpr ?_)]
        unfold f
        split
        · rename_i him
          rw [window_accum, min_eq_right (show i+1 ≤ m by omega),
            min_eq_right (show i+1-k ≤ m by omega)]
          unfold accum
          rw [← sum_sdiff_eq_sub (range_mono (by omega))]
          have h : (k : ℝ) * q i = ∑ _j ∈ range (i+1) \ range (i+1-k), q i := by
            rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (range_mono (by omega)),
              card_range, card_range, show i+1-(i+1-k) = k by omega]
          rw [h]
          exact sum_le_sum fun j hj => hm (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hj).1))
        · exact hn
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, window_mass, ht, ← sum_filter, he',
        sum_const, nsmul_eq_mul, card_range]
      ring

lemma local_lower {q : ℕ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone q)
    (p : Finset ℕ) (ht : accum (fun i => occ p i - q i) m = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |pv m (fun i => occ p i - q i) i| ≤ B)
    (k : ℕ) (hk : k ≤ m) :
    (∑ i ∈ range m, residue (k*q i)) - (2*(k:ℝ)^2 + 10*((k:ℝ)+1)^2*B) ≤
      squareSum m k (fun i => occ p i - q i) := by
  have hd := (abs_le.mp (drift_bound m k hk hq hm ht hB hb)).1
  have he := (abs_le.mp (surface_compare m k q hk hq hm)).1
  linarith [integer_window_lower p m k q]

lemma window_bound_l1 {q z : ℕ → ℝ} (m k x : ℕ) :
    |window m k x q - window m k x z| ≤ ∑ i ∈ range m, |q i-z i| := by
  rw [← window_sub]
  unfold window
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by split <;> simp

lemma local_upper {q z : ℕ → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone z)
    (p : Finset ℕ) (ht : accum (fun i => occ p i - q i) m = 0)
    (hb : ∀ i, |pv m (fun i => occ p i - q i) i| ≤ 2)
    (hl : (∑ i ∈ range m, |q i-z i|) ≤ 2)
    (hf : FewExceptions m (fun i => occ p i - z i)) (k : ℕ) (hk : k ≤ m) :
    squareSum m k (fun i => occ p i - q i) ≤
    (∑ i ∈ range m, residue (k*q i)) + 300*((k:ℝ)+1)^2 := by
  obtain ⟨S,hS,he⟩ := hf k
  let d := fun i => occ p i - q i
  let f := fun x => |window m k x q - window m k x z|
  have h₁ : (∑ x ∈ range (m+k), f x) ≤ 2*k := by
    exact (window_l1 q z m k).trans (by rw [mul_comm 2]; gcongr)
  have h₂ : (∑ i ∈ range m, residue (k*z i)) ≤
      (∑ i ∈ range m, residue (k*q i)) + 2*k := by
    rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range m, k * |q i-z i| := by
        refine sum_le_sum fun i _ => (le_abs_self _).trans ((residue_lipschitz _ _).trans ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      _ ≤ _ := by rw [← mul_sum, mul_comm 2]; gcongr
  have h₃ : (∑ x ∈ range (m+k), if x ∈ S then (25:ℝ) else 0) ≤ 75*k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hx : ((range (m+k)).filter (· ∈ S)).card ≤ 3*k :=
      (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans hS
    have hy : (((range (m+k)).filter (· ∈ S)).card : ℝ) ≤ 3*k := by exact_mod_cast hx
    linarith
  have h₄ := (abs_le.mp (drift_bound m k hk hz hm ht (by norm_num : (0:ℝ) ≤ 2) hb)).2
  have h₅ := (abs_le.mp (surface_compare m k z hk hz hm)).2
  have ha : squareSum m k d ≤ surface m k z + drift m k d z +
      12*(∑ x ∈ range (m+k), f x) + ∑ x ∈ range (m+k), if x ∈ S then (25:ℝ) else 0 := by
    unfold squareSum surface drift
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hd := window_abs hb k x
    change |window m k x d| ≤ _ at hd
    have ht' := tilt_abs (window m k x z)
    have hnf : 0 ≤ f x := abs_nonneg _
    by_cases h : x ∈ S
    · rw [if_pos h]
      have hmul := abs_mul (tilt (window m k x z)) (window m k x d)
      have hlim : |tilt (window m k x z) * window m k x d| ≤ 4 := by
        rw [hmul]
        exact (mul_le_mul ht' hd (abs_nonneg _) (by norm_num)).trans (by norm_num)
      nlinarith [(abs_le.mp hlim).1, (residue_bounds (window m k x z)).1,
        sq_abs (window m k x d), abs_nonneg (window m k x d)]
    rw [if_neg h, add_zero]
    have hy := he x (mem_sdiff.mpr ⟨hx,h⟩)
    rw [window_sub] at hy
    obtain ⟨a, ha⟩ := window_occ m k x p
    rw [ha] at hy
    have hr := residue_eq _ _ hy
    have heq : window m k x d = (a:ℝ) - window m k x q := by
      unfold d
      rw [window_sub, ha]
    have hd' : |window m k x d - ((a:ℝ) - window m k x z)| = f x := by
      rw [heq, sub_sub_sub_cancel_left, abs_sub_comm]
    have hmul : |(window m k x d - ((a:ℝ) - window m k x z)) *
        (window m k x d + ((a:ℝ) - window m k x z) - tilt (window m k x z))| ≤ f x * 6 := by
      rw [abs_mul, hd']
      apply mul_le_mul_of_nonneg_left _ hnf
      have hd₂ := abs_le.mp hd
      have ht₂ := abs_le.mp ht'
      have hy₂ := abs_lt.mp hy
      exact abs_le.mpr (by constructor <;> linarith)
    nlinarith [(abs_le.mp hmul).2]
  unfold d at ha
  nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]

def trunc (m R : ℕ) (q : ℕ → ℝ) :=
  ∑ j ∈ range R, weight logK j * ∑ i ∈ range m, residue ((↑(j+1):ℝ)*q i)

def loss (R : ℕ) :=
  ∑ j ∈ range R, weight logK j * (300*((↑(j+1):ℝ)+1)^2)

lemma loss_nonneg (R : ℕ) : 0 ≤ loss R :=
  sum_nonneg fun j _ => mul_nonneg (logK_weight _) (by positivity)

lemma trunc_lower {q : ℕ → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone q)
    (p : Finset ℕ) (ht : accum (fun i => occ p i - q i) m = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |pv m (fun i => occ p i - q i) i| ≤ B)
    (R : ℕ) (hR : R ≤ m) :
    trunc m R q - loss R * (1+B) ≤ penalty m logK (fun i => occ p i - q i) := by
  apply le_trans _ (penalty_lower _ R hR _)
  unfold trunc loss
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hk := (mem_range.mp hj).trans_le hR
  rw [mul_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (local_lower hq hm p ht hB hb (j+1) hk))
    (logK_weight _)
  apply sub_le_sub le_rfl
  nlinarith [Nat.cast_nonneg (α := ℝ) (j+1), mul_nonneg (sq_nonneg ((↑(j+1):ℝ)+1)) hB]

lemma trunc_upper {q z : ℕ → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone z)
    (p : Finset ℕ) (ht : accum (fun i => occ p i - q i) m = 0)
    (hb : ∀ i, |pv m (fun i => occ p i - q i) i| ≤ 2)
    (hl : (∑ i ∈ range m, |q i-z i|) ≤ 2)
    (hf : FewExceptions m (fun i => occ p i - z i)) {W : ℝ}
    (hs : ∀ k, squareSum m k (fun i => occ p i - q i) ≤ W)
    (R : ℕ) (hR : R ≤ m) :
    penalty m logK (fun i => occ p i - q i) ≤ trunc m R q + loss R + slope logK R * W := by
  apply (penalty_sandwich hR _ 0 W (fun k _ _ => squareSum_nonneg _ _ _)
    (fun k _ _ => hs k)).2.trans
  apply add_le_add _ le_rfl
  unfold trunc loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (local_upper hz hm p ht hb hl hf (j+1)
    ((mem_range.mp hj).trans_le hR)) (logK_weight _)

def grid (n : ℕ) := 2*n+1

structure Band (n l r : ℕ) (q : ℕ → ℝ) : Prop where
  box : ∀ i, q i ∈ Set.Icc (0:ℝ) 1
  dec : Antitone q
  tot : accum q (grid n) = n
  lr : l < r
  rm : r ≤ grid n
  dist : (n : ℝ) - l ≤ 5 * Real.sqrt n
  size : (r:ℝ) - l ≤ 10 * Real.sqrt n
  left : ∀ i, i < l → q i = 1
  right : ∀ i, r ≤ i → q i = 0

def dev (p : Finset ℕ) (q : ℕ → ℝ) := fun i => occ p i - q i

lemma dev_edge {p : Finset ℕ} {q : ℕ → ℝ} (h : Band n l r q)
    (hp : p ⊆ range (grid n)) (hc : p.card = n) :
    Edge (grid n) l r (dev p q) := by
  refine ⟨h.lr,h.rm,?_,?_,?_,?_⟩
  · unfold dev
    rw [accum_diff, h.tot, accum, sum_occ hp, hc, sub_self]
  · intro i
    unfold dev occ
    split <;> linarith [(h.box i).1]
  · intro i hi
    unfold dev occ
    rw [h.left i hi]
    split <;> norm_num
  · intro i hi _
    unfold dev occ
    rw [h.right i hi]
    split <;> norm_num

lemma flat_bound {p : Finset ℕ} {q : ℕ → ℝ} (h : Band n l r q)
    (hp : p ⊆ range (grid n)) (hc : p.card = n) (ha : mass p ≤ 2*n)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (u : ℝ) (hu : u = Real.sqrt n) (hu₁ : 1 ≤ u)
    (hbig : 16 + 16/ε ≤ u)
    (hb : 24 ≤ ε*u)
    (hb' : 256*(20 + 16/ε)*(C+1) ≤ ε^3 * u)
    (H : ℝ) (hH : 0 ≤ H) (hP : penalty (grid n) logK (dev p q) ≤ C*u + 2*H)
    (hlarge : ∃ i, H ≤ |pv (grid n) (dev p q) i|) : H ≤ ε*u := by
  let B := ⌈ε*u/8⌉₊
  let K := ⌈(16 + 16/ε)*u⌉₊
  have hu₀ : 0 < u := by linarith
  have hu₂ : u^2 = n := by rw [hu, Real.sq_sqrt (Nat.cast_nonneg _)]
  have b₁ : ε*u/8 ≤ (B : ℝ) := Nat.le_ceil _
  have b₂ : (B : ℝ) < ε*u/8+1 := Nat.ceil_lt_add_one (by positivity)
  have k₁ : (16 + 16/ε)*u ≤ (K : ℝ) := Nat.le_ceil _
  have k₂ : (K : ℝ) < (16 + 16/ε)*u+1 := Nat.ceil_lt_add_one (by positivity)
  have hr := h.lr
  have hK : r-l ≤ K := by
    have hsize := h.size
    rw [← hu] at hsize
    have : ((r-l : ℕ) : ℝ) ≤ K := by
      rw [Nat.cast_sub hr.le]
      nlinarith [show 0 ≤ 16/ε*u by positivity]
    exact_mod_cast this
  have hKm : K ≤ grid n := by
    have : (K : ℝ) ≤ 2*(n:ℝ)+1 := by nlinarith [mul_le_mul_of_nonneg_right hbig hu₀.le]
    unfold grid
    exact_mod_cast this
  have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
  have e := dev_edge h hp hc
  have hfar (x : ℕ) (hx : l+K ≤ x) (hx' : x ≤ grid n) :
      -(B:ℝ) ≤ accum (dev p q) x := by
    have hxl : (l:ℝ) + K ≤ x := by exact_mod_cast hx
    have hd := h.dist
    rw [← hu] at hd
    have hx₀ : 16/ε*u ≤ (x:ℝ)-n := by linarith
    have hx₁ : (n:ℝ) < x := by linarith [show 0 < 16/ε*u by positivity]
    have hx₂ : n < x := by exact_mod_cast hx₁
    apply far_accum hp (fun i => (h.box i).1) (by rw [hc, h.tot]) _ _ hx' _ (by rw [hc]; exact hx₂)
    rw [hc]
    apply ha.trans
    have hprod := mul_le_mul hx₀ b₁ (by positivity) (by linarith)
    have eq : 16/ε*u * (ε*u/8) = 2*u^2 := by field_simp; ring
    have he : 2*(n:ℝ) ≤ ((x-n:ℕ):ℝ)*B := by rw [Nat.cast_sub hx₂.le]; linarith
    exact_mod_cast he
  obtain ⟨i,hi⟩ := hlarge
  have he := e.control i B K hB hK hKm hfar
  by_contra! hno
  have h₁ : H/2 ≤ |pv (grid n) (dev p q) i| - 3*B := by linarith
  have h₂ : (ε*u/8)^2*(H/2) ≤ ((20+16/ε)*u) * (C*u + 2*H) := by
    apply le_trans _ (he.trans (mul_le_mul (by linarith : (K:ℝ)+1 ≤ (20+16/ε)*u)
      hP (penalty_nonneg _ _) (by positivity)))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) b₁ 2) h₁ (by positivity) (by positivity)
  have h₃ : 256*(20 + 16/ε)*(C+1)*u*H ≤ ε^3 * u*u*H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hu₀.le) hH
  have h₄ : ε * (C*u+2*H) < 2*(C+1)*H := by
    have hH' := lt_trans (by positivity : (0:ℝ) < ε*u) hno
    nlinarith [mul_le_mul_of_nonneg_left hno.le hC, mul_le_mul_of_nonneg_right hε' hH,
      mul_nonneg hC hH]
  have h₅ := mul_le_mul_of_nonneg_left h₂ hε.le
  have h₆ := mul_lt_mul_of_pos_left h₄ (by positivity : (0:ℝ) < (20+16/ε)*u)
  linarith only [h₃, h₅, h₆]

lemma peak (m : ℕ) (v : ℕ → ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ i, |pv m v i| ≤ H) ∧ ∃ i, H ≤ |pv m v i| := by
  obtain ⟨i, _, hi⟩ := exists_max_image (range (m+1)) (fun i => |pv m v i|)
    (by exact ⟨0, by simp⟩)
  refine ⟨_,abs_nonneg (pv m v i),?_,i,le_rfl⟩
  intro j
  have h := hi (min m j) (mem_range.mpr (by omega))
  rw [show pv m v (min m j) = pv m v j by
    unfold pv
    rw [show min m (min m j+1) = min m (j+1) by omega]] at h
  exact h

structure LowerPath (n l r : ℕ) (q : ℕ → ℝ) (V err : ℝ) : Prop where
  band : Band n l r q
  path : ∃ p : Finset ℕ, p ⊆ range (grid n) ∧ p.card = n ∧ mass p ≤ 2*n ∧
    ∀ H : ℝ, (∀ i, |pv (grid n) (dev p q) i| ≤ H) →
      penalty (grid n) logK (dev p q) ≤ V + err + 2*H

structure UpperPath (n : ℕ) (q : ℕ → ℝ) (V err : ℝ) : Prop where
  path : ∃ (p : Finset ℕ) (z : ℕ → ℝ), (∀ i, z i ∈ Set.Icc (0:ℝ) 1) ∧ Antitone z ∧
    accum (dev p q) (grid n) = 0 ∧
    (∀ i, |pv (grid n) (dev p q) i| ≤ 2) ∧
    (∑ i ∈ range (grid n), |q i-z i|) ≤ 2 ∧ FewExceptions (grid n) (dev p z) ∧
    (∀ k, squareSum (grid n) k (dev p q) ≤ 320*Real.sqrt n) ∧
    V ≤ penalty (grid n) logK (dev p q) + err + 4

lemma UpperPath.bound {q : ℕ → ℝ} {V err : ℝ} (h : UpperPath n q V err)
    {R : ℕ} (hr : R ≤ grid n) :
    V ≤ trunc (grid n) R q + loss R + slope logK R * (320*Real.sqrt n) + err + 4 := by
  obtain ⟨p,z,hz,hm,ht,hb,hl,hf,hs,hV⟩ := h.path
  exact hV.trans (add_le_add (add_le_add (trunc_upper hz hm p ht hb hl hf hs R hr)
    le_rfl) le_rfl)

lemma LowerPath.bound {q : ℕ → ℝ} {V err : ℝ} (h : LowerPath n l r q V err)
    (h' : UpperPath n q V err) (herr : err ≤ Real.sqrt n)
    {R : ℕ} (hr : R ≤ grid n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hu₁ : 1 ≤ Real.sqrt n) (hu₂ : 16 + 16/ε ≤ Real.sqrt n)
    (hu₃ : 24 ≤ ε*Real.sqrt n)
    (hu₄ : 256*(20+16/ε)*(320*slope logK 0+7) ≤ ε^3*Real.sqrt n) :
    trunc (grid n) R q - loss R*(1+ε*Real.sqrt n) - err - 2*(ε*Real.sqrt n) ≤ V := by
  obtain ⟨p,hp,hc,ha,hv⟩ := h.path
  obtain ⟨H,hH,hb,hmax⟩ := peak (grid n) (dev p q)
  have hv₀ := h'.bound (Nat.zero_le (grid n))
  simp only [trunc, loss, range_zero, sum_empty] at hv₀
  have hsl := logK_inc 0
  have Hle := flat_bound h.band hp hc ha (320*slope logK 0+6) ε (by positivity) hε hε'
    (Real.sqrt n) rfl hu₁ hu₂ hu₃ (by linarith) H hH (by linarith [hv H hb]) hmax
  have hbr : ∀ i, |pv (grid n) (dev p q) i| ≤ ε*Real.sqrt n := fun i => (hb i).trans Hle
  have hx := trunc_lower h.band.box h.band.dec p (dev_edge h.band hp hc).tot
    (by positivity : 0 ≤ ε*Real.sqrt n) hbr _ hr
  unfold dev at *
  linarith [hv (ε*Real.sqrt n) hbr]

open Filter
lemma converge_squeeze {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ a : ℝ, ∀ᶠ n in atTop, |f n - a| < ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := h (ε/2) (by linarith)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ha
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  have h₁ := abs_lt.mp (hN i hi)
  have h₂ := abs_lt.mp (hN j hj)
  exact abs_lt.mpr (by constructor <;> linarith)

lemma sqrt_infty : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma const_normalized (a : ℝ) :
    Tendsto (fun n : ℕ => a / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_infty

/- Fix a window cutoff. The minimum and the rounded competitor have matching
bounds from the local integer cost. The tail estimate on the competitor is
uniform, so we can choose the cutoff before taking n large and use completeness. -/
lemma converge_paths {V err : ℕ → ℝ} {q : ℕ → ℕ → ℝ}
    (herr : Tendsto (fun n => err n / Real.sqrt n) atTop (𝓝 0))
    (hpath : ∀ᶠ n in atTop, (∃ l r, LowerPath n l r (q n) (V n) (err n)) ∧
      UpperPath n (q n) (V n) (err n))
    (htr : ∀ R, HasLimit (fun n => trunc (grid n) R (q n))) : HasLimit V := by
  apply converge_squeeze
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < ε/1280 by positivity)
  let R := j+1
  have hr : 0 < R := by omega
  have hsl : 320*slope logK R < ε/4 := by
    have he : 1 / (R:ℝ) < ε/1280 := by simpa [R] using hj
    linarith [(slopes_bounds hr).2]
  obtain ⟨c,hc⟩ := htr R
  have hl := loss_nonneg R
  let δ := min (1/2:ℝ) (ε/(4*(loss R+2)))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_left _ _
  have hd'' : (loss R+2)*δ ≤ ε/4 := by
    have hp := (le_div_iff₀ (by positivity : 0 < 4*(loss R+2))).mp
      (show δ ≤ ε/(4*(loss R+2)) from min_le_right _ _)
    linarith
  have h₁ := sqrt_infty.eventually (Filter.eventually_ge_atTop (16+16/δ))
  have h₂ := sqrt_infty.eventually (Filter.eventually_ge_atTop (24/δ))
  have h₃ := sqrt_infty.eventually (Filter.eventually_ge_atTop
    (256*(20+16/δ)*(320*slope logK 0+7)/δ^3))
  refine ⟨c, ?_⟩
  filter_upwards [hpath, h₁,h₂,h₃, Filter.eventually_ge_atTop R,
    sqrt_infty.eventually (Filter.eventually_ge_atTop 1),
    Metric.tendsto_nhds.mp hc (ε/4) (by positivity),
    Metric.tendsto_nhds.mp herr (ε/4) (by positivity),
    Metric.tendsto_nhds.mp herr 1 (by norm_num),
    Metric.tendsto_nhds.mp (const_normalized (loss R + 4)) (ε/4) (by positivity)]
    with n hn h₁ h₂ h₃ hnR hu hc' he he' hL
  obtain ⟨⟨l,r,hlo⟩,hup⟩ := hn
  have hR : R ≤ grid n := by unfold grid; omega
  have ht : 0 < Real.sqrt n := by linarith
  simp only [Real.dist_eq,sub_zero,abs_lt] at hc' he he' hL
  have hub := hup.bound hR
  have hlb := hlo.bound hup ((div_lt_iff₀ ht).mp he'.2 |>.le.trans (by simp)) hR δ hd hd'
    hu h₁ (by linarith [(div_le_iff₀ hd).mp h₂])
    (by linarith [(div_le_iff₀ (pow_pos hd 3)).mp h₃])
  have heu := (div_lt_iff₀ ht).mp he.2
  have hLu := (div_lt_iff₀ ht).mp hL.2
  have hTu := (div_lt_iff₀ ht).mp (sub_lt_iff_lt_add.mp hc'.2)
  have hTl := (lt_div_iff₀ ht).mp (lt_sub_iff_add_lt.mp hc'.1)
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]
    linarith only [hTl, heu, hLu, hlb, mul_le_mul_of_nonneg_right hd'' ht.le,
      mul_pos hε ht]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht]
    linarith only [hTu, heu, hLu, hub, mul_lt_mul_of_pos_right hsl ht]

def confined (m l r : ℕ) (p : Finset ℕ) (q : ℕ → ℝ) :=
  ∀ i, i ≤ l ∨ r ≤ i → i ≤ m → accum (dev p q) i = 0

def linearCost (n N : ℕ) (q : ℕ → ℝ) (p : Finset ℕ) :=
  2 * (action (grid n) logK q +
    ∑ i ∈ range (grid n), dev p q i * fieldAt (grid n) logK q i) -
    Real.log N.factorial

structure Equilibrium (n N l r : ℕ) (q : ℕ → ℝ) (err : ℝ) : Prop extends Band n l r q where
  area : (N : ℝ) ≤ scaledArea n (grid n) q
  area' : scaledArea n (grid n) q < N+1
  lower : ∀ p : Finset ℕ, p ⊆ range (grid n) → p.card = n → mass p = N →
    -err ≤ linearCost n N q p
  upper : ∀ p : Finset ℕ, p ⊆ range (grid n) → p.card = n → mass p = N →
    confined (grid n) l r p q → linearCost n N q p ≤ err

lemma energy_split {N : ℕ} {q : ℕ → ℝ} {p : Finset ℕ} (h : Band n l r q)
    (hp : p ⊆ range (grid n)) (hc : p.card = n) :
    2*energy N p = linearCost n N q p + penalty (grid n) logK (dev p q) := by
  unfold energy linearCost dev
  rw [exact_energy hp q (by rw [hc]; exact h.tot)]
  ring

lemma path_upper {N : ℕ} {q z : ℕ → ℝ} {p : Finset ℕ} {V err : ℝ}
    (h : Equilibrium n N l r q err) (hp : p ⊆ range (grid n)) (hc : p.card = n)
    (ha : mass p = N) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (hm : Antitone z)
    (hzq : (∑ i ∈ range (grid n), |q i-z i|) ≤ 2)
    (hs : confined (grid n) l r p q) (hb : ∀ i, |pv (grid n) (dev p q) i| ≤ 2)
    (hf : FewExceptions (grid n) (dev p z))
    (hv : V ≤ 2 * energy N p + 4) : UpperPath n q V err := by
  have ht := (dev_edge h.toBand hp hc).tot
  refine ⟨⟨p,z,hz,hm,ht,hb,hzq,hf,?_,?_⟩⟩
  · intro k
    apply (short_support ht hs hb k).trans
    rw [Nat.cast_sub h.lr.le]
    linarith [h.size]
  · rw [energy_split h.toBand hp hc] at hv
    linarith [h.upper p hp hc ha hs]

lemma young_subset {p : Finset ℕ} (hp : Young n p) : p ⊆ range (grid n) := by
  intro i hi
  have hm := single_le_sum (f := fun a => (range a \ p).card)
    (fun _ _ => Nat.zero_le _) hi
  change (range i \ p).card ≤ mass p at hm
  have hh := card_sdiff_add_card_inter (range i) p
  rw [card_range] at hh
  have hc : (range i ∩ p).card ≤ p.card := card_le_card inter_subset_right
  have h₁ := hp.1
  have h₂ := hp.2
  unfold grid
  exact mem_range.mpr (by omega)

lemma best_reached {P : Finset ℕ → Prop} {E : Finset ℕ → ℝ} (hfin : {p | P p}.Finite)
    (hne : ∃ p, P p) :
    (∃ p, P p ∧ best P E = E p) ∧ ∀ p, P p → best P E ≤ E p := by
  let T := {x | ∃ p, P p ∧ x = E p}
  have hf : T.Finite := (hfin.image E).subset (by
    rintro x ⟨p,hp,rfl⟩
    exact ⟨p,hp,rfl⟩)
  obtain ⟨p,hp⟩ := hne
  have hn : T.Nonempty := ⟨E p,p,hp,rfl⟩
  exact ⟨hn.csInf_mem hf,fun p hp => csInf_le hf.bddBelow ⟨p,hp,rfl⟩⟩

lemma ordinary_paths {q : ℕ → ℝ} {err : ℝ} (h : Equilibrium n n l r q err) :
    LowerPath n l r q (2*Y n) err ∧ UpperPath n q (2*Y n) err := by
  obtain ⟨p,hp,hy,hr⟩ := round_ordinary h.box h.dec h.tot h.area h.area'
  have hfin : {p | Young n p}.Finite :=
    (finite_toSet ((range (grid n)).powerset)).subset (fun _ he => mem_powerset.mpr (young_subset he))
  obtain ⟨⟨p₀,hp₀,he⟩,hmin⟩ := best_reached (E := energy n) hfin ⟨p,hy⟩
  constructor
  · refine ⟨h.toBand,p₀,young_subset hp₀,hp₀.1,by rw [hp₀.2]; omega,?_⟩
    intro H hH
    have hh := (abs_nonneg _).trans (hH 0)
    unfold Y
    rw [he, energy_split h.toBand (young_subset hp₀) hp₀.1]
    linarith [h.lower p₀ (young_subset hp₀) hp₀.1 hp₀.2]
  · obtain ⟨hb,hf⟩ := ordinary_rounding hr
    apply path_upper h hp hy.1 hy.2 h.box h.dec (by simp) _
      (fun i => (hb i).trans (by norm_num)) hf
    · unfold Y
      linarith [hmin p hy]
    · intro i hi him
      have hu := hr.1 i (mem_range.mpr (Nat.lt_succ_of_le him))
      dsimp only at hu
      unfold dev
      rw [accum_diff,accum_occ]
      have hi' : ∃ a : ℕ, accum q i = a := by
        rcases hi with hi|hi
        · refine ⟨i, ?_⟩
          unfold accum
          rw [sum_congr rfl (g := fun _ => (1:ℝ))
            (fun j hj => h.left j ((mem_range.mp hj).trans_le hi))]
          simp
        · refine ⟨n,?_⟩
          rw [← h.tot]
          symm
          unfold accum
          rw [← sub_eq_zero, ← sum_sdiff_eq_sub (range_mono him)]
          refine sum_eq_zero fun j hj => h.right _ ?_
          simp only [Finset.mem_sdiff, mem_range] at hj
          omega
      obtain ⟨a,ha⟩ := hi'
      rw [ha] at hu ⊢
      push_cast at hu
      have h₁ : ((range i ∩ p).card : ℝ) < a+1 := by linarith [(abs_lt.mp hu).1]
      have h₂ : (a:ℝ) < (range i ∩ p).card+1 := by linarith [(abs_lt.mp hu).2]
      have h₃ : (range i ∩ p).card < a+1 := by exact_mod_cast h₁
      have h₄ : a < (range i ∩ p).card+1 := by exact_mod_cast h₂
      rw [show (range i ∩ p).card = a by omega, sub_self]

def correction (n : ℕ) : ℝ :=
  Real.log (2*n).factorial - 2*Real.log n.factorial - 2*n*Real.log 2

lemma correction_bound (n : ℕ) (hn : 4 ≤ n) : |correction n| ≤ Real.log n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have hf : (n.centralBinom : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    exact_mod_cast (show n.centralBinom * n.factorial * n.factorial = (2*n).factorial by
      simpa [Nat.centralBinom_eq_two_mul_choose, show 2*n-n=n by omega] using
        Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega))
  have hu : (n.centralBinom : ℝ) ≤ (4:ℝ)^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  have hl : (4:ℝ)^n < (n:ℝ)*n.centralBinom := by exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn
  have h₁ := Real.log_le_log hc hu
  have h₂ := Real.log_lt_log (by positivity) hl
  have h₃ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [Real.log_pow, h₃] at h₁
  rw [Real.log_pow, h₃, Real.log_mul hn'.ne' hc.ne'] at h₂
  unfold correction
  rw [← hf, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity), abs_le]
  constructor <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]

lemma log_over_root :
    Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

lemma correction_limit :
    Tendsto (fun n : ℕ => correction n / Real.sqrt n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ log_over_root
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (correction_bound n hn) (Real.sqrt_nonneg _)

lemma double_subset (hs : Strict n s) : double n s ⊆ range (grid n) := by
  intro i hi
  apply mem_range.mpr
  unfold grid
  rcases mem_union.mp hi with h|h
  · have := mem_range.mp (mem_sdiff.mp h).1
    omega
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have := hs.le ha
    omega

lemma double_middle (hs : Strict n s) :
    accum (occ (double n s)) (n+1) = n - (s.card:ℝ) := by
  have hsub : s.image (fun a => n-a) ⊆ range n := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    have := hs.le ha
    have := hs.1 a ha
    exact mem_range.mpr (by omega)
  have he : range (n+1) ∩ double n s = low n s := by
    ext i
    by_cases hi : i < n
    · rw [mem_inter, mem_range, mem_double_lt hi]
      simp [low,hi,show i < n+1 by omega]
    · by_cases hj : i = n
      · subst i
        have h0 : 0 ∉ s := fun h => (lt_irrefl 0) (hs.1 _ h)
        have hh := mem_double_high (n := n) (s := s) 0
        simp [low, show n ∉ double n s by simpa [h0] using hh]
      · simp [low,hi,show ¬ i < n+1 by omega]
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hs.inj, card_range] at hcard
  rw [accum_occ, he, low, card_sdiff_of_subset hsub, card_range, card_image_of_injOn hs.inj,
    Nat.cast_sub hcard]

def center (n : ℕ) (q : ℕ → ℝ) := (n : ℝ) - accum q (n+1)
def strictTarget (n : ℕ) (q : ℕ → ℝ) :=
  4*S n - correction n + 2 * Real.log 2 * center n q

lemma shift_identity (n : ℕ) (s : Finset ℕ) (q : ℕ → ℝ) :
    4 * shifted n s - correction n + 2 * Real.log 2 * center n q =
    2 * energy (2*n) (double n s) + 2 * Real.log 2 * (center n q - s.card) := by
  unfold shifted correction
  ring

lemma center_control {q : ℕ → ℝ} (hs : Strict n s) {H : ℝ}
    (hb : ∀ i, |pv (grid n) (dev (double n s) q) i| ≤ H) :
    |2 * Real.log 2 * (center n q - s.card)| ≤ 2*H := by
  have hh := hb n
  unfold pv dev at hh
  rw [min_eq_right (show n+1 ≤ grid n by unfold grid; omega), accum_diff, double_middle hs] at hh
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.log 2)]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold center
  rw [show (n:ℝ) - accum q (n+1) - s.card = n - (s.card:ℝ) - accum q (n+1) by ring]
  exact mul_le_mul (by linarith) hh (abs_nonneg _) (by norm_num)

def heights (n : ℕ) (q : ℕ → ℝ) (i : ℕ) := ((min i n : ℕ):ℝ) - accum q i

def rightHeights (n : ℕ) (q : ℕ → ℝ) (j : ℕ) :=
  (heights n q (n+j) + heights n q (n+j+1))/2

/- Reflection shifts the center by half a lattice spacing. Average adjacent
heights before rounding the right half to preserve exactly the strict area.
Monotonicity controls the total change caused by averaging. -/
def mid (q : ℕ → ℝ) (i : ℕ) := (q i + (if i = 0 then 1 else q (i-1)))/2

lemma mid_good {q : ℕ → ℝ} (hb : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hd : Antitone q) :
    (∀ i, mid q i ∈ Set.Icc (0:ℝ) 1) ∧ Antitone (mid q) ∧
    ∀ i, q i ≤ mid q i := by
  unfold mid
  refine ⟨?_,?_,?_⟩
  · intro i
    split <;> constructor <;> linarith [(hb i).1,(hb i).2,(hb (i-1)).1,(hb (i-1)).2]
  · intro i j hij
    have hh := hd hij
    dsimp only
    split_ifs <;> first | omega | linarith [(hb (j-1)).2, hd (show i-1 ≤ j-1 by omega)]
  · intro i
    split <;> linarith [(hb i).2,hd (show i-1 ≤ i by omega)]

lemma mid_accum (q : ℕ → ℝ) (i : ℕ) :
    accum (mid q) (i+1) = (accum q (i+1) + 1 + accum q i)/2 := by
  induction i with
  | zero => simp [accum, mid]
  | succ i ih =>
    rw [accum_succ, ih, accum_succ q (i+1), accum_succ q i]
    simp only [mid,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    ring

lemma mid_close {q : ℕ → ℝ} (hb : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hd : Antitone q)
    (m : ℕ) : (∑ i ∈ range m, |q i - mid q i|) ≤ 2 := by
  have hh := (mid_good hb hd).2.2
  have e : (∑ i ∈ range m, |q i - mid q i|) = accum (mid q) m - accum q m := by
    unfold accum
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hh _))]
  rw [e]
  cases m with
  | zero => simp [accum]
  | succ i =>
    rw [mid_accum, accum_succ]
    linarith [(hb i).1]

lemma heights_mass {q : ℕ → ℝ} (ht : accum q m = n) (hn : n ≤ m) :
    (∑ i ∈ range (m+1), heights n q i) = scaledArea n m q := by
  have e (i : ℕ) : accum (occ (range n)) i = (min i n : ℕ) := by
    rw [accum_occ, range_inter_range, card_range]
  have he : accum (occ (range n)) m = (n:ℝ) := by rw [e,min_eq_right hn]
  have hv : (∑ i ∈ range m, (i:ℝ) * occ (range n) i) = ∑ i ∈ range n, (i:ℝ) := by
    simp_rw [mul_comm _ (occ (range n) _)]
    exact occ_sum (range_mono hn) (fun i => (i:ℝ))
  unfold heights scaledArea
  simp_rw [← e]
  rw [sum_sub_distrib, accum_total, accum_total, hv, he, ht]
  ring

structure Mirror (n : ℕ) (q : ℕ → ℝ) : Prop where
  symm : ∀ j ≤ n, heights n q (n-j) = heights n q (n+j)
  edge : q (2*n) = 0

lemma right_sum {q : ℕ → ℝ} (ht : accum q (grid n) = n) (hs : Mirror n q) :
    (∑ i ∈ range (n+1), rightHeights n q i) = scaledArea n (grid n) q / 2 := by
  have he := heights_mass ht (show n ≤ grid n by unfold grid; omega)
  rw [show grid n + 1 = n+1 + (n+1) by unfold grid; omega,
    sum_range_add, ← sum_range_reflect (heights n q) (n+1)] at he
  have hh : (∑ i ∈ range (n+1), heights n q (n+1-1-i)) =
      (∑ i ∈ range (n+1), heights n q (n+i)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel,hs.symm i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [hh] at he
  unfold rightHeights
  rw [← sum_div, sum_add_distrib]
  simp_rw [show ∀ i, n+i+1 = n+1+i from fun i => by omega]
  rw [he]

lemma steps_strict {g : ℕ → ℤ} (hstep : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (hend : g n = 0) (harea : (∑ i ∈ range (n+1), g i) = n) :
    Strict n ((steps n g).image Nat.succ) := by
  constructor
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Nat.succ_pos _
  let p := steps n g
  have hp : p ⊆ range n := filter_subset _ _
  have hcard : (p.card:ℝ) = g 0 := by
    have e := steps_accum hstep n le_rfl
    rw [hend,Int.cast_zero,sub_zero] at e
    exact (sum_occ hp).symm.trans e
  have he := accum_total n (occ p)
  rw [sum_congr rfl (g := fun i => (g 0 : ℝ) - g i)
    (fun i hi => steps_accum hstep i (Nat.le_of_lt_succ (mem_range.mp hi))),
    sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, ← Int.cast_sum, harea,
    show accum (occ p) n = (g 0:ℝ) from (sum_occ hp).trans hcard] at he
  have hp' : (∑ i ∈ range n, (i:ℝ) * occ p i) = ∑ i ∈ p, (i:ℝ) := by
    simp_rw [mul_comm _ (occ p _)]
    exact occ_sum hp (fun i => (i:ℝ))
  rw [hp'] at he
  push_cast at he
  rw [sum_image Nat.succ_injective.injOn]
  change ∑ i ∈ p, (i+1) = n
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,Nat.cast_sum,hcard]
  linarith

lemma strict_round {q : ℕ → ℝ} (hb : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hd : Antitone q)
    (ht : accum q (grid n) = n) (hs : Mirror n q)
    (hl : 2*(n:ℝ) ≤ scaledArea n (grid n) q)
    (hu : scaledArea n (grid n) q < 2*n+1) :
    ∃ g : ℕ → ℤ, Strict n ((steps n g).image Nat.succ) ∧
      BoundedRound (range (n+1)) (rightHeights n q) g ∧
      g n = 0 ∧ ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1 := by
  have hh := right_sum ht hs
  obtain ⟨g,hg,hr⟩ := round_total (range (n+1)) (rightHeights n q) n
    (by push_cast; linarith) (by push_cast; linarith)
  have he (j : ℕ) (hj : j ≤ n+1) (hz : q (n+j) = 0 ∨ j = n+1) :
      heights n q (n+j) = 0 := by
    unfold heights
    rw [min_eq_right (by omega)]
    suffices h : accum q (n+j) = n by rw [h, sub_self]
    rw [← ht]
    symm
    unfold accum grid
    rw [← sub_eq_zero, ← sum_sdiff_eq_sub (range_mono (by omega))]
    refine sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_sdiff, mem_range] at hi
    rcases hz with h|h
    · exact le_antisymm ((hd (show n+j ≤ i by omega)).trans h.le) (hb i).1
    · omega
  have he' (j : ℕ) (hj : j ≤ n) (hz : q (n+j) = 0) : g j = 0 := by
    apply precise_round hr (mem_range.mpr (by omega))
    unfold rightHeights
    rw [he j (by omega) (.inl hz), Nat.add_assoc n j 1,
      he (j+1) (by omega) (.inl (le_antisymm
        ((hd (show n+j ≤ n+(j+1) by omega)).trans hz.le) (hb _).1))]
    norm_num
  have hend := he' n le_rfl (by rw [← two_mul,hs.edge])
  have hstep (i : ℕ) (hi : i < n) : g i - g (i+1) = 0 ∨ g i - g (i+1) = 1 := by
    have e : rightHeights n q i - rightHeights n q (i+1) =
        (q (n+i) + q (n+i+1))/2 := by
      unfold rightHeights heights
      rw [← Nat.add_assoc n i 1, accum_succ q (n+i+1),accum_succ q (n+i)]
      simp only [min_eq_right (show n ≤ n+i by omega),
        min_eq_right (show n ≤ n+i+1 by omega), min_eq_right (show n ≤ n+i+1+1 by omega)]
      ring
    rcases (hb (n+i)).1.eq_or_lt with h|h
    · left
      rw [he' i hi.le h.symm,he' (i+1) hi (le_antisymm
        ((hd (show n+i ≤ n+(i+1) by omega)).trans h.ge) (hb _).1),sub_self]
    · exact drop_binary hr (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (by linarith [(hb (n+i+1)).1]) (by linarith [(hb (n+i)).2,(hb (n+i+1)).2])
  exact ⟨g,steps_strict hstep hend hg,hr,hend,hstep⟩

def reflected (n : ℕ) (g : ℕ → ℤ) := double n ((steps n g).image Nat.succ)

lemma refl_left {g : ℕ → ℤ} (hg : g n = 0)
    (hb : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (j : ℕ) (hj : j ≤ n) :
    accum (occ (reflected n g)) j = j - (g (n-j) : ℝ) := by
  induction j with
  | zero => simp [accum,hg]
  | succ j ih =>
    have hlt : j < n := hj
    have hx : j ∈ reflected n g ↔ g (n-(j+1)) - g (n-j) ≠ 1 := by
      unfold reflected
      rw [mem_double_lt hlt]
      have e : j ∈ (((steps n g).image Nat.succ).image (fun a => n-a)) ↔
          g (n-(j+1)) - g (n-j) = 1 := by
        constructor
        · intro h
          obtain ⟨a,ha,he⟩ := mem_image.mp h
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
          have hi' := mem_range.mp (mem_filter.mp hi).1
          rw [show n-(j+1) = i by omega,show n-j = i+1 by omega]
          exact (mem_filter.mp hi).2
        · intro hh
          refine mem_image.mpr ⟨(n-(j+1)).succ, mem_image.mpr ⟨_, ?_, rfl⟩, by omega⟩
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [show n-(j+1)+1 = n-j by omega]; exact hh⟩
      exact not_congr e
    rw [accum_succ,ih hlt.le,occ,Nat.cast_succ]
    simp only [hx]
    have hh := hb (n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega] at hh
    rcases hh with h|h
    · rw [if_pos (by omega)]
      have : (g (n-(j+1)) : ℝ) - g (n-j) = 0 := by exact_mod_cast h
      linarith
    · rw [if_neg (not_not.mpr h)]
      have : (g (n-(j+1)) : ℝ) - g (n-j) = 1 := by exact_mod_cast h
      linarith

lemma refl_right {g : ℕ → ℤ} (hg : g n = 0)
    (hb : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (j : ℕ) (hj : j ≤ n) :
    accum (occ (reflected n g)) (n+1+j) = n - (g j : ℝ) := by
  induction j with
  | zero =>
    have hz : n ∉ reflected n g := by
      have he := mem_double_high (n := n) (s := (steps n g).image Nat.succ) 0
      simpa [reflected] using he
    rw [Nat.add_zero,accum_succ,refl_left hg hb n le_rfl,Nat.sub_self,occ,if_neg hz,add_zero]
  | succ j ih =>
    have hlt : j < n := hj
    have hx : n+1+j ∈ reflected n g ↔ g j - g (j+1) = 1 := by
      unfold reflected
      rw [show n+1+j = n+(j+1) by omega, mem_double_high]
      simp [steps,hlt]
    rw [← Nat.add_assoc,accum_succ,ih hlt.le,occ]
    simp only [hx]
    rcases hb j hlt with h|h
    · rw [if_neg (by omega)]
      have : (g j : ℝ) - g (j+1) = 0 := by exact_mod_cast h
      linarith
    · rw [if_pos h]
      have : (g j : ℝ) - g (j+1) = 1 := by exact_mod_cast h
      linarith

def foldIndex (n i : ℕ) := if i ≤ n then n-i else i-(n+1)

lemma fold_le (n i : ℕ) (hi : i ≤ grid n) : foldIndex n i ≤ n := by
  unfold grid at hi
  unfold foldIndex
  split <;> omega

lemma reflect_dev {q : ℕ → ℝ} {g : ℕ → ℤ} (hg : g n = 0)
    (hb : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (hs : Mirror n q) (ht : accum q (grid n) = n)
    (i : ℕ) (hi : i ≤ grid n) :
    accum (dev (reflected n g) (mid q)) i =
      rightHeights n q (foldIndex n i) - g (foldIndex n i) -
        if i ≤ n then 0 else 1/2 := by
  unfold dev
  rw [accum_diff]
  by_cases h : i ≤ n
  · rw [refl_left hg hb i h,foldIndex,if_pos h,if_pos h,sub_zero]
    cases i with
    | zero =>
      have he := hs.symm n le_rfl
      rw [Nat.sub_self] at he
      have h₁ : heights n q (n+n+1) = 0 := by
        rw [show n+n+1=grid n by unfold grid; omega,heights,ht,
          min_eq_right (by unfold grid;omega),sub_self]
      rw [rightHeights,Nat.sub_zero,h₁,← he]
      simp [accum_zero,heights]
    | succ i =>
      rw [mid_accum,rightHeights,← hs.symm (n-(i+1)) (by omega),
        show n+(n-(i+1))+1 = n+(n-i) by omega,← hs.symm (n-i) (by omega),
        show n-(n-(i+1))=i+1 by omega,show n-(n-i)=i by omega]
      unfold heights
      rw [min_eq_left h,min_eq_left (show i ≤ n by omega)]
      push_cast
      ring
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    have hjn : j ≤ n := by unfold grid at hi; omega
    rw [foldIndex,if_neg h,if_neg h,hj,Nat.add_sub_cancel_left,refl_right hg hb j hjn]
    rw [show n+1+j = n+j+1 by omega,mid_accum,rightHeights]
    unfold heights
    rw [min_eq_right (show n ≤ n+j by omega),min_eq_right (show n ≤ n+j+1 by omega)]
    ring

lemma reflect_exceptions {q : ℕ → ℝ} {g : ℕ → ℤ} (hg : g n = 0)
    (hb : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (hs : Mirror n q) (ht : accum q (grid n) = n)
    (hr : BoundedRound (range (n+1)) (rightHeights n q) g) :
    FewExceptions (grid n) (dev (reflected n g) (mid q)) := by
  obtain ⟨z,hz⟩ := cut_round hr
  have hf (i : ℕ) (hi : i ≤ grid n) : foldIndex n i ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (fold_le _ _ hi))
  intro k
  refine ⟨(Ico (n-z) (n-z+k) ∪ Ico n (n+k)) ∪ Ico (n+z) (n+z+k), ?_, ?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right (card_union_le _ _) _).trans
    rw [Nat.card_Ico,Nat.card_Ico,Nat.card_Ico]
    omega
  intro x hx
  simp only [Finset.mem_sdiff,mem_range,mem_union,mem_Ico] at hx
  let i := min (grid n) (x+1-k)
  let j := min (grid n) (x+1)
  have hi : i ≤ grid n := min_le_left _ _
  have hj : j ≤ grid n := min_le_left _ _
  have hij : i ≤ j := by unfold i j; omega
  rw [window_accum,reflect_dev hg hb hs ht _ hj,reflect_dev hg hb hs ht _ hi]
  by_cases h : j ≤ n
  · have h' := hij.trans h
    have ho : foldIndex n j ≤ foldIndex n i := by
      simp only [foldIndex, if_pos h, if_pos h']; omega
    have hc : foldIndex n i < z ∨ z ≤ foldIndex n j := by
      simp only [foldIndex, if_pos h, if_pos h']
      unfold i j grid at *
      omega
    have he := hz _ (hf j hj) _ (hf i hi) ho hc
    rw [if_pos h,if_pos h']
    convert he using 2
    ring
  · have h' : ¬ i ≤ n := by unfold i j grid at *; omega
    have ho : foldIndex n i ≤ foldIndex n j := by
      simp only [foldIndex, if_neg h, if_neg h']; omega
    have hc : foldIndex n j < z ∨ z ≤ foldIndex n i := by
      simp only [foldIndex, if_neg h, if_neg h']
      unfold i j grid at *
      omega
    have he := hz _ (hf i hi) _ (hf j hj) ho hc
    rw [if_neg h,if_neg h',← abs_neg]
    convert he using 2
    ring

lemma reflect_bound {q : ℕ → ℝ} {g : ℕ → ℤ} (hg : g n = 0)
    (hb : ∀ i < n, g i - g (i+1) = 0 ∨ g i - g (i+1) = 1)
    (hs : Mirror n q) (h : Band n l r q) (hl : l ≤ n) (hr' : n+1 ≤ r)
    (hzero : q (r-1) = 0)
    (hr : BoundedRound (range (n+1)) (rightHeights n q) g) :
    (∀ i, |pv (grid n) (dev (reflected n g) q) i| ≤ 2) ∧
    confined (grid n) l r (reflected n g) q := by
  let p := reflected n g
  have he (j : ℕ) (hj : j+1 ≤ grid n) :
      |accum (dev p q) (j+1) + (if j+1 ≤ n then 0 else 1/2) - (1-q j)/2| < 1 := by
    have hx := hr.1 _ (mem_range.mpr (Nat.lt_succ_of_le (fold_le n _ hj)))
    have ha := reflect_dev hg hb hs h.tot _ hj
    change accum (dev p (mid q)) _ = _ at ha
    unfold dev at ha ⊢
    rw [accum_diff, mid_accum, accum_succ q] at ha
    rw [accum_diff,accum_succ q]
    rw [← abs_neg]
    convert hx using 2
    linarith
  constructor
  · intro i
    unfold pv
    generalize heq : min (grid n) (i+1) = j
    cases j with
    | zero => simp [accum_zero]
    | succ j =>
      have hh := abs_lt.mp (he j (heq ▸ min_le_left _ _))
      change |accum (dev p q) (j+1)| ≤ 2
      split_ifs at hh <;> exact abs_le.mpr (by constructor <;>
        linarith [(h.box j).1,(h.box j).2])
  intro i hi him
  cases i with
  | zero => exact accum_zero _
  | succ j =>
    have hlt := he j him
    have hv : |accum (dev p q) (j+1)| < 1 ∧ ∃ a : ℕ, accum q (j+1) = a := by
      rcases hi with hi|hi
      · rw [if_pos (hi.trans hl),h.left j (by omega)] at hlt
        refine ⟨by simpa using hlt, j+1, ?_⟩
        unfold accum
        rw [sum_congr rfl (g := fun _ => (1:ℝ))
          (fun i hi' => h.left i ((mem_range.mp hi').trans_le hi))]
        simp
      · have hjq : q j = 0 := le_antisymm
          ((h.dec (show r-1 ≤ j by omega)).trans hzero.le) (h.box _).1
        rw [if_neg (by omega),hjq] at hlt
        refine ⟨by simpa using hlt,n,?_⟩
        rw [← h.tot]
        symm
        unfold accum
        rw [← sub_eq_zero, ← sum_sdiff_eq_sub (range_mono him)]
        refine sum_eq_zero fun j' hj' => h.right _ ?_
        simp only [Finset.mem_sdiff,mem_range] at hj'
        omega
    obtain ⟨hh,a,ha⟩ := hv
    unfold dev at hh ⊢
    rw [accum_diff,accum_occ,ha,abs_lt] at hh
    rw [accum_diff,accum_occ,ha]
    have h₁ : ((range (j+1) ∩ p).card : ℝ) < a+1 := by linarith
    have h₂ : (a:ℝ) < (range (j+1) ∩ p).card+1 := by linarith
    have h₃ : (range (j+1) ∩ p).card < a+1 := by exact_mod_cast h₁
    have h₄ : a < (range (j+1) ∩ p).card+1 := by exact_mod_cast h₂
    change ((range (j+1) ∩ p).card:ℝ) - a = 0
    rw [show (range (j+1) ∩ p).card = a by omega, sub_self]

lemma strict_paths {q : ℕ → ℝ} {err : ℝ} (h : Equilibrium n (2*n) l r q err)
    (hs : Mirror n q) (hl : l ≤ n) (hr : n+1 ≤ r) (hz : q (r-1) = 0) :
    LowerPath n l r q (strictTarget n q) err ∧ UpperPath n q (strictTarget n q) err := by
  obtain ⟨⟨s,hs',he⟩,hmin⟩ := best_reached (E := shifted n) (Strict.finite n) (Strict.exists_set n)
  constructor
  · refine ⟨h.toBand,double n s,double_subset hs',double_card hs',(double_mass hs').le,?_⟩
    intro H hH
    have ha := h.lower _ (double_subset hs') (double_card hs') (double_mass hs')
    unfold strictTarget S
    rw [he,shift_identity,energy_split h.toBand (double_subset hs') (double_card hs')]
    linarith [(abs_le.mp (center_control hs' hH)).1]
  obtain ⟨g,hg,hrd,hend,hst⟩ := strict_round h.box h.dec h.tot hs
    (by simpa using h.area) (by simpa using h.area')
  obtain ⟨hb,hc⟩ := reflect_bound hend hst hs h.toBand hl hr hz hrd
  obtain ⟨hm,hd,_⟩ := mid_good h.box h.dec
  apply path_upper h (double_subset hg) (double_card hg) (double_mass hg) hm hd
    (mid_close h.box h.dec _) hc hb (reflect_exceptions hend hst hs h.tot hrd)
  unfold strictTarget S
  have heq := shift_identity n ((steps n g).image Nat.succ) q
  linarith [(abs_le.mp (center_control hg hb)).2, hmin _ hg]

/- Convergence of the finite range terms by monotone Riemann bounds. -/

def mesh (n i : ℕ) := ((i : ℝ)-n)/Real.sqrt n

structure Density (ρ : ℝ → ℝ) : Prop where
  mono : Antitone ρ
  unit : ∀ x, ρ x ∈ Set.Icc (0:ℝ) 1
  left : ∀ x, x ≤ -4 → ρ x = 1
  right : ∀ x, 4 ≤ x → ρ x = 0

def Samples (n : ℕ) (ρ : ℝ → ℝ) (q : ℕ → ℝ) :=
  ∀ i < grid n, ρ (mesh n (i+1)) ≤ q i ∧ q i ≤ ρ (mesh n i)

lemma cont_residue : Continuous residue := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using residue_lipschitz x y

lemma sample_estimate {ρ : ℝ → ℝ} {q : ℕ → ℝ} (hρ : Density ρ) (hq : Samples n ρ q)
    (hn : 16 ≤ n) (k : ℕ) :
    |(∑ i ∈ range (grid n), residue (k*q i)) / Real.sqrt n -
      ∫ x in (-4:ℝ)..4, residue (k*ρ x)| ≤ k / Real.sqrt n := by
  let f := fun x => residue ((k:ℝ)*ρ x)
  have ht : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu := Real.sqrt_pos.mpr ht
  have hs : 4 * Real.sqrt n ≤ (n:ℝ) := by
    have h₁ : (16:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sq_sqrt ht.le]
  have hl : mesh n 0 ≤ -4 := by rw [mesh, div_le_iff₀ hu]; push_cast; linarith
  have hr : 4 ≤ mesh n (grid n) := by rw [mesh,le_div_iff₀ hu,grid]; push_cast; linarith
  have hi (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    · exact (cont_residue.measurable.comp
        (measurable_const.mul hρ.mono.measurable)).aestronglyMeasurable
    · filter_upwards with x
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (residue_bounds _).1]
      linarith [(residue_bounds ((k:ℝ)*ρ x)).2]
  have hleft : (∫ x in mesh n 0..(-4:ℝ), f x) = 0 := by
    have hf : Set.EqOn f (fun _ => 0) (Set.uIcc (mesh n 0) (-4)) := by
      rw [Set.uIcc_of_le hl]
      intro x hx
      simp [f,hρ.left x hx.2,residue]
    rw [intervalIntegral.integral_congr hf]
    simp
  have hright : (∫ x in (4:ℝ)..mesh n (grid n), f x) = 0 := by
    have hf : Set.EqOn f (fun _ => 0) (Set.uIcc 4 (mesh n (grid n))) := by
      rw [Set.uIcc_of_le hr]
      intro x hx
      simp [f,hρ.right x hx.1,residue]
    rw [intervalIntegral.integral_congr hf]
    simp
  have he : (∫ x in (-4:ℝ)..4, f x) =
      ∑ i ∈ range (grid n), ∫ x in mesh n i..mesh n (i+1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (mesh n 0) (-4)) (hi _ (mesh n (grid n))),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-4) 4) (hi _ (mesh n (grid n))),hleft,hright,
      zero_add,add_zero]
  have he' : (∑ i ∈ range (grid n), (ρ (mesh n i) - ρ (mesh n (i+1)))) = 1 := by
    have hx := sum_range_sub (fun i => ρ (mesh n i)) (grid n)
    simp only [sum_sub_distrib] at hx ⊢
    rw [hρ.right _ hr,hρ.left _ hl] at hx
    linarith
  change |(_ : ℝ) - (∫ x in (-4:ℝ)..4, f x)| ≤ _
  rw [he,sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (grid n), (k/Real.sqrt n)*(ρ (mesh n i) - ρ (mesh n (i+1))) := by
      refine sum_le_sum fun i hi' => ?_
      have hd : mesh n (i+1) - mesh n i = 1/Real.sqrt n := by
        unfold mesh
        push_cast
        ring
      have hab : mesh n i ≤ mesh n (i+1) := by linarith [show 0 < 1/Real.sqrt n by positivity]
      let b := (k:ℝ)*(ρ (mesh n i) - ρ (mesh n (i+1)))
      let a := residue ((k:ℝ)*q i)
      have heq (x : ℝ) (hx : x ∈ Set.Icc (mesh n i) (mesh n (i+1))) : |a - f x| ≤ b := by
        have hq' := hq i (mem_range.mp hi')
        apply (residue_lipschitz _ _).trans
        rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact abs_le.mpr (by constructor <;> linarith [hρ.mono hx.1,hρ.mono hx.2])
      have hu' := intervalIntegral.integral_mono_on hab (hi _ _) (intervalIntegrable_const (c := a+b))
        (fun x hx => show f x ≤ a+b by linarith [(abs_le.mp (heq x hx)).1])
      have hl' := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := a-b)) (hi _ _)
        (fun x hx => show a-b ≤ f x by linarith [(abs_le.mp (heq x hx)).2])
      rw [intervalIntegral.integral_const,hd,smul_eq_mul] at hu' hl'
      rw [show (k:ℝ)/Real.sqrt n * (ρ (mesh n i)-ρ (mesh n (i+1))) = b / Real.sqrt n by
        unfold b;ring]
      change |a / Real.sqrt n - _| ≤ _
      simp only [div_eq_mul_inv] at hu' hl' ⊢
      exact abs_le.mpr (by constructor <;> linarith)
    _ = _ := by rw [← mul_sum,he',mul_one]

lemma sampled_limits {ρ : ℝ → ℝ} {q : ℕ → ℕ → ℝ} (hρ : Density ρ)
    (hs : ∀ᶠ n in atTop, Samples n ρ (q n)) (R : ℕ) :
    HasLimit (fun n => trunc (grid n) R (q n)) := by
  let I (k : ℕ) := ∫ x in (-4:ℝ)..4, residue (k*ρ x)
  have h (k : ℕ) : Tendsto (fun n => (∑ i ∈ range (grid n), residue (k*q n i)) / Real.sqrt n)
      atTop (𝓝 (I k)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs,Filter.eventually_ge_atTop 16,(const_normalized k).eventually
      (gt_mem_nhds hε)] with n hn hn' he
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (sample_estimate hρ hn hn' k) he
  refine ⟨∑ j ∈ range R, weight logK j * I (j+1), ?_⟩
  simp only [trunc,sum_div]
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa only [mul_div_assoc] using (h (j+1)).const_mul (weight logK j)

/- Both graphs use the same sufficient conditions. The size is n for Young
boundaries and 2n for the reflected boundaries. The central count controls
the additional length correction in the strict dimension. -/
structure Witness (N : ℕ → ℕ) where
  q : ℕ → ℕ → ℝ
  ρ : ℝ → ℝ
  err : ℕ → ℝ
  density : Density ρ
  error : Tendsto (fun n => err n / Real.sqrt n) atTop (𝓝 0)
  sampled : ∀ᶠ n in atTop, Samples n ρ (q n)
  eqm : ∀ᶠ n in atTop, ∃ l r, Equilibrium n (N n) l r (q n) (err n) ∧
    Mirror n (q n) ∧ l ≤ n ∧ n+1 ≤ r ∧ q n (r-1) = 0
  central : HasLimit (fun n => center n (q n))

lemma ordinary_limit (w : Witness id) : HasLimit Y := by
  have hw : HasLimit (fun n => 2*Y n) := by
    apply converge_paths w.error _ (sampled_limits w.density w.sampled)
    filter_upwards [w.eqm] with n hn
    obtain ⟨l,r,he,_⟩ := hn
    exact ⟨⟨l,r,(ordinary_paths he).1⟩,(ordinary_paths he).2⟩
  obtain ⟨c,hc⟩ := hw
  refine ⟨c/2,?_⟩
  convert hc.div_const 2 using 1
  funext n
  ring

lemma strict_limit (w : Witness (fun n => 2*n)) : HasLimit S := by
  have hw : HasLimit (fun n => strictTarget n (w.q n)) := by
    apply converge_paths w.error _ (sampled_limits w.density w.sampled)
    filter_upwards [w.eqm] with n hn
    obtain ⟨l,r,he,hm,hl,hr,hz⟩ := hn
    have h := strict_paths he hm hl hr hz
    exact ⟨⟨l,r,h.1⟩,h.2⟩
  obtain ⟨c,hc⟩ := hw
  obtain ⟨a,ha⟩ := w.central
  refine ⟨(c+0-2*Real.log 2*a)/4,?_⟩
  convert ((hc.add correction_limit).sub (ha.const_mul (2*Real.log 2))).div_const 4 using 1
  funext n
  simp only [strictTarget]
  ring

theorem reduction (wo : Witness id) (ws : Witness (fun n => 2*n)) :
    type_of% @OMA.S_arxiv_2006_10183.main := by
  have hy : ∀ n : ℕ, Real.log n.factorial / 2 - Real.log (ordinaryMax n) = Y n :=
    ordinary_eq
  have hs : ∀ n : ℕ, Real.log n.factorial / 2 - (n : ℝ) * Real.log 2 / 2 -
      Real.log (strictMax n) = S n := strict_eq
  have hw : HasLimit Y := ordinary_limit wo
  have hd : HasLimit S := strict_limit ws
  constructor
  · simp_rw [hy]
    exact hw
  · simp_rw [hs]
    exact hd

/- The continuous profile is a mixture of cuts. -/
def mean (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

lemma mean_const (a : ℝ) : mean (fun _ => a) = a := by simp [mean]

lemma mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma mean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x - g x) = mean f - mean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma mean_mul (a : ℝ) (f : ℝ → ℝ) : mean (fun x => a*f x) = a*mean f :=
  intervalIntegral.integral_const_mul _ _

lemma mean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun x _ => hle x

lemma mean_eq {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : mean f = mean g := by rw [funext h]

lemma mean_sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (hc : ∀ i, Continuous (f i)) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [mean_add (hc i) (continuous_finsetSum _ (fun j _ => hc j)), ih]

def ramp (x : ℝ) (i : ℕ) := max (x-i) 0 - max (x-(i+1:ℝ)) 0

lemma ramp_unit (x : ℝ) (i : ℕ) : ramp x i ∈ Set.Icc (0:ℝ) 1 := by
  unfold ramp
  constructor <;> grind

lemma ramp_dec (x : ℝ) : Antitone (ramp x) := by
  intro i j hij
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold ramp
  grind

lemma ramp_one {x : ℝ} {i : ℕ} (h : i+1 ≤ x) : ramp x i = 1 := by
  unfold ramp
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

lemma ramp_zero {x : ℝ} {i : ℕ} (h : x ≤ i) : ramp x i = 0 := by
  unfold ramp
  rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_self]

lemma ramp_accum {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    accum (ramp x) i = x - max (x-i) 0 := by
  induction i with
  | zero => simp [accum_zero,hx]
  | succ i ih =>
    rw [accum_succ,ih,ramp,Nat.cast_succ]
    ring

lemma ramp_moment {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hx' : x ≤ m) :
    2*(∑ i ∈ range m, (i:ℝ)*ramp x i) = x^2-x+residue x := by
  let a := ⌊x⌋₊
  have h₁ : (a:ℝ) ≤ x := Nat.floor_le hx
  have h₂ : x < (a:ℝ)+1 := Nat.lt_floor_add_one x
  have h₃ : a ≤ m := by exact_mod_cast h₁.trans hx'
  have hsum : (∑ i ∈ range m, (i:ℝ)*ramp x i) =
      (∑ i ∈ range a, (i:ℝ)) + a*(x-a) := by
    have hs : (∑ i ∈ range m, (i:ℝ)*ramp x i) =
        (∑ i ∈ range (a+1), (i:ℝ)*ramp x i) := by
      by_cases h : a < m
      · symm
        refine sum_subset (range_mono h) fun i hi hn => ?_
        simp only [mem_range] at hn
        have hh : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i by omega)
        rw [ramp_zero (h₂.le.trans hh), mul_zero]
      · rw [show m=a by omega,sum_range_succ,ramp_zero (show x ≤ a by
          exact hx'.trans (by exact_mod_cast (show m ≤ a by omega))),mul_zero,add_zero]
    rw [hs,sum_range_succ]
    have hlast : ramp x a = x-a := by unfold ramp; grind
    rw [hlast]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hle : (i:ℝ)+1 ≤ a := by exact_mod_cast (show i+1 ≤ a from mem_range.mp hi)
    rw [ramp_one (hle.trans h₁),mul_one]
  have es (j : ℕ) : 2*(∑ i ∈ range j, (i:ℝ)) = (j:ℝ)^2-j := by
    induction j with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ]
      push_cast
      ring_nf at ih ⊢
      linarith
  have hf : Int.fract x = x - a := by
    unfold Int.fract
    rw [Int.floor_eq_iff.mpr (show ((a:ℤ):ℝ) ≤ x ∧ x < ((a:ℤ):ℝ)+1 by
      push_cast;exact ⟨h₁,h₂⟩)]
    simp
  rw [hsum,residue,hf]
  linarith [es a]

structure Law (a : ℕ) (u : ℝ → ℝ) : Prop where
  cont : Continuous u
  bound : ∀ x, |u x| ≤ 3
  mirror : ∀ x, u (1-x) = -u x
  var : mean (fun x => u x ^ 2) = 2*a

def cut (u : ℝ → ℝ) (n : ℕ) (x : ℝ) := (n:ℝ) + Real.sqrt n * u x
def profile (u : ℝ → ℝ) (n i : ℕ) := mean fun x => ramp (cut u n x) i

lemma cut_cont {u : ℝ → ℝ} (h : Continuous u) (n : ℕ) : Continuous (cut u n) := by
  unfold cut
  fun_prop

lemma ramp_cont {u : ℝ → ℝ} (h : Continuous u) (n i : ℕ) :
    Continuous fun x => ramp (cut u n x) i := by
  have := cut_cont h n
  unfold ramp
  fun_prop

variable {a : ℕ} {u : ℝ → ℝ}

lemma Law.centered (h : Law a u) : mean u = 0 := by
  have e : mean (fun x => u (1-x)) = mean u := by
    unfold mean
    rw [intervalIntegral.integral_comp_sub_left u 1,sub_self,sub_zero]
  simp_rw [h.mirror] at e
  unfold mean at e
  rw [intervalIntegral.integral_neg] at e
  unfold mean
  linarith

lemma Law.cut_mean (h : Law a u) (n : ℕ) : mean (cut u n) = n := by
  unfold cut
  rw [mean_add (f := fun _ => (n:ℝ)) (g := fun x => Real.sqrt n * u x) continuous_const (continuous_const.mul h.cont),mean_mul,h.centered,mean_const]
  ring

lemma Law.cut_sq (h : Law a u) (n : ℕ) :
    mean (fun x => cut u n x ^ 2) = (n : ℝ)^2 + 2*a*n := by
  have hc := h.cont
  have e : (fun x => cut u n x ^ 2) =
      (fun x => (n:ℝ)^2 + (2*(n:ℝ)*Real.sqrt n)*u x + (Real.sqrt n)^2 * u x ^ 2) := by
    funext x
    unfold cut
    ring
  rw [e,mean_add (by fun_prop) (by fun_prop),mean_add continuous_const (by fun_prop),
    mean_const,mean_mul,mean_mul,h.centered,h.var,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

lemma cut_pos (h : Law a u) (hn : 16 ≤ n) (x : ℝ) :
    0 ≤ cut u n x ∧ cut u n x ≤ 2*(n:ℝ) := by
  have h₁ : (16:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 4 * Real.sqrt n ≤ (n:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hx := abs_le.mp (h.bound x)
  have hp := Real.sqrt_nonneg (n:ℝ)
  unfold cut
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hp, mul_le_mul_of_nonneg_left hx.2 hp]

lemma profile_accum (h : Law a u) (hn : 16 ≤ n) (i : ℕ) :
    accum (profile u n) i = n - mean (fun x => max (cut u n x - i) 0) := by
  have hc := cut_cont h.cont n
  unfold accum profile
  rw [← mean_sum (range i) _ (ramp_cont h.cont n)]
  change mean (fun x => accum (ramp (cut u n x)) i) = _
  rw [mean_eq (g := fun x => cut u n x - max (cut u n x - i) 0)
    (fun x => ramp_accum (cut_pos h hn x).1 i)]
  rw [mean_sub hc (by fun_prop),h.cut_mean]

lemma profile_total (h : Law a u) (hn : 16 ≤ n) :
    accum (profile u n) (grid n) = n := by
  rw [profile_accum h hn]
  have he (x : ℝ) : max (cut u n x - grid n) 0 = 0 := by
    apply max_eq_right
    unfold grid
    push_cast
    linarith [(cut_pos h hn x).2]
  simp_rw [he]
  rw [mean_const,sub_zero]

lemma profile_unit (h : Law a u) (n i : ℕ) : profile u n i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← mean_const 0]
    exact mean_mono continuous_const (ramp_cont h.cont _ _) fun x => (ramp_unit _ _).1
  · rw [← mean_const 1]
    exact mean_mono (ramp_cont h.cont _ _) continuous_const fun x => (ramp_unit _ _).2

lemma profile_mono (h : Law a u) (n : ℕ) : Antitone (profile u n) := by
  intro i j hij
  exact mean_mono (ramp_cont h.cont _ _) (ramp_cont h.cont _ _) fun x => ramp_dec _ hij

lemma mean_reflect (f : ℝ → ℝ) : mean (fun x => f (1-x)) = mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_sub_left f 1,sub_self,sub_zero]

lemma profile_mirror (h : Law a u) (hn : 16 ≤ n) : Mirror n (profile u n) := by
  have hc := cut_cont h.cont n
  constructor
  · intro j hj
    unfold heights
    rw [min_eq_left (Nat.sub_le _ _),min_eq_right (Nat.le_add_right _ _),
      profile_accum h hn,profile_accum h hn, Nat.cast_sub hj,Nat.cast_add]
    have he : mean (fun x => max (cut u n x - (n-j:ℝ)) 0) =
        mean (fun x => max (cut u n x - (n+j:ℝ)) 0) + j := by
      let f (x : ℝ) := max (cut u n x - (n+j:ℝ)) 0
      have heq : (fun x => max (cut u n x - (n-j:ℝ)) 0) =
          fun x => f (1-x) + (cut u n x - (n-j:ℝ)) := by
        funext x
        unfold f cut
        rw [h.mirror]
        simp only [max_def] ; split_ifs <;> linarith
      rw [heq,mean_add (by unfold f; fun_prop) (by fun_prop),mean_reflect,
        mean_sub hc continuous_const,h.cut_mean,mean_const]
      unfold f
      ring
    linarith
  · unfold profile
    have he (x : ℝ) : ramp (cut u n x) (2*n) = 0 :=
      ramp_zero (by push_cast; exact (cut_pos h hn x).2)
    simp_rw [he]
    exact mean_const _

lemma profile_area (h : Law a u) (hn : 16 ≤ n) :
    ((a*n:ℕ):ℝ) ≤ scaledArea n (grid n) (profile u n) ∧
    scaledArea n (grid n) (profile u n) < ((a*n:ℕ):ℝ)+1 := by
  let A (x : ℝ) := 2 * ∑ i ∈ range (grid n), (i:ℝ)*ramp (cut u n x) i
  let B (x : ℝ) := (cut u n x)^2 - cut u n x
  have ha : Continuous A :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (ramp_cont h.cont n i)))
  have hcut := cut_cont h.cont n
  have hb : Continuous B := (hcut.pow 2).sub hcut
  have hl (x : ℝ) : B x ≤ A x ∧ A x ≤ B x + 1/4 := by
    have hh := cut_pos h hn x
    unfold A B
    rw [ramp_moment hh.1 (show cut u n x ≤ (grid n:ℝ) by unfold grid;push_cast;linarith [hh.2])]
    exact ⟨le_add_of_nonneg_right (residue_bounds _).1,
      add_le_add le_rfl (residue_bounds _).2⟩
  have h₁ := mean_mono hb ha fun x => (hl x).1
  have h₂ := mean_mono ha (hb.add (continuous_const (y := 1/4))) fun x => (hl x).2
  have he : mean A = 2 * (∑ i ∈ range (grid n), i*profile u n i) := by
    unfold A profile
    rw [mean_mul,mean_sum (range (grid n)) (fun i x => (i:ℝ)*ramp (cut u n x) i)
      (fun i => continuous_const.mul (ramp_cont h.cont n i))]
    simp_rw [mean_mul]
  have hf : mean B = (n:ℝ)^2 + 2*a*n - n := by
    unfold B
    rw [mean_sub (f := fun x => cut u n x ^ 2) (hcut.pow 2) hcut,h.cut_sq,h.cut_mean]
  change mean A ≤ mean (fun x => B x + 1/4) at h₂
  rw [mean_add hb continuous_const,mean_const] at h₂
  have hs (i : ℕ) : 2 * (∑ j ∈ range i, (j:ℝ)) = (i:ℝ)^2-i := by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ]; push_cast; linarith
  unfold scaledArea
  push_cast
  constructor <;> linarith [hs n]

def leftEdge (a n : ℕ) := n - ⌈2 * Real.sqrt a * Real.sqrt n⌉₊ - 1
def rightEdge (a n : ℕ) := n + ⌈2 * Real.sqrt a * Real.sqrt n⌉₊ + 1

lemma profile_band (h : Law a u) (hsize : 2 * Real.sqrt a ≤ 3)
    (hsupp : ∀ x, |u x| ≤ 2 * Real.sqrt a) (hn : 16 ≤ n) :
    Band n (leftEdge a n) (rightEdge a n) (profile u n) ∧
    leftEdge a n ≤ n ∧ n+1 ≤ rightEdge a n ∧ profile u n (rightEdge a n - 1) = 0 := by
  have hh : (16:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 4 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ), Real.sq_sqrt (Nat.cast_nonneg n)]
  have h₂ : 4 * Real.sqrt n ≤ (n:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  let b := ⌈2 * Real.sqrt a * Real.sqrt n⌉₊
  have hb : 2 * Real.sqrt a * Real.sqrt n ≤ (b:ℝ) := Nat.le_ceil _
  have hb' : (b:ℝ) < 3 * Real.sqrt n + 1 := by
    apply lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.sqrt a*Real.sqrt n))
    exact add_le_add (mul_le_mul_of_nonneg_right hsize (Real.sqrt_nonneg _)) le_rfl
  have hc : b+1 ≤ n := by exact_mod_cast (show (b:ℝ)+1 ≤ n by linarith)
  have hright (i : ℕ) (hi : n+b ≤ i) : profile u n i = 0 := by
    have hi' : (n:ℝ)+b ≤ i := by exact_mod_cast hi
    unfold profile
    rw [mean_eq (g := fun _ => (0:ℝ)) (fun x => ramp_zero (by
      unfold cut
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hsupp x)).2 (Real.sqrt_nonneg (n:ℝ))])),
      mean_const]
  change Band n (n-b-1) (n+b+1) _ ∧ n-b-1 ≤ n ∧ n+1 ≤ n+b+1 ∧ profile u n (n+b+1-1) = 0
  refine ⟨⟨profile_unit h n,profile_mono h n,profile_total h hn,by omega,
    by unfold grid;omega,?_,?_,?_,fun i hi => hright _ (by omega)⟩,
    by omega,by omega,hright _ (by omega)⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ n-b),Nat.cast_sub (by omega : b ≤ n)]
    push_cast
    linarith
  · rw [Nat.cast_sub (by omega : 1 ≤ n-b),Nat.cast_sub (by omega : b ≤ n)]
    push_cast
    linarith
  · intro i hi
    have hi' : (i:ℝ)+1+b ≤ n := by exact_mod_cast (show i+1+b ≤ n by omega)
    unfold profile
    rw [mean_eq (g := fun _ => (1:ℝ)) (fun x => ramp_one (by
      unfold cut
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hsupp x)).1 (Real.sqrt_nonneg (n:ℝ))])),
      mean_const]

def densityOf (u : ℝ → ℝ) (t : ℝ) :=
  mean fun x => if t < u x then 1 else 0

lemma unit_interval (h : Continuous u) (t : ℝ) :
    IntervalIntegrable (fun x => if t < u x then (1:ℝ) else 0)
      MeasureTheory.volume 0 1 := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
  · exact (Measurable.ite (measurableSet_lt measurable_const h.measurable)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with x
    split <;> norm_num

lemma Law.density (h : Law a u) : Density (densityOf u) := by
  constructor
  · intro x y hxy
    refine intervalIntegral.integral_mono_on zero_le_one (unit_interval h.cont y)
      (unit_interval h.cont x) (fun z _ => ?_)
    split_ifs <;> norm_num
    all_goals linarith
  · intro x
    constructor
    · rw [← mean_const 0]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (unit_interval h.cont x) (fun z _ => by split <;> norm_num)
    · rw [← mean_const 1]
      exact intervalIntegral.integral_mono_on zero_le_one (unit_interval h.cont x)
        intervalIntegrable_const (fun z _ => by split <;> norm_num)
  · intro x hx
    have he (z : ℝ) : x < u z := by linarith [(abs_le.mp (h.bound z)).1]
    simp [densityOf,he,mean_const]
  · intro x hx
    have he (z : ℝ) : ¬ x < u z := by linarith [(abs_le.mp (h.bound z)).2]
    simp [densityOf,he,mean_const]

lemma Law.samples (h : Law a u) (hn : 0 < n) :
    Samples n (densityOf u) (profile u n) := by
  have ht : 0 < Real.sqrt n := by positivity
  intro i hi
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one (unit_interval h.cont (mesh n (i+1)))
      ((ramp_cont h.cont n i).intervalIntegrable _ _) (fun x _ => ?_)
    split
    · rename_i h₁
      unfold mesh at h₁
      rw [div_lt_iff₀ ht,Nat.cast_succ] at h₁
      rw [ramp_one (by unfold cut; linarith)]
    · exact (ramp_unit _ _).1
  · refine intervalIntegral.integral_mono_on zero_le_one
      ((ramp_cont h.cont n i).intervalIntegrable _ _) (unit_interval h.cont (mesh n i))
      (fun x _ => ?_)
    split
    · exact (ramp_unit _ _).2
    · rename_i h₁
      unfold mesh at h₁
      rw [not_lt,le_div_iff₀ ht] at h₁
      rw [ramp_zero (by unfold cut; linarith)]

lemma Law.central (h : Law a u) : HasLimit (fun n => center n (profile u n)) := by
  let f (x : ℝ) := max (u x) 0
  have hc : Continuous f := h.cont.max continuous_const
  refine ⟨mean f,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 16,Metric.tendsto_nhds.mp (const_normalized 1)
    ε hε] with n hn he
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  let g (x : ℝ) := max (cut u n x - ((n+1:ℕ):ℝ)) 0
  have hg : Continuous g := ((cut_cont h.cont n).sub continuous_const).max continuous_const
  have hp (x : ℝ) : Real.sqrt n*f x - 1 ≤ g x ∧ g x ≤ Real.sqrt n*f x := by
    unfold f g cut
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero,Nat.cast_succ]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have h₁ : mean (fun x => Real.sqrt n*f x - 1) ≤ mean g :=
    mean_mono (by fun_prop) hg fun x => (hp x).1
  have h₂ : mean g ≤ mean (fun x => Real.sqrt n * f x) :=
    mean_mono hg (by fun_prop) fun x => (hp x).2
  rw [mean_sub (by fun_prop) continuous_const, mean_mul, mean_const] at h₁
  rw [mean_mul] at h₂
  rw [Real.dist_eq,center,profile_accum h hn,sub_sub_cancel]
  rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)] at he
  change |mean g / Real.sqrt n - mean f| < ε
  rw [abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ ht,sub_lt_iff_lt_add,div_lt_iff₀ ht]
  rw [div_lt_iff₀ ht] at he
  constructor <;> linarith

def arc (a : ℕ) (x : ℝ) := 2 * Real.sqrt a * Real.cos (x * Real.pi)

lemma law_arc (a : ℕ) (ha : a ≤ 2) : Law a (arc a) := by
  have hle : 2 * Real.sqrt a ≤ 3 := by
    have ha' : (a:ℝ) ≤ 2 := by exact_mod_cast ha
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg a),Real.sqrt_nonneg (a:ℝ)]
  constructor
  · unfold arc; fun_prop
  · intro x
    unfold arc
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt a)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hle
  · intro x
    rw [arc,arc,show (1-x)*Real.pi = Real.pi - x*Real.pi by ring,Real.cos_pi_sub,mul_neg]
  · have hp := Real.pi_pos
    unfold arc
    simp_rw [mul_pow]
    rw [mean_mul]
    unfold mean
    rw [intervalIntegral.integral_comp_mul_right (fun z => Real.cos z ^ 2) Real.pi_ne_zero,zero_mul,one_mul]
    rw [integral_cos_sq]
    simp [Real.sin_pi, Real.sq_sqrt (Nat.cast_nonneg a),smul_eq_mul]
    field_simp

def FieldEstimate (a : ℕ) := ∃ err : ℕ → ℝ,
    Tendsto (fun n => err n / Real.sqrt n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ p : Finset ℕ, p ⊆ range (grid n) → p.card = n → mass p = a*n →
      -err n ≤ linearCost n (a*n) (profile (arc a) n) p ∧
      (confined (grid n) (leftEdge a n) (rightEdge a n) p (profile (arc a) n) →
        linearCost n (a*n) (profile (arc a) n) p ≤ err n)

lemma witness_of_field {a : ℕ} (ha : a ≤ 2) (he : FieldEstimate a) :
    Nonempty (Witness (fun n => a*n)) := by
  obtain ⟨err,herr,hbound⟩ := he
  have h := law_arc a ha
  refine ⟨⟨profile (arc a), densityOf (arc a), err, h.density, herr, ?_, ?_, h.central⟩⟩
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact h.samples hn
  · filter_upwards [hbound,Filter.eventually_ge_atTop 16] with n hn hn'
    have hsize : 2 * Real.sqrt a ≤ 3 := by
      have ha' : (a:ℝ) ≤ 2 := by exact_mod_cast ha
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg a),Real.sqrt_nonneg (a:ℝ)]
    have hsup (x : ℝ) : |arc a x| ≤ 2 * Real.sqrt a := by
      unfold arc
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt a)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    obtain ⟨hb,hl,hr,hz⟩ := profile_band h hsize hsup hn'
    have hm := profile_area h hn'
    exact ⟨_,_,⟨hb,hm.1,hm.2,fun p hp hc ht => (hn p hp hc ht).1,
      fun p hp hc ht => (hn p hp hc ht).2⟩,profile_mirror h hn',hl,hr,hz⟩

theorem field_reduction (h : ∀ a : ℕ, 1 ≤ a → a ≤ 2 → FieldEstimate a) :
    type_of% @OMA.S_arxiv_2006_10183.main := by
  have wo := witness_of_field (a := 1) (by decide) (h 1 le_rfl (by decide))
  have ws := witness_of_field (a := 2) le_rfl (h 2 (by decide) le_rfl)
  simp only [one_mul] at wo
  obtain ⟨wo⟩ := wo
  obtain ⟨ws⟩ := ws
  exact reduction wo ws

open MeasureTheory Real
open scoped Interval

/- The arcsine law is the image of uniform measure on the unit interval by
wave. Averaging the logarithm gives zero inside the support by the sine
product identity. Integrating this equality gives the vanishing of potential. -/
def wave (t x : ℝ) := 2*t*cos (x*π)
def lp (t x : ℝ) := log x - log t
def bfun (t x : ℝ) := x*log x - (1+log t)*x
def potential (t x : ℝ) := mean fun y => bfun t (x - wave t y)

lemma wave_cont (t : ℝ) : Continuous (wave t) := by unfold wave; fun_prop

lemma wave_bound {t : ℝ} (ht : 0 < t) (x : ℝ) : |wave t x| ≤ 2*t := by
  unfold wave
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*t)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

lemma bfun_cont (t : ℝ) : Continuous (bfun t) := by
  unfold bfun
  exact Real.continuous_mul_log.sub (by fun_prop)

lemma wave_log_int (t x : ℝ) : IntervalIntegrable
    (fun y => lp t (x - wave t y)) volume 0 1 := by
  have h : AnalyticOnNhd ℝ (fun y : ℝ => x - wave t y) (Set.uIcc 0 1) := by
    intro y _
    unfold wave
    fun_prop
  exact h.meromorphicOn.intervalIntegrable_log.sub intervalIntegrable_const

lemma int_sine_pair (w : ℝ) :
    (∫ x in (0:ℝ)..π, (log (sin ((w+x)/2)) + log (sin ((w-x)/2)))) = -2*π*log 2 := by
  have h₁ : IntervalIntegrable (fun x => log (sin ((w+x)/2))) volume 0 π := by
    apply MeromorphicOn.intervalIntegrable_log (f := fun x => sin ((w+x)/2))
    intro x _
    fun_prop
  have h₂ : IntervalIntegrable (fun x => log (sin ((w-x)/2))) volume 0 π := by
    apply MeromorphicOn.intervalIntegrable_log (f := fun x => sin ((w-x)/2))
    intro x _
    fun_prop
  have hper : Function.Periodic (fun x => log (sin x)) π := by
    intro x
    simp [sin_add_pi,log_neg_eq_log]
  rw [intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_comp_add_left (fun z => log (sin (z/2))) w,
    intervalIntegral.integral_comp_sub_left (fun z => log (sin (z/2))) w,
    add_zero,sub_zero,
    intervalIntegral.integral_comp_div (fun z => log (sin z)) two_ne_zero,
    intervalIntegral.integral_comp_div (fun z => log (sin z)) two_ne_zero,
    smul_eq_mul,smul_eq_mul,← mul_add,add_comm (∫ _ in _.._, _),
    intervalIntegral.integral_add_adjacent_intervals (f := fun x => log (sin x)) intervalIntegrable_log_sin
      intervalIntegrable_log_sin,
    show (w+π)/2 = (w-π)/2 + π by ring,
    hper.intervalIntegral_add_eq _ 0,zero_add,integral_log_sin_zero_pi]
  ring

lemma log_potential_inside {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ 2*t) :
    mean (fun y => lp t (x - wave t y)) = 0 := by
  have hp : 0 < 2*t := by positivity
  let w := arccos (x/(2*t))
  have hw : w ∈ Set.Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have hw' : cos w = x/(2*t) := Real.cos_arccos
    ((le_div_iff₀ hp).mpr (by linarith [(abs_le.mp hx).1]))
    ((div_le_iff₀ hp).mpr (by linarith [(abs_le.mp hx).2]))
  have hw'' : 2*t*cos w = x := by rw [hw']; field_simp
  have he : (∫ y in (0:ℝ)..π, lp t (x-2*t*cos y)) =
      ∫ y in (0:ℝ)..π, (2*log 2+(log (sin ((w+y)/2)) + log (sin ((w-y)/2)))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume w] with y hy
    rw [Set.uIoc_of_le pi_pos.le]
    intro h
    have hcos : cos w - cos y ≠ 0 := sub_ne_zero.mpr fun h' =>
      hy (Real.strictAntiOn_cos.injOn ⟨h.1.le,h.2⟩ hw h'.symm)
    rw [cos_sub_cos] at hcos
    have ha : sin ((w+y)/2) ≠ 0 := fun h₁ => hcos (by rw [h₁]; ring)
    have hb : sin ((w-y)/2) ≠ 0 := fun h₁ => hcos (by rw [h₁]; ring)
    have e : x-2*t*cos y = -(2*2*t*sin ((w+y)/2)*sin ((w-y)/2)) := by
      calc
        _ = 2*t*(cos w - cos y) := by linarith
        _ = _ := by rw [cos_sub_cos];ring
    rw [e,lp,log_neg_eq_log,log_mul (by exact mul_ne_zero (by positivity) ha) hb,
      log_mul (by positivity) ha,log_mul (by norm_num) ht.ne',
      log_mul (by norm_num) (by norm_num)]
    ring
  have h₁ : IntervalIntegrable (fun y => log (sin ((w+y)/2))) volume 0 π := by
    apply MeromorphicOn.intervalIntegrable_log (f := fun y => sin ((w+y)/2))
    intro y _
    fun_prop
  have h₂ : IntervalIntegrable (fun y => log (sin ((w-y)/2))) volume 0 π := by
    apply MeromorphicOn.intervalIntegrable_log (f := fun y => sin ((w-y)/2))
    intro y _
    fun_prop
  unfold mean wave
  rw [intervalIntegral.integral_comp_mul_right (fun y => lp t (x-2*t*cos y)) pi_ne_zero,
    zero_mul,one_mul,he,intervalIntegral.integral_add intervalIntegrable_const (h₁.add h₂),
    int_sine_pair,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

lemma lp_int (t a b : ℝ) : IntervalIntegrable (lp t) volume a b :=
  intervalIntegral.intervalIntegrable_log'.sub intervalIntegrable_const

lemma lp_primitive (t a b : ℝ) :
    (∫ x in a..b, lp t x) = bfun t b - bfun t a := by
  unfold lp bfun
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log' intervalIntegrable_const,
    integral_log,intervalIntegral.integral_const,smul_eq_mul]
  ring

/- Control the singularity before swapping the integrals. Translation puts
each inner interval in a fixed enlargement of the original interval. -/
lemma int2_lp {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    IntegrableOn (Function.uncurry fun x y => lp t (x-wave t y))
      (Set.uIoc a b ×ˢ Set.uIoc 0 1) := by
  let F := Function.uncurry fun x y => lp t (x-wave t y)
  have hm : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_fst.sub ((wave_cont t).measurable.comp measurable_snd)).log).sub
      measurable_const
  rw [Set.uIoc_of_le hab,Set.uIoc_of_le zero_le_one, IntegrableOn,
    Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro y
    simpa only [F,Function.uncurry,IntegrableOn, sub_add_cancel] using ((lp_int t (a-wave t y) (b-wave t y)).comp_sub_right (wave t y)).1
  · let K := ∫ x in (a-2*t)..(b+2*t), ‖lp t x‖
    apply (integrable_const K).mono' hm.norm.integral_prod_left'.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    change (∫ x in Set.Ioc a b, ‖lp t (x-wave t y)‖) ≤ K
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right (fun x => ‖lp t x‖)]
    obtain ⟨hl,hr⟩ := abs_le.mp (wave_bound ht y)
    exact intervalIntegral.integral_mono_interval (by linarith : a-2*t ≤ a-wave t y)
      (by linarith) (by linarith : b-wave t y ≤ b+2*t)
      (Eventually.of_forall fun x => norm_nonneg _) (lp_int t _ _).norm

lemma b_comp (t x : ℝ) : Continuous (fun y => bfun t (x-wave t y)) :=
  (bfun_cont t).comp (continuous_const.sub (wave_cont t))

lemma potential_diff {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    potential t b - potential t a =
      ∫ x in a..b, mean (fun y => lp t (x-wave t y)) := by
  unfold potential
  rw [← mean_sub (b_comp t b) (b_comp t a)]
  unfold mean
  rw [intervalIntegral_intervalIntegral_swap (int2_lp ht hab)]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [intervalIntegral.integral_comp_sub_right (lp t),lp_primitive]

lemma potential_neg (t x : ℝ) : potential t (-x) = -potential t x := by
  unfold potential
  rw [← mean_reflect (fun y => bfun t (-x-wave t y))]
  unfold mean
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [wave,wave,show (1-y)*π = π - y*π by ring,cos_pi_sub,
    show -x-2*t*(-cos (y*π)) = -(x-2*t*cos (y*π)) by ring,
    bfun,bfun,log_neg_eq_log]
  ring

lemma potential_zero {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ 2*t) :
    potential t x = 0 := by
  have h0 := potential_neg t 0
  rw [neg_zero] at h0
  have h (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2*t) : potential t z = 0 := by
    have he := potential_diff ht hz
    have eq : (∫ s in (0:ℝ)..z, mean (fun y => lp t (s-wave t y))) =
        ∫ _ in (0:ℝ)..z, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hz]
      exact fun s hs => log_potential_inside ht (by rw [abs_of_nonneg hs.1];exact hs.2.trans hz')
    rw [eq] at he
    simp only [intervalIntegral.integral_zero] at he
    linarith
  rcases le_total 0 x with hp | hp
  · exact h x hp ((le_abs_self x).trans hx)
  · have he := h (-x) (by linarith) ((neg_le_abs x).trans hx)
    rw [potential_neg] at he
    linarith

lemma potential_pos {t x : ℝ} (ht : 0 < t) (hx : 2*t ≤ x) :
    0 ≤ potential t x := by
  have h0 := potential_zero ht (le_of_eq (abs_of_pos (by positivity : 0 < 2*t)))
  rw [← sub_zero (potential t x),← h0,potential_diff ht hx,h0]
  apply intervalIntegral.integral_nonneg hx
  intro z hz
  rw [← log_potential_inside ht (le_of_eq (abs_of_pos (by positivity : 0 < 2*t)))]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (wave_log_int _ _) (wave_log_int _ _)
  intro y hy
  have hc : cos (y*π) < 1 := by
    rw [← cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩
      ⟨mul_nonneg hy.1.le pi_pos.le, mul_le_of_le_one_left pi_pos.le hy.2.le⟩
      (mul_pos hy.1 pi_pos)
  exact sub_le_sub_right (Real.log_le_log
    (sub_pos.mpr (mul_lt_of_lt_one_right (by positivity : 0 < 2*t) hc))
    (sub_le_sub_right hz.1 _)) _

lemma potential_small {t x : ℝ} (ht : 1 ≤ t) (hx : |x| ≤ 2*t+3) :
    |potential t x| ≤ 21 := by
  have ht' : 0 < t := by linarith
  have hh (z : ℝ) (hz : 2*t ≤ z) (hz' : z ≤ 2*t+3) : |potential t z| ≤ 21 := by
    rw [abs_of_nonneg (potential_pos ht' hz)]
    have h0 := potential_zero ht' (le_of_eq (abs_of_pos (by positivity : 0 < 2*t)))
    rw [← sub_zero (potential t z),← h0,← mean_const 21]
    unfold potential
    rw [← mean_sub (b_comp t z) (b_comp t (2*t))]
    apply mean_mono ((b_comp _ _).sub (b_comp _ _)) continuous_const
    intro y
    simp only [Pi.sub_apply]
    rw [← lp_primitive]
    obtain ⟨hl,hr⟩ := abs_le.mp (wave_bound ht' y)
    have hle : 2*t-wave t y ≤ z-wave t y := by linarith
    calc
      _ ≤ ∫ _ in (2*t-wave t y)..(z-wave t y), (7:ℝ) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hle (lp_int t _ _) intervalIntegrable_const
        intro s hs
        have hs' : 0 < s := by linarith [hs.1]
        unfold lp
        rw [← log_div hs'.ne' ht'.ne']
        have hb : s/t ≤ 7 := (div_le_iff₀ ht').mpr (by linarith [hs.2])
        linarith [log_le_sub_one_of_pos (div_pos hs' ht')]
      _ ≤ 21 := by rw [intervalIntegral.integral_const,smul_eq_mul]; linarith
  rcases le_total |x| (2*t) with h|h
  · rw [potential_zero ht' h];norm_num
  have he := hh |x| h hx
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h] at he
  · rwa [abs_of_nonpos h,potential_neg,abs_neg] at he

def W (t x : ℝ) := x*bfun t x/2 - x^2/4

lemma W_cont (t : ℝ) : Continuous (W t) := by
  have := bfun_cont t
  unfold W
  fun_prop

lemma W_der {x : ℝ} (t : ℝ) (hx : x ≠ 0) :
    HasDerivAt (W t) (bfun t x) x := by
  have hb := ((hasDerivAt_id' x).mul (hasDerivAt_log hx)).sub
    ((hasDerivAt_id' x).const_mul (1+log t))
  have h := (((hasDerivAt_id' x).mul hb).div_const 2).sub
    (((hasDerivAt_id' x).pow 2).div_const 4)
  convert! h using 1
  unfold bfun
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

lemma W_prim (t a b : ℝ) : (∫ x in a..b, bfun t x) = W t b - W t a := by
  have hi := (bfun_cont t).intervalIntegrable (μ := volume)
  have h (x : ℝ) : (∫ z in (0:ℝ)..x, bfun t z) = W t x - W t 0 := by
    rcases le_total 0 x with h|h
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (W_cont t).continuousOn
        (fun z hz => W_der t hz.1.ne') (hi _ _)
    rw [intervalIntegral.integral_symm,← neg_sub (W t 0) (W t x)]
    exact congrArg Neg.neg (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
      (W_cont t).continuousOn (fun z hz => W_der t hz.2.ne) (hi _ _))
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b), h a, h b]

lemma double_int {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (a b c d : ℝ) : IntegrableOn (Function.uncurry f) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

lemma W_flat {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ 2*t) :
    mean (fun y => W t (x-wave t y)) = mean (fun y => W t (wave t y)) := by
  have h : (∫ z in (0:ℝ)..x, ∫ y in (0:ℝ)..1, bfun t (z-wave t y)) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := x) (E := ℝ) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro z hz
    apply potential_zero ht
    rw [Set.mem_uIcc] at hz
    rw [abs_le] at hx ⊢
    rcases hz with hz|hz <;> constructor <;> linarith [hz.1,hz.2]
  have hc : Continuous (Function.uncurry fun z y => bfun t (z-wave t y)) :=
    (bfun_cont t).comp (continuous_fst.sub ((wave_cont _).comp continuous_snd))
  rw [intervalIntegral_intervalIntegral_swap (double_int hc 0 x 0 1)] at h
  apply sub_eq_zero.mp
  rw [← mean_sub (f := fun y => W t (x-wave t y)) (g := fun y => W t (wave t y)) ((W_cont t).comp (continuous_const.sub (wave_cont t)))
    ((W_cont t).comp (wave_cont t))]
  unfold mean
  refine Eq.trans (intervalIntegral.integral_congr ?_) h
  intro y _
  dsimp only
  rw [intervalIntegral.integral_comp_sub_right (bfun t),W_prim,zero_sub]
  unfold W bfun
  rw [log_neg_eq_log]
  ring

lemma wave_avg (t : ℝ) : mean (wave t) = 0 ∧ mean (fun x => wave t x ^ 2) = 2*t^2 := by
  have h := law_arc 1 (by decide)
  have he : wave t = fun x => t * arc 1 x := by
    funext x
    simp [wave, arc];ring
  rw [he,mean_mul,h.centered]
  simp_rw [mul_pow]
  rw [mean_mul,h.var]
  norm_num
  ring

/- The average of W is unchanged by translation within the support. Average
again at an independent point of the same law. The two terms linear in bfun
vanish by symmetry and the identity potential_zero, leaving the variance. -/
lemma W_avg {t : ℝ} (ht : 0 < t) :
    mean (fun y => W t (wave t y)) = -t^2 := by
  let F := fun x y => wave t y * bfun t (wave t x - wave t y)
  have hc : Continuous (Function.uncurry F) := ((wave_cont t).comp continuous_snd).mul
    ((bfun_cont t).comp (((wave_cont t).comp continuous_fst).sub
      ((wave_cont t).comp continuous_snd)))
  have hav : mean (fun x => mean (F x)) = 0 := by
    unfold mean
    rw [intervalIntegral_intervalIntegral_swap (double_int hc 0 1 0 1)]
    change mean _ = _
    conv_rhs => rw [← mean_const 0]
    apply mean_eq
    intro y
    change mean (fun x => F x y) = 0
    have he : (fun x => F x y) =
        (fun x => -wave t y * bfun t (wave t y - wave t x)) := by
      funext x
      unfold F bfun
      rw [show wave t x - wave t y = -(wave t y-wave t x) by ring,log_neg_eq_log]
      ring
    rw [he,mean_mul,show mean (fun x => bfun t (wave t y - wave t x)) = 0 from
      potential_zero ht (wave_bound ht y),mul_zero]
  let A := mean (fun y => W t (wave t y))
  have hs (x : ℝ) : mean (F x) = (-2*A-t^2) - (1/2:ℝ)*wave t x ^ 2 := by
    have hw := wave_cont t
    have hb := b_comp t (wave t x)
    have hi : Continuous (fun y => W t (wave t x - wave t y)) :=
      (W_cont t).comp (continuous_const.sub hw)
    have he : F x = fun y =>
        wave t x * bfun t (wave t x - wave t y) -
        2*W t (wave t x - wave t y) -
        (1/2:ℝ)*wave t x^2 + wave t x * wave t y - (1/2:ℝ)*wave t y^2 := by
      funext y
      unfold F W
      ring
    rw [he,mean_sub (by fun_prop) (by fun_prop),mean_add (by fun_prop) (by fun_prop),
      mean_sub (by fun_prop) continuous_const,mean_sub (by fun_prop) (by fun_prop),
      mean_const,mean_mul,mean_mul,mean_mul,mean_mul,
      W_flat ht (wave_bound ht x),(wave_avg t).1,(wave_avg t).2,
      show mean (fun y => bfun t (wave t x - wave t y)) = 0 from
        potential_zero ht (wave_bound ht x)]
    unfold A
    ring
  simp_rw [hs] at hav
  rw [mean_sub (g := fun x => (1/2:ℝ)*wave t x ^ 2) continuous_const (continuous_const.mul ((wave_cont t).pow 2)),mean_const,
    mean_mul,(wave_avg t).2] at hav
  change A = _
  linarith

open Stirling

lemma fact_error {j : ℕ} (hj : 0 < j) :
    |log j.factorial - log (2*π)/2 - (((j:ℝ)+1/2)*log j - j)| ≤ 1/(12*j) := by
  have hj' : (0:ℝ) < j := by positivity
  let g := fun k : ℕ => log (stirlingSeq k) - 1/(12*(k:ℝ))
  have ht : Tendsto g atTop (𝓝 (log (√π))) := by
    have h := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
    have h' : Tendsto (fun k : ℕ => (1:ℝ)/(12*k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0:ℝ) < 12))
    simpa only [sub_zero] using h.sub h'
  have hu : g j ≤ log (√π) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop j] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      apply ih.trans
      have hk : (0:ℝ) < k := by exact_mod_cast hj.trans_le h
      have he : 1/(12*(k:ℝ)*(k+1)) = 1/(12*k) - 1/(12*(k+1)) := by field_simp;ring
      have hd := log_stirlingSeq_sdiff_le k
      rw [he] at hd
      unfold g
      push_cast
      linarith
  unfold g at hu
  rw [log_stirlingSeq_formula,log_mul (by norm_num) hj'.ne',
    log_div hj'.ne' (exp_pos 1).ne',log_exp,log_sqrt pi_pos.le] at hu
  rw [abs_le]
  have hl := le_log_factorial_stirling hj.ne'
  rw [log_mul (by norm_num) pi_ne_zero] at hl ⊢
  constructor <;> linarith [show 0 < (1:ℝ)/(12*j) by positivity]

lemma log_two_pi : |log (2*π)| ≤ 8 := by
  rw [abs_of_nonneg (log_nonneg (by linarith [pi_gt_three] : 1 ≤ 2*π))]
  linarith [log_le_self (by positivity : 0 ≤ 2*π), pi_lt_four]

lemma base_eval (j : ℕ) : base logK j = log j.factorial - log (2*π)/2 := by
  unfold base
  rw [← log_fact]
  have e : (∑ i ∈ range j, logK (j-i)) = ∑ i ∈ range j, log (j-i : ℕ) := by
    apply sum_congr rfl
    intro i hi
    rw [logK,if_neg (Nat.sub_ne_zero_of_lt (mem_range.mp hi))]
  rw [e,logK,if_pos rfl]
  ring

lemma log_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x*(log x-log y)-(x-y) ∧ x*(log x-log y)-(x-y) ≤ (x-y)^2/y := by
  have ha := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hx.ne' hy.ne'] at ha
  rw [log_div hy.ne' hx.ne', mul_sub x, mul_sub x, mul_div_cancel₀ _ hx.ne'] at hb
  constructor
  · linarith
  · apply (sub_le_sub_right ha (x-y)).trans
    exact le_of_eq (by field_simp)

lemma base_error (t : ℝ) (j : ℕ) :
    |base logK j - ((j:ℝ)+1/2)*log t - bfun t ((j:ℝ)+1/2)| ≤ 10/(j+1:ℝ) := by
  rw [base_eval,bfun]
  by_cases hj : j = 0
  · subst j
    simp only [Nat.factorial_zero,Nat.cast_one,log_one,Nat.cast_zero,zero_add,div_one,
      one_div,log_inv]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp log_two_pi).1,(abs_le.mp log_two_pi).2,
      log_nonneg (by norm_num : (1:ℝ) ≤ 2),log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hp : (0:ℝ) < j := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (fact_error (Nat.pos_of_ne_zero hj))
  obtain ⟨h₃,h₄⟩ := log_shift (by positivity : 0 < (j:ℝ)+1/2) hp
  have he : (1:ℝ)/(12*j) + ((j:ℝ)+1/2-j)^2/j ≤ 10/(j+1:ℝ) := by
    field_simp
    nlinarith
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ ((j:ℝ)+1/2-j)^2/j by positivity]

def site (i k : ℕ) : ℝ := (i:ℝ)+1/2-k
def rad (i k : ℕ) : ℕ := if k ≤ i then i-k else k-i-1

lemma site_abs (i k : ℕ) : |site i k| = (rad i k : ℝ) + 1/2 := by
  unfold site rad
  split_ifs with h
  · have hk : (k:ℝ) ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith),Nat.cast_sub h];ring
  · have hk : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    rw [abs_of_nonpos (by linarith),Nat.cast_sub (by omega : 1 ≤ k-i),
      Nat.cast_sub (by omega : i ≤ k)]
    push_cast;ring

lemma xlog_small {x : ℝ} (hx : |x| ≤ 3) : |x*log x| ≤ 9 := by
  have hp := abs_nonneg x
  have he : |x*log x| = |(|x| * log |x|)| := by rw [abs_mul, abs_mul, abs_abs, log_abs]
  rw [he,abs_le]
  constructor
  · linarith [Real.self_sub_one_le_mul_log hp]
  · nlinarith [mul_le_mul_of_nonneg_left (log_le_self hp) hp]

def tangent (t y : ℝ) := (if 2 ≤ |y| then log |y| else 0) - log t

lemma bfun_affine (t : ℝ) {x y : ℝ} (h : |x-y| ≤ 1) :
    |bfun t x - bfun t y - (x-y)*tangent t y| ≤ 100/(|y|+1) := by
  have hy := abs_nonneg y
  unfold tangent bfun
  by_cases he : 2 ≤ |y|
  · rw [if_pos he, log_abs]
    have aux {u v : ℝ} (huv : |u-v| ≤ 1) (hv : 2 ≤ v) :
        |u * log u - (1+log t)*u - (v*log v - (1+log t)*v) -
          (u-v)*(log v - log t)| ≤ 100/(v+1) := by
      have hu : 0 < u := by linarith [(abs_le.mp huv).1]
      have hv' : 0 < v := by linarith
      obtain ⟨hl,hr⟩ := log_shift hu hv'
      have hs : (u-v)^2/v ≤ 100/(v+1) := by
        have hsq : (u-v)^2 ≤ 1 := by nlinarith [sq_abs (u-v),abs_nonneg (u-v)]
        rw [div_le_div_iff₀ hv' (by positivity)]
        nlinarith
      rw [abs_le]
      constructor <;> linarith
    rcases le_total 0 y with hh|hh
    · rw [abs_of_nonneg hh] at he ⊢
      exact aux h he
    · rw [abs_of_nonpos hh] at he ⊢
      have hl := aux (u := -x) (v := -y) (by rw [show -x- -y = -(x-y) by ring,abs_neg];exact h) he
      rw [log_neg_eq_log,log_neg_eq_log] at hl
      rw [abs_le] at hl ⊢
      constructor <;> linarith [hl.1,hl.2]
  · rw [if_neg he]
    have h' : |x| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub x y]
    have hl := abs_le.mp (xlog_small h')
    have hr := abs_le.mp (xlog_small (show |y| ≤ 3 by linarith))
    have hs : (20:ℝ) ≤ 100/(|y|+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith [hl.1,hl.2,hr.1,hr.2,(abs_le.mp h).1,(abs_le.mp h).2]

lemma site_affine (t : ℝ) (i k : ℕ) {d : ℝ} (hd : |d| ≤ 1) :
    |bfun t (site i k + d) - bfun t (site i k) - d*tangent t (site i k)| ≤
      100/(rad i k + 1 : ℝ) := by
  have ha := bfun_affine t (x := site i k + d) (y := site i k) (by simpa using hd)
  rw [add_sub_cancel_left,site_abs] at ha
  exact ha.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

/- The field of an integer cut is given by two signed factorial sums.
Interpolating adjacent cuts reproduces every affine term, so the sum of
the residual errors costs only a harmonic sum. -/
def cutF (i k : ℕ) := base logK i - ∑ j ∈ range k, logK (kern i j)

lemma base_succ (i : ℕ) : base logK (i+1) = base logK i + logK (i+1) := by
  unfold base
  rw [sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  ring

lemma signed_base (i k : ℕ) : cutF i k =
    if k ≤ i then base logK (i-k) else -base logK (k-i-1) := by
  induction k with
  | zero => simp [cutF]
  | succ k ih =>
    rw [show cutF i (k+1) = cutF i k - logK (kern i k) by
      unfold cutF;rw [sum_range_succ];ring,ih]
    rcases lt_trichotomy k i with h|h|h
    · rw [if_pos h.le,if_pos (show k+1 ≤ i from h), kern,Nat.dist_eq_sub_of_le_right h.le,
        show i-k = (i-(k+1))+1 by omega,base_succ]
      ring
    · subst k
      simp [kern,Nat.dist,base]
      ring
    · rw [if_neg (by omega),if_neg (by omega),kern,Nat.dist_eq_sub_of_le h.le,
        show k+1-i-1 = k-i by omega,show k-i = (k-i-1)+1 by omega,base_succ,Nat.add_sub_cancel]
      ring

lemma cutF_error (i k : ℕ) (t : ℝ) :
    |cutF i k - site i k * log t - bfun t (site i k)| ≤ 10/(rad i k + 1:ℝ) := by
  rw [signed_base,rad]
  split_ifs with h
  · rw [show site i k = ((i-k:ℕ):ℝ)+1/2 by unfold site;rw [Nat.cast_sub h];ring]
    exact base_error t _
  · rw [show site i k = -(((k-i-1:ℕ):ℝ)+1/2) by
      unfold site;rw [Nat.cast_sub (by omega : 1 ≤ k-i),Nat.cast_sub (by omega : i ≤ k)]
      push_cast;ring]
    have he := base_error t (k-i-1)
    unfold bfun at he ⊢
    rw [log_neg_eq_log,abs_le]
    rw [abs_le] at he
    constructor <;> linarith [he.1,he.2]

lemma ramp_sum (f : ℕ → ℝ) {x : ℝ} {k : ℕ} (hk : k < m)
    (hl : (k:ℝ) ≤ x) (hr : x ≤ (k:ℝ)+1) :
    (∑ i ∈ range m, ramp x i * f i) = (∑ i ∈ range k, f i) + (x-k)*f k := by
  have h : (∑ i ∈ range m, ramp x i * f i) = ∑ i ∈ range (k+1), ramp x i * f i := by
    symm
    refine sum_subset (range_mono hk) fun i _ hi => ?_
    have he : (k:ℝ)+1 ≤ i := by exact_mod_cast (le_of_not_gt (mt mem_range.mpr hi))
    rw [ramp_zero (hr.trans he),zero_mul]
  rw [h,sum_range_succ,show ramp x k = x-k by unfold ramp;grind]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have he : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)
  rw [ramp_one (he.trans hl),one_mul]

lemma ramp_field {x : ℝ} {k : ℕ} (hk : k < m)
    (hl : (k:ℝ) ≤ x) (hr : x ≤ (k:ℝ)+1) (i : ℕ) :
    fieldAt m logK (ramp x) i = cutF i k + (x-k)*(cutF i (k+1)-cutF i k) := by
  unfold fieldAt cutF
  simp_rw [mul_comm _ (ramp x _)]
  rw [ramp_sum (fun j => logK (kern i j)) hk hl hr, sum_range_succ]
  ring

lemma ramp_field_error {x : ℝ} {k : ℕ} (hk : k < m)
    (hl : (k:ℝ) ≤ x) (hr : x ≤ (k:ℝ)+1) (i : ℕ) (t : ℝ) :
    |fieldAt m logK (ramp x) i - ((i:ℝ)+1/2-x)*log t - bfun t ((i:ℝ)+1/2-x)| ≤
      300/(rad i k + 1:ℝ) := by
  let d := x-k
  have h0 : 0 ≤ d := by unfold d;linarith
  have h1 : d ≤ 1 := by unfold d;linarith
  have hrad : (rad i k:ℝ)+1 ≤ 2*((rad i (k+1):ℝ)+1) := by
    exact_mod_cast (show rad i k + 1 ≤ 2*(rad i (k+1)+1) by unfold rad;split_ifs <;> omega)
  have hb : 10/(rad i (k+1)+1:ℝ) ≤ 20/(rad i k + 1:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : site i (k+1) = site i k + (-1) := by unfold site;push_cast;ring
  have hc := abs_le.mp ((cutF_error i (k+1) t).trans hb)
  rw [he] at hc
  have ha := abs_le.mp (cutF_error i k t)
  have ht := abs_le.mp (site_affine t i k (d := -1) (by norm_num))
  have hd := abs_le.mp (site_affine t i k (d := -d) (by rw [abs_neg,abs_of_nonneg h0];exact h1))
  rw [ramp_field hk hl hr,show (i:ℝ)+1/2-x = site i k + (-d) by unfold site d;ring]
  change |cutF i k + d*(cutF i (k+1)-cutF i k) - _ - _| ≤ _
  have hh : 0 ≤ 1-d := by linarith
  have hp : 0 ≤ (180:ℝ)/(rad i k+1) := by positivity
  have hj := mul_le_mul_of_nonneg_right h1 hp
  simp only [div_eq_mul_inv] at ha hc ht hd hj hp ⊢
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha.1 hh,
    mul_le_mul_of_nonneg_left ha.2 hh,mul_le_mul_of_nonneg_left hc.1 h0,
    mul_le_mul_of_nonneg_left hc.2 h0,mul_le_mul_of_nonneg_left ht.1 h0,
    mul_le_mul_of_nonneg_left ht.2 h0,hd.1,hd.2,hj,hp]

def Hlog (m : ℕ) := 1+log ((m:ℝ)+1)
def invSite (j : ℕ) : ℝ := 1/(j+1:ℝ)

lemma Hlog_pos (m : ℕ) : 1 ≤ Hlog m :=
  le_add_of_nonneg_right (log_nonneg (by simp))

lemma invSite_sum (m : ℕ) : (∑ i ∈ range m, invSite i) ≤ Hlog m := by
  have he (j : ℕ) : invSite (j+1) ≤ log ((j+1:ℕ)+1:ℝ)-log (j+1:ℝ) := by
    unfold invSite
    push_cast
    have h := one_sub_inv_le_log_of_pos (by positivity :
      0 < ((j:ℝ)+1+1)/(j+1))
    rw [log_div (by positivity) (by positivity), inv_div] at h
    have h' : 1 - ((j:ℝ)+1)/(j+1+1) = 1/(j+1+1:ℝ) := by field_simp;ring
    rwa [h'] at h
  have h := sum_le_sum (s := range m) (fun j _ => he j)
  rw [sum_range_sub (fun i : ℕ => log (i+1:ℝ))] at h
  have hh := sum_range_succ' invSite m
  rw [sum_range_succ] at hh
  have hp : 0 ≤ invSite m := by unfold invSite;positivity
  simp only [Nat.cast_zero,zero_add,log_one,sub_zero] at h
  rw [show invSite 0 = 1 by simp [invSite] ] at hh
  unfold Hlog
  linarith

lemma radial_sum {k : ℕ} (hk : k ≤ m) (C : ℝ) (hc : 0 ≤ C) :
    (∑ i ∈ range m, C/(rad i k+1:ℝ)) ≤ 2*C*Hlog m := by
  have ha (b : ℕ) (hb : b ≤ m) : (∑ i ∈ range b, invSite i) ≤ Hlog m :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hb)
      (fun i _ _ => by unfold invSite;positivity)).trans (invSite_sum m)
  have he : (∑ i ∈ range m, invSite (rad i k)) =
      (∑ i ∈ range k, invSite i) + ∑ i ∈ range (m-k), invSite i := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, sum_range_add]
    rw [← sum_range_reflect invSite k]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [rad,if_neg (by omega),show k-i-1=k-1-i by omega]
    · refine sum_congr rfl fun i hi => ?_
      rw [rad,if_pos (by omega),Nat.add_sub_cancel_left]
  simp_rw [show ∀ j : ℕ, C/(j+1:ℝ) = C*invSite j from fun j => by unfold invSite;ring,
    ← mul_sum,he]
  rw [show 2*C*Hlog m = C*(Hlog m+Hlog m) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha _ hk) (ha _ (Nat.sub_le _ _))) hc

def scale (a n : ℕ) := Real.sqrt a * Real.sqrt n

lemma cut_wave (a n : ℕ) (x : ℝ) : cut (arc a) n x = (n:ℝ)+wave (scale a n) x := by
  unfold cut wave scale arc;ring

lemma floor_cut (h : Law a u) (hn : 16 ≤ n) (x : ℝ) :
    ∃ k < grid n, (k:ℝ) ≤ cut u n x ∧ cut u n x ≤ (k:ℝ)+1 := by
  obtain ⟨hl,hr⟩ := cut_pos h hn x
  have h₁ := Nat.floor_le hl
  exact ⟨_, Nat.lt_succ_of_le (show ⌊cut u n x⌋₊ ≤ 2*n by exact_mod_cast h₁.trans hr),
    h₁,(Nat.lt_floor_add_one _).le⟩

lemma mean_abs {f : ℝ → ℝ} (h : Continuous f) :
    |mean f| ≤ mean (fun x => |f x|) := by
  rw [abs_le]
  have hl := mean_mono (f := fun x => -f x) (g := fun x => |f x|) h.neg h.abs
    (fun x => neg_le_abs _)
  have hr := mean_mono h h.abs (fun x => le_abs_self _)
  unfold mean at *
  rw [intervalIntegral.integral_neg] at hl
  exact ⟨by linarith,hr⟩

lemma mean_bound {f : ℝ → ℝ} {C : ℝ} (h : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    |mean f| ≤ C :=
  (mean_abs h).trans ((mean_mono h.abs continuous_const hC).trans_eq (mean_const C))

lemma mean_bound_sum {f : ℕ → ℝ → ℝ} {C : ℝ} (s : Finset ℕ)
    (h : ∀ i, Continuous (f i)) (hC : ∀ x, (∑ i ∈ s, |f i x|) ≤ C) :
    (∑ i ∈ s, |mean (f i)|) ≤ C := by
  apply (sum_le_sum fun i (_ : i ∈ s) => mean_abs (h i)).trans
  rw [← mean_sum s (fun i x => |f i x|) (fun i => (h i).abs)]
  exact (mean_mono (continuous_finsetSum _ (fun i _ => (h i).abs))
    continuous_const hC).trans_eq (mean_const C)

lemma ramp_field_cont (h : Continuous u) (n m i : ℕ) :
    Continuous (fun x => fieldAt m logK (ramp (cut u n x)) i) := by
  unfold fieldAt
  exact continuous_const.sub (continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (ramp_cont h _ _)))

lemma ramp_field_mean (h : Continuous u) (n m i : ℕ) :
    mean (fun x => fieldAt m logK (ramp (cut u n x)) i) =
      fieldAt m logK (profile u n) i := by
  unfold fieldAt profile
  let f := fun j x => logK (kern i j)*ramp (cut u n x) j
  have hf (j : ℕ) : Continuous (f j) := continuous_const.mul (ramp_cont h _ _)
  rw [mean_sub (g := fun x => ∑ j ∈ range m, f j x) continuous_const
      (continuous_finsetSum _ fun j _ => hf j),
    mean_const,mean_sum _ _ hf]
  exact congrArg (fun z => base logK i - z)
    (sum_congr rfl fun j _ => mean_mul (logK (kern i j)) _)

def nf (n : ℕ) (t : ℝ) (q : ℕ → ℝ) (i : ℕ) :=
  fieldAt (grid n) logK q i - site i n * log t

lemma profile_error (ha : a ≤ 2) (hn : 16 ≤ n) :
    (∑ i ∈ range (grid n), |nf n (scale a n) (profile (arc a) n) i -
      potential (scale a n) (site i n)|) ≤ 600 * Hlog (grid n) := by
  let t := scale a n
  let c := cut (arc a) n
  let f := fun i x => fieldAt (grid n) logK (ramp (c x)) i -
      log t * ((i:ℝ)+1/2-c x) - bfun t (site i n-wave t x)
  have h := law_arc a ha
  have hc : Continuous c := cut_cont h.cont _
  have hd (i : ℕ) : Continuous (fun x => log t * ((i:ℝ)+1/2-c x)) := by fun_prop
  have hf (i : ℕ) : Continuous (f i) :=
    ((ramp_field_cont h.cont _ _ _).sub (hd i)).sub (b_comp t _)
  have he (i : ℕ) : nf n t (profile (arc a) n) i - potential t (site i n) = mean (f i) := by
    unfold f nf potential
    rw [mean_sub (f := fun x => fieldAt (grid n) logK (ramp (cut (arc a) n x)) i - log t * ((i:ℝ)+1/2-c x)) ((ramp_field_cont h.cont _ _ _).sub (hd i)) (b_comp t _),
      mean_sub (ramp_field_cont h.cont _ _ _) (hd i),
      ramp_field_mean h.cont,mean_mul,
      mean_sub continuous_const hc,show mean c = (n:ℝ) from h.cut_mean _,mean_const]
    unfold site
    ring
  change (∑ i ∈ range (grid n), |nf n t (profile (arc a) n) i - potential t (site i n)|) ≤ _
  simp_rw [he]
  apply mean_bound_sum _ hf
  intro x
  obtain ⟨k,hk,hl,hr⟩ := floor_cut h hn x
  have hsum := radial_sum hk.le 300 (by norm_num)
  rw [show (2:ℝ)*300=600 by norm_num] at hsum
  refine le_trans (sum_le_sum fun i _ => ?_) hsum
  unfold f
  rw [show site i n-wave t x = (i:ℝ)+1/2-c x by unfold c t site;rw [cut_wave];ring,
    mul_comm (log t)]
  exact ramp_field_error hk hl hr i t

/- Integrate the field of the unshifted cut by midpoint quadrature. Only
the final cell can be fractional, and its slope is bounded logarithmically. -/
def BV (n : ℕ) (t : ℝ) (i : ℕ) := cutF i n - site i n * log t

lemma vacuum_field (n : ℕ) (t : ℝ) (i : ℕ) :
    nf n t (occ (range n)) i = BV n t i := by
  unfold nf BV fieldAt cutF
  simp_rw [mul_comm _ (occ (range n) _)]
  rw [occ_sum (range_mono (show n ≤ grid n by unfold grid;omega)) (fun j => logK (kern i j))]

lemma cell_error (n i : ℕ) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |W t ((i:ℝ)+d-n) - W t ((i:ℝ)-n) - d*BV n t i -
      (d^2/2-d/2)*tangent t (site i n)| ≤ 110/(rad i n+1:ℝ) := by
  let F := fun x : ℝ => bfun t (x+((i:ℝ)-n))
  let G := fun x : ℝ => BV n t i + (x-1/2)*tangent t (site i n)
  have hf : Continuous F := (bfun_cont t).comp (continuous_id'.add continuous_const)
  have hg : Continuous G := by unfold G;fun_prop
  have he (x : ℝ) (hx : x ∈ Set.uIoc 0 d) : ‖F x - G x‖ ≤ 110/(rad i n+1:ℝ) := by
    rw [Set.uIoc_of_le hd] at hx
    have hv := abs_le.mp (site_affine t i n (d := x-1/2) (by
      rw [abs_le];constructor <;> linarith [hx.1,hx.2]))
    have hb := abs_le.mp (cutF_error i n t)
    unfold F G BV
    rw [Real.norm_eq_abs,abs_le,
      show x+((i:ℝ)-n) = site i n + (x-1/2) by unfold site;ring]
    simp only [div_eq_mul_inv] at hv hb ⊢
    constructor <;> linarith [hv.1,hv.2,hb.1,hb.2]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    Real.norm_eq_abs,sub_zero,abs_of_nonneg hd] at hh
  have hF : (∫ x in (0:ℝ)..d, F x) = W t ((i:ℝ)+d-n) - W t ((i:ℝ)-n) := by
    unfold F
    rw [intervalIntegral.integral_comp_add_right (bfun t),W_prim,zero_add,
      show d+((i:ℝ)-n) = (i:ℝ)+d-n by ring]
  have hG : (∫ x in (0:ℝ)..d, G x) = d*BV n t i + (d^2/2-d/2)*tangent t (site i n) := by
    unfold G
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => (x-1/2)*tangent t (site i n)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        intervalIntegrable_const,integral_id,intervalIntegral.integral_const,
      intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring
  rw [hF,hG,← sub_sub] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) hd')

lemma whole_cells (n k : ℕ) (hk : k ≤ grid n) (t : ℝ) :
    |(∑ i ∈ range k, BV n t i) - (W t ((k:ℝ)-n) - W t (-(n:ℝ)))| ≤
      220*Hlog (grid n) := by
  let F := fun j : ℕ => W t ((j:ℝ)-n)
  have he (i : ℕ) : |(F (i+1)-F i)-BV n t i| ≤ 110/(rad i n+1:ℝ) := by
    simpa [F,show (1:ℝ)^2/2-1/2=0 by norm_num] using
      cell_error n i t (d := 1) zero_le_one le_rfl
  have hs := (Finset.abs_sum_le_sum_abs
    (fun i => (F (i+1)-F i)-BV n t i) (range k)).trans
    (sum_le_sum (fun i _ => he i))
  rw [sum_sub_distrib,sum_range_sub,show F 0 = W t (-(n:ℝ)) by simp [F],abs_sub_comm] at hs
  refine (hs.trans (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun i _ _ => by positivity))).trans ?_
  have h := radial_sum (show n ≤ grid n by unfold grid;omega) 110 (by norm_num)
  norm_num at h
  exact h

lemma tangent_bound {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ (grid n:ℝ)) {k : ℕ}
    (hk : k < grid n) : |tangent t (site k n)| ≤ Hlog (grid n) := by
  have ht0 := log_nonneg ht
  have ht1 := log_le_log (by linarith : 0 < t) (show t ≤ (grid n:ℝ)+1 by linarith)
  have hr : (rad k n : ℝ) ≤ grid n := by
    exact_mod_cast (show rad k n ≤ grid n by unfold rad grid at *;split_ifs <;> omega)
  have he := site_abs k n
  unfold tangent Hlog
  split_ifs with h
  · have hs := log_le_log (by linarith : 0 < |site k n|)
      (show |site k n| ≤ (grid n:ℝ)+1 by linarith)
    rw [abs_le]
    constructor <;> linarith [log_nonneg (by linarith : 1 ≤ |site k n|)]
  · rw [abs_le];constructor <;> linarith

lemma last_cell {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ (grid n:ℝ)) {k : ℕ}
    (hk : k < grid n) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |W t ((k:ℝ)+d-n) - W t ((k:ℝ)-n) - d*BV n t k| ≤ 111*Hlog (grid n) := by
  have he := cell_error n k t hd hd'
  have hb : 110/(rad k n+1:ℝ) ≤ 110 :=
    div_le_self (by norm_num) (by simp)
  have hc : |(d^2/2-d/2)*tangent t (site k n)| ≤ Hlog (grid n) := by
    rw [abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (tangent_bound ht ht' hk)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg d]
  rw [abs_le] at he hc ⊢
  constructor <;> linarith [he.1,he.2,hc.1,hc.2,Hlog_pos (grid n)]

lemma cut_energy {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ (grid n:ℝ)) {k : ℕ}
    (hk : k < grid n) {x : ℝ} (hl : (k:ℝ) ≤ x) (hr : x ≤ (k:ℝ)+1) :
    |(∑ i ∈ range (grid n), (ramp x i - occ (range n) i)*BV n t i) -
      W t (x-n)| ≤ 551*Hlog (grid n) := by
  have h₁ := whole_cells n k hk.le t
  have h₂ := whole_cells n n (by unfold grid;omega) t
  have h₃ := last_cell ht ht' hk (d := x-k) (by linarith) (by linarith)
  rw [add_sub_cancel] at h₃
  rw [sub_self,show W t 0 = 0 by simp [W] ] at h₂
  simp_rw [sub_mul,sum_sub_distrib]
  rw [ramp_sum _ hk hl hr,occ_sum (range_mono (show n ≤ grid n by unfold grid;omega))]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma profile_energy (ha : a ≤ 2) (hn : 16 ≤ n)
    (ht : 1 ≤ scale a n) (ht' : scale a n ≤ (grid n:ℝ)) :
    |(∑ i ∈ range (grid n), (profile (arc a) n i - occ (range n) i)*BV n (scale a n) i) +
      (scale a n)^2| ≤ 551*Hlog (grid n) := by
  let t := scale a n
  let f := fun i x => (ramp (cut (arc a) n x) i - occ (range n) i)*BV n t i
  have h := law_arc a ha
  have hc (i : ℕ) : Continuous (f i) :=
    ((ramp_cont h.cont n i).sub continuous_const).mul continuous_const
  have hw : Continuous (fun x => W t (wave t x)) := (W_cont t).comp (wave_cont _)
  have he (i : ℕ) : mean (f i) = (profile (arc a) n i - occ (range n) i)*BV n t i := by
    unfold f profile
    simp_rw [mul_comm _ (BV n t i)]
    rw [mean_mul,mean_sub (ramp_cont h.cont _ _) continuous_const,mean_const]
  have hm : |mean (fun x => (∑ i ∈ range (grid n), f i x) - W t (wave t x))| ≤
      551*Hlog (grid n) := by
    apply mean_bound ((continuous_finsetSum _ (fun i _ => hc i)).sub hw)
    intro x
    obtain ⟨k,hk,hl,hr⟩ := floor_cut h hn x
    have hx := cut_energy ht ht' hk hl hr
    rw [show cut (arc a) n x - n = wave t x by rw [cut_wave,add_sub_cancel_left] ] at hx
    exact hx
  rw [mean_sub (f := fun x => ∑ i ∈ range (grid n), f i x)
    (continuous_finsetSum _ (fun i _ => hc i)) hw,mean_sum _ _ hc,
    W_avg (by unfold t;linarith : 0 < t),sub_neg_eq_add] at hm
  simp_rw [he] at hm
  exact hm

def coeff (n : ℕ) (p : Finset ℕ) (q : ℕ → ℝ) (i : ℕ) :=
  2 * occ p i - q i - occ (range n) i

lemma action_secant (m : ℕ) (q v : ℕ → ℝ) :
    2 * (action m logK q - action m logK v) =
      ∑ i ∈ range m, (q i-v i)*(fieldAt m logK v i + fieldAt m logK q i) := by
  have ha := action_expand m logK q v
  have hb := action_expand m logK v q
  have hq : quad m logK (fun i => v i-q i) = quad m logK (fun i => q i-v i) := by
    unfold quad
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hq] at hb
  have he : (∑ i ∈ range m, (q i-v i)*(fieldAt m logK v i + fieldAt m logK q i)) =
      (∑ i ∈ range m, (q i-v i)*fieldAt m logK v i) -
      ∑ i ∈ range m, (v i-q i)*fieldAt m logK q i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  linarith

lemma vacuum_action (n : ℕ) : action (grid n) logK (occ (range n)) = 0 := by
  rw [← cost_action (range_mono (show n ≤ grid n by unfold grid;omega))]
  exact sum_eq_zero fun i hi => by
    rw [sdiff_eq_empty_iff_subset.mpr (range_mono (mem_range.mp hi).le),sum_empty]

lemma weighted_site {p : Finset ℕ} (hp : p ⊆ range (grid n)) (hc : p.card = n) :
    (∑ i ∈ range (grid n), (occ p i-occ (range n) i)*site i n) = mass p := by
  have h := area_occ hp
  rw [hc,scaledArea] at h
  have hs : (∑ i ∈ range (grid n), occ p i) = (n:ℝ) := by rw [sum_occ hp,hc]
  have hr := range_mono (show n ≤ grid n by unfold grid;omega)
  have hs' : (∑ i ∈ range (grid n), occ (range n) i) = (n:ℝ) := by rw [sum_occ hr,card_range]
  have he : (∑ i ∈ range (grid n), occ (range n) i*(i:ℝ)) = ∑ i ∈ range n, (i:ℝ) :=
    occ_sum hr _
  have eq (i : ℕ) : (occ p i-occ (range n) i)*site i n =
      (i:ℝ)*occ p i - occ (range n) i*i + (occ p i-occ (range n) i)*(1/2-n:ℝ) := by
    unfold site
    ring
  simp_rw [eq,sum_add_distrib,← sum_mul,sum_sub_distrib]
  rw [he,hs,hs',h]
  ring

/- Polarize against the unshifted cut. The normalization by log t is
exact because the particle count and first moment are fixed. -/
lemma linear_split {p : Finset ℕ} {N : ℕ} (hp : p ⊆ range (grid n)) (hc : p.card = n)
    (hm : mass p = N) (q : ℕ → ℝ) (t : ℝ) :
    linearCost n N q p =
      (∑ i ∈ range (grid n), (q i-occ (range n) i)*BV n t i) +
      (∑ i ∈ range (grid n), coeff n p q i*nf n t q i) +
      (2*N*log t - log N.factorial) := by
  have he := action_secant (grid n) q (occ (range n))
  rw [vacuum_action,sub_zero] at he
  have hs := weighted_site hp hc
  rw [hm] at hs
  unfold linearCost
  rw [mul_add,he,← hs, mul_sum, mul_sum,sum_mul]
  rw [← sum_add_distrib]
  have hi : (∑ i ∈ range (grid n), ((q i-occ (range n) i) *
      (fieldAt (grid n) logK (occ (range n)) i + fieldAt (grid n) logK q i) +
      2*(dev p q i*fieldAt (grid n) logK q i))) =
      (∑ i ∈ range (grid n), (q i-occ (range n) i)*BV n t i) +
      (∑ i ∈ range (grid n), coeff n p q i*nf n t q i) +
      (∑ i ∈ range (grid n), 2*((occ p i-occ (range n) i)*site i n)*log t) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← vacuum_field]
    unfold dev coeff nf
    ring
  rw [hi]
  ring

/- Only two lattice sites at either end may cross the edge of the support.
Farther out the potential term has the favorable sign for every candidate
and vanishes on a confined competitor. -/
def rim (n b : ℕ) : Finset ℕ := {n-b-1,n-b,n+b-1,n+b}
def charge (n b i : ℕ) : ℝ := if i ∈ rim n b then 42 else 0

lemma charge_bound (n b : ℕ) : (∑ i ∈ range (grid n), charge n b i) ≤ 168 := by
  have hc : (rim n b).card ≤ 4 := by
    unfold rim
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have he : (((range (grid n) ∩ rim n b).card):ℝ) ≤ 4 := by
    exact_mod_cast (card_le_card (inter_subset_right (s₁ := range (grid n)))).trans hc
  unfold charge
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  linarith

lemma coeff_bound {q : ℕ → ℝ} (h : Band n l r q) (p : Finset ℕ) (i : ℕ) :
    |coeff n p q i| ≤ 2 := by
  have hh := h.box i
  rw [abs_le]
  unfold coeff occ
  split_ifs <;> constructor <;> linarith [hh.1,hh.2]

lemma confined_eq {q : ℕ → ℝ} {p : Finset ℕ} (hc : confined m l r p q)
    {i : ℕ} (hi : i < m) (he : i < l ∨ r ≤ i) : occ p i = q i := by
  have h₁ := hc i (by omega) hi.le
  have h₂ := hc (i+1) (by omega) hi
  rw [accum_succ,h₁,zero_add] at h₂
  exact sub_eq_zero.mp h₂

lemma outer_sign {q : ℕ → ℝ} {b : ℕ} (h : Band n (n-b-1) (n+b+1) q)
    (p : Finset ℕ) {i : ℕ} (hi : i < grid n) (ho : i < n-b-1 ∨ n+b+1 ≤ i)
    {t : ℝ} (ht : 1 ≤ t) (hb : 2*t ≤ b) :
    0 ≤ coeff n p q i * potential t (site i n) ∧
    (confined (grid n) (n-b-1) (n+b+1) p q →
      coeff n p q i * potential t (site i n) = 0) := by
  have ht' : 0 < t := by linarith
  have hocc : occ p i ∈ Set.Icc (0:ℝ) 1 := by unfold occ;split <;> simp
  have he := fun hc => confined_eq hc hi ho (p := p) (q := q)
  unfold coeff
  rcases ho with hl | hr
  · have hi' : (i:ℝ)+b+2 ≤ n := by exact_mod_cast (show i+b+2 ≤ n by omega)
    have hv := potential_pos ht' (show 2*t ≤ -site i n by unfold site;linarith)
    rw [potential_neg] at hv
    rw [h.left _ hl, show occ (range n) i = 1 by simp [occ,show i < n by omega] ]
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hocc.2]) (by linarith)
    · intro hc
      rw [he hc,h.left _ hl];ring
  · have hi' : (n:ℝ)+b+1 ≤ i := by exact_mod_cast hr
    have hv := potential_pos ht' (show 2*t ≤ site i n by unfold site;linarith)
    rw [h.right _ hr,show occ (range n) i = 0 by simp [occ,show ¬ i < n by omega] ]
    constructor
    · exact mul_nonneg (by linarith [hocc.1]) hv
    · intro hc
      rw [he hc,h.right _ hr];ring

lemma inner_small {q : ℕ → ℝ} {b : ℕ} (h : Band n (n-b-1) (n+b+1) q)
    (p : Finset ℕ) {i : ℕ} (hl : n-b-1 ≤ i) (hr : i < n+b+1)
    {t : ℝ} (ht : 1 ≤ t) (hb : (b:ℝ) < 2*t+1) :
    |coeff n p q i * potential t (site i n)| ≤ charge n b i := by
  unfold charge
  split_ifs with he
  · have hl' : (n:ℝ) ≤ i+b+1 := by exact_mod_cast (show n ≤ i+b+1 by omega)
    have hr' : (i:ℝ) ≤ n+b := by exact_mod_cast (show i ≤ n+b by omega)
    have hs : |site i n| ≤ 2*t+3 := by
      rw [abs_le];unfold site;constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_mul (coeff_bound h p _) (potential_small ht hs)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · simp only [rim,mem_insert,mem_singleton] at he
    have hl' : (n:ℝ)+1 ≤ i+b := by exact_mod_cast (show n+1 ≤ i+b by omega)
    have hr' : (i:ℝ)+2 ≤ n+b := by exact_mod_cast (show i+2 ≤ n+b by omega)
    have hs : |site i n| ≤ 2*t := by
      rw [abs_le];unfold site;constructor <;> linarith
    rw [potential_zero (by linarith) hs,mul_zero,abs_zero]

lemma potential_sum {q : ℕ → ℝ} {b : ℕ} (h : Band n (n-b-1) (n+b+1) q)
    (p : Finset ℕ) {t : ℝ} (ht : 1 ≤ t) (hb : 2*t ≤ b) (hb' : (b:ℝ) < 2*t+1) :
    -168 ≤ (∑ i ∈ range (grid n), coeff n p q i * potential t (site i n)) ∧
    (confined (grid n) (n-b-1) (n+b+1) p q →
      (∑ i ∈ range (grid n), coeff n p q i * potential t (site i n)) ≤ 168) := by
  have he (i : ℕ) (hi : i ∈ range (grid n)) :
      -charge n b i ≤ coeff n p q i * potential t (site i n) ∧
      (confined (grid n) (n-b-1) (n+b+1) p q →
        coeff n p q i * potential t (site i n) ≤ charge n b i) := by
    by_cases ho : i < n-b-1 ∨ n+b+1 ≤ i
    · obtain ⟨hl,hr⟩ := outer_sign h p (mem_range.mp hi) ho ht hb
      have hc : 0 ≤ charge n b i := by unfold charge;split <;> norm_num
      exact ⟨by linarith,fun hf => (hr hf).le.trans hc⟩
    · obtain ⟨hl,hr⟩ := abs_le.mp (inner_small h p (i := i) (by omega) (by omega) ht hb')
      exact ⟨hl,fun _ => hr⟩
  constructor
  · apply le_trans (neg_le_neg (charge_bound n b))
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i hi => (he i hi).1
  · intro hc
    exact (sum_le_sum fun i hi => (he i hi).2 hc).trans (charge_bound n b)

lemma profile_linear_error (ha : a ≤ 2) (hn : 16 ≤ n) (p : Finset ℕ)
    (h : Band n l r (profile (arc a) n)) :
    |(∑ i ∈ range (grid n), coeff n p (profile (arc a) n) i *
       nf n (scale a n) (profile (arc a) n) i) -
      (∑ i ∈ range (grid n), coeff n p (profile (arc a) n) i *
       potential (scale a n) (site i n))| ≤ 1200*Hlog (grid n) := by
  have he := mul_le_mul_of_nonneg_left (profile_error ha hn) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum,← mul_assoc,show (2:ℝ)*600 = 1200 by norm_num] at he
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans he)
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (coeff_bound h p i) (abs_nonneg _)

lemma scale_sq (a n : ℕ) : (scale a n)^2 = ((a*n:ℕ):ℝ) := by
  rw [scale,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    Nat.cast_mul]

lemma norm_error {N : ℕ} (hN : 0 < N) (hN' : N ≤ grid n) {t : ℝ}
    (hs : t^2 = (N:ℝ)) :
    |(2*N*log t - log N.factorial) - t^2| ≤ 6*Hlog (grid n) := by
  have hl : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : (2:ℝ)*N*log t = N*log N := by
    rw [← hs,log_pow]
    push_cast
    ring
  rw [he,hs]
  have hu : (N:ℝ) ≤ grid n := by exact_mod_cast hN'
  have hh : log N ≤ log ((grid n:ℝ)+1) := log_le_log (by positivity) (by linarith)
  have hj := abs_le.mp (fact_error hN)
  have hp := abs_le.mp log_two_pi
  have hb : (1:ℝ)/(12*N) ≤ 1 := div_le_self (by norm_num) (by linarith)
  unfold Hlog
  rw [abs_le]
  constructor <;> linarith [log_nonneg hl,hj.1,hj.2,hp.1,hp.2]

lemma Hlog_normalized :
    Tendsto (fun n => 2000 * Hlog (grid n) / Real.sqrt n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2000 * ((1+log 4)/Real.sqrt n + log n/Real.sqrt n))
      atTop (𝓝 0) := by
    simpa using ((const_normalized (1+log 4)).add log_over_root).const_mul 2000
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : Hlog (grid n) ≤ 1 + log 4 + log n := by
    have hl : (grid n:ℝ)+1 ≤ 4*n := by unfold grid;push_cast;linarith
    have he := log_le_log (by positivity : 0 < (grid n:ℝ)+1) hl
    rw [log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)] at he
    unfold Hlog;linarith
  have hp : 0 ≤ Hlog (grid n) := le_trans zero_le_one (Hlog_pos _)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← add_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (sqrt_nonneg _)) (by norm_num)

theorem field_estimate (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 2) : FieldEstimate a := by
  refine ⟨fun n => 2000 * Hlog (grid n), Hlog_normalized, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  intro p hp hc hm
  have hsize : 2 * Real.sqrt a ≤ 3 := by
    have ha'' : (a:ℝ) ≤ 2 := by exact_mod_cast ha'
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg a),Real.sqrt_nonneg (a:ℝ)]
  have hsup (x : ℝ) : |arc a x| ≤ 2 * Real.sqrt a := by
    unfold arc
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt a)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  obtain ⟨h,_,_,_⟩ := profile_band (law_arc a ha') hsize hsup hn
  have hN : 0 < a*n := Nat.mul_pos ha (by omega)
  have hN' : a*n ≤ grid n := (Nat.mul_le_mul_right n ha').trans (Nat.le_succ _)
  have hl : (1:ℝ) ≤ ((a*n:ℕ):ℝ) := by exact_mod_cast hN
  have hr : ((a*n:ℕ):ℝ) ≤ (grid n : ℝ) := by exact_mod_cast hN'
  have hs := scale_sq a n
  have ht : 1 ≤ scale a n := by
    have ht0 : 0 ≤ scale a n := by unfold scale;positivity
    nlinarith
  have ht' : scale a n ≤ (grid n:ℝ) := by nlinarith
  let b := ⌈2*Real.sqrt a*Real.sqrt n⌉₊
  have hb : 2*scale a n ≤ b := by rw [scale,← mul_assoc];exact Nat.le_ceil _
  have hb' : (b:ℝ) < 2*scale a n+1 := by
    rw [scale,← mul_assoc]
    exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hv,hu⟩ := potential_sum (b := b) h p ht hb hb'
  have he := abs_le.mp (profile_energy ha' hn ht ht')
  have hf := abs_le.mp (profile_linear_error ha' hn p h)
  have hg := abs_le.mp (norm_error hN hN' hs)
  have hh := Hlog_pos (grid n)
  rw [linear_split hp hc hm _ (scale a n)]
  constructor
  · linarith only [hv,he.1,hf.1,hg.1,hh]
  · intro hconf
    linarith only [hu hconf,he.2,hf.2,hg.2,hh]

end Boundary

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10183.main := by
  exact Boundary.field_reduction Boundary.field_estimate
