import OMAStatements.S_arxiv_2008_00573

/-!
# A linear bound at fixed numbers of vertices and faces

Credit for the assembly criterion below, through the theorem `assemble`,
belongs to @Cameron-Lyons, arxiv-2008.00573.R3 (Apache-2.0).
The present reduction adds a rooted construction, local insertion lemmas,
a list criterion and its transfer to the flag model. It builds on the
rectangle viewpoint of R3 and research by o2, x1, r1 and r2.
The symmetry argument at the end adapts @TheBeems, R3.H2.R1.

The open steps are list constructions in the tight case and in the
remaining strict range. Both have finitely many inputs at fixed n,m.
-/

namespace OMA.R_arxiv_2008_00573_R4

open OMA.S_arxiv_2008_00573 Finset

section

/-!
## Repairing two alternating cycles at once

We use Boolean tests constant along the two matchings to detect distinct
cycles. The cancellation argument works in characteristic two for these
tests and over the integers for a putative two-coloring.
-/

variable {X : Type} [Fintype X] {p b : X → X} {a : X}

/-- A sum that cancels along one matching and all but one pair of the other
must also cancel on the last pair. -/
theorem cancel_pair {G : Type} [AddCommGroup G] (w : X → G)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hw : ∀ x, w x + w (p x) = 0)
    (h : ∀ x, x ≠ a → x ≠ b a → w x + w (b x) = 0) :
    w a + w (b a) = 0 := by
  classical
  have hz : ∑ x, w x = 0 :=
    sum_involution (fun x _ => p x) (fun x _ => hw x) (fun x _ _ => hpf x)
      (fun _ _ => mem_univ _) (fun x _ => hp x)
  have hh : ∑ x ∈ univ.filter (fun x => ¬ (x = a ∨ x = b a)), w x = 0 := by
    refine sum_involution (fun x _ => b x) ?_ (fun x _ _ => hbf x) ?_ (fun x _ => hb x)
    · intro x hx
      simp only [mem_filter, not_or] at hx
      exact h x hx.2.1 hx.2.2
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_or] at hx ⊢
      exact ⟨fun e => hx.2 (by rw [← e, hb x]), fun e => hx.1 (hb.injective e)⟩
  have hu : univ.filter (fun x => x = a ∨ x = b a) = {a,b a} := by
    ext; simp
  have hsum := sum_filter_add_sum_filter_not univ (fun x => x = a ∨ x = b a) w
  rw [hu, sum_pair (hbf a).symm, hh, hz, add_zero] at hsum
  exact hsum

/-- A test propagated along every edge except a single pair also agrees there. -/
theorem local_equal (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) = u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) = u x) :
    u (b a) = u a := by
  by_contra hne
  let w := fun x => if f x = f a ∧ u x = u a then (1 : ZMod 2) else 0
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp, hup]
      split <;> simp [htwo]
    · intro x hx hy
      by_cases h : f x = f a
      · simp only [w, hfb, hub x h hx hy]
        split <;> simp [htwo]
      · simp [w, hfb, h]
  simp [w, hne] at hw

/-- The analogous conclusion for alternating signs on the edges. -/
theorem local_opposite (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (u : X → Bool) (hup : ∀ x, u (p x) ≠ u x)
    (hub : ∀ x, f x = f a → x ≠ a → x ≠ b a → u (b x) ≠ u x) :
    u (b a) ≠ u a := by
  intro he
  let s := fun v : Bool => if v then (1 : ℤ) else -1
  have hs : ∀ i j, j ≠ i → s i + s j = 0 := by decide
  let w := fun x => if f x = f a then s (u x) else 0
  have hw : w a + w (b a) = 0 := by
    apply cancel_pair w hp hpf hb hbf
    · intro x
      simp only [w, hfp]
      split
      · exact hs _ _ (hup x)
      · simp
    · intro x hx hy
      simp only [w, hfb]
      split
      · next h => exact hs _ _ (hub x h hx hy)
      · simp
  simp only [w, hfb, he, if_true] at hw
  cases h : u a <;> simp [h, s] at hw

end

section

variable {X : Type} {b c : X → X} {a z : X}

/-- Reconnect two pairs by conjugating with the transposition of two flags. -/
theorem re_pair (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (_hbz : b a ≠ z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = z ∧ c (b a) = b z ∧
      ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x := by
  classical
  let s := Equiv.swap (b a) z
  have hi : Function.Involutive s := Equiv.swap_apply_self _ _
  have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne (hbf a).symm haz
  have hsb : s (b z) = b z :=
    Equiv.swap_apply_of_ne_of_ne (fun e => haz (hb.injective e.symm)) (hbf z)
  refine ⟨fun x => s (b (s x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hi _, hb _]
  · intro x he
    apply hbf (s x)
    simpa only [hi _] using congrArg s he
  · simp only [hsa]; exact Equiv.swap_apply_left _ _
  · simp only [show s (b a) = z from Equiv.swap_apply_left _ _]
    exact hsb
  · intro x h1 h2 h3 h4
    simp only [show s x = x from Equiv.swap_apply_of_ne_of_ne h2 h3]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (hb.injective e))
      (fun h => h4 (by rw [← h, hb x]))

theorem close_pair (hb : Function.Involutive b)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (u : X → Bool) (hc : ∀ x, u (c x) = u x)
    (ha : u (b a) = u a) : ∀ x, u (b x) = u x := by
  have hz : u z = u a := by rw [← hca, hc]
  have hw : u (b z) = u a := by rw [← hcb, hc, ha]
  intro x
  by_cases h1 : x = a
  · exact h1.symm ▸ ha
  by_cases h2 : x = b a
  · rw [h2, hb a, ha]
  by_cases h3 : x = z
  · rw [h3, hw, hz]
  by_cases h4 : x = b z
  · rw [h4, hb z, hz, hw]
  rw [← hoff x h1 h2 h3 h4, hc]

/-- If the labels of a and z coincide, the change respects those labels. -/
theorem re_pair_label {Y : Type} (hc : Function.Involutive c)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (v : X → Y) (hv : ∀ x, v (b x) = v x)
    (haz : v a = v z) : ∀ x, v (c x) = v x := by
  intro x
  by_cases h1 : x = a
  · rw [h1, hca, haz]
  by_cases h2 : x = b a
  · rw [h2, hcb, hv, hv, haz]
  by_cases h3 : x = z
  · rw [h3, ← hca, hc a, hca, haz]
  by_cases h4 : x = b z
  · rw [h4, ← hcb, hc (b a), hcb, hv, hv, haz]
  rw [hoff x h1 h2 h3 h4, hv]

variable [Fintype X] {p q : X → X}

/-- The two old pairs are in separate p-cycles, so either reconnection
preserves every p-cycle and cannot restore a lost two-coloring. -/
theorem keep_first (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (hca : c a = z) (hcb : c (b a) = b z)
    (hoff : ∀ x, x ≠ a → x ≠ b a → x ≠ z → x ≠ b z → c x = b x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (hsep : f a ≠ f z) :
    (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x, u (b x) = u x) ∧
    (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
      ∀ x, u (b x) ≠ u x) := by
  have away : ∀ x, f x = f a → x ≠ a → x ≠ b a → c x = b x := by
    intro x h h1 h2
    apply hoff x h1 h2
    · intro E; exact hsep (h.symm.trans (congrArg f E))
    · intro E; exact hsep (by rw [← h, E, hfb])
  constructor
  · intro u hup huc
    apply close_pair hb hca hcb hoff u huc
    apply local_equal hp hpf hb hbf f hfp hfb u hup
    intro x h h1 h2
    rw [← away x h h1 h2, huc]
  · intro u hup huc
    have ha : u (b a) ≠ u a := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      rw [← away x h h1 h2]
      exact huc x
    have hz : u (b z) ≠ u z := by
      apply local_opposite hp hpf hb hbf f hfp hfb u hup
      intro x h h1 h2
      have e : c x = b x := by
        apply hoff x _ _ h1 h2
        · intro E; exact hsep (by rw [← E,h])
        · intro E; exact hsep (by rw [← h, E, hfb])
      rw [← e]; exact huc x
    intro x
    by_cases h1 : x = a
    · rw [h1]; exact ha
    by_cases h2 : x = b a
    · rw [h2, hb a]; exact ha.symm
    by_cases h3 : x = z
    · rw [h3]; exact hz
    by_cases h4 : x = b z
    · rw [h4, hb z]; exact hz.symm
    rw [← hoff x h1 h2 h3 h4]
    exact huc x

end

section

variable {X : Type} [Fintype X] {p q b : X → X} {a z : X}

/-- If one reconnection cuts a q-cycle, the other leaves it whole. -/
theorem choose_join (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x)
    (haz : a ≠ z) (hbz : b a ≠ z) :
    ∃ (y : X) (c : X → X), (y = z ∨ y = b z) ∧
      Function.Involutive c ∧ (∀ x, c x ≠ x) ∧
      c a = y ∧ c (b a) = b y ∧
      (∀ x, x ≠ a → x ≠ b a → x ≠ y → x ≠ b y → c x = b x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) := by
  classical
  obtain ⟨c, hc, hcf, hca, hcb, hoff⟩ := re_pair hb hbf haz hbz
  by_cases h : ∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      u (b a) = u a
  · refine ⟨z,c,Or.inl rfl,hc,hcf,hca,hcb,hoff,?_⟩
    intro u hu hv
    exact close_pair hb hca hcb hoff u hv (h u hu hv)
  push Not at h
  obtain ⟨f,hfq,hfc,hne⟩ := h
  obtain ⟨d,hd,hdf,hda,hdb,hdout⟩ := re_pair hb hbf
    (show a ≠ b z from fun e => hbz (by rw [e, hb z]))
    (show b a ≠ b z from fun e => haz (hb.injective e))
  refine ⟨b z,d,Or.inr rfl,hd,hdf,hda,hdb,hdout,?_⟩
  intro u hu hv
  apply close_pair hb hda hdb hdout u hv
  have eq : u (c a) = u a := by
    apply local_equal hq hqf hc hcf f hfq hfc u hu
    intro x hfx hxa hxc
    have h1 : x ≠ b a := fun e => hne (e ▸ hfx)
    have h2 : x ≠ z := hca ▸ hxc
    have h3 : x ≠ b z := by
      intro e
      apply hne
      rw [← hfx, e, ← hcb, hfc]
    rw [hoff x hxa h1 h2 h3, ← hdout x hxa h1 h3 (by rw [hb z]; exact h2), hv]
  rw [hca] at eq
  rw [← hv (b a), hdb, hb z, eq]

/-- In the successful change the space of Boolean tests invariant on p-links
strictly decreases, that on q-links does not grow, and every new alternating
sign assignment is an old one. -/
theorem improve_join {Y : Type} (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (haz : L a = L z) (hsep : f a ≠ f z) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (¬ ∀ x, f (c x) = f x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
        ∀ x, u (b x) = u x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (c x) ≠ u x) →
        ∀ x, u (b x) ≠ u x) := by
  obtain ⟨y,c,hy,hc,hcf,hca,hcb,hoff,hqkeep⟩ := choose_join hq hqf hb hbf
    (show a ≠ z from fun e => hsep (congrArg f e))
    (show b a ≠ z from fun e => hsep (by rw [← e,hfb]))
  have hLy : L a = L y := by rcases hy with rfl|rfl <;> simp [hL,haz]
  have hfy : f a ≠ f y := by rcases hy with rfl|rfl <;> simpa only [hfb] using hsep
  obtain ⟨hkeep,hsign⟩ := keep_first hp hpf hb hbf hca hcb hoff f hfp hfb hfy
  refine ⟨c,hc,hcf,re_pair_label hc hca hcb hoff L hL hLy,?_,hkeep,hqkeep,hsign⟩
  intro h
  exact hfy (by rw [← hca,h])

end

section

variable {X Y : Type} [Fintype X] {p q b : X → X}

/-- At a minimum, every Boolean test constant on a link is constant on
each incidence class. -/
theorem at_minimum (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x)
    (B : Finset (X → X))
    (hgood : ∀ c : X → X, Function.Involutive c → (∀ x, c x ≠ x) → (∀ x, L (c x) = L x) →
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) → c ∈ B)
    (T : (X → X) → (X → X) → Finset (X → Bool))
    (hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x))
    (hmin : ∀ c ∈ B, (T p b).card + (T q b).card ≤ (T p c).card + (T q c).card)
    (f : X → Bool) (hfp : ∀ x, f (p x) = f x) (hfb : ∀ x, f (b x) = f x)
    (a z : X) (haz : L a = L z) : f a = f z := by
  by_contra hsep
  obtain ⟨c,hc,hcf,hLc,hnot,hp',hq',hsg⟩ :=
    improve_join L hp hpf hq hqf hb hbf hL f hfp hfb haz hsep
  have hB := hgood c hc hcf hLc (fun u hup _ => hsg u hup)
  have ltp : (T p c).card < (T p b).card := by
    apply card_lt_card
    constructor
    · intro u hu
      rw [hT] at hu ⊢
      exact ⟨hu.1,hp' u hu.1 hu.2⟩
    · intro h
      exact hnot (((hT _ _ _).1 (h ((hT _ _ _).2 ⟨hfp,hfb⟩))).2)
  have leq : (T q c).card ≤ (T q b).card := by
    apply card_le_card
    intro u hu
    rw [hT] at hu ⊢
    exact ⟨hu.1,hq' u hu.1 hu.2⟩
  exact (Nat.not_le_of_lt (Nat.add_lt_add_of_lt_of_le ltp leq)) (hmin c hB)

/-- Optimize over matchings that introduce no new two-colorings. -/
theorem join_links (L : X → Y)
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hq : Function.Involutive q) (hqf : ∀ x, q x ≠ x)
    (hb : Function.Involutive b) (hbf : ∀ x, b x ≠ x) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x) ∧
      (∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) ∧
      (∀ f : X → Bool, (∀ x, f (q x) = f x) → (∀ x, f (c x) = f x) →
        ∀ a z, L a = L z → f a = f z) := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      (∀ u : X → Bool, (∀ x, u (p x) ≠ u x) → (∀ x, u (q x) ≠ u x) →
        (∀ x, u (c x) ≠ u x) → ∀ x, u (b x) ≠ u x)
  let T := fun r c : X → X => univ.filter fun u : X → Bool =>
    (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x)
  have hT : ∀ r c u, u ∈ T r c ↔ (∀ x, u (r x) = u x) ∧ (∀ x, u (c x) = u x) := by
    intros; simp [T]
  have hne : B.Nonempty :=
    ⟨b, mem_filter.mpr ⟨mem_univ _,hb,hbf,hL,fun _ _ _ h => h⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (T p c).card + (T q c).card) hne
  obtain ⟨hi,hf,hl,hs⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,hf,hl,hs,?_,?_⟩
  · refine at_minimum L hp hpf hq hqf hi hf hl B ?_ T hT hmin
    intro d hd hdf hld hsd
    exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h1 h2 h3)⟩
  · refine at_minimum L hq hqf hp hpf hi hf hl B ?_ T hT ?_
    · intro d hd hdf hld hsd
      exact mem_filter.mpr ⟨mem_univ _,hd,hdf,hld,fun u h1 h2 h3 => hs u h1 h2 (hsd u h2 h1 h3)⟩
    · intro d hd
      rw [Nat.add_comm, Nat.add_comm (T q d).card]
      exact hmin d hd

end

section

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- A matching on all but one point cannot exist on an even fiber. -/
theorem other_fixed {b : X → X} (L : X → Y) (hb : Function.Involutive b)
    (hL : ∀ x, L (b x) = L x) (a : X) (ha : b a = a)
    (he : Even (univ.filter fun x => L x = L a).card) :
    ∃ z, z ≠ a ∧ L z = L a ∧ b z = z := by
  classical
  by_contra! h
  let U := univ.filter fun x => L x = L a
  have hua : a ∈ U := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hz : ∑ _x ∈ U.erase a, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => b x) (fun _ _ => by decide) ?_ ?_ (fun x _ => hb x)
    · intro x hx _
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact h x h1 (mem_filter.mp h2).2
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun e => h1 (hb.injective (e.trans ha.symm)),
        mem_filter.mpr ⟨mem_univ _,(hL x).trans (mem_filter.mp h2).2⟩⟩
  have hm : ∑ _x ∈ U, (1 : ZMod 2) = 0 := by
    obtain ⟨k,hk⟩ := he
    change U.card = k + k at hk
    rw [sum_const, hk, add_smul, ← smul_add]
    rw [show (1 : ZMod 2) + 1 = 0 from by decide,smul_zero]
  have ht := add_sum_erase U (fun _ => (1 : ZMod 2)) hua
  rw [hm,hz, add_zero] at ht
  exact one_ne_zero ht

/-- Complete a partial pairing while keeping every prescribed pair. -/
theorem complete_pairs (L : X → Y) (he : ∀ a, Even (univ.filter fun x => L x = L a).card)
    (b : X → X) (hb : Function.Involutive b) (hL : ∀ x, L (b x) = L x) :
    ∃ c : X → X, Function.Involutive c ∧ (∀ x, c x ≠ x) ∧ (∀ x, L (c x) = L x) ∧
      ∀ x, b x ≠ x → c x = b x := by
  classical
  let B := univ.filter fun c : X → X =>
    Function.Involutive c ∧ (∀ x, L (c x) = L x) ∧ ∀ x, b x ≠ x → c x = b x
  let F := fun c : X → X => univ.filter fun x => c x = x
  have hne : B.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb,hL,fun _ _ => rfl⟩⟩
  obtain ⟨c,hc,hmin⟩ := exists_min_image B (fun c => (F c).card) hne
  obtain ⟨hi,hl,hext⟩ := (mem_filter.mp hc).2
  refine ⟨c,hi,?_,hl,hext⟩
  intro a ha
  obtain ⟨z,hza,hzl,hz⟩ := other_fixed L hi hl a ha (he a)
  let d := fun x => if x = a then z else if x = z then a else c x
  have hda : d a = z := by simp [d]
  have hdz : d z = a := by simp [d,hza]
  have hdo : ∀ x, c x ≠ x → d x = c x := by
    intro x hx
    have h1 : x ≠ a := fun e => hx (e.symm ▸ ha)
    have h2 : x ≠ z := fun e => hx (e.symm ▸ hz)
    simp [d,h1,h2]
  have hsub : d ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_,?_⟩
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hdz]
      by_cases h2 : x = z
      · rw [h2,hdz,hda]
      have h3 : c x ≠ a := fun e => h1 (hi.injective (e.trans ha.symm))
      have h4 : c x ≠ z := fun e => h2 (hi.injective (e.trans hz.symm))
      simp [d,h1,h2,h3,h4,hi x]
    · intro x
      by_cases h1 : x = a
      · rw [h1,hda,hzl]
      by_cases h2 : x = z
      · rw [h2,hdz,hzl]
      simp [d,h1,h2,hl]
    · intro x hx
      rw [hdo x (by rw [hext x hx]; exact hx), hext x hx]
  apply (Nat.not_lt_of_le (hmin d hsub))
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h1,?_⟩
    by_contra h
    exact h ((hdo x h).symm.trans h2)
  · intro h
    exact hza (hda.symm.trans (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,ha⟩))).2)

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The fixed points count as cycles of length one. -/
theorem sign_labeled (σ : Perm X) (L : X → Y) (hl : Function.Surjective L)
    (h : ∀ x y, L x = L y ↔ σ.SameCycle x y) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card X + Fintype.card Y) := by
  classical
  have hs : ∀ s : Finset Y, ∃ τ : Perm X,
      (∀ x, τ x = if L x ∈ s then σ x else x) ∧
      Perm.sign τ = (-1 : ℤˣ) ^ ((univ.filter fun x => L x ∈ s).card + s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨τ,hτ,ht⟩ := ih
      obtain ⟨a,ha⟩ := hl i
      let D := univ.filter fun x => L x = i
      have hD : ∀ x, x ∈ D ↔ σ.SameCycle a x := by
        intro x
        simp only [D,mem_filter,mem_univ,true_and,← h,ha]
        exact eq_comm
      have sc : Perm.sign (σ.cycleOf a) = (-1 : ℤˣ) ^ (D.card + 1) := by
        by_cases hx : σ a = a
        · have hd : D = {a} := by
            ext x
            rw [hD,mem_singleton]
            exact ⟨fun t => (t.eq_of_left hx).symm,fun e => e ▸ SameCycle.refl _ _⟩
          rw [(cycleOf_eq_one_iff σ).mpr hx,hd]
          simp
        · have hd : (σ.cycleOf a).support = D := by
            ext x
            rw [mem_support,hD]
            constructor
            · intro h1
              by_contra h2
              exact h1 (cycleOf_apply_of_not_sameCycle h2)
            · intro h1
              rw [h1.cycleOf_apply]
              exact fun e => hx (h1.apply_eq_self_iff.mpr e)
          rw [(isCycle_cycleOf σ hx).sign,hd,pow_succ, mul_neg_one]
      refine ⟨τ * σ.cycleOf a,?_,?_⟩
      · intro x
        rw [mul_apply,hτ]
        by_cases e : L x = i
        · have hc := (h a x).1 (ha.trans e.symm)
          have hle : L (σ x) = L x := ((h x (σ x)).2 (SameCycle.refl σ x).apply_right).symm
          rw [hc.cycleOf_apply,hle,e,if_neg hi, if_pos (mem_insert_self ..)]
        · have hn : ¬ σ.SameCycle a x := fun he => e (((h a x).2 he).symm.trans ha)
          rw [cycleOf_apply_of_not_sameCycle hn]
          simp [e]
      · have huv : (univ.filter fun x => L x ∈ insert i s) =
            D ∪ (univ.filter fun x => L x ∈ s) := by
          ext; simp [D]
        have hd : Disjoint D (univ.filter fun x => L x ∈ s) := by
          rw [disjoint_left]
          intro x hx hy
          exact hi (((mem_filter.mp hx).2) ▸ (mem_filter.mp hy).2)
        rw [map_mul,ht,sc,← pow_add,huv,card_union_of_disjoint hd,card_insert_of_notMem hi]
        congr 1
        omega
  obtain ⟨τ,hτ,ht⟩ := hs univ
  have h' : τ = σ := by ext x; simp [hτ]
  simpa [h'] using ht

end

section

open Equiv Equiv.Perm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p q : X → X} {s : X → Bool}

/-- Walking two steps in a bicolored component gives a permutation of
the positive flags, with one cycle for each label. -/
theorem sign_links (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hsp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (L : X → Y) (hl : Function.Surjective L)
    (hlp : ∀ x, L (p x) = L x) (hlq : ∀ x, L (q x) = L x)
    (ht : ∀ f : X → Bool, (∀ x, f (p x) = f x) → (∀ x, f (q x) = f x) →
      ∀ x y, L x = L y → f x = f y) :
    ∃ σ : Perm {x // s x = true}, (∀ x, (σ x).val = p (q x.val)) ∧
      Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card {x // s x = true} + Fintype.card Y) := by
  classical
  let Z := {x // s x = true}
  have hneg : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have sp : ∀ x, s (p x) = !(s x) := fun x => hneg _ _ (hsp x)
  have sq : ∀ x, s (q x) = !(s x) := fun x => hneg _ _ (hsq x)
  let σ : Perm Z :=
    { toFun := fun x => ⟨p (q x.val),by simp [sp,sq,x.property]⟩
      invFun := fun x => ⟨q (p x.val),by simp [sp,sq,x.property]⟩
      left_inv := fun x => Subtype.ext (by simp [hp _,hq _])
      right_inv := fun x => Subtype.ext (by simp [hq _,hp _]) }
  refine ⟨σ,fun _ => rfl,?_⟩
  let lift : X → Z := fun x =>
    if h : s x = true then ⟨x,h⟩ else ⟨q x,by simp [sq,h]⟩
  have back (x : Z) : lift x.val = x := by simp [lift,x.property]
  have eqq (x : X) : lift (q x) = lift x := by
    apply Subtype.ext
    cases h : s x <;> simp [lift,sq,h,hq x]
  have ep (x : X) : σ.SameCycle (lift x) (lift (p x)) := by
    cases h : s x with
    | false =>
      have he : σ (lift x) = lift (p x) := by
        apply Subtype.ext
        change p (q (lift x).val) = _
        simp [lift,h,sp,hq x]
      exact ⟨1, by simpa using he⟩
    | true =>
      have he : σ (lift (p x)) = lift x := by
        apply Subtype.ext
        change p (q (lift (p x)).val) = _
        simp [lift,h,sp,hq _,hp _]
      exact SameCycle.symm ⟨1, by simpa using he⟩
  let V := fun x : Z => L x.val
  have hV (x : Z) : V (σ x) = V x := (hlp (q x.val)).trans (hlq _)
  apply sign_labeled σ V
  · intro y
    obtain ⟨x,rfl⟩ := hl y
    refine ⟨lift x,?_⟩
    by_cases h : s x = true <;> simp [V,lift,h,hlq]
  · intro x y
    constructor
    · intro he
      let f := fun r => decide (σ.SameCycle x (lift r))
      have hfp : ∀ r, f (p r) = f r := by
        intro r
        have hiff : σ.SameCycle x (lift (p r)) ↔ σ.SameCycle x (lift r) :=
          ⟨fun v => v.trans (ep r).symm,fun v => v.trans (ep r)⟩
        simp only [f,hiff]
      have hfq : ∀ r, f (q r) = f r := fun r => by simp [f,eqq]
      have hxy := ht f hfp hfq x.val y.val he
      simpa [f,back,SameCycle.refl] using hxy
    · intro h
      obtain ⟨j,hj⟩ := h.exists_nat_pow_eq
      rw [← hj]
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_apply,hV]
        exact ih

omit [DecidableEq X] in
theorem half_positive (hp : Function.Involutive p) (hsp : ∀ x, s (p x) ≠ s x) :
    Fintype.card X = 2 * Fintype.card {x // s x = true} := by
  let e : {x // s x = true} ≃ {x // ¬ s x = true} :=
    { toFun := fun x => ⟨p x.val,fun h => hsp x.val (h.trans x.property.symm)⟩
      invFun := fun x => ⟨p x.val,by
        have h := hsp x.val
        have h' := x.property
        cases h1 : s x.val <;> cases h2 : s (p x.val) <;> simp_all⟩
      left_inv := fun x => Subtype.ext (hp x.val)
      right_inv := fun x => Subtype.ext (hp x.val) }
  have h := Fintype.card_subtype_compl (fun x => s x = true)
  have h' := Fintype.card_congr e
  have hle := Fintype.card_subtype_le (fun x => s x = true)
  omega

end

section

open Equiv Equiv.Perm

variable {e n m : ℕ}

/-- A two-coloring forces the Euler characteristic to be even. -/
theorem orientable_even (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hv : Function.Surjective v) (hf : Function.Surjective f)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (s : Flag e → Bool) (sp : ∀ x, s (p x) ≠ s x) (hsq : ∀ x, s (q x) ≠ s x)
    (sc : ∀ x, s (c x) ≠ s x) :
    Even (n + m + e) := by
  classical
  have hsz : Fintype.card {x // s x = true} = 2*e := by
    have h := half_positive hp sp
    rw [show Fintype.card (Flag e) = 4*e from Fintype.card_fin _] at h
    omega
  obtain ⟨σ,hσ,hs⟩ := sign_links hp hc sp sc v hv hvp hvc hV
  obtain ⟨τ,hτ,ht⟩ := sign_links hc hq sc hsq f hf hfc hfq (fun u hu hv => hF u hv hu)
  have hvv (x) : ((σ * τ) x).val = p (q x.val) := by
    rw [mul_apply,hσ,hτ,hc]
  have hsquare : (σ * τ) ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [sq, mul_apply]
    change ((σ * τ) ((σ * τ) x)).val = x.val
    rw [hvv,hvv,hcomm (p (q x)),hp,hq]
  have he : IsEmpty (Function.fixedPoints (σ * τ)) := by
    constructor
    rintro ⟨x,hx⟩
    apply hfree x.val
    rw [← hvv]
    exact congrArg Subtype.val hx
  have hsg := sign_of_pow_two_eq_one hsquare
  rw [Fintype.card_eq_zero_iff.mpr he,hsz,Nat.sub_zero,Nat.mul_div_cancel_left _ (by decide),
    map_mul,hs,ht,hsz,Fintype.card_fin,Fintype.card_fin,← pow_add] at hsg
  have hunit : (-1 : ℤˣ) ^ (2 * e + n + (2 * e + m) + e) = 1 := by
    rw [pow_add,hsg,← pow_add]
    exact (show Even (e + e) from ⟨e,rfl⟩).neg_one_pow
  rcases Nat.even_or_odd (n + m + e) with h|h
  · exact h
  obtain ⟨r,hr⟩ := h
  have ho : Odd (2 * e + n + (2 * e + m) + e) := ⟨2*e+r,by omega⟩
  rw [ho.neg_one_pow] at hunit
  exact absurd hunit (by decide)

end

section

variable {e n m : ℕ}

/-- Reachability from a fixed flag is a Boolean test for the generators. -/
theorem reachable_by_tests (mv : Fin 3 → Flag e → Flag e)
    (hi : ∀ i, Function.Involutive (mv i))
    (I : Finset (Fin 3)) (x y : Flag e)
    (ht : ∀ u : Flag e → Bool, (∀ i ∈ I, ∀ z, u (mv i z) = u z) → u x = u y) :
    SameOrbit mv I x y := by
  classical
  let u := fun z => decide (SameOrbit mv I x z)
  have hu : ∀ i ∈ I, ∀ z, u (mv i z) = u z := by
    intro i hI z
    have hiff : SameOrbit mv I x (mv i z) ↔ SameOrbit mv I x z := by
      constructor
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,hi i z⟩
      · intro H
        exact Relation.ReflTransGen.tail H ⟨i,hI,rfl⟩
    simp only [u,hiff]
  have he : u y = true := (ht u hu).symm.trans (decide_eq_true (show SameOrbit mv I x x from
    Relation.ReflTransGen.refl))
  exact of_decide_eq_true he

theorem orbit_label {Y : Type} {mv : Fin 3 → Flag e → Flag e}
    (L : Flag e → Y) (I : Finset (Fin 3))
    (hL : ∀ i ∈ I, ∀ z, L (mv i z) = L z) {x y} (h : SameOrbit mv I x y) :
    L x = L y := by
  induction h with
  | refl => rfl
  | tail _ t ih =>
    obtain ⟨i,hi,rfl⟩ := t
    exact ih.trans (hL i hi _).symm

theorem positive_labels {Y : Type} (L : Flag e → Y) (d : Y → ℕ)
    (hd : ∀ i, 0 < d i) (hv : ∀ i, {x | L x = i}.ncard = 2 * d i) :
    Function.Surjective L := by
  intro i
  have h : 0 < {x | L x = i}.ncard := by rw [hv i]; exact Nat.mul_pos (by decide) (hd i)
  exact (Set.ncard_pos (Set.toFinite _)).mp h

/-- Assemble a flag map from the two connected link systems. -/
theorem realize_connected (d : Fin n → ℕ) (t : Fin m → ℕ)
    (p q c : Flag e → Flag e)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (hc : Function.Involutive c)
    (hpf : ∀ x, p x ≠ x) (hqf : ∀ x, q x ≠ x) (hcf : ∀ x, c x ≠ x)
    (hcomm : ∀ x, p (q x) = q (p x)) (hfree : ∀ x, p (q x) ≠ x)
    (v : Flag e → Fin n) (f : Flag e → Fin m)
    (hd : ∀ i, {x | v x = i}.ncard = 2 * d i)
    (ht : ∀ j, {x | f x = j}.ncard = 2 * t j)
    (hvp : ∀ x, v (p x) = v x) (hvc : ∀ x, v (c x) = v x)
    (hfq : ∀ x, f (q x) = f x) (hfc : ∀ x, f (c x) = f x)
    (hV : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y)
    (hF : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y)
    (hG : ∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
    (hodd : ∀ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) → (∀ x, s (q x) ≠ s x) →
      (∀ x, s (c x) ≠ s x) → False) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  let mv : Fin 3 → Flag e → Flag e := ![q,c,p]
  have hminv : ∀ i, Function.Involutive (mv i) := by
    intro i
    fin_cases i
    · exact hq
    · exact hc
    · exact hp
  have hnf : ∀ i x, mv i x ≠ x := by
    intro i
    fin_cases i
    · exact hqf
    · exact hcf
    · exact hpf
  have hcon : ∀ x y, SameOrbit mv univ x y := by
    intro x y
    apply reachable_by_tests mv hminv
    intro u hu
    exact hG u (hV u (hu 2 (mem_univ _)) (hu 1 (mem_univ _)))
      (hF u (hu 0 (mem_univ _)) (hu 1 (mem_univ _))) x y
  let M : FlagMap e := ⟨mv,hminv,hnf,fun x => (hcomm x).symm,
    fun x => fun h => hfree x ((hcomm x).trans h),hcon⟩
  refine ⟨M,⟨v,f,?_,?_,hd,ht⟩,?_⟩
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hV u (hu 2 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label v {1,2} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hvc
        · exact hvp)
  · intro x y
    constructor
    · intro he
      apply reachable_by_tests mv hminv
      intro u hu
      exact hF u (hu 0 (by decide)) (hu 1 (by decide)) x y he
    · exact orbit_label f {0,1} (by
        intro i h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hfq
        · exact hfc)
  · rintro ⟨s,hs⟩
    exact hodd s (hs 2) (hs 0) (hs 1)

end

section

/-- A form of Edmonds' local criterion that also forces nonorientability.
For even Euler characteristic it is enough to have an odd circuit using
just a partial matching within the incidence classes. -/
theorem assemble {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (hpos : ∀ i, 0 < d i) (hpos' : ∀ j, 0 < t j)
    (data : ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        (Even (n + m + e) → ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x)) :
    ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  obtain ⟨p,q,v,f,hp,hq,hpf,hqf,hcomm,hfree,hvp,hfq,hd,ht,he,hV,hF,hG,hodd⟩ := data
  let L := fun x => (v x, f x)
  have hbase : ∃ r : Flag e → Flag e, Function.Involutive r ∧
      (∀ x, L (r x) = L x) ∧
      (Even (n + m + e) →
        ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
          ∀ x, r x ≠ x → s (r x) ≠ s x) := by
    by_cases hev : Even (n + m + e)
    · obtain ⟨r,hi,hl,hs⟩ := hodd hev
      exact ⟨r,hi,hl,fun _ => hs⟩
    · exact ⟨id,fun _ => rfl,fun _ => rfl,fun h => (hev h).elim⟩
  obtain ⟨r,hr,hL,hs⟩ := hbase
  obtain ⟨b,hb,hbf,hLb,hext⟩ := complete_pairs L he r hr hL
  obtain ⟨c,hc,hcf,hLc,hcol,hvp',hfq'⟩ := join_links L hp hpf hq hqf hb hbf hLb
  have hvc (x) : v (c x) = v x := congrArg Prod.fst (hLc x)
  have hfc (x) : f (c x) = f x := congrArg Prod.snd (hLc x)
  have hV' : ∀ u : Flag e → Bool, (∀ x, u (p x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, v x = v y → u x = u y :=
    fun u hu hv => hV u hu (hvp' u hu hv)
  have hF' : ∀ u : Flag e → Bool, (∀ x, u (q x) = u x) → (∀ x, u (c x) = u x) →
      ∀ x y, f x = f y → u x = u y :=
    fun u hu hv => hF u hu (hfq' u hu hv)
  apply realize_connected d t p q c hp hq hc hpf hqf hcf hcomm hfree v f hd ht
    hvp hvc hfq hfc hV' hF' hG
  intro s sp sq sc
  have hov := orientable_even p q c hp hq hc hcomm hfree v f (positive_labels v d hpos hd)
    (positive_labels f t hpos' ht) hvp hvc hfq hfc hV' hF' s sp sq sc
  apply hs hov
  refine ⟨s,sp,sq,?_⟩
  intro x hx
  rw [← hext x hx]
  exact hcol s sp sq sc x

end


/-!
The induction keeps one marked cell and two sets I,J of unmarked live
labels. All labels outside those sets and the marks have degree zero.
When a small unmarked degree is present and both marks are large,
attach the small label there. Otherwise exhaust the smaller mark,
or both marks when their degrees are close. The numbers 7 and 10
cover the largest charges to a fresh label and to the total budget.
-/
section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function

omit [DecidableEq V] in
theorem pick_large (I : Finset V) (d : V → ℕ) (x : ℕ)
    (h : (∀ i ∈ I, 7 ≤ d i) ∨ 10 * (#I + 2) ≤ x + ∑ i ∈ I, d i)
    (hx : x < x + ∑ i ∈ I, d i) (hb : x ≤ 10 ∨ ∀ i ∈ I, 7 ≤ d i) :
    ∃ i ∈ I, 7 ≤ d i := by
  have hn : I.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at hx
    simp at hx
  obtain ⟨i, hi⟩ := hn
  by_cases ht : ∀ i ∈ I, 7 ≤ d i
  · exact ⟨i, hi, ht i hi⟩
  have hs := h.resolve_left ht
  have hl := hb.resolve_right ht
  by_contra! hno
  have hu := sum_le_card_nsmul I (fun i => d i) 6 (fun a ha => by have := hno a ha; omega)
  rw [smul_eq_mul] at hu
  omega

theorem clean_erase (I : Finset V) (d : V → ℕ) (x i : V)
    (hi : i ∈ I) (hx : x ∉ I)
    (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ i → a ∉ I.erase i → update (update d x 0) i k a = 0) ∧
    (∀ a ∈ I.erase i, update (update d x 0) i k a = d a) ∧
    (∑ a ∈ I.erase i, update (update d x 0) i k a) + d i = ∑ a ∈ I, d a ∧
    #(I.erase i) + 1 = #I := by
  have he (a) (ha : a ∈ I.erase i) : update (update d x 0) i k a = d a := by
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    have hax : a ≠ x := by rintro rfl; contradiction
    simp [hai, hax]
  refine ⟨?_, he, ?_, card_erase_add_one hi⟩
  · intro a hai ha
    rw [update_of_ne hai]
    by_cases e : a = x
    · simp [e]
    rw [update_of_ne e]
    exact hd a e fun hh => ha (mem_erase.mpr ⟨hai, hh⟩)
  · rw [sum_congr rfl he, sum_erase_add _ _ hi]

theorem clean_keep (I : Finset V) (d : V → ℕ) (x : V)
    (hx : x ∉ I) (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ x → a ∉ I → update d x k a = 0) ∧
    (∀ a ∈ I, update d x k a = d a) ∧
    (∑ a ∈ I, update d x k a) = ∑ a ∈ I, d a := by
  have he (a) (ha : a ∈ I) : update d x k a = d a :=
    update_of_ne (by rintro rfl; contradiction) _ _
  exact ⟨fun a h g => (update_of_ne h _ _).trans (hd a h g), he, sum_congr rfl he⟩

theorem clean_low (I : Finset V) (d : V → ℕ) (x i : V)
    (hi : i ∈ I) (hx : x ∉ I)
    (hd : ∀ a, a ≠ x → a ∉ I → d a = 0) (k : ℕ) :
    (∀ a, a ≠ x → a ∉ I.erase i → update (update d i 0) x k a = 0) ∧
    (∀ a ∈ I.erase i, update (update d i 0) x k a = d a) ∧
    (∑ a ∈ I.erase i, update (update d i 0) x k a) + d i = ∑ a ∈ I, d a ∧
    #(I.erase i) + 1 = #I := by
  have he (a) (ha : a ∈ I.erase i) : update (update d i 0) x k a = d a := by
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    have hax : a ≠ x := by rintro rfl; contradiction
    simp [hai, hax]
  refine ⟨?_, he, ?_, card_erase_add_one hi⟩
  · intro a hax ha
    rw [update_of_ne hax]
    by_cases e : a = i
    · simp [e]
    rw [update_of_ne e]
    exact hd a hax fun hh => ha (mem_erase.mpr ⟨e, hh⟩)
  · rw [sum_congr rfl he, sum_erase_add _ _ hi]

theorem budget_induction (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Pbase : ∀ (d : V → ℕ) (t : F → ℕ) (x : V) (y : F),
      (∀ i, i ≠ x → d i = 0) → (∀ j, j ≠ y → t j = 0) →
      0 < d x → d x = t y → Even (d x) → P d t x y)
    (Prow : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (update (update d x 0) u (d u - c)) (update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y)
    (Pcol : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (update d x (d x - (t y + c))) (update (update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w)
    (Psq : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (update (update d x 0) u (d u - a)) (update (update t y 0) w (t w - b)) u w) →
      P d t x y)
    (PsqT : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (update (update d x 0) u (d u - b)) (update (update t y 0) w (t w - a)) u w) →
      P d t x y)
    (N : ℕ) (I : Finset V) (J : Finset F) (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hN : #I + #J = N) (hx : x ∉ I) (hy : y ∉ J)
    (hd0 : ∀ i, i ≠ x → i ∉ I → d i = 0) (ht0 : ∀ j, j ≠ y → j ∉ J → t j = 0)
    (hI : ∀ i ∈ I, 0 < d i) (hJ : ∀ j ∈ J, 0 < t j)
    (hd : 0 < d x) (ht : 0 < t y)
    (hr : 3 ≤ d x ∨ 3 ≤ t y ∨ (2 ≤ d x ∧ 2 ≤ t y))
    (s : ℕ) (sd : d x + (∑ i ∈ I, d i) = s) (st : t y + (∑ j ∈ J, t j) = s)
    (hs : Even s)
    (hl : 10 * (N + 2) ≤ s ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j)) :
    P d t x y := by
  induction N using Nat.strong_induction_on generalizing I J d t x y s with
  | h N ih =>
    rw [Nat.even_iff] at hs
    have hdx : d x ≤ s := by omega
    have hty : t y ≤ s := by omega
    by_cases he : s = d x ∧ s = t y
    · have hi : I = ∅ := by
        by_contra h
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
        have := hI i hi
        omega
      have hj : J = ∅ := by
        by_contra h
        obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
        have := hJ j hj
        omega
      apply Pbase d t x y (fun i h => hd0 i h (by simp [hi])) (fun j h => ht0 j h (by simp [hj])) hd
      · omega
      · rw [Nat.even_iff]; omega
    by_cases hlow : (d x ≤ 8 ∨ t y ≤ 8) ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j)
    swap
    · rw [not_or] at hlow
      obtain ⟨h, ha⟩ := hlow
      have hb := hl.resolve_right ha
      rw [not_and_or] at ha
      rcases ha with ha | ha
      · push Not at ha
        obtain ⟨i, hi, hdi⟩ := ha
        let c := 2 - d i % 2
        have hix : i ≠ x := by rintro rfl; contradiction
        have hdi0 := hI i hi
        have hce : c = 2 - d i % 2 := rfl
        obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_low I d x i hi hx hd0 (d x - c)
        obtain ⟨ht1, ht2, ht3⟩ := clean_keep J t y hy ht0 (t y - (d i + c))
        refine (Prow d t i x y c hix hdi0 rfl (by omega) (by omega) ?_).2
        refine ih (#(I.erase i) + #J) (by omega) (I.erase i) J _ _ x y rfl
          (fun hh => hx (mem_of_mem_erase hh)) hy hd1 ht1 ?_ ?_ ?_ ?_ ?_
          (s - (d i + c)) ?_ ?_ ?_ (Or.inl (by omega))
        · intro a hm
          rw [hd2 a hm]
          exact hI _ (mem_of_mem_erase hm)
        · intro a hm
          rw [ht2 a hm]
          exact hJ _ hm
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      · push Not at ha
        obtain ⟨j, hj, htj⟩ := ha
        let c := 2 - t j % 2
        have hjy : j ≠ y := by rintro rfl; contradiction
        have htj0 := hJ j hj
        have hce : c = 2 - t j % 2 := rfl
        obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_low J t y j hj hy ht0 (t y - c)
        obtain ⟨hd1, hd2, hd3⟩ := clean_keep I d x hx hd0 (d x - (t j + c))
        refine (Pcol t d j y x c hjy htj0 rfl (by omega) (by omega) ?_).2
        refine ih (#(J.erase j) + #I) (by omega) I (J.erase j) _ _ x y (by omega)
          hx (fun hh => hy (mem_of_mem_erase hh)) hd1 ht1 ?_ ?_ ?_ ?_ ?_
          (s - (t j + c)) ?_ ?_ ?_ (Or.inl (by omega))
        · intro a hm
          rw [hd2 a hm]
          exact hI _ hm
        · intro a hm
          rw [ht2 a hm]
          exact hJ _ (mem_of_mem_erase hm)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
    have hpick : ∀ (z : ℕ), z ≤ 10 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) →
        (z = d x → z < s → ∃ i ∈ I, 7 ≤ d i) ∧
        (z = t y → z < s → ∃ j ∈ J, 7 ≤ t j) := by
      intro z hz
      constructor
      · rintro rfl' h
        apply pick_large I d (d x) _ (by omega)
        · exact hz.imp (by omega) And.left
        · exact hl.symm.imp And.left (by omega)
      · rintro rfl' h
        apply pick_large J t (t y) _ (by omega)
        · exact hz.imp (by omega) And.right
        · exact hl.symm.imp And.right (by omega)
    rcases le_total (d x) (t y) with hle | hle
    · have hdb : d x ≤ 8 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) :=
        hlow.imp_left (by omega)
      obtain ⟨i, hi, hdi⟩ := (hpick (d x) (hdb.imp_left (by omega))).1 rfl (by omega)
      have hix : x ≠ i := by rintro rfl; contradiction
      let c := 2 - d x % 2
      have hce : c = 2 - d x % 2 := rfl
      by_cases hf : d x + c < t y
      · obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - c)
        obtain ⟨ht1, ht2, ht3⟩ := clean_keep J t y hy ht0 (t y - (d x + c))
        refine (Prow d t x i y c hix hd rfl (by omega) hf ?_).1
        refine ih (#(I.erase i) + #J) (by omega) (I.erase i) J _ _ i y rfl
          (notMem_erase _ _) hy hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (d x + c)) ?_ ?_ ?_ ?_
        · intro a hm
          rw [hd2 a hm]
          exact hI _ (mem_of_mem_erase hm)
        · intro a hm
          rw [ht2 a hm]
          exact hJ _ hm
        case refine_9 =>
          by_cases hb : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
          · exact Or.inr ⟨fun a hm => (hd2 a hm).symm ▸ hb.1 _ (mem_of_mem_erase hm),
              fun a hm => (ht2 a hm).symm ▸ hb.2 _ hm⟩
          · have := hl.resolve_right hb
            have := hdb.resolve_right hb
            exact Or.inl (by omega)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      have hts : t y < s := by
        by_contra h
        have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
        omega
      obtain ⟨j, hj, htj⟩ := (hpick (t y) (hdb.imp_left (by omega))).2 rfl hts
      have hjy : y ≠ j := by rintro rfl; contradiction
      apply Psq d t x i y j hix hjy (by omega) hle (by omega) hdi htj
      intro a b ha hb hab hev
      rw [Nat.even_iff] at hev
      obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - a)
      obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - b)
      refine ih (#(I.erase i) + #(J.erase j)) (by omega) (I.erase i) (J.erase j) _ _ i j rfl
        (notMem_erase _ _) (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (d x + a)) ?_ ?_ ?_ ?_
      · intro z hm
        rw [hd2 z hm]
        exact hI _ (mem_of_mem_erase hm)
      · intro z hm
        rw [ht2 z hm]
        exact hJ _ (mem_of_mem_erase hm)
      case refine_9 =>
        by_cases h : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
        · exact Or.inr ⟨fun z hm => (hd2 z hm).symm ▸ h.1 _ (mem_of_mem_erase hm),
            fun z hm => (ht2 z hm).symm ▸ h.2 _ (mem_of_mem_erase hm)⟩
        · have := hl.resolve_right h
          have := hdb.resolve_right h
          exact Or.inl (by omega)
      all_goals (simp only [update_self, Nat.even_iff]; omega)
    · have htb : t y ≤ 8 ∨ ((∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j) :=
        hlow.imp_left (by omega)
      obtain ⟨j, hj, htj⟩ := (hpick (t y) (htb.imp_left (by omega))).2 rfl (by omega)
      have hjy : y ≠ j := by rintro rfl; contradiction
      let c := 2 - t y % 2
      have hce : c = 2 - t y % 2 := rfl
      by_cases hf : t y + c < d x
      · obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - c)
        obtain ⟨hd1, hd2, hd3⟩ := clean_keep I d x hx hd0 (d x - (t y + c))
        refine (Pcol t d y j x c hjy ht rfl (by omega) hf ?_).1
        refine ih (#(J.erase j) + #I) (by omega) I (J.erase j) _ _ x j (by omega)
          hx (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (t y + c)) ?_ ?_ ?_ ?_
        · intro a hm
          rw [hd2 a hm]
          exact hI _ hm
        · intro a hm
          rw [ht2 a hm]
          exact hJ _ (mem_of_mem_erase hm)
        case refine_9 =>
          by_cases hb : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
          · exact Or.inr ⟨fun a hm => (hd2 a hm).symm ▸ hb.1 _ hm,
              fun a hm => (ht2 a hm).symm ▸ hb.2 _ (mem_of_mem_erase hm)⟩
          · have := hl.resolve_right hb
            have := htb.resolve_right hb
            exact Or.inl (by omega)
        all_goals (simp only [update_self, Nat.even_iff]; omega)
      have hds : d x < s := by
        by_contra h
        have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
        omega
      obtain ⟨i, hi, hdi⟩ := (hpick (d x) (htb.imp_left (by omega))).1 rfl hds
      have hix : x ≠ i := by rintro rfl; contradiction
      apply PsqT t d y j x i hjy hix (by omega) hle (by omega) htj hdi
      intro a b ha hb hab hev
      rw [Nat.even_iff] at hev
      obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - a)
      obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - b)
      refine ih (#(J.erase j) + #(I.erase i)) (by omega) (I.erase i) (J.erase j) _ _ i j (by omega)
        (notMem_erase _ _) (notMem_erase _ _) hd1 ht1 ?_ ?_ ?_ ?_ ?_ (s - (t y + a)) ?_ ?_ ?_ ?_
      · intro z hm
        rw [hd2 z hm]
        exact hI _ (mem_of_mem_erase hm)
      · intro z hm
        rw [ht2 z hm]
        exact hJ _ (mem_of_mem_erase hm)
      case refine_9 =>
        by_cases h : (∀ i ∈ I, 7 ≤ d i) ∧ ∀ j ∈ J, 7 ≤ t j
        · exact Or.inr ⟨fun z hm => (hd2 z hm).symm ▸ h.1 _ (mem_of_mem_erase hm),
            fun z hm => (ht2 z hm).symm ▸ h.2 _ (mem_of_mem_erase hm)⟩
        · have := hl.resolve_right h
          have := htb.resolve_right h
          exact Or.inl (by omega)
      all_goals (simp only [update_self, Nat.even_iff]; omega)

end

/-!
Q records a list with prescribed degrees covering a specified set of cells.
P asks only for coverage of one marked cell. The abstract extension rule
adds k identical rectangles at a corner, allowing either new labels or
endpoints in the same link. Q need only retain the incidences requested
by subsequent steps.
-/
section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function
variable (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S')
include root add

theorem start_map (Qstart : ∀ (x : V) (y : F),
      Q (fun i => if i = x then 2 else 0) (fun j => if j = y then 2 else 0)
        (fun i j => i = x ∧ j = y)) (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hd : ∀ i, i ≠ x → d i = 0) (ht : ∀ j, j ≠ y → t j = 0)
    (hpos : 0 < d x) (he : d x = t y) (hv : Even (d x)) : P d t x y := by
  obtain ⟨k, hk⟩ := hv
  let S := fun (i : V) (j : F) => i = x ∧ j = y
  have hs : S x y := ⟨rfl,rfl⟩
  have h := add x x y y (k-1) (Qstart x y) hs (.inr hs) (.inr hs) (.inl rfl)
    S (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨S, ?_, hs⟩
  convert h using 1
  · funext i
    by_cases hi : i = x
    · simp [hi]; omega
    · simp [hi, hd i hi]
  · funext j
    by_cases hj : j = y
    · simp [hj]; omega
    · simp [hj, ht j hj]

theorem attach_row : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (update (update d x 0) u (d u - c)) (update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y := by
  intro d t x u y c hxu hx hc hu hy prev
  obtain ⟨S, h, hS⟩ := (root _ _ _ _).mp prev
  let B := fun i j => (i = u ∨ i = x) ∧ j = y
  have hB : B x y := ⟨.inr rfl,rfl⟩
  have h1 := add u x y y c h hS (.inl (by simp [hxu])) (.inr hS) (.inr (.inl rfl))
    B (fun i j hij => .inr ⟨by omega, hij.1, .inl hij.2⟩)
  let k := (d x - c) / 2
  have hk : c + k + k = d x := by unfold k; omega
  have h2 := add x x y y k h1 hB (.inr hB) (.inr hB) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h3 : Q d t B := by
    convert h2 using 1
    · funext i
      by_cases hi : i = x
      · simp [hi,hxu]; omega
      by_cases hi' : i = u
      · simp [hi',Ne.symm hxu]; omega
      simp [hi,hi']
    · funext j
      by_cases hj : j = y
      · simp [hj]; omega
      simp [hj]
  exact ⟨(root _ _ _ _).mpr ⟨B,h3,hB⟩, (root _ _ _ _).mpr ⟨B,h3,⟨.inl rfl,rfl⟩⟩⟩

/-- Put two copies of the full rectangle at a new pair of labels. The four
remaining operations occur at already occupied cells. -/
theorem attach_square : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (update (update d x 0) u (d u - a)) (update (update t y 0) w (t w - b)) u w) →
      P d t x y := by
  intro d t x u y w hxu hyw hx hle hgap hu hw prev
  let p := d x % 2
  let q := t y % 2
  let r := t y / 2 - d x / 2
  let k := d x / 2 - 1
  let a := 2 + p + q + q + r + r
  let b := 2 + p + p + q
  have hh : a ≤ 5 ∧ b ≤ 5 ∧ d x + a = t y + b ∧ Even (d x + a) ∧
      d x = 2 + p + k + k ∧ t y = 2 + q + r + r + k + k := by
    rw [Nat.even_iff]
    unfold a b p q r k
    omega
  obtain ⟨ha,hb,hab,hev,hk,hr⟩ := hh
  obtain ⟨S,h,hS⟩ := (root _ _ _ _).mp (prev a b ha hb hab hev)
  let B := fun i j => (i = u ∨ i = x) ∧ (j = w ∨ j = y)
  have h1 := add u x w y 2 h hS (.inl (by simp [hxu])) (.inl (by simp [hyw]))
    (.inr (.inr (by decide))) B (fun _ _ a => .inr ⟨by decide, a⟩)
  have huw : B u w := ⟨.inl rfl,.inl rfl⟩
  have hxw : B x w := ⟨.inr rfl,.inl rfl⟩
  have huy : B u y := ⟨.inl rfl,.inr rfl⟩
  have hxy : B x y := ⟨.inr rfl,.inr rfl⟩
  have h2 := add u x w w p h1 huw (.inr hxw) (.inr huw) (.inr (.inl rfl))
    B (fun _ _ a => .inl a)
  have h3 := add u u w y q h2 huw (.inr huw) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h4 := add u u y y r h3 huy (.inr huy) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h5 := add x x y y k h4 hxy (.inr hxy) (.inr hxy) (.inl rfl)
    B (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨B,?_,hxy⟩
  convert h5 using 1
  · funext i
    by_cases hi : i = x
    · simp [hi,hxu]; omega
    by_cases hi' : i = u
    · simp [hi',Ne.symm hxu]; unfold a at *; omega
    simp [hi,hi']
  · funext j
    by_cases hj : j = y
    · simp [hj,hyw]; omega
    by_cases hj' : j = w
    · simp [hj',Ne.symm hyw]; unfold b at *; omega
    simp [hj,hj']

theorem attach_duals : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (update d x (d x - (t y + c))) (update (update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w := by
  apply attach_row (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S,h,g⟩ => ⟨fun i j => S j i,h,g⟩, fun ⟨S,h,g⟩ => ⟨fun i j => S j i,h,g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1,a.2.2,a.2.1⟩

theorem attach_dual_square : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (update (update d x 0) u (d u - b)) (update (update t y 0) w (t w - a)) u w) →
      P d t x y := by
  apply attach_square (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S,h,g⟩ => ⟨fun i j => S j i,h,g⟩, fun ⟨S,h,g⟩ => ⟨fun i j => S j i,h,g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1,a.2.2,a.2.1⟩

end

/-! ## Verification of the local extension rule -/
section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
open Function

omit [DecidableEq F] in
theorem link_insert (C : V → F → Prop) (d : V → ℕ) (u x : V) (w y : F)
    (hpos : ∀ i j, C i j → 0 < d i) (hs : C u w) (hx : d x = 0 ∨ C x w)
    (z : V → F → Bool)
    (ho : ∀ i j l, C i j → C i l → z i j = z i l)
    (hn : ∀ i, i = u ∨ i = x → z i w = z i y) :
    ∀ i j l, (C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
      (C i l ∨ ((i = u ∨ i = x) ∧ (l = w ∨ l = y))) → z i j = z i l := by
  intro i j l h g
  by_cases hi : i = u ∨ i = x
  · have step (a) (ha : C i a ∨ ((i = u ∨ i = x) ∧ (a = w ∨ a = y))) : z i a = z i w := by
      rcases ha with ha | ⟨_, rfl | rfl⟩
      · apply ho i a w ha
        rcases hi with rfl | rfl
        · exact hs
        exact hx.resolve_left (Nat.ne_of_gt (hpos i a ha))
      · rfl
      · exact (hn i hi).symm
    exact (step j h).trans (step l g).symm
  exact ho _ _ _ (h.resolve_right (fun a => hi a.1)) (g.resolve_right (fun a => hi a.1))

omit [DecidableEq V] [DecidableEq F] in
theorem global_insert (C : V → F → Prop) (u x : V) (w y : F)
    (hs : C u w) (z : V → F → Bool)
    (ho : ∀ i j a b, C i j → C a b → z i j = z a b)
    (hn : ∀ i j, (i = u ∨ i = x) → (j = w ∨ j = y) → z i j = z u w) :
    ∀ i j a b, (C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
      (C a b ∨ ((a = u ∨ a = x) ∧ (b = w ∨ b = y))) → z i j = z a b := by
  have step (i j) (h : C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y))) : z i j = z u w :=
    h.elim (fun g => ho i j u w g hs) (fun g => hn i j g.1 g.2)
  exact fun i j a b h g => (step i j h).trans (step a b g).symm

theorem load_pair (u x i : V) (k : ℕ) :
    k * ((if u = i then 1 else 0) + (if x = i then 1 else 0)) =
    (if i = u then k else 0) + (if i = x then k else 0) := by
  simp [mul_add, eq_comm]

theorem even_block (u x i : V) (w y j : F) (k : ℕ) (h : u = x ∨ w = y ∨ Even k) :
    Even (k * (((if u = i then 1 else 0) + (if x = i then 1 else 0)) *
      ((if w = j then 1 else 0) + (if y = j then 1 else 0)))) := by
  have twice (n : ℕ) : Even (n+n) := ⟨n,rfl⟩
  rcases h with rfl | rfl | h
  · exact Even.mul_left ((twice _).mul_right _) _
  · exact Even.mul_left ((twice _).mul_left _) _
  exact h.mul_right _

variable
    (A : (Bool → V) → V → ℕ) (B : (Bool → F) → F → ℕ)
    (hA : ∀ a i, A a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (hB : ∀ a i, B a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (Qok : ∀ d t S, Q d t S ↔ ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i j, S i j → C i j) ∧ (∀ i j, C i j → 0 < d i ∧ 0 < t j) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      (∃ r ∈ L, r.1 false = r.1 true ∧ r.2 false = r.2 true))
include hA hB Qok

theorem one_block : ∀ (x : V) (y : F),
      Q (fun i => if i = x then 2 else 0) (fun j => if j = y then 2 else 0)
        (fun i j => i = x ∧ j = y) := by
  intro x y
  let R : (Bool → V) × (Bool → F) := (fun _ => x, fun _ => y)
  refine (Qok _ _ _).mpr ⟨[R], fun i j => i = x ∧ j = y,
    fun _ _ a => a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, R, by simp, rfl,rfl⟩
  · rintro i j ⟨rfl,rfl⟩; simp
  · intro i; by_cases h : i = x <;> simp [R,hA,h,Ne.symm]
  · intro j; by_cases h : j = y <;> simp [R,hB,h,Ne.symm]
  · intro i j
    simp [R,hA,hB]
  · intro r h b c
    simp only [List.mem_singleton] at h
    exact h.symm ▸ (show R.1 b = x ∧ R.2 c = y from ⟨rfl,rfl⟩)
  · rintro z hz i j l ⟨_,rfl⟩ ⟨_,e⟩; rw [e]
  · rintro z hz j i l ⟨rfl,_⟩ ⟨e,_⟩; rw [e]
  · rintro z hz i j a b ⟨rfl,rfl⟩ ⟨e,f⟩; rw [e,f]

theorem extend_blocks : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S' := by
  intro d t S u x w y k h hs hx hy he S' hS
  obtain ⟨L,C,sc,hp,hd,ht,hpar,hsup,hv,hf,hg,r,hr,h1,h2⟩ := (Qok _ _ _).mp h
  apply (Qok _ _ _).mpr
  by_cases hk : k = 0
  · subst k
    simp only [ite_self,add_zero]
    exact ⟨L,C,fun i j a => sc i j ((hS i j a).resolve_right (by simp)),hp,hd,ht,hpar,
      hsup,hv,hf,hg,r,hr,h1,h2⟩
  let R : (Bool → V) × (Bool → F) :=
    (fun b => if b then x else u, fun b => if b then y else w)
  let M := L ++ List.replicate k R
  have old (a) (ha : a ∈ L) : a ∈ M := List.mem_append_left _ ha
  have new : R ∈ M := by simp [M,hk]
  have hcw := sc _ _ hs
  refine ⟨M,fun i j => C i j ∨ ((i = u ∨ i = x) ∧ (j = w ∨ j = y)),
    fun i j a => (hS i j a).imp (sc i j) And.right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    r, old _ hr,h1,h2⟩
  · intro i j hc
    rcases hc with hc | ⟨hix,hjy⟩
    · obtain ⟨hi,hj⟩ := hp _ _ hc
      constructor <;> omega
    · constructor
      · rcases hix with rfl | rfl <;> simp <;> omega
      · rcases hjy with rfl | rfl <;> simp <;> omega
  · intro i
    simp only [M, List.map_append,List.sum_append,hd,List.map_replicate,List.sum_replicate,
      smul_eq_mul]
    simp only [hA, R, Bool.false_eq_true, if_false, if_true, load_pair, add_assoc]
  · intro j
    simp only [M, List.map_append,List.sum_append,ht,List.map_replicate,List.sum_replicate,
      smul_eq_mul]
    simp only [hB, R, Bool.false_eq_true, if_false, if_true, load_pair, add_assoc]
  · intro i j
    simp only [M, List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,smul_eq_mul]
    apply (hpar i j).add
    rw [hA,hB]
    exact even_block u x i w y j k he
  · intro a ha b c
    rcases List.mem_append.mp ha with ho | hn
    · exact .inl (hsup _ ho b c)
    · have hR := (List.mem_replicate.mp hn).2
      subst a
      right
      cases b <;> cases c <;> simp [R]
  · intro z hz
    apply link_insert C d u x w y (fun i j g => (hp i j g).1) hcw (hx.imp_right (sc _ _))
      z (hv z (fun a ha => hz a (old a ha)))
    rintro i (rfl | rfl)
    · exact hz R new false
    · exact hz R new true
  · intro z hz j i l hi hl
    have hflip := link_insert (fun j i => C i j) t w y u x (fun a b g => (hp b a g).2)
      hcw (hy.imp_right (sc _ _)) (fun a b => z b a) (hf z (fun a ha => hz a (old a ha)))
    apply hflip _ j i l (hi.imp_right And.symm) (hl.imp_right And.symm)
    rintro a (rfl | rfl)
    · exact hz R new false
    · exact hz R new true
  · intro z hz
    apply global_insert C u x w y hcw z (hg z (fun a ha => hz a (old a ha)))
    rintro i j (rfl | rfl) (rfl | rfl)
    · exact hz R new false false
    · exact hz R new false true
    · exact hz R new true false
    · exact hz R new true true

end

/-! ## From rectangle lists to R3 -/

section
open OMA.S_arxiv_2008_00573

theorem test_of_cell {X V F : Type} (v : X → V) (f : X → F)
    (u : X → Bool) (h : ∀ x y, (v x,f x) = (v y,f y) → u x = u y) :
    ∃ z : V → F → Bool, ∀ x, z (v x) (f x) = u x := by
  classical
  refine ⟨fun i j => decide (∃ a, (v a,f a) = (i,j) ∧ u a = true), ?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨a,h₁,h₂⟩ => (h a x h₁).symm.trans h₂, fun g => ⟨x,rfl,g⟩⟩

theorem list_tally {X : Type} (L : List X) (h : X → ℕ) :
    (L.map h).sum = ∑ i, h (L.get i) := by
  have h1 := congrArg (fun a : List X => (a.map h).sum) (List.ofFn_get L).symm
  exact h1.trans (by rw [List.map_ofFn, List.sum_ofFn]; rfl)

theorem count_equiv {X Y : Type} [Fintype X] [Fintype Y] (E : X ≃ Y)
    (p : Y → Prop) [DecidablePred p] :
    #{x | p x} = ∑ a, if p (E a) then 1 else 0 := by
  rw [card_filter]
  exact (E.sum_comp fun a => if p a then (1 : ℕ) else 0).symm

theorem degree_count {X Y : Type} [Fintype X] [Fintype Y] (E : X ≃ Y)
    (p : Y → Prop) [DecidablePred p] :
    {x | p x}.ncard = ∑ a, if p (E a) then 1 else 0 := by
  rw [← count_equiv E p, ← Set.ncard_coe_finset]
  congr 1
  ext
  simp

theorem cell_count {V F : Type} [DecidableEq V] [DecidableEq F] (a : Bool → V)
    (b : Bool → F) (i : V) (j : F) :
    (∑ s : Bool, ∑ t : Bool, if (a s, b t) = (i,j) then 1 else 0 : ℕ) =
    ((if a false = i then 1 else 0) + (if a true = i then 1 else 0)) *
    ((if b false = j then 1 else 0) + (if b true = j then 1 else 0)) := by
  simp only [Fintype.sum_bool, Prod.mk.injEq]
  by_cases h : a false = i <;> by_cases g : a true = i <;>
    by_cases l : b false = j <;> by_cases r : b true = j <;> simp [h,g,l,r]

theorem diagonal_test (e n m : ℕ) (L : List ((Bool → Fin n) × (Bool → Fin m)))
    (h : ∃ r ∈ L, r.1 false = r.1 true ∧ r.2 false = r.2 true) :
    let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      Even (n + m + e) → ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  classical
  intro X g _
  obtain ⟨r,hr,hv,hf⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  let a : X := (i,false,false)
  let z : X := (i,true,true)
  have he : g a = g z := Prod.ext hv hf
  let b := Equiv.swap a z
  have hb : b a = z := Equiv.swap_apply_left _ _
  have hz : b z = a := Equiv.swap_apply_right _ _
  refine ⟨b, Equiv.swap_apply_self _ _, ?_, ?_⟩
  · intro x
    by_cases h : x = a
    · rw [h,hb,he]
    by_cases k : x = z
    · rw [k,hz,he]
    rw [show b x = x from Equiv.swap_apply_of_ne_of_ne h k]
  · rintro ⟨s,sp,sq,sb⟩
    have hh := sb a (by rw [hb]; intro ha; have e : true = false := congrArg (fun l : X => l.2.1) ha; contradiction)
    rw [hb] at hh
    have ht : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
    exact hh (ht _ _ _ (sp i true false) (sq i false false))

theorem list_bridge (e n m : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e)
    (A : (Bool → Fin n) → (Fin n) → ℕ) (B : (Bool → Fin m) → (Fin m) → ℕ)
    (hA : ∀ a i, A a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (hB : ∀ a i, B a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (input : ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      Even (n + m + e) → ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a) :
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        (Even (n + m + e) → ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x) := by
  classical
  obtain ⟨L,C,hd,ht,hpar,hc,hv,hf,hg,ho⟩ := input
  have le : L.length = e := by
    have hs : (∑ i, d i) = ∑ _k : Fin L.length, (2 : ℕ) := by
      simp_rw [← hd, list_tally]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp [hA,sum_add_distrib]
    simp at hs
    omega
  let X := Fin L.length × Bool × Bool
  let E : X ≃ Flag e := Fintype.equivOfCardEq (by
    simp [OMA.S_arxiv_2008_00573.Flag,X,le]; ring)
  let p : Flag e → Flag e := fun a => E ((E.symm a).1,(E.symm a).2.1, !(E.symm a).2.2)
  let q : Flag e → Flag e := fun a => E ((E.symm a).1,!(E.symm a).2.1,(E.symm a).2.2)
  let v : Flag e → Fin n := fun a => (L.get (E.symm a).1).1 (E.symm a).2.1
  let f : Flag e → Fin m := fun a => (L.get (E.symm a).1).2 (E.symm a).2.2
  have vp (a) : v (p a) = v a := by simp [p,v]
  have fq (a) : f (q a) = f a := by simp [q,f]
  have cov (a) : C (v a) (f a) := hc _ (L.get_mem _) _ _
  refine ⟨p,q,v,f,?_,?_,?_,?_,?_,?_,vp,fq,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a; simp [p]
  · intro a; simp [q]
  · intro a h
    have k := congrArg (fun z => (E.symm z).2.2) h
    simp [p] at k
  · intro a h
    have k := congrArg (fun z => (E.symm z).2.1) h
    simp [q] at k
  · intro a; simp [p,q]
  · intro a h
    have k := congrArg (fun z => (E.symm z).2.1) h
    simp [p,q] at k
  · intro i
    rw [degree_count E (fun a => v a = i), ← hd, list_tally, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [v, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, hA]
    omega
  · intro j
    rw [degree_count E (fun a => f a = j), ← ht, list_tally, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [f, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, hB]
    omega
  · intro a
    rw [count_equiv E,Fintype.sum_prod_type]
    convert hpar (v a) (f a) using 1
    rw [list_tally]
    apply sum_congr rfl
    intro k _
    rw [hA,hB,Fintype.sum_prod_type]
    simp only [v,f,Equiv.symm_apply_apply]
    exact cell_count _ _ _ _
  · intro u hu hh a b h
    obtain ⟨z,hz⟩ := test_of_cell v f u hh
    rw [← hz a, ← hz b]
    have g : ∀ r ∈ L, ∀ c, z (r.1 c) (r.2 false) = z (r.1 c) (r.2 true) := by
      intro r hr c
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
      have hh' := (hz (p (E (k,c,true)))).trans ((hu _).trans (hz _).symm)
      simpa [p,v,f] using hh'
    have ha := cov a
    rw [h] at ha ⊢
    exact hv z g _ _ _ ha (cov b)
  · intro u hu hh a b h
    obtain ⟨z,hz⟩ := test_of_cell v f u hh
    rw [← hz a, ← hz b]
    have g : ∀ r ∈ L, ∀ c, z (r.1 false) (r.2 c) = z (r.1 true) (r.2 c) := by
      intro r hr c
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
      have hh' := (hz (q (E (k,true,c)))).trans ((hu _).trans (hz _).symm)
      simpa [q,v,f] using hh'
    have ha := cov a
    rw [h] at ha ⊢
    exact hf z g _ _ _ ha (cov b)
  · intro u h₁ h₂ a b
    obtain ⟨z,hz⟩ := test_of_cell v f u (fun i j h => h₁ i j (congrArg Prod.fst h))
    rw [← hz a, ← hz b]
    refine hg z ?_ _ _ _ _ (cov a) (cov b)
    intro r hr i j
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    have hh := (hz (E (k,i,j))).trans (((h₁ _ (E (k,i,false)) (by simp [v])).trans
      (h₂ _ (E (k,false,false)) (by simp [f]))).trans (hz _).symm)
    simpa [v,f] using hh
  · intro hev
    obtain ⟨b,hi,hg',hb⟩ := ho hev
    refine ⟨fun a => E (b (E.symm a)), ?_, ?_, ?_⟩
    · intro a; simp [hi _]
    · intro a
      simp only [v,f,Equiv.symm_apply_apply]
      exact hg' _
    · rintro ⟨s,sp,sq,sb⟩
      apply hb
      refine ⟨fun x => s (E x), ?_, ?_, ?_⟩
      · intro i j k; simpa [p] using sp (E (i,j,k))
      · intro i j k; simpa [q] using sq (E (i,j,k))
      · intro a ha
        simpa using sb (E a) (by simp [ha])

end

theorem select_marks (e n m : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hn : 0 < n) (hm : 0 < m) (sd : ∑ i, d i = 2*e) (st : ∑ j, t j = 2*e)
    (h : 5 * (n+m) ≤ e ∨ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)) :
    ∃ x y, 4 ≤ d x + t y ∧
      (10 * (n + m) ≤ 2 * e ∨ ((∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)) := by
  rcases h with h | ⟨x,y,hx,hi,hj⟩
  · have hi : ∃ i, 2 ≤ d i := by
      by_contra! g
      have hu := sum_le_card_nsmul univ (fun i => d i) 1 (fun i _ => by have := g i; omega)
      simp only [card_univ, Fintype.card_fin,smul_eq_mul] at hu
      omega
    have hj : ∃ j, 2 ≤ t j := by
      by_contra! g
      have hu := sum_le_card_nsmul univ (fun j => t j) 1 (fun j _ => by have := g j; omega)
      simp only [card_univ, Fintype.card_fin,smul_eq_mul] at hu
      omega
    obtain ⟨x,hx⟩ := hi
    obtain ⟨y,hy⟩ := hj
    exact ⟨x,y,by omega,.inl (by omega)⟩
  exact ⟨x,y,hx,.inr ⟨hi,hj⟩⟩

theorem large_list (e n m : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hn : 0 < n) (hm : 0 < m) (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j)
    (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (h : 5 * (n+m) ≤ e ∨ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j))
    (A : (Bool → Fin n) → (Fin n) → ℕ) (B : (Bool → Fin m) → (Fin m) → ℕ)
    (hA : ∀ a i, A a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
    (hB : ∀ a i, B a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0)) :
    ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      Even (n + m + e) → ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let Q := fun (d : Fin n → ℕ) (t : Fin m → ℕ) (S : Fin n → Fin m → Prop) =>
    ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : (Fin n) → (Fin m) → Prop),
      (∀ i j, S i j → C i j) ∧ (∀ i j, C i j → 0 < d i ∧ 0 < t j) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      (∃ r ∈ L, r.1 false = r.1 true ∧ r.2 false = r.2 true)
  let P := fun d t x y => ∃ S, Q d t S ∧ S x y
  have add := @extend_blocks (Fin n) (Fin m) _ _ A B hA hB Q (fun _ _ _ => Iff.rfl)
  have seed := one_block A B hA hB Q (fun _ _ _ => Iff.rfl)
  have root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y := fun _ _ _ _ => Iff.rfl
  obtain ⟨x,y,hr,hb⟩ := select_marks e n m d t hn hm sd st h
  have hi := card_erase_add_one (mem_univ x)
  have hj := card_erase_add_one (mem_univ y)
  simp only [card_univ,Fintype.card_fin] at hi hj
  have result : P d t x y := by
    refine budget_induction P (start_map P Q root @add seed) (attach_row P Q root @add)
      (attach_duals P Q root @add) (attach_square P Q root @add) (attach_dual_square P Q root @add)
      _ (univ.erase x) (univ.erase y) d t x y rfl (notMem_erase _ _) (notMem_erase _ _)
      (fun i h g => (g (mem_erase.mpr ⟨h,mem_univ _⟩)).elim)
      (fun j h g => (g (mem_erase.mpr ⟨h,mem_univ _⟩)).elim)
      (fun i _ => hd i) (fun j _ => ht j) (hd x) (ht y) (by omega)
      (2 * e) ?_ ?_ (even_two_mul _) ?_
    · rw [add_sum_erase _ _ (mem_univ x), sd]
    · rw [add_sum_erase _ _ (mem_univ y), st]
    · rcases hb with g|⟨g,k⟩
      · exact .inl (by omega)
      exact .inr ⟨fun i a => g i (mem_erase.mp a).1, fun j a => k j (mem_erase.mp a).1⟩
  obtain ⟨S,⟨L,C,_,_,hd,ht,he,hc,hv,hf,hg,hD⟩,_⟩ := result
  exact ⟨L,C,hd,ht,he,hc,hv,hf,hg,diagonal_test e n m L hD⟩

def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
    ¬ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j) →
    let A := fun (a : Bool → Fin n) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → Fin m) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      Even (n + m + e) → ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a

def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → e < 5 * (n + m) →
    ¬ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j) →
    let A := fun (a : Bool → Fin n) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → Fin m) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → Fin n) × (Bool → Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      Even (n + m + e) → ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a

theorem ordered_lists (h₁ : H1) (h₂ : H2) (e n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hnm : n ≤ m) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j)
    (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e) (h : n + m ≤ e) :
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        (Even (n + m + e) → ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x) := by
  let A := fun (a : Bool → Fin n) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let B := fun (a : Bool → Fin m) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  refine list_bridge e n m d t sd A B (fun _ _ => rfl) (fun _ _ => rfl) ?_
  by_cases hi : 5 * (n+m) ≤ e ∨ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)
  · exact large_list e n m d t hn hm hd ht sd st hi A B (fun _ _ => rfl) (fun _ _ => rfl)
  rw [not_or] at hi
  rcases h.eq_or_lt with he|he
  · exact h₁ e n m hn hm hnm d t hd ht sd st he hi.2
  exact h₂ e n m hn hm hnm d t hd ht sd st he (lt_of_not_ge hi.1) hi.2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573.main := by
  intro h₁ h₂ e n m hn hm d t hd ht sd st h
  apply assemble hd ht
  rcases le_total n m with hnm|hmn
  · exact ordered_lists h₁ h₂ e n m hn hm hnm d t hd ht sd st h
  obtain ⟨p,q,v,f,hp,hq,fp,fq,c,r,vp,fq',dv,tf,ev,lv,lf,g,ob⟩ :=
    ordered_lists h₁ h₂ e m n hm hn hmn t d ht hd st sd (by omega)
  refine ⟨q,p,f,v,hq,hp,fq,fp,fun x => (c x).symm,?_,fq',vp,tf,dv,?_,?_,?_,?_,?_⟩
  · intro x
    rw [← c x]
    exact r x
  · intro a
    have eq : (univ.filter fun x => (f x,v x) = (f a,v a)) =
        (univ.filter fun x => (v x,f x) = (v a,f a)) := by
      ext x
      simp only [mem_filter, Prod.mk.injEq, and_comm]
    rw [eq]
    exact ev a
  · intro u hu he
    exact lf u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · intro u hu he
    exact lv u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · exact fun u hf hv => g u hv hf
  · intro hev
    obtain ⟨b,hb,labels,odd⟩ := ob (by rwa [Nat.add_comm m n])
    refine ⟨b,hb,fun x => congrArg Prod.swap (labels x),?_⟩
    rintro ⟨s,sq,sp,sb⟩
    exact odd ⟨s,sp,sq,sb⟩

end OMA.R_arxiv_2008_00573_R4
