import OMAStatements.S_arxiv_2008_00573_c2

-- Reduction arxiv-2008.00573-c2.R1 of On the degree sequences of dual graphs on surfaces
-- Credit: @doncan-orozco
-- Source: the lemmas up to `reachable_by_tests` and `orbit_label` (pairing flags inside each
-- vertex-face class so that every link becomes one cycle) are taken from
-- reductions/arxiv-2008.00573.R3.lean, credit @Cameron-Lyons.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction to Euler characteristic zero and to a bounded family below zero

A *design* lists for each edge `k` its two ends `V k false`, `V k true` and its two sides
`F k false`, `F k true`. It has degrees `d`, `t` when every label occurs that often, and it
comes from a map (`design_map`, no rotation system is needed) when every vertex-face pair
occurs an even number of times, the faces around each vertex and the vertices around each
face are linked, and the whole is connected. The three Boolean tests say this.

`H1` and `H2` ask for designs in which a chosen vertex `x` and a chosen face `y` meet.

* `H1`: Euler characteristic zero, `x` and `y` of degree at least two and not both two, and no
  pendant edge or digon that could be removed at the corner `(x, y)`.
* `H2`: negative Euler characteristic, only for `x`, `y` of small degree, and only when all
  degrees are at most ten or one side has all its degrees at most three.

Everything else is proved here. Two designs that share one corner, and nothing else, can be
glued there, and the degrees add (`glue_designs`). So a small design with a corner reduces a
degree pair to a smaller one that needs only one prescribed corner (`step_ind`). The
statement with a prescribed corner is therefore strong enough for an induction on the number
of edges. The corner must not have degrees `(1, 1)`, `(1, 2)`, `(1, 3)` or their duals, which
can fail. The 36 small designs used are the lemmas `pc_…`, the choice between them is made in
`case_two`, `case_three` and `case_cubic`.

Both hypotheses are special cases of the statement with a corner. An exhaustive enumeration
of maps confirmed that statement for all degree pairs with characteristic at most zero up to
seven edges, and with characteristic zero up to eight edges. That is evidence, not a proof.
-/

namespace OMA.R_arxiv_2008_00573_c2_R1

open OMA.S_arxiv_2008_00573_c2 Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m = e →
    2 ≤ d x → 2 ≤ t y → ¬ (d x = 2 ∧ t y = 2) →
    ¬ (∃ i, i ≠ x ∧ d i = 1 ∧ 3 ≤ d x ∧ 4 ≤ t y) →
    ¬ (∃ j, j ≠ y ∧ t j = 1 ∧ 4 ≤ d x ∧ 3 ≤ t y) →
    ¬ (∃ i j, i ≠ x ∧ j ≠ y ∧ d i = 2 ∧ t j = 2 ∧ 4 ≤ d x ∧ 4 ≤ t y) →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y →
    ((∀ i, d i ≤ 3) ∨ t y ≤ 5 ∧ ((∀ i, d i ≤ 10) ∧ (∀ j, t j ≤ 10) ∨ ∀ j, t j ≤ 3)) →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y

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
      (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) :
    ∃ M : FlagMap e, HasDegrees M d t := by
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
  refine ⟨M,v,f,?_,?_,hd,ht⟩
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

end

section

variable {e n m : ℕ}

theorem fiber_count (φ : Flag e ≃ Fin e × Bool × Bool) (P : Fin e × Bool × Bool → Prop)
    [DecidablePred P] : {x | P (φ x)}.ncard = (univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  have : (↑(univ.filter P) : Set (Fin e × Bool × Bool)) = φ '' {x | P (φ x)} := by
    ext y
    constructor
    · intro hy
      refine ⟨φ.symm y, ?_, by simp⟩
      simpa using hy
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [this, Set.ncard_image_of_injective _ φ.injective]

/-- A finite incidence design gives a flag map with the same degrees. -/
theorem design_map {d : Fin n → ℕ} {t : Fin m → ℕ}
    (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m)
    (hd : ∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i)
    (ht : ∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j)
    (hev : ∀ i j, Even (univ.filter fun x : Fin e × Bool × Bool =>
      V x.1 x.2.1 = i ∧ F x.1 x.2.2 = j).card)
    (hV : ∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
      ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c'))
    (hF : ∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
      ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c'))
    (hG : ∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k x y, a (V k x) = b (F k y)) →
      ∀ k k', a (V k false) = a (V k' false)) :
    ∃ M : FlagMap e, HasDegrees M d t := by
  classical
  let φ : Flag e ≃ Fin e × Bool × Bool := Fintype.equivOfCardEq (by simp [OMA.S_arxiv_2008_00573_c2.Flag]; ring)
  let P : Fin e × Bool × Bool → Fin e × Bool × Bool := fun x => (x.1, x.2.1, !x.2.2)
  let Q : Fin e × Bool × Bool → Fin e × Bool × Bool := fun x => (x.1, !x.2.1, x.2.2)
  let p : Flag e → Flag e := fun x => φ.symm (P (φ x))
  let q : Flag e → Flag e := fun x => φ.symm (Q (φ x))
  let v : Flag e → Fin n := fun x => V (φ x).1 (φ x).2.1
  let f : Flag e → Fin m := fun x => F (φ x).1 (φ x).2.2
  have hp : Function.Involutive p := by intro x; simp [p, P]
  have hq : Function.Involutive q := by intro x; simp [q, Q]
  have fixP : ∀ y, P y ≠ y := by rintro ⟨k,a,b⟩; cases b <;> simp [P]
  have fixQ : ∀ y, Q y ≠ y := by rintro ⟨k,a,b⟩; cases a <;> simp [Q]
  have fixPQ : ∀ y, P (Q y) ≠ y := by rintro ⟨k,a,b⟩; cases a <;> simp [P, Q]
  have hpf : ∀ x, p x ≠ x := fun x h => fixP (φ x) (by
    have := congrArg φ h; simpa [p] using this)
  have hqf : ∀ x, q x ≠ x := fun x h => fixQ (φ x) (by
    have := congrArg φ h; simpa [q] using this)
  have hcomm : ∀ x, p (q x) = q (p x) := by intro x; simp [p, q, P, Q]
  have hfree : ∀ x, p (q x) ≠ x := fun x h => fixPQ (φ x) (by
    have := congrArg φ h; simpa [p, q] using this)
  have hvp : ∀ x, v (p x) = v x := by intro x; simp [v, p, P]
  have hfq : ∀ x, f (q x) = f x := by intro x; simp [f, q, Q]
  have hdeg : ∀ i, {x | v x = i}.ncard = 2 * d i := by
    intro i
    rw [fiber_count φ (fun y => V y.1 y.2.1 = i), ← hd i]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  have htdeg : ∀ j, {x | f x = j}.ncard = 2 * t j := by
    intro j
    rw [fiber_count φ (fun y => F y.1 y.2.2 = j), ← ht j]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  let L := fun x => (v x, f x)
  have he : ∀ a, Even (univ.filter fun x => L x = L a).card := by
    intro a
    have h := fiber_count φ (fun y => V y.1 y.2.1 = v a ∧ F y.1 y.2.2 = f a)
    have h2 : {x | V (φ x).1 (φ x).2.1 = v a ∧ F (φ x).1 (φ x).2.2 = f a}
        = ↑(univ.filter fun x => L x = L a) := by
      ext x; simp [L, v, f]
    rw [h2, Set.ncard_coe_finset] at h
    rw [h]; exact hev _ _
  obtain ⟨b,hb,hbf,hLb,_⟩ := complete_pairs L he id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨c,hc,hcf,hLc,_,hvp',hfq'⟩ := join_links L hp hpf hq hqf hb hbf hLb
  have hvc (x) : v (c x) = v x := congrArg Prod.fst (hLc x)
  have hfc (x) : f (c x) = f x := congrArg Prod.snd (hLc x)
  -- a test constant on incidence classes is a function of the incidence
  have desc : ∀ u : Flag e → Bool, (∀ a z, L a = L z → u a = u z) →
      ∃ g : Fin n → Fin m → Bool, ∀ x, u x = g (v x) (f x) := by
    intro u hu
    refine ⟨fun i j => decide (∃ x, v x = i ∧ f x = j ∧ u x = true), fun x => ?_⟩
    by_cases h : u x = true
    · rw [h]; symm; rw [decide_eq_true_eq]; exact ⟨x, rfl, rfl, h⟩
    · have h' : u x = false := by simpa using h
      rw [h']; symm; rw [decide_eq_false_iff_not]
      rintro ⟨y, h1, h2, h3⟩
      exact h ((hu x y (Prod.ext h1.symm h2.symm)).trans h3)
  have back : ∀ k a b, v (φ.symm (k,a,b)) = V k a ∧ f (φ.symm (k,a,b)) = F k b := by
    intro k a b; simp [v, f]
  apply realize_connected d t p q c hp hq hc hpf hqf hcf hcomm hfree v f hdeg htdeg
    hvp hvc hfq hfc
  · intro u hu hv x y hxy
    obtain ⟨g, hg⟩ := desc u (hvp' u hu hv)
    rw [hg, hg]
    refine hV g ?_ _ _ _ _ _ _ hxy
    intro k b
    have h := hu (φ.symm (k,b,true))
    rw [hg, hg, hvp] at h
    simpa [v, f, p, P] using h
  · intro u hu hv x y hxy
    obtain ⟨g, hg⟩ := desc u (hfq' u hu hv)
    rw [hg, hg]
    refine hF g ?_ _ _ _ _ _ _ hxy
    intro k c
    have h := hu (φ.symm (k,true,c))
    rw [hg, hg, hfq] at h
    simpa [v, f, q, Q] using h
  · intro u hu hw x y
    let A : Fin n → Bool := fun i => decide (∃ x, v x = i ∧ u x = true)
    let B : Fin m → Bool := fun i => decide (∃ x, f x = i ∧ u x = true)
    have hA : ∀ x, A (v x) = u x := by
      intro x
      by_cases h : u x = true
      · rw [h, decide_eq_true_eq]; exact ⟨x, rfl, h⟩
      · have h' : u x = false := by simpa using h
        rw [h', decide_eq_false_iff_not]
        rintro ⟨y, h1, h2⟩
        exact h ((hu x y h1.symm).trans h2)
    have hB : ∀ x, B (f x) = u x := by
      intro x
      by_cases h : u x = true
      · rw [h, decide_eq_true_eq]; exact ⟨x, rfl, h⟩
      · have h' : u x = false := by simpa using h
        rw [h', decide_eq_false_iff_not]
        rintro ⟨y, h1, h2⟩
        exact h ((hw x y h1.symm).trans h2)
    have hAB : ∀ k a b, A (V k a) = B (F k b) := by
      intro k a b
      have h1 := hA (φ.symm (k,a,b)); have h2 := hB (φ.symm (k,a,b))
      rw [(back k a b).1] at h1; rw [(back k a b).2] at h2
      rw [h1, h2]
    have h0 : ∀ x, u x = A (V (φ x).1 false) := by
      intro x
      rw [← hA x]
      exact (hAB _ _ true).trans (hAB _ false true).symm
    rw [h0 x, h0 y]
    exact hG A B hAB _ _

end

section

/-- Two designs that share one incident vertex-face pair, and no other label,
combine to a design; the degrees add. -/
theorem glue_designs {n m e e' p q : ℕ}
    (A : Fin e' → Bool → Fin (p + 1)) (B : Fin e' → Bool → Fin (q + 1))
    (φ : Fin (p + 1) → Fin n) (ψ : Fin (q + 1) → Fin m)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (ev : ∀ i j, Even (univ.filter fun x : Fin e' × Bool × Bool =>
      A x.1 x.2.1 = i ∧ B x.1 x.2.2 = j).card)
    (lv : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k b, g (A k b) (B k false) = g (A k b) (B k true)) →
      ∀ k b c k' b' c', A k b = A k' b' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lf : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k c, g (A k false) (B k c) = g (A k true) (B k c)) →
      ∀ k b c k' b' c', B k c = B k' c' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lc : ∀ (a : Fin (p + 1) → Bool) (b : Fin (q + 1) → Bool),
      (∀ k x y, a (A k x) = b (B k y)) → ∀ k k', a (A k false) = a (A k' false))
    (cor : ∃ k b c, A k b = 0 ∧ B k c = 0)
    (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m)
    (ev' : ∀ i j, Even (univ.filter fun x : Fin e × Bool × Bool =>
      V x.1 x.2.1 = i ∧ F x.1 x.2.2 = j).card)
    (lv' : ∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
      ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c'))
    (lf' : ∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
      ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c'))
    (lc' : ∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k x y, a (V k x) = b (F k y)) →
      ∀ k k', a (V k false) = a (V k' false))
    (cor' : ∃ k b c, V k b = φ 0 ∧ F k c = ψ 0)
    (dv : ∀ i k b, V k b = φ i → i = 0) (df : ∀ j k c, F k c = ψ j → j = 0) :
    ∃ (V' : Fin (e' + e) → Bool → Fin n) (F' : Fin (e' + e) → Bool → Fin m),
      (∀ k b, V' (Fin.castAdd e k) b = φ (A k b)) ∧ (∀ k b, V' (Fin.natAdd e' k) b = V k b) ∧
      (∀ k b, F' (Fin.castAdd e k) b = ψ (B k b)) ∧ (∀ k b, F' (Fin.natAdd e' k) b = F k b) ∧
      (∀ i j, Even (univ.filter fun x : Fin (e' + e) × Bool × Bool =>
        V' x.1 x.2.1 = i ∧ F' x.1 x.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V' k b) (F' k false) = g (V' k b) (F' k true)) →
        ∀ k b c k' b' c', V' k b = V' k' b' → g (V' k b) (F' k c) = g (V' k' b') (F' k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V' k false) (F' k c) = g (V' k true) (F' k c)) →
        ∀ k b c k' b' c', F' k c = F' k' c' → g (V' k b) (F' k c) = g (V' k' b') (F' k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k x y, a (V' k x) = b (F' k y)) →
        ∀ k k', a (V' k false) = a (V' k' false)) := by
  classical
  let V' : Fin (e' + e) → Bool → Fin n := fun k x =>
    Fin.addCases (motive := fun _ => Fin n) (fun k => φ (A k x)) (fun k => V k x) k
  let F' : Fin (e' + e) → Bool → Fin m := fun k x =>
    Fin.addCases (motive := fun _ => Fin m) (fun k => ψ (B k x)) (fun k => F k x) k
  have V1 : ∀ k b, V' (Fin.castAdd e k) b = φ (A k b) := by intro k x; simp [V']
  have V2 : ∀ k b, V' (Fin.natAdd e' k) b = V k b := by intro k x; simp [V']
  have F1 : ∀ k b, F' (Fin.castAdd e k) b = ψ (B k b) := by intro k x; simp [F']
  have F2 : ∀ k b, F' (Fin.natAdd e' k) b = F k b := by intro k x; simp [F']
  obtain ⟨k1, b1, c1, hA, hB⟩ := cor
  obtain ⟨k2, b2, c2, hV, hF⟩ := cor'
  refine ⟨V', F', V1, V2, F1, F2, ?_, ?_, ?_, ?_⟩
  · intro i j
    have e1 : (univ.filter fun x : Fin (e' + e) × Bool × Bool =>
        V' x.1 x.2.1 = i ∧ F' x.1 x.2.2 = j).card =
        (univ.filter fun x : Fin e' × Bool × Bool =>
          φ (A x.1 x.2.1) = i ∧ ψ (B x.1 x.2.2) = j).card +
        (univ.filter fun x : Fin e × Bool × Bool =>
          V x.1 x.2.1 = i ∧ F x.1 x.2.2 = j).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add,
        V1, V2, F1, F2]
    rw [e1]
    refine Even.add ?_ (ev' i j)
    by_cases h1 : ∃ i0, φ i0 = i
    · by_cases h2 : ∃ j0, ψ j0 = j
      · obtain ⟨i0, rfl⟩ := h1
        obtain ⟨j0, rfl⟩ := h2
        simpa only [hφ.eq_iff, hψ.eq_iff] using ev i0 j0
      · rw [Finset.filter_eq_empty_iff.mpr]
        · simp
        · rintro x - ⟨-, h⟩
          exact h2 ⟨_, h⟩
    · rw [Finset.filter_eq_empty_iff.mpr]
      · simp
      · rintro x - ⟨h, -⟩
        exact h1 ⟨_, h⟩
  · intro g hg
    have p1 := lv (fun i j => g (φ i) (ψ j)) (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lv' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', φ (A k b) = V k' b' →
        g (φ (A k b)) (ψ (B k c)) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : A k b = 0 := dv _ k' b' h.symm
      have q1 := p1 k b c k1 b1 c1 (h0.trans hA.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hV, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' (hφ h)
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro g hg
    have p1 := lf (fun i j => g (φ i) (ψ j)) (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lf' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', ψ (B k c) = F k' c' →
        g (φ (A k b)) (ψ (B k c)) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : B k c = 0 := df _ k' c' h.symm
      have q1 := p1 k b c k1 b1 c1 (h0.trans hB.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hF, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' (hψ h)
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro a b h
    have h1 : ∀ k x y, a (φ (A k x)) = b (ψ (B k y)) := fun k x y => by
      have := h (Fin.castAdd e k) x y; simpa only [V1, F1] using this
    have h2 : ∀ k x y, a (V k x) = b (F k y) := fun k x y => by
      have := h (Fin.natAdd e' k) x y; simpa only [V2, F2] using this
    have p1 := lc (fun i => a (φ i)) (fun j => b (ψ j)) h1
    have p2 := lc' a b h2
    have cross : ∀ k k', a (φ (A k false)) = a (V k' false) := by
      intro k k'
      have q1 : a (φ (A k1 false)) = a (φ 0) := by
        rw [h1 k1 false c1, ← h1 k1 b1 c1, hA]
      have q2 : a (V k2 false) = a (φ 0) := by
        rw [h2 k2 false c2, ← h2 k2 b2 c2, hV]
      exact (p1 k k1).trans (q1.trans (q2.symm.trans (p2 k2 k')))
    intro k k'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2]
    · exact p1 k k'
    · exact cross k k'
    · exact (cross k' k).symm
    · exact p2 k k'

end

section

variable (Des : ∀ (n m _e : ℕ), (Fin n → ℕ) → (Fin m → ℕ) → Fin n → Fin m → Prop)
  (hDes : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    Des n m e d t x y ↔ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y)

theorem push_at {n p : ℕ} (φ : Fin (p + 1) → Fin n) (hφ : Function.Injective φ)
    (w : Fin (p + 1) → ℕ) (i : Fin (p + 1)) : (∑ j, if φ j = φ i then w j else 0) = w i := by
  simp [hφ.eq_iff]

theorem push_off {n p : ℕ} (φ : Fin (p + 1) → Fin n)
    (w : Fin (p + 1) → ℕ) (v : Fin n) (h : ∀ i, φ i ≠ v) :
    (∑ j, if φ j = v then w j else 0) = 0 := by
  simp [h]

theorem push_le {n p : ℕ} (φ : Fin (p + 1) → Fin n) (hφ : Function.Injective φ)
    (w : Fin (p + 1) → ℕ) (d : Fin n → ℕ) (h : ∀ i, w i ≤ d (φ i)) (v : Fin n) :
    (∑ j, if φ j = v then w j else 0) ≤ d v := by
  by_cases hv : ∃ i, φ i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [push_at φ hφ]
    exact h i
  · rw [push_off φ w v (fun i hi => hv ⟨i, hi⟩)]
    exact Nat.zero_le _

theorem push_sum {n p : ℕ} (φ : Fin (p + 1) → Fin n) (hφ : Function.Injective φ)
    (w : Fin (p + 1) → ℕ) (d : Fin n → ℕ) (h : ∀ i, w i ≤ d (φ i)) :
    (∑ v, (d v - ∑ j, if φ j = v then w j else 0)) + ∑ i, w i = ∑ v, d v := by
  have h1 : ∑ i, w i = ∑ v, ∑ j, if φ j = v then w j else 0 := by
    rw [Finset.sum_comm]; simp
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (push_le φ hφ w d h v)

theorem push_supp {n p : ℕ} (φ : Fin (p + 1) → Fin n) (hφ : Function.Injective φ)
    (w : Fin (p + 1) → ℕ) (d : Fin n → ℕ) (h0 : w 0 < d (φ 0))
    (h : ∀ i, i ≠ 0 → d (φ i) = w i ∧ 0 < w i) :
    (univ.filter fun v => 0 < d v - ∑ j, if φ j = v then w j else 0).card + p =
      (univ.filter fun v => 0 < d v).card := by
  classical
  have e1 : (univ.filter fun v => 0 < d v) =
      (univ.filter fun v => 0 < d v - ∑ j, if φ j = v then w j else 0) ∪
      ((univ.erase (0 : Fin (p + 1))).image φ) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_erase, and_true]
    by_cases hv : ∃ i, φ i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [push_at φ hφ]
      by_cases hi : i = 0
      · subst hi
        constructor
        · intro _; left; omega
        · intro _; omega
      · have := h i hi
        constructor
        · intro _; right; exact ⟨i, hi, rfl⟩
        · intro _; omega
    · rw [push_off φ w v (fun i hi => hv ⟨i, hi⟩)]
      constructor
      · intro h; left; simpa using h
      · rintro (h | ⟨i, -, hi⟩)
        · simpa using h
        · exact absurd ⟨i, hi⟩ hv
  have e2 : Disjoint (univ.filter fun v => 0 < d v - ∑ j, if φ j = v then w j else 0)
      ((univ.erase (0 : Fin (p + 1))).image φ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_image, mem_erase, mem_univ, and_true] at hv'
    obtain ⟨i, hi, rfl⟩ := hv'
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [push_at φ hφ] at hv
    have := h i hi
    omega
  rw [e1, Finset.card_union_of_disjoint e2, Finset.card_image_of_injective _ hφ]
  simp

include hDes in
theorem step {n m e e' p q : ℕ}
    (A : Fin e' → Bool → Fin (p + 1)) (B : Fin e' → Bool → Fin (q + 1))
    (φ : Fin (p + 1) → Fin n) (ψ : Fin (q + 1) → Fin m)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (ev : ∀ i j, Even (univ.filter fun x : Fin e' × Bool × Bool =>
      A x.1 x.2.1 = i ∧ B x.1 x.2.2 = j).card)
    (lv : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k b, g (A k b) (B k false) = g (A k b) (B k true)) →
      ∀ k b c k' b' c', A k b = A k' b' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lf : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k c, g (A k false) (B k c) = g (A k true) (B k c)) →
      ∀ k b c k' b' c', B k c = B k' c' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lc : ∀ (a : Fin (p + 1) → Bool) (b : Fin (q + 1) → Bool),
      (∀ k x y, a (A k x) = b (B k y)) → ∀ k k', a (A k false) = a (A k' false))
    (cor : ∃ k b c, A k b = 0 ∧ B k c = 0)
    (dp : Fin (p + 1) → ℕ) (tp : Fin (q + 1) → ℕ)
    (hdp : ∀ i, (univ.filter fun s : Fin e' × Bool => A s.1 s.2 = i).card = dp i)
    (htp : ∀ j, (univ.filter fun s : Fin e' × Bool => B s.1 s.2 = j).card = tp j)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd : ∀ i, i ≠ 0 → d (φ i) = dp i) (hd0 : dp 0 ≤ d (φ 0))
    (ht : ∀ i, i ≠ 0 → t (ψ i) = tp i) (ht0 : tp 0 ≤ t (ψ 0))
    (x : Fin n) (y : Fin m)
    (hxy : (x = φ 0 ∧ y = ψ 0) ∨ ∃ k b c, φ (A k b) = x ∧ ψ (B k c) = y)
    (M : Des n m e (fun v => d v - ∑ j, if φ j = v then dp j else 0)
      (fun v => t v - ∑ j, if ψ j = v then tp j else 0) (φ 0) (ψ 0)) :
    Des n m (e' + e) d t x y := by
  classical
  rw [hDes] at M ⊢
  obtain ⟨V, F, c1, c2, c3, c4, c5, c6, c7⟩ := M
  have wd : ∀ i, dp i ≤ d (φ i) := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hd0
    · exact (hd i hi).ge
  have wt : ∀ i, tp i ≤ t (ψ i) := fun i => by
    by_cases hi : i = 0
    · subst hi; exact ht0
    · exact (ht i hi).ge
  have dv : ∀ i k b, V k b = φ i → i = 0 := by
    intro i k b h
    by_contra hi
    have h1 := c1 (φ i)
    simp only [push_at φ hφ, hd i hi, Nat.sub_self, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, mem_univ, true_implies] at h1
    exact h1 (x := (k, b)) h
  have df : ∀ i k b, F k b = ψ i → i = 0 := by
    intro i k b h
    by_contra hi
    have h1 := c2 (ψ i)
    simp only [push_at ψ hψ, ht i hi, Nat.sub_self, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, mem_univ, true_implies] at h1
    exact h1 (x := (k, b)) h
  obtain ⟨V', F', V1, V2, F1, F2, k3, k4, k5, k6⟩ :=
    glue_designs A B φ ψ hφ hψ ev lv lf lc cor V F c3 c4 c5 c6 c7 dv df
  refine ⟨V', F', ?_, ?_, k3, k4, k5, k6, ?_⟩
  · intro v
    have h1 := c1 v
    have h2 := push_le φ hφ dp d wd v
    have h3 : (∑ j, if φ j = v then dp j else 0) =
        (univ.filter fun s : Fin e' × Bool => φ (A s.1 s.2) = v).card := by
      by_cases hv : ∃ i, φ i = v
      · obtain ⟨i, rfl⟩ := hv
        rw [push_at φ hφ, ← hdp i]
        simp only [hφ.eq_iff]
      · rw [push_off φ dp v (fun i hi => hv ⟨i, hi⟩), eq_comm, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro s _ hs
        exact hv ⟨_, hs⟩
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool] at h1 h3
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add,
      V1, V2]
    omega
  · intro v
    have h1 := c2 v
    have h2 := push_le ψ hψ tp t wt v
    have h3 : (∑ j, if ψ j = v then tp j else 0) =
        (univ.filter fun s : Fin e' × Bool => ψ (B s.1 s.2) = v).card := by
      by_cases hv : ∃ i, ψ i = v
      · obtain ⟨i, rfl⟩ := hv
        rw [push_at ψ hψ, ← htp i]
        simp only [hψ.eq_iff]
      · rw [push_off ψ tp v (fun i hi => hv ⟨i, hi⟩), eq_comm, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro s _ hs
        exact hv ⟨_, hs⟩
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool] at h1 h3
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add,
      F1, F2]
    omega
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨k, b, c, rfl, rfl⟩
    · obtain ⟨k, b, c, h1, h2⟩ := c7
      exact ⟨Fin.natAdd e' k, b, c, by rw [V2, h1], by rw [F2, h2]⟩
    · exact ⟨Fin.castAdd e k, b, c, V1 k b, F1 k c⟩

include hDes in
/-- The induction step with all the bookkeeping. -/
theorem step_ind {n m e k e' p q : ℕ} (k' : ℕ)
    (A : Fin e' → Bool → Fin (p + 1)) (B : Fin e' → Bool → Fin (q + 1))
    (dp : Fin (p + 1) → ℕ) (tp : Fin (q + 1) → ℕ)
    (he : 0 < e') (hk : k' + e' = k + p + q)
    (hdp : ∀ i, (univ.filter fun s : Fin e' × Bool => A s.1 s.2 = i).card = dp i)
    (htp : ∀ j, (univ.filter fun s : Fin e' × Bool => B s.1 s.2 = j).card = tp j)
    (ev : ∀ i j, Even (univ.filter fun x : Fin e' × Bool × Bool =>
      A x.1 x.2.1 = i ∧ B x.1 x.2.2 = j).card)
    (lv : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k b, g (A k b) (B k false) = g (A k b) (B k true)) →
      ∀ k b c k' b' c', A k b = A k' b' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lf : ∀ g : Fin (p + 1) → Fin (q + 1) → Bool,
      (∀ k c, g (A k false) (B k c) = g (A k true) (B k c)) →
      ∀ k b c k' b' c', B k c = B k' c' → g (A k b) (B k c) = g (A k' b') (B k' c'))
    (lc : ∀ (a : Fin (p + 1) → Bool) (b : Fin (q + 1) → Bool),
      (∀ k x y, a (A k x) = b (B k y)) → ∀ k k', a (A k false) = a (A k' false))
    (cor : ∃ k b c, A k b = 0 ∧ B k c = 0)
    (φ : Fin (p + 1) → Fin n) (ψ : Fin (q + 1) → Fin m)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (hd : ∀ i, i ≠ 0 → d (φ i) = dp i ∧ 0 < dp i)
    (ht : ∀ i, i ≠ 0 → t (ψ i) = tp i ∧ 0 < tp i)
    (x : Fin n) (y : Fin m)
    (hxy : (x = φ 0 ∧ y = ψ 0) ∨ ∃ k b c, φ (A k b) = x ∧ ψ (B k c) = y)
    (hG : (2 ≤ d (φ 0) - dp 0 ∧ 2 ≤ t (ψ 0) - tp 0) ∨
      (d (φ 0) - dp 0 = 1 ∧ 4 ≤ t (ψ 0) - tp 0) ∨ (4 ≤ d (φ 0) - dp 0 ∧ t (ψ 0) - tp 0 = 1))
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y) :
    Des n m e d t x y := by
  classical
  have wd : ∀ i, dp i ≤ d (φ i) := fun i => by
    by_cases hi : i = 0
    · subst hi; omega
    · exact (hd i hi).1.ge
  have wt : ∀ i, tp i ≤ t (ψ i) := fun i => by
    by_cases hi : i = 0
    · subst hi; omega
    · exact (ht i hi).1.ge
  have s1 := push_sum φ hφ dp d wd
  have s2 := push_sum ψ hψ tp t wt
  have s3 : ∑ i, dp i = 2 * e' := by
    have : ∑ i, (univ.filter fun s : Fin e' × Bool => A s.1 s.2 = i).card = 2 * e' := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun s : Fin e' × Bool => A s.1 s.2)
        (s := univ) (t := univ) (by intro _ _; simp)]
      simp [mul_comm]
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (hdp i).symm
  have s4 : ∑ i, tp i = 2 * e' := by
    have : ∑ i, (univ.filter fun s : Fin e' × Bool => B s.1 s.2 = i).card = 2 * e' := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun s : Fin e' × Bool => B s.1 s.2)
        (s := univ) (t := univ) (by intro _ _; simp)]
      simp [mul_comm]
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (htp i).symm
  have c1 := push_supp φ hφ dp d (by omega) hd
  have c2 := push_supp ψ hψ tp t (by omega) ht
  obtain ⟨e2, rfl⟩ : ∃ e2, e = e' + e2 := ⟨e - e', by omega⟩
  refine step Des hDes A B φ ψ hφ hψ ev lv lf lc cor dp tp hdp htp d t
    (fun i hi => (hd i hi).1) (wd 0) (fun i hi => (ht i hi).1) (wt 0) x y hxy ?_
  refine IH e2 (by omega) k' _ _ _ _ (by omega) (by omega) (by omega) ?_
  simp only [push_at φ hφ, push_at ψ hψ]
  exact hG

end

theorem vec1_inj {α : Type} (a : α) : Function.Injective ![a] := by
  intro i j _
  exact Subsingleton.elim i j

theorem vec2_inj {α : Type} {a b : α} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]

theorem vec3_inj {α : Type} {a b c : α} (h : a ≠ b) (h1 : a ≠ c) (h2 : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm, h1, h1.symm, h2, h2.symm]

theorem vec4_inj {α : Type} {a b c u : α} (h : a ≠ b) (h1 : a ≠ c) (h3 : a ≠ u)
    (h2 : b ≠ c) (h4 : b ≠ u) (h5 : c ≠ u) : Function.Injective ![a, b, c, u] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm, h1, h1.symm, h2, h2.symm, h3, h3.symm,
    h4, h4.symm, h5, h5.symm]
section
variable (Des : ∀ (n m _e : ℕ), (Fin n → ℕ) → (Fin m → ℕ) → Fin n → Fin m → Prop)
  (hDes : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    Des n m e d t x y ↔ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y)


include hDes in
theorem pc_loop {n m e k : ℕ} (k' : ℕ) (hk : k' + 1 = k + 0)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (x : Fin n) (y : Fin m)
    
    (hG : (2 ≤ d x - 2 ∧ 2 ≤ t y - 2) ∨
      (d x - 2 = 1 ∧ 4 ≤ t y - 2) ∨ (4 ≤ d x - 2 ∧ t y - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 1) (p := 0) (q := 0)
    (fun k b => bif b then ![0] k else ![0] k)
    (fun k b => bif b then ![0] k else ![0] k)
    ![2] ![2] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![x] ![y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inl ⟨rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec1_inj x
  · exact vec1_inj y
  · clear IH; simp [Fin.forall_fin_succ]
  · clear IH; simp [Fin.forall_fin_succ]

include hDes in
theorem pc_newface {n m e k : ℕ} (k' : ℕ) (hk : k' + 1 = k + 1)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (x : Fin n) (g y : Fin m)
    (hgy : g ≠ y) (ty : t y = 1)
    (hG : (2 ≤ d x - 2 ∧ 2 ≤ t g - 1) ∨
      (d x - 2 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d x - 2 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 1) (p := 0) (q := 1)
    (fun k b => bif b then ![0] k else ![0] k)
    (fun k b => bif b then ![1] k else ![0] k)
    ![2] ![1, 1] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, false, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec1_inj x
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_newface0 {n m e k : ℕ} (k' : ℕ) (hk : k' + 1 = k + 1)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (x : Fin n) (y h : Fin m)
    (hyh : y ≠ h) (th : t h = 1)
    (hG : (2 ≤ d x - 2 ∧ 2 ≤ t y - 1) ∨
      (d x - 2 = 1 ∧ 4 ≤ t y - 1) ∨ (4 ≤ d x - 2 ∧ t y - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 1) (p := 0) (q := 1)
    (fun k b => bif b then ![0] k else ![0] k)
    (fun k b => bif b then ![1] k else ![0] k)
    ![2] ![1, 1] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![x] ![y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inl ⟨rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec1_inj x
  · exact vec2_inj hyh
  · clear IH; simp [Fin.forall_fin_succ]
  · clear IH; simp [Fin.forall_fin_succ, th]

include hDes in
theorem pc_digon0 {n m e k : ℕ} (k' : ℕ) (hk : k' + 2 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (x c : Fin n) (y h : Fin m)
    (hxc : x ≠ c) (hyh : y ≠ h) (dc : d c = 2) (th : t h = 2)
    (hG : (2 ≤ d x - 2 ∧ 2 ≤ t y - 2) ∨
      (d x - 2 = 1 ∧ 4 ≤ t y - 2) ∨ (4 ≤ d x - 2 ∧ t y - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 2) (p := 1) (q := 1)
    (fun k b => bif b then ![1, 1] k else ![0, 0] k)
    (fun k b => bif b then ![1, 1] k else ![0, 0] k)
    ![2, 2] ![2, 2] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![x, c] ![y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inl ⟨rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hxc
  · exact vec2_inj hyh
  · clear IH; simp [Fin.forall_fin_succ, dc]
  · clear IH; simp [Fin.forall_fin_succ, th]

include hDes in
theorem pc_digon {n m e k : ℕ} (k' : ℕ) (hk : k' + 2 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 2) (ty : t y = 2)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 2) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 2 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 2) (p := 1) (q := 1)
    (fun k b => bif b then ![1, 1] k else ![0, 0] k)
    (fun k b => bif b then ![1, 1] k else ![0, 0] k)
    ![2, 2] ![2, 2] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 2 = k + 1)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (y : Fin m)
    (hzx : z ≠ x) (dx : d x = 2)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t y - 4) ∨
      (d z - 2 = 1 ∧ 4 ≤ t y - 4) ∨ (4 ≤ d z - 2 ∧ t y - 4 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 2) (p := 1) (q := 0)
    (fun k b => bif b then ![1, 1] k else ![0, 0] k)
    (fun k b => bif b then ![0, 0] k else ![0, 0] k)
    ![2, 2] ![4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec1_inj y
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ]

include hDes in
theorem pc_two3 {n m e k : ℕ} (k' : ℕ) (hk : k' + 3 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 2) (ty : t y = 3)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 3) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 3) ∨ (4 ≤ d z - 4 ∧ t g - 3 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 3) (p := 1) (q := 1)
    (fun k b => bif b then ![0, 1, 1] k else ![0, 0, 0] k)
    (fun k b => bif b then ![1, 1, 1] k else ![0, 0, 0] k)
    ![4, 2] ![3, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two3_4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 4) (ty : t y = 3)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 5) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 2 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 1, 2] k)
    (fun k b => bif b then ![1, 1, 1, 0] k else ![0, 0, 0, 0] k)
    ![2, 2, 4] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two3_3 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 3) (ty : t y = 3)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 5) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 3 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 0, 1, 1] k else ![0, 0, 0, 0] k)
    ![3, 2, 3] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 3 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 2) (ty : t y = 4)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 2) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 4 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 3) (p := 1) (q := 1)
    (fun k b => bif b then ![0, 1, 1] k else ![0, 0, 0] k)
    (fun k b => bif b then ![1, 1, 1] k else ![1, 0, 0] k)
    ![4, 2] ![2, 4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨1, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two4_4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 4) (ty : t y = 4)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 4) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 4) ∨ (4 ≤ d z - 2 ∧ t g - 4 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 1, 2] k)
    (fun k b => bif b then ![1, 1, 1, 1] k else ![0, 0, 0, 0] k)
    ![2, 2, 4] ![4, 4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 3 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 2) (ty : t y = 5)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 1) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 4 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 3) (p := 1) (q := 1)
    (fun k b => bif b then ![0, 1, 1] k else ![0, 0, 0] k)
    (fun k b => bif b then ![1, 1, 1] k else ![0, 1, 1] k)
    ![4, 2] ![1, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two5_4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 4) (ty : t y = 5)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 3) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 3) ∨ (4 ≤ d z - 2 ∧ t g - 3 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 1, 2] k)
    (fun k b => bif b then ![1, 1, 1, 1] k else ![0, 0, 0, 1] k)
    ![2, 2, 4] ![3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two5_3 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 3) (ty : t y = 5)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 3) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 3) ∨ (4 ≤ d z - 3 ∧ t g - 3 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 1, 1, 1] k else ![0, 0, 1, 0] k)
    ![3, 2, 3] ![3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_two4_33 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c c2 : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hzc2 : z ≠ c2) (hxc : x ≠ c) (hxc2 : x ≠ c2) (hcc2 : c ≠ c2) (hgy : g ≠ y) (dx : d x = 2) (dc : d c = 3) (dc2 : d c2 = 3) (ty : t y = 4)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 6) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 6) ∨ (4 ≤ d z - 2 ∧ t g - 6 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 3) (q := 1)
    (fun k b => bif b then ![1, 2, 3, 3, 3] k else ![0, 0, 1, 2, 2] k)
    (fun k b => bif b then ![1, 1, 1, 0, 1] k else ![0, 0, 0, 0, 0] k)
    ![2, 2, 3, 3] ![6, 4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c, c2] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec4_inj hzx hzc hzc2 hxc hxc2 hcc2
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc, dc2]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_three4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 3 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 3) (ty : t y = 4)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 2) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 3 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 3) (p := 1) (q := 1)
    (fun k b => bif b then ![1, 1, 1] k else ![0, 0, 0] k)
    (fun k b => bif b then ![1, 1, 1] k else ![0, 0, 1] k)
    ![3, 3] ![2, 4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_three5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 3 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 3) (ty : t y = 5)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 1) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 3 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 3) (p := 1) (q := 1)
    (fun k b => bif b then ![0, 1, 1] k else ![0, 0, 1] k)
    (fun k b => bif b then ![1, 1, 1] k else ![0, 1, 1] k)
    ![3, 3] ![1, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 2)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (dx : d x = 3) (ty : t y = 3)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 5) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 5 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 1) (q := 1)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    (fun k b => bif b then ![1, 0, 1, 1] k else ![0, 0, 0, 0] k)
    ![5, 3] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub_v1 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 3) (dc : d c = 1) (ty : t y = 3)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 5) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 4 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![0, 1, 1, 2] k else ![0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 1, 1, 0] k else ![0, 0, 0, 0] k)
    ![4, 3, 1] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub_f1 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 1)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 4) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 4) ∨ (4 ≤ d z - 5 ∧ t g - 4 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    (fun k b => bif b then ![2, 0, 1, 1] k else ![1, 0, 0, 0] k)
    ![5, 3] ![4, 3, 1] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨1, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_v2 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 3) (dc : d c = 2) (ty : t y = 3)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 5) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 3 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 1, 2, 2] k else ![0, 0, 0, 1] k)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    ![3, 3, 2] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub_f2 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 2)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 3) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 3) ∨ (4 ≤ d z - 5 ∧ t g - 3 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    (fun k b => bif b then ![1, 1, 2, 2] k else ![0, 0, 0, 1] k)
    ![5, 3] ![3, 3, 2] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_v3 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 3) (dc : d c = 3) (ty : t y = 3)
    (hG : (2 ≤ d z - 2 ∧ 2 ≤ t g - 5) ∨
      (d z - 2 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 2 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 0, 1, 1] k)
    (fun k b => bif b then ![1, 1, 0, 1] k else ![0, 0, 0, 0] k)
    ![2, 3, 3] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub_f3 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 3)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 2) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 5 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    (fun k b => bif b then ![2, 1, 2, 2] k else ![1, 0, 0, 1] k)
    ![5, 3] ![2, 3, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨1, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_v4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (dx : d x = 3) (dc : d c = 4) (ty : t y = 3)
    (hG : (2 ≤ d z - 1 ∧ 2 ≤ t g - 5) ∨
      (d z - 1 = 1 ∧ 4 ≤ t g - 5) ∨ (4 ≤ d z - 1 ∧ t g - 5 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 2) (q := 1)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 1, 1, 2] k)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    ![1, 3, 4] ![5, 3] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, false, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec2_inj hgy
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty]

include hDes in
theorem pc_cub_f4 {n m e k : ℕ} (k' : ℕ) (hk : k' + 4 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 4)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 1) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 5 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 4) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 1] k else ![0, 0, 0, 0] k)
    (fun k b => bif b then ![1, 2, 2, 2] k else ![0, 1, 1, 2] k)
    ![5, 3] ![1, 3, 4] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub7_5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 5)
    (hG : (2 ≤ d z - 7 ∧ 2 ≤ t g - 2) ∨
      (d z - 7 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 7 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 0, 1, 1, 1] k else ![0, 0, 0, 0, 0] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 0, 1, 1, 2] k)
    ![7, 3] ![2, 3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_1_5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 1) (ty : t y = 3) (th : t h = 5)
    (hG : (2 ≤ d z - 6 ∧ 2 ≤ t g - 2) ∨
      (d z - 6 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 6 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 0, 1, 1, 2] k else ![0, 0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 0, 1, 1, 2] k)
    ![6, 3, 1] ![2, 3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_2_5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 2) (ty : t y = 3) (th : t h = 5)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 2) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 5 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 2, 2] k else ![0, 0, 0, 0, 1] k)
    (fun k b => bif b then ![2, 1, 2, 2, 2] k else ![2, 0, 0, 1, 1] k)
    ![5, 3, 2] ![2, 3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨1, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_3_5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 3) (ty : t y = 3) (th : t h = 5)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 2) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 4 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![1, 1, 2, 2, 2] k else ![0, 0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 0, 1, 2, 1] k)
    ![4, 3, 3] ![2, 3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_4_5 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 4) (ty : t y = 3) (th : t h = 5)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 2) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 2) ∨ (4 ≤ d z - 3 ∧ t g - 2 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![1, 1, 2, 2, 2] k else ![0, 0, 0, 1, 2] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 0, 1, 1, 2] k)
    ![3, 3, 4] ![2, 3, 5] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨0, true, true, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub7_6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 3)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (ty : t y = 3) (th : t h = 6)
    (hG : (2 ≤ d z - 7 ∧ 2 ≤ t g - 1) ∨
      (d z - 7 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 7 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 1) (q := 2)
    (fun k b => bif b then ![0, 0, 1, 1, 1] k else ![0, 0, 0, 0, 0] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 2, 1, 1, 2] k)
    ![7, 3] ![1, 3, 6] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec2_inj hzx
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_1_6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 1) (ty : t y = 3) (th : t h = 6)
    (hG : (2 ≤ d z - 6 ∧ 2 ≤ t g - 1) ∨
      (d z - 6 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 6 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 0, 1, 1, 2] k else ![0, 0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 2, 1, 1, 2] k)
    ![6, 3, 1] ![1, 3, 6] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_2_6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 2) (ty : t y = 3) (th : t h = 6)
    (hG : (2 ≤ d z - 5 ∧ 2 ≤ t g - 1) ∨
      (d z - 5 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 5 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 2, 2] k else ![0, 0, 0, 0, 1] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 1, 1, 2, 2] k)
    ![5, 3, 2] ![1, 3, 6] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_3_6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 3) (ty : t y = 3) (th : t h = 6)
    (hG : (2 ≤ d z - 4 ∧ 2 ≤ t g - 1) ∨
      (d z - 4 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 4 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 1, 1, 2, 2] k else ![0, 0, 0, 1, 2] k)
    (fun k b => bif b then ![1, 2, 2, 2, 2] k else ![0, 1, 1, 2, 2] k)
    ![4, 3, 3] ![1, 3, 6] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨1, true, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

include hDes in
theorem pc_cub_4_6 {n m e k : ℕ} (k' : ℕ) (hk : k' + 5 = k + 4)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
    (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
    (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
    (z x c : Fin n) (g y h : Fin m)
    (hzx : z ≠ x) (hzc : z ≠ c) (hxc : x ≠ c) (hgy : g ≠ y) (hgh : g ≠ h) (hyh : y ≠ h) (dx : d x = 3) (dc : d c = 4) (ty : t y = 3) (th : t h = 6)
    (hG : (2 ≤ d z - 3 ∧ 2 ≤ t g - 1) ∨
      (d z - 3 = 1 ∧ 4 ≤ t g - 1) ∨ (4 ≤ d z - 3 ∧ t g - 1 = 1)) :
    Des n m e d t x y := by
  refine step_ind Des hDes k' (e' := 5) (p := 2) (q := 2)
    (fun k b => bif b then ![0, 1, 2, 2, 2] k else ![0, 0, 1, 1, 2] k)
    (fun k b => bif b then ![2, 2, 2, 2, 2] k else ![0, 2, 1, 1, 1] k)
    ![3, 3, 4] ![1, 3, 6] (by omega) (by omega) (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ⟨0, false, false, rfl, rfl⟩
    ![z, x, c] ![g, y, h] ?_ ?_ d t sd st hc ?_ ?_ x y (Or.inr ⟨2, false, false, rfl, rfl⟩) hG IH
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · clear IH; simp [Fin.forall_fin_succ]; try grind
  · exact vec3_inj hzx hzc hxc
  · exact vec3_inj hgy hgh hyh
  · clear IH; simp [Fin.forall_fin_succ, dx, dc]
  · clear IH; simp [Fin.forall_fin_succ, ty, th]

end

section

theorem sum_le_card {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (c : ℕ)
    (hS : ∀ i ∈ S, 0 < d i) (h : ∀ i, i ∉ S → d i ≤ c) :
    ∑ i, d i + c * S.card ≤ ∑ i ∈ S, d i + c * (univ.filter fun i => 0 < d i).card := by
  classical
  have h1 : ∑ i, (d i + if i ∈ S then c else 0) ≤
      ∑ i, ((if i ∈ S then d i else 0) + if 0 < d i then c else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, hS i hi]
    · have := h i hi
      by_cases h0 : 0 < d i <;> simp [hi, h0] <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h1
  simpa [mul_comm] using h1

theorem sum_ge_card {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) (c : ℕ)
    (hS : ∀ i ∈ S, 0 < d i) (h : ∀ i, i ∉ S → 0 < d i → c ≤ d i) :
    ∑ i ∈ S, d i + c * (univ.filter fun i => 0 < d i).card ≤ ∑ i, d i + c * S.card := by
  classical
  have h1 : ∑ i, ((if i ∈ S then d i else 0) + if 0 < d i then c else 0) ≤
      ∑ i, (d i + if i ∈ S then c else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, hS i hi]
    · by_cases h0 : 0 < d i
      · have := h i hi h0
        simp [hi, h0]; omega
      · simp [hi, h0]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h1
  simpa [mul_comm] using h1

theorem le1 {n : ℕ} (d : Fin n → ℕ) (x : Fin n) (c : ℕ) (hx : 0 < d x)
    (h : ∀ i, i ≠ x → d i ≤ c) :
    ∑ i, d i + c ≤ d x + c * (univ.filter fun i => 0 < d i).card := by
  have := sum_le_card d {x} c (by simpa using hx) (by simpa using h)
  simpa using this

theorem le2 {n : ℕ} (d : Fin n → ℕ) (x z : Fin n) (c : ℕ) (hx : 0 < d x) (hz : 0 < d z)
    (hxz : x ≠ z) (h : ∀ i, i ≠ x → i ≠ z → d i ≤ c) :
    ∑ i, d i + 2 * c ≤ d x + d z + c * (univ.filter fun i => 0 < d i).card := by
  have := sum_le_card d {x, z} c (by simp [hx, hz]) (by simpa using h)
  rw [Finset.sum_pair hxz, Finset.card_pair hxz] at this
  omega

theorem le3 {n : ℕ} (d : Fin n → ℕ) (x z u : Fin n) (c : ℕ) (hx : 0 < d x) (hz : 0 < d z)
    (hu : 0 < d u) (hxz : x ≠ z) (hxu : x ≠ u) (hzu : z ≠ u)
    (h : ∀ i, i ≠ x → i ≠ z → i ≠ u → d i ≤ c) :
    ∑ i, d i + 3 * c ≤ d x + d z + d u + c * (univ.filter fun i => 0 < d i).card := by
  have := sum_le_card d {x, z, u} c (by simp [hx, hz, hu]) (by simpa using h)
  rw [Finset.sum_insert (by simp [hxz, hxu]), Finset.sum_pair hzu,
    Finset.card_insert_of_notMem (by simp [hxz, hxu]), Finset.card_pair hzu] at this
  omega

theorem ge1 {n : ℕ} (d : Fin n → ℕ) (x : Fin n) (c : ℕ) (hx : 0 < d x)
    (h : ∀ i, i ≠ x → 0 < d i → c ≤ d i) :
    d x + c * (univ.filter fun i => 0 < d i).card ≤ ∑ i, d i + c := by
  have := sum_ge_card d {x} c (by simpa using hx) (by simpa using h)
  simpa using this

theorem ge2 {n : ℕ} (d : Fin n → ℕ) (x z : Fin n) (c : ℕ) (hx : 0 < d x) (hz : 0 < d z)
    (hxz : x ≠ z) (h : ∀ i, i ≠ x → i ≠ z → 0 < d i → c ≤ d i) :
    d x + d z + c * (univ.filter fun i => 0 < d i).card ≤ ∑ i, d i + 2 * c := by
  have := sum_ge_card d {x, z} c (by simp [hx, hz]) (by simpa using h)
  rw [Finset.sum_pair hxz, Finset.card_pair hxz] at this
  omega

theorem card_pos_of {n : ℕ} (d : Fin n → ℕ) (x : Fin n) (hx : 0 < d x) :
    0 < (univ.filter fun i => 0 < d i).card :=
  Finset.card_pos.mpr ⟨x, by simpa using hx⟩

end

section

variable (Des : ∀ (n m _e : ℕ), (Fin n → ℕ) → (Fin m → ℕ) → Fin n → Fin m → Prop)
  (hDes : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    Des n m e d t x y ↔ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y)
  {n m e k : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ)
  (sd : ∑ i, d i = 2 * e) (st : ∑ i, t i = 2 * e)
  (hc : (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e)
  (IH : ∀ e2 < e, ∀ (k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    ∑ i, d i = 2 * e2 → ∑ i, t i = 2 * e2 →
    (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e2 →
    ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e2 d t x y)
  (x : Fin n) (y : Fin m)

include hDes sd st hc IH

/-- The face has degree one. -/
theorem case_one (hx : 4 ≤ d x) (hy : t y = 1) : Des n m e d t x y := by
  have hN := card_pos_of d x (by omega)
  obtain ⟨g, hg, hgy⟩ : ∃ g, 3 ≤ t g ∧ g ≠ y := by
    by_contra! h
    have := le1 t y 2 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
    omega
  exact pc_newface Des hDes k (by omega) d t sd st hc IH x g y hgy hy (by omega)

/-- Vertex and face of degree two. -/
theorem case_two_two (hx : d x = 2) (hy : t y = 2) : Des n m e d t x y := by
  have hN := card_pos_of d x (by omega)
  have hM := card_pos_of t y (by omega)
  obtain ⟨z, hz, hzx⟩ : ∃ z, 3 ≤ d z ∧ z ≠ x := by
    by_contra! h
    have := le1 d x 2 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
    omega
  obtain ⟨g, hg, hgy⟩ : ∃ g, 3 ≤ t g ∧ g ≠ y := by
    by_contra! h
    have := le1 t y 2 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
    omega
  by_cases h1 : ∃ z, 4 ≤ d z ∧ z ≠ x
  · by_cases h2 : ∃ g, 4 ≤ t g ∧ g ≠ y
    · obtain ⟨z, hz, hzx⟩ := h1
      obtain ⟨g, hg, hgy⟩ := h2
      exact pc_digon Des hDes k (by omega) d t sd st hc IH z x g y hzx hgy hx hy (by omega)
    · push Not at h2
      have := le1 t y 3 (by omega) (fun i hi => by by_contra! h'; exact hi (h2 i (by omega)))
      obtain ⟨z, hz, hzx⟩ : ∃ z, 6 ≤ d z ∧ z ≠ x := by
        by_contra! h
        have := le1 d x 5 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
        omega
      exact pc_digon Des hDes k (by omega) d t sd st hc IH z x g y hzx hgy hx hy (by omega)
  · push Not at h1
    have := le1 d x 3 (by omega) (fun i hi => by by_contra! h'; exact hi (h1 i (by omega)))
    obtain ⟨g, hg, hgy⟩ : ∃ z, 6 ≤ t z ∧ z ≠ y := by
      by_contra! h
      have := le1 t y 5 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
      omega
    exact pc_digon Des hDes k (by omega) d t sd st hc IH z x g y hzx hgy hx hy (by omega)

/-- A vertex of degree two on a face of degree at least three, negative characteristic. -/
theorem case_two (hk : 0 < k) (hx : d x = 2) (hy : 3 ≤ t y)
    (hB : (∃ i, 11 ≤ d i) ∨ ∃ j, 11 ≤ t j) (hD : ∃ i, 4 ≤ d i) (hT : ∃ j, 4 ≤ t j) :
    Des n m e d t x y := by
  have hN := card_pos_of d x (by omega)
  have hM := card_pos_of t y (by omega)
  obtain ⟨z, hz⟩ := hD
  have hzx : z ≠ x := by rintro rfl; omega
  by_cases h6 : 6 ≤ t y
  · exact pc_two6 Des hDes (k - 1) (by omega) d t sd st hc IH z x y hzx hx (by omega)
  by_cases hb : ∃ i, 11 ≤ d i
  · obtain ⟨z, hz⟩ := hb
    have hzx : z ≠ x := by rintro rfl; omega
    obtain h | h | h : t y = 3 ∨ t y = 4 ∨ t y = 5 := by omega
    · obtain ⟨g, hg⟩ := hT
      have hgy : g ≠ y := by rintro rfl; omega
      exact pc_two3 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
    · obtain ⟨g, hg, hgy⟩ : ∃ g, 3 ≤ t g ∧ g ≠ y := by
        by_contra! h
        have := le1 t y 2 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
        omega
      exact pc_two4 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
    · obtain ⟨g, hg, hgy⟩ : ∃ g, 2 ≤ t g ∧ g ≠ y := by
        by_contra! h
        have := le1 t y 1 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
        omega
      exact pc_two5 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
  obtain ⟨g, hg⟩ := hB.resolve_left hb
  have hgy : g ≠ y := by rintro rfl; omega
  by_cases h5 : ∃ i, 5 ≤ d i
  · obtain ⟨z, hz⟩ := h5
    have hzx : z ≠ x := by rintro rfl; omega
    obtain h | h | h : t y = 3 ∨ t y = 4 ∨ t y = 5 := by omega
    · exact pc_two3 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
    · exact pc_two4 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
    · exact pc_two5 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
  push Not at h5
  have hz4 : d z = 4 := by have := h5 z; omega
  by_cases h4 : ∃ c, d c = 4 ∧ c ≠ z
  · obtain ⟨c, hc4, hcz⟩ := h4
    have hxc : x ≠ c := by rintro rfl; omega
    obtain h | h | h : t y = 3 ∨ t y = 4 ∨ t y = 5 := by omega
    · exact pc_two3_4 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hcz.symm hxc hgy
        hx hc4 h (by omega)
    · exact pc_two4_4 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hcz.symm hxc hgy
        hx hc4 h (by omega)
    · exact pc_two5_4 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hcz.symm hxc hgy
        hx hc4 h (by omega)
  push Not at h4
  have h3 : ∀ i, i ≠ z → d i ≤ 3 := fun i hi => by
    have := h5 i
    by_contra! h'
    exact hi (h4 i (by omega))
  obtain ⟨c, hc3⟩ : ∃ c, d c = 3 := by
    by_contra! h
    have := le2 d x z 2 (by omega) (by omega) hzx.symm (fun i _ hi => by
      have := h3 i hi; have := h i; omega)
    omega
  have hzc : z ≠ c := by rintro rfl; omega
  have hxc : x ≠ c := by rintro rfl; omega
  obtain h | h | h : t y = 3 ∨ t y = 4 ∨ t y = 5 := by omega
  · exact pc_two3_3 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hxc hgy
      hx hc3 h (by omega)
  · obtain ⟨u, hu3, huc⟩ : ∃ u, d u = 3 ∧ u ≠ c := by
      by_contra! h'
      have hM2 : 1 < (univ.filter fun j => 0 < t j).card :=
        Finset.one_lt_card.mpr ⟨g, by simp; omega, y, by simp; omega, hgy⟩
      have := le3 d x z c 2 (by omega) (by omega) (by omega) hzx.symm hxc hzc (fun i _ hi hic => by
        have := h3 i hi
        by_contra! h''
        exact hic (h' i (by omega)))
      omega
    have hzu : z ≠ u := by rintro rfl; omega
    have hxu : x ≠ u := by rintro rfl; omega
    exact pc_two4_33 Des hDes (k - 1) (by omega) d t sd st hc IH z x c u g y hzx hzc hzu hxc hxu
      huc.symm hgy hx hc3 hu3 h (by omega)
  · exact pc_two5_3 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hxc hgy
      hx hc3 h (by omega)

/-- Degree three against four or five. -/
theorem case_three (hk : 0 < k) (hx : d x = 3) (hy : t y = 4 ∨ t y = 5)
    (hB : (∃ i, 11 ≤ d i) ∨ ∃ j, 11 ≤ t j) (hD : ∃ i, 4 ≤ d i) :
    Des n m e d t x y := by
  have hN := card_pos_of d x (by omega)
  have hM := card_pos_of t y (by omega)
  obtain ⟨z, g, hzx, hgy, hG⟩ : ∃ z g, z ≠ x ∧ g ≠ y ∧
      ((11 ≤ d z ∧ 7 ≤ t g + t y) ∨ (4 ≤ d z ∧ 11 ≤ t g)) := by
    by_cases hb : ∃ i, 11 ≤ d i
    · obtain ⟨z, hz⟩ := hb
      have hzx : z ≠ x := by rintro rfl; omega
      rcases hy with h | h
      · obtain ⟨g, hg, hgy⟩ : ∃ g, 3 ≤ t g ∧ g ≠ y := by
          by_contra! h
          have := le1 t y 2 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
          omega
        exact ⟨z, g, hzx, hgy, by omega⟩
      · obtain ⟨g, hg, hgy⟩ : ∃ g, 2 ≤ t g ∧ g ≠ y := by
          by_contra! h
          have := le1 t y 1 (by omega) (fun i hi => by by_contra! h'; exact hi (h i (by omega)))
          omega
        exact ⟨z, g, hzx, hgy, by omega⟩
    · obtain ⟨g, hg⟩ := hB.resolve_left hb
      obtain ⟨z, hz⟩ := hD
      exact ⟨z, g, by rintro rfl; omega, by rintro rfl; omega, by omega⟩
  rcases hy with h | h
  · exact pc_three4 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)
  · exact pc_three5 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y hzx hgy hx h (by omega)

/-- Degree three against three, with a large vertex. -/
theorem case_cubic (hk : 0 < k) (hx : d x = 3) (hy : t y = 3)
    (hB : ∃ i, 11 ≤ d i) (hT : ∃ j, 4 ≤ t j) :
    Des n m e d t x y := by
  have hN := card_pos_of d x (by omega)
  have hM := card_pos_of t y (by omega)
  obtain ⟨z, hz⟩ := hB
  have hzx : z ≠ x := by rintro rfl; omega
  -- one small vertex, when there is a face of degree at least seven
  have small_face : ∀ g h, g ≠ y → y ≠ h → g ≠ h → 0 < t h → t h ≤ 4 → 6 ≤ t g + t h →
      Des n m e d t x y := by
    intro g h hgy hyh hgh p1 p2 p3
    obtain q | q | q | q : t h = 1 ∨ t h = 2 ∨ t h = 3 ∨ t h = 4 := by omega
    · exact pc_cub_f1 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y h hzx hgy hgh hyh hx hy q
        (by omega)
    · exact pc_cub_f2 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y h hzx hgy hgh hyh hx hy q
        (by omega)
    · exact pc_cub_f3 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y h hzx hgy hgh hyh hx hy q
        (by omega)
    · exact pc_cub_f4 Des hDes (k - 1) (by omega) d t sd st hc IH z x g y h hzx hgy hgh hyh hx hy q
        (by omega)
  by_cases h7 : ∃ g, 7 ≤ t g
  · obtain ⟨g, hg⟩ := h7
    have hgy : g ≠ y := by rintro rfl; omega
    by_cases hk2 : 2 ≤ k
    · exact pc_cub Des hDes (k - 2) (by omega) d t sd st hc IH z x g y hzx hgy hx hy (by omega)
    by_cases hv : ∃ c, 0 < d c ∧ d c ≤ 4 ∧ c ≠ x
    · obtain ⟨c, p1, p2, hcx⟩ := hv
      have hzc : z ≠ c := by rintro rfl; omega
      obtain q | q | q | q : d c = 1 ∨ d c = 2 ∨ d c = 3 ∨ d c = 4 := by omega
      · exact pc_cub_v1 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hcx.symm hgy
          hx q hy (by omega)
      · exact pc_cub_v2 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hcx.symm hgy
          hx q hy (by omega)
      · exact pc_cub_v3 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hcx.symm hgy
          hx q hy (by omega)
      · exact pc_cub_v4 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y hzx hzc hcx.symm hgy
          hx q hy (by omega)
    by_cases hf : ∃ h, 0 < t h ∧ t h ≤ 4 ∧ h ≠ y
    · obtain ⟨h, p1, p2, hhy⟩ := hf
      exact small_face g h hgy hhy.symm (by rintro rfl; omega) p1 p2 (by omega)
    push Not at hv hf
    have r1 := ge2 d x z 5 (by omega) (by omega) hzx.symm (fun i hi _ h0 => by
      by_contra! h'; exact hi (hv i h0 (by omega)))
    have r2 := ge2 t y g 5 (by omega) (by omega) hgy.symm (fun i hi _ h0 => by
      by_contra! h'; exact hi (hf i h0 (by omega)))
    omega
  push Not at h7
  obtain ⟨g0, hg0⟩ := hT
  obtain ⟨g, -, hmax⟩ := Finset.exists_max_image univ t ⟨y, mem_univ y⟩
  have hg4 : 4 ≤ t g := hg0.trans (hmax g0 (mem_univ _))
  have hgy : g ≠ y := by rintro rfl; omega
  have hg7 := h7 g
  by_cases hs : ∃ h, 0 < t h ∧ t h ≤ 4 ∧ 6 ≤ t g + t h ∧ h ≠ y ∧ h ≠ g
  · obtain ⟨h, p1, p2, p3, p4, p5⟩ := hs
    exact small_face g h hgy p4.symm p5.symm p1 p2 p3
  push Not at hs
  have big2 := le2 d x z 0
  have hs5 : 14 ≤ 2 * e := by
    have := Finset.add_le_sum (f := d) (s := univ) (fun i _ => Nat.zero_le _)
      (mem_univ x) (mem_univ z) hzx.symm
    omega
  by_cases hg5 : t g = 4
  · have := le2 t y g 1 (by omega) (by omega) hgy.symm (fun i hi hi' => by
      by_contra! h'
      have := hmax i (mem_univ _)
      exact hi' (hs i (by omega) (by omega) (by omega) hi))
    omega
  have h5 : ∀ i, i ≠ y → 0 < t i → 5 ≤ t i := by
    intro i hi h0
    by_contra! h'
    by_cases hig : i = g
    · subst hig; omega
    · exact hig (hs i h0 (by omega) (by omega) hi)
  obtain ⟨h, hh0, hhy, hhg⟩ : ∃ h, 0 < t h ∧ h ≠ y ∧ h ≠ g := by
    by_contra! h'
    have := le2 t y g 0 (by omega) (by omega) hgy.symm (fun i hi hi' => by
      by_contra! h''
      exact hi' (h' i (by omega) hi))
    omega
  have hh5 := h5 h hhy hh0
  have hhm := h7 h
  by_cases hk2 : 2 ≤ k
  · obtain q | q : t h = 5 ∨ t h = 6 := by omega
    · exact pc_cub7_5 Des hDes (k - 2) (by omega) d t sd st hc IH z x g y h hzx hgy hhg.symm
        hhy.symm hx hy q (by omega)
    · exact pc_cub7_6 Des hDes (k - 2) (by omega) d t sd st hc IH z x g y h hzx hgy hhg.symm
        hhy.symm hx hy q (by omega)
  by_cases hv : ∃ c, 0 < d c ∧ d c ≤ 4 ∧ c ≠ x
  · obtain ⟨c, p1, p2, hcx⟩ := hv
    have hzc : z ≠ c := by rintro rfl; omega
    obtain q | q : t h = 5 ∨ t h = 6 := by omega
    · obtain r | r | r | r : d c = 1 ∨ d c = 2 ∨ d c = 3 ∨ d c = 4 := by omega
      · exact pc_cub_1_5 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_2_5 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_3_5 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_4_5 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
    · obtain r | r | r | r : d c = 1 ∨ d c = 2 ∨ d c = 3 ∨ d c = 4 := by omega
      · exact pc_cub_1_6 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_2_6 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_3_6 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
      · exact pc_cub_4_6 Des hDes (k - 1) (by omega) d t sd st hc IH z x c g y h hzx hzc hcx.symm
          hgy hhg.symm hhy.symm hx r hy q (by omega)
  push Not at hv
  have r1 := ge2 d x z 5 (by omega) (by omega) hzx.symm (fun i hi _ h0 => by
    by_contra! h'; exact hi (hv i h0 (by omega)))
  have r2 := ge1 t y 5 (by omega) h5
  omega

end

section

variable (Des : ∀ (n m _e : ℕ), (Fin n → ℕ) → (Fin m → ℕ) → Fin n → Fin m → Prop)
  (hDes : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    Des n m e d t x y ↔ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y)

include hDes in
theorem dual_design {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    (h : Des n m e d t x y) : Des m n e t d y x := by
  rw [hDes] at h ⊢
  obtain ⟨V, F, c1, c2, c3, c4, c5, c6, k, b, c, h1, h2⟩ := h
  refine ⟨F, V, c2, c1, ?_, ?_, ?_, ?_, k, c, b, h2, h1⟩
  · intro i j
    have : (univ.filter fun s : Fin e × Bool × Bool => F s.1 s.2.1 = i ∧ V s.1 s.2.2 = j).card =
        (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = j ∧ F s.1 s.2.2 = i).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2.2, s.2.1)) ?_ ?_ ?_
      · rintro ⟨k, b, c⟩ h
        simpa [and_comm] using h
      · rintro ⟨k, b, c⟩ _ ⟨k', b', c'⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        tauto
      · rintro ⟨k, b, c⟩ h
        exact ⟨(k, c, b), by simpa [and_comm] using h, rfl⟩
    rw [this]; exact c3 j i
  · intro g hg k b c k' b' c' h
    exact c5 (fun i j => g j i) hg k c b k' c' b' h
  · intro g hg k b c k' b' c' h
    exact c4 (fun i j => g j i) (fun k b => hg k b) k c b k' c' b' h
  · intro a b h k k'
    rw [h k false false, h k' false false]
    exact c6 b a (fun k p q => (h k q p).symm) k k'

include hDes in
theorem relabel {n m N M e : ℕ} (σ : Fin N → Fin n) (τ : Fin M → Fin m)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (h1 : ∀ v, 0 < d v → ∃ i, σ i = v)
    (h2 : ∀ v, 0 < t v → ∃ i, τ i = v) (x : Fin N) (y : Fin M)
    (h : Des N M e (fun i => d (σ i)) (fun i => t (τ i)) x y) :
    Des n m e d t (σ x) (τ y) := by
  classical
  rw [hDes] at h ⊢
  obtain ⟨V, F, c1, c2, c3, c4, c5, c6, k, b, c, r1, r2⟩ := h
  refine ⟨fun k b => σ (V k b), fun k b => τ (F k b), ?_, ?_, ?_, ?_, ?_, ?_,
    k, b, c, congrArg σ r1, congrArg τ r2⟩
  · intro v
    by_cases hv : ∃ i, σ i = v
    · obtain ⟨i, rfl⟩ := hv
      simpa only [hσ.eq_iff] using c1 i
    · have : d v = 0 := by by_contra h0; exact hv (h1 v (by omega))
      rw [this, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ hs => hv ⟨_, hs⟩
  · intro v
    by_cases hv : ∃ i, τ i = v
    · obtain ⟨i, rfl⟩ := hv
      simpa only [hτ.eq_iff] using c2 i
    · have : t v = 0 := by by_contra h0; exact hv (h2 v (by omega))
      rw [this, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ hs => hv ⟨_, hs⟩
  · intro i j
    by_cases hi : ∃ i0, σ i0 = i
    · by_cases hj : ∃ j0, τ j0 = j
      · obtain ⟨i0, rfl⟩ := hi
        obtain ⟨j0, rfl⟩ := hj
        simpa only [hσ.eq_iff, hτ.eq_iff] using c3 i0 j0
      · rw [Finset.filter_eq_empty_iff.mpr]
        · simp
        · rintro s - ⟨-, h⟩; exact hj ⟨_, h⟩
    · rw [Finset.filter_eq_empty_iff.mpr]
      · simp
      · rintro s - ⟨h, -⟩; exact hi ⟨_, h⟩
  · intro g hg k b c k' b' c' h
    exact c4 (fun i j => g (σ i) (τ j)) hg k b c k' b' c' (hσ h)
  · intro g hg k b c k' b' c' h
    exact c5 (fun i j => g (σ i) (τ j)) hg k b c k' b' c' (hτ h)
  · intro a b h k k'
    exact c6 (fun i => a (σ i)) (fun j => b (τ j)) h k k'

theorem support_labels {n : ℕ} (d : Fin n → ℕ) :
    ∃ σ : Fin (univ.filter fun i => 0 < d i).card → Fin n, Function.Injective σ ∧
      (∀ v, 0 < d v → ∃ i, σ i = v) ∧ (∀ i, 0 < d (σ i)) ∧ ∑ i, d (σ i) = ∑ v, d v := by
  classical
  let f := (univ.filter fun i => 0 < d i).orderEmbOfFin rfl
  have hr : ∀ v, 0 < d v → ∃ i, f i = v := by
    intro v hv
    have : v ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]; simpa using hv
    exact this
  have hp : ∀ i, 0 < d (f i) := by
    intro i
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (univ.filter fun i => 0 < d i) rfl i)).2
  refine ⟨f, f.injective, hr, hp, ?_⟩
  have h1 : ∑ i, d (f i) = ∑ v ∈ univ.map f.toEmbedding, d v := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro v _ hv
  by_contra h0
  obtain ⟨i, hi⟩ := hr v (by omega)
  exact hv (by simp only [mem_map, mem_univ, true_and]; exact ⟨i, hi⟩)

include hDes in
/-- Everything follows from the two families of positive degree sequences in `h1` and `h2`. -/
theorem all_designs
    (h1 : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m = e →
      2 ≤ d x → 2 ≤ t y → ¬ (d x = 2 ∧ t y = 2) →
      ¬ (∃ i, i ≠ x ∧ d i = 1 ∧ 3 ≤ d x ∧ 4 ≤ t y) →
      ¬ (∃ j, j ≠ y ∧ t j = 1 ∧ 4 ≤ d x ∧ 3 ≤ t y) →
      ¬ (∃ i j, i ≠ x ∧ j ≠ y ∧ d i = 2 ∧ t j = 2 ∧ 4 ≤ d x ∧ 4 ≤ t y) → Des n m e d t x y)
    (h2 : ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
      (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y →
      ((∀ i, d i ≤ 3) ∨ t y ≤ 5 ∧ ((∀ i, d i ≤ 10) ∧ (∀ j, t j ≤ 10) ∨ ∀ j, t j ≤ 3)) →
      Des n m e d t x y) :
    ∀ (e n m k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e → ∑ i, t i = 2 * e →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e →
      ((2 ≤ d x ∧ 2 ≤ t y) ∨ (d x = 1 ∧ 4 ≤ t y) ∨ (4 ≤ d x ∧ t y = 1)) → Des n m e d t x y := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e IH =>
  -- the half with `d x ≤ t y` when the characteristic is negative
  have half : ∀ (n m k : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
      ∑ i, d i = 2 * e → ∑ i, t i = 2 * e →
      (univ.filter fun i => 0 < d i).card + (univ.filter fun j => 0 < t j).card + k = e →
      0 < k → 2 ≤ d x → d x ≤ t y → Des n m e d t x y := by
    intro n m k d t x y sd st hc hk hx hxy
    have IH1 := fun e2 (he : e2 < e) k d t x y => IH e2 he n m k d t x y
    have IH2 := fun e2 (he : e2 < e) k d t x y => IH e2 he m n k d t x y
    by_cases a1 : 4 ≤ d x ∨ d x = 3 ∧ 6 ≤ t y
    · exact pc_loop Des hDes (k - 1) (by omega) d t sd st hc IH1 x y (by omega)
    by_cases a2 : d x = 2 ∧ t y = 2
    · exact case_two_two Des hDes d t sd st hc IH1 x y a2.1 a2.2
    by_cases a3 : (∀ i, d i ≤ 3) ∨
        t y ≤ 5 ∧ ((∀ i, d i ≤ 10) ∧ (∀ j, t j ≤ 10) ∨ ∀ j, t j ≤ 3)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := support_labels d
      obtain ⟨τ, t1, t2, t3, t4⟩ := support_labels t
      obtain ⟨x, rfl⟩ := s2 x (by omega)
      obtain ⟨y, rfl⟩ := t2 y (by omega)
      refine relabel Des hDes σ τ s1 t1 d t s2 t2 x y (h2 _ _ e _ _ x y s3 t3 (by rw [s4, sd])
        (by rw [t4, st]) (by omega) (by omega) (by omega) ?_)
      rcases a3 with a | ⟨a, ⟨b, c⟩ | c⟩
      · exact Or.inl fun i => a _
      · exact Or.inr ⟨a, Or.inl ⟨fun i => b _, fun i => c _⟩⟩
      · exact Or.inr ⟨a, Or.inr fun i => c _⟩
    push Not at a3
    obtain ⟨⟨z, hz⟩, a4⟩ := a3
    by_cases a5 : 6 ≤ t y
    · have hx2 : d x = 2 := by omega
      exact pc_two6 Des hDes (k - 1) (by omega) d t sd st hc IH1 z x y
        (by rintro rfl; omega) hx2 (by omega)
    obtain ⟨a6, g, hg⟩ := a4 (by omega)
    have hB : (∃ i, 11 ≤ d i) ∨ ∃ j, 11 ≤ t j := by
      by_contra! h
      obtain ⟨j, hj⟩ := a6 (fun i => by have := h.1 i; omega)
      have := h.2 j
      omega
    by_cases a7 : d x = 2
    · have a9 : 3 ≤ t y := by
        have : t y ≠ 2 := fun h => a2 ⟨a7, h⟩
        omega
      exact case_two Des hDes d t sd st hc IH1 x y hk a7 a9 hB ⟨z, hz⟩ ⟨g, hg⟩
    by_cases a8 : t y = 3
    · rcases hB with h | h
      · exact case_cubic Des hDes d t sd st hc IH1 x y hk (by omega) a8 h ⟨g, hg⟩
      · exact dual_design Des hDes (case_cubic Des hDes (k := k) t d st sd (by omega) IH2 y x hk a8
          (by omega) h ⟨z, hz⟩)
    · exact case_three Des hDes d t sd st hc IH1 x y hk (by omega) (by omega) hB ⟨z, hz⟩
  intro n m k d t x y sd st hc hG
  have IH1 := fun e2 (he : e2 < e) k d t x y => IH e2 he n m k d t x y
  have IH2 := fun e2 (he : e2 < e) k d t x y => IH e2 he m n k d t x y
  by_cases b1 : t y = 1
  · exact case_one Des hDes d t sd st hc IH1 x y (by omega) b1
  by_cases b2 : d x = 1
  · exact dual_design Des hDes (case_one Des hDes (k := k) t d st sd (by omega) IH2 y x (by omega) b2)
  by_cases b3 : 0 < k
  · rcases le_total (d x) (t y) with h | h
    · exact half n m k d t x y sd st hc b3 (by omega) h
    · exact dual_design Des hDes (half m n k t d y x st sd (by omega) b3 (by omega) h)
  by_cases b4 : d x = 2 ∧ t y = 2
  · exact case_two_two Des hDes d t sd st hc IH1 x y b4.1 b4.2
  by_cases b5 : ∃ j, j ≠ y ∧ t j = 1 ∧ 4 ≤ d x ∧ 3 ≤ t y
  · obtain ⟨h, p1, p2, p3, p4⟩ := b5
    exact pc_newface0 Des hDes k (by omega) d t sd st hc IH1 x y h p1.symm p2 (by omega)
  by_cases b6 : ∃ i, i ≠ x ∧ d i = 1 ∧ 3 ≤ d x ∧ 4 ≤ t y
  · obtain ⟨h, p1, p2, p3, p4⟩ := b6
    exact dual_design Des hDes (pc_newface0 Des hDes (k := k) k (by omega) t d st sd (by omega) IH2 y x h
      p1.symm p2 (by omega))
  by_cases b7 : ∃ i j, i ≠ x ∧ j ≠ y ∧ d i = 2 ∧ t j = 2 ∧ 4 ≤ d x ∧ 4 ≤ t y
  · obtain ⟨c, h, p1, p2, p3, p4, p5, p6⟩ := b7
    exact pc_digon0 Des hDes k (by omega) d t sd st hc IH1 x c y h p1.symm p2.symm p3 p4 (by omega)
  obtain ⟨σ, s1, s2, s3, s4⟩ := support_labels d
  obtain ⟨τ, t1, t2, t3, t4⟩ := support_labels t
  obtain ⟨x, rfl⟩ := s2 x (by omega)
  obtain ⟨y, rfl⟩ := t2 y (by omega)
  refine relabel Des hDes σ τ s1 t1 d t s2 t2 x y (h1 _ _ e _ _ x y s3 t3 (by rw [s4, sd])
    (by rw [t4, st]) (by omega) (by omega) (by omega) b4 ?_ ?_ ?_)
  · rintro ⟨i, p1, p⟩; exact b6 ⟨σ i, fun h => p1 (s1 h), p⟩
  · rintro ⟨i, p1, p⟩; exact b5 ⟨τ i, fun h => p1 (t1 h), p⟩
  · rintro ⟨i, j, p1, p2, p⟩
    exact b7 ⟨σ i, τ j, fun h => p1 (s1 h), fun h => p2 (t1 h), p⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573_c2.main := by
  intro h1 h2 e n m hn hm d t hd ht sd st hnm
  have cd : (univ.filter fun i => 0 < d i).card = n := by
    rw [Finset.filter_true_of_mem fun i _ => hd i]; simp
  have ct : (univ.filter fun i => 0 < t i).card = m := by
    rw [Finset.filter_true_of_mem fun i _ => ht i]; simp
  obtain ⟨x, hx⟩ : ∃ x, 3 ≤ d x := by
    by_contra! h
    have : ∑ i, d i ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => by have := h i; omega
    simp at this
    omega
  obtain ⟨y, hy⟩ : ∃ y, 3 ≤ t y := by
    by_contra! h
    have : ∑ i, t i ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => by have := h i; omega
    simp at this
    omega
  obtain ⟨V, F, c1, c2, c3, c4, c5, c6, -⟩ :=
    all_designs (fun n m e d t x y => 
      ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y) (fun _ _ _ _ _ _ _ => Iff.rfl) h1 h2
      e n m (e - n - m) d t x y sd st (by omega) (by omega)
  exact design_map V F c1 c2 c3 c4 c5 c6

end OMA.R_arxiv_2008_00573_c2_R1
