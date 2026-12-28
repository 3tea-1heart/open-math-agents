import OMAReductions.R_opg_5_flow_conjecture_R1_H1_R1

-- Reduction opg-5-flow-conjecture.R1.H1.R1.H2.R1 of step opg-5-flow-conjecture.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

open OMA.S_opg_5_flow_conjecture
open Finset
open scoped Classical

namespace OMA.R_opg_5_flow_conjecture_R1_H1_R1_H2_R1

/-
A structural reduction for Tutte's five-flow problem.
All cuts ignore loops. This lets the contractions keep the same vertex and
edge types. Contracted internal edges become loops, and unused labels become
isolated vertices. Zero contributions to cuts and vertex equations can thus be retained.

Proof outline
1. Prove an integer transshipment theorem by residual cuts. Applying it at
   capacities one and three converts a balanced vertex signing into a flow.
2. Derive a common signing from two edge sets with the specified parity.
3. Convert between modular and integer flows. Minimize the number of
   nonloop edges in a counterexample with fixed vertex and edge types.
4. Contract shores and match boundary flows up to a scalar. For a boundary
   of size three, two choices from three projective classes suffice. Two
   even edge sets covering the graph give those choices directly.
5. Delete independent edges and restore short circuits by translation.
   The remaining cut system satisfies the hypotheses of the signing lemma.

The signing condition is the five-flow instance of Jaeger's balanced
valuation criterion. The proof below derives the direction used here.
The matching argument is related to Steffen, Intersecting 1-factors and
nowhere-zero 5-flows, arXiv 1306.5645.
-/

-- Local flexibility. A modular flow is already given. Ask for a second
-- projective boundary value at a vertex of degree three. The proof below covers the
-- case when two even edge sets cover all the edges.
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V],
    28 ≤ Fintype.card V → ∀ t h : E → V,
    let D := fun S : Finset V => univ.filter fun e => ¬(t e ∈ S ↔ h e ∈ S)
    let evenSet := fun p : E → Bool => ∀ x, ((D {x}).filter fun e => p e = true).card % 2 = 0
    let good := fun f : E → ZMod 5 => (∀ e, f e ≠ 0) ∧ ∀ x : V,
      (∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))) = 0
    (∀ S, (D S).card = 0 ∨ 3 ≤ (D S).card) →
    (∀ x, (D {x}).card ≤ 3) →
    (∃ f, good f) →
    (¬∃ p q, evenSet p ∧ evenSet q ∧ ∀ i, p i = true ∨ q i = true) →
    ∀ x, (D {x}).card = 3 → ∀ a b, a ∈ D {x} → b ∈ D {x} → a ≠ b →
      ∃ f g, good f ∧ good g ∧ f a * g b ≠ g a * f b

-- A vertex signing problem on the cubic part. Every cut separating two
-- nonloop edges has size at least four. The next two conditions on even edge
-- sets and alternating matchings exclude all cycles through length six
-- after ignoring loops. For any pair of edge sets with the prescribed
-- parity, some cut has more than three fifths of its edges in each set.
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V],
    28 ≤ Fintype.card V → ∀ t h : E → V,
    let D := fun S : Finset V => univ.filter fun e => ¬(t e ∈ S ↔ h e ∈ S)
    let N := fun (p : E → Bool) (S : Finset V) => ((D S).filter fun e => p e = true).card
    let J := fun p => ∀ x, N p {x} % 2 = (D {x}).card % 2
    (∀ S, (D S).card = 0 ∨ 3 ≤ (D S).card) →
    (∀ x, (D {x}).card ≤ 3) →
    (∀ S : Finset V, ∀ i j, t i ≠ h i → t j ≠ h j →
      t i ∈ S → h i ∈ S → t j ∉ S → h j ∉ S → 4 ≤ (D S).card) →
    (∀ p : E → Bool, (∀ x, N p {x} % 2 = 0) → (∃ e, p e = true ∧ t e ≠ h e) →
      6 ≤ (univ.filter fun e => p e = true).card) →
    (∀ A B : Finset E, A.card = 3 → B.card = 3 → Disjoint A B →
      (∀ i ∈ A ∪ B, t i ≠ h i) →
      (∀ x, (D {x} ∩ A).card = (D {x} ∩ B).card ∧ (D {x} ∩ A).card ≤ 1) → False) →
    (∀ p q, J p → J q → ∃ S, 3 * (D S).card < 5 * min (N p S) (N q S)) →
      ∃ b : V → ℤ, (∀ x, |b x| = if (D {x}).card = 3 then 1 else 0) ∧
        ∀ S : Finset V, 5 * |∑ x ∈ S, b x| ≤ 3 * ((D S).card : ℤ)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R1_H1_R1.H2 := by
  intro hyp1 hyp2 V E _ _ _ t h hsize hbr _hnl hdegree _hsimple
  let divg (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))

  let bd (S : Finset V) (u v : V) : ℤ :=
    (if u ∈ S then 1 else 0) - (if v ∈ S then 1 else 0)

  let cap (t h : E → V) (c : E → ℤ) (S : Finset V) : ℤ :=
    ∑ e, |bd S (t e) (h e)| * c e

  let ok (c f : E → ℤ) : Prop :=
    ∀ e, -c e ≤ f e ∧ f e ≤ c e ∧ f e % 2 = c e % 2

  have cut_balance (t h : E → V) (f : E → ℤ) (S : Finset V) :
      (∑ x ∈ S, divg t h f x) = ∑ e, bd S (t e) (h e) * f e := by
    unfold divg
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_sub_distrib]
    simp [bd, sub_mul]

  have divg_univ [Fintype V] (t h : E → V) (f : E → ℤ) :
      ∑ x, divg t h f x = 0 := by
    simp [cut_balance, bd]

  have divg_mod (t h : E → V) {f g : E → ℤ} (hfg : ∀ e, f e % 2 = g e % 2) (x : V) :
      divg t h f x % 2 = divg t h g x % 2 := by
    unfold divg
    conv_lhs => rw [sum_int_mod]
    conv_rhs => rw [sum_int_mod]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    have he := hfg e
    split_ifs <;> omega

  have adjust (t h : E → V) {c f : E → ℤ} (hf : ok c f) (e : E) (d : ℤ)
      (hl : -c e ≤ f e + d) (hr : f e + d ≤ c e) (hd : d % 2 = 0) :
      ∃ g : E → ℤ, ok c g ∧ (∀ i, i ≠ e → g i = f i) ∧
        ∀ x, divg t h g x = divg t h f x +
          ((if t e = x then d else 0) - (if h e = x then d else 0)) := by
    classical
    let g : E → ℤ := fun i => if i = e then f i + d else f i
    refine ⟨g, ?_, fun i hi => if_neg hi, ?_⟩
    · intro i
      by_cases hi : i = e
      · subst i
        have hm := (hf e).2.2
        simp only [g, if_true]
        exact ⟨hl, hr, by omega⟩
      · simpa [g, hi] using hf i
    · intro x
      unfold divg; rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
      rw [sum_eq_single_of_mem e (mem_univ e)]
      · simp only [g, if_true]
        split_ifs <;> ring
      · intro i _ hi
        simp [g, hi]

  -- Each vertex in S can absorb two units from a using only edges internal to S.
  let routed (t h : E → V) (c f : E → ℤ) (a : V) (S : Finset V) : Prop :=
    ∀ v ∈ S, ∃ g : E → ℤ, ok c g ∧
      (∀ i, g i ≠ f i → t i ∈ S ∧ h i ∈ S) ∧
      ∀ x, divg t h g x = divg t h f x - (if a = x then 2 else 0) + (if v = x then 2 else 0)

  have routed_insert {t h : E → V} {c f : E → ℤ} {a : V} {S : Finset V}
      (hr : routed t h c f a S) {u v : V} (hu : u ∈ S) (hv : v ∉ S) (e : E)
      (d : ℤ) (hor : (t e = u ∧ h e = v ∧ d = -2) ∨ (t e = v ∧ h e = u ∧ d = 2))
      (hl : -c e ≤ f e + d) (hh : f e + d ≤ c e) :
      routed t h c f a (insert v S) := by
    intro w hw
    rcases mem_insert.mp hw with hw | hw
    · subst w
      obtain ⟨g, hg, hs, hdiv⟩ := hr u hu
      have ge : g e = f e := by
        by_contra hne
        obtain ⟨ht, hh'⟩ := hs e hne
        rcases hor with ⟨_, h, _⟩ | ⟨h, _, _⟩
        · exact hv (h ▸ hh')
        · exact hv (h ▸ ht)
      have hd : d % 2 = 0 := by rcases hor with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
      obtain ⟨g', hg', hs', hdiv'⟩ := adjust t h hg e d (ge.symm ▸ hl) (ge.symm ▸ hh) hd
      refine ⟨g', hg', ?_, ?_⟩
      · intro i hi
        by_cases he : i = e
        · subst i
          rcases hor with ⟨ht, hh', _⟩ | ⟨ht, hh', _⟩ <;> simp [ht, hh', hu]
        · have hp := hs i (by rwa [hs' i he] at hi)
          exact ⟨mem_insert_of_mem hp.1, mem_insert_of_mem hp.2⟩
      · intro x
        rw [hdiv', hdiv]
        rcases hor with ⟨ht, hh', hd'⟩ | ⟨ht, hh', hd'⟩ <;>
          rw [ht, hh', hd'] <;> split_ifs <;> omega
    · obtain ⟨g, hg, hs, hdiv⟩ := hr w hw
      exact ⟨g, hg, fun i hi => ⟨mem_insert_of_mem (hs i hi).1,
        mem_insert_of_mem (hs i hi).2⟩, hdiv⟩

  -- Each residual move transfers two units of divergence and preserves
  -- parity. Maximality forces all edges leaving this set to be saturated.
  have saturated (t h : E → V) {c f : E → ℤ} (hf : ok c f) (a : V) :
      ∃ S : Finset V, a ∈ S ∧ routed t h c f a S ∧
        (∑ x ∈ S, divg t h f x) = -cap t h c S := by
    classical
    let A := (univ : Finset (Finset V)).filter fun S => a ∈ S ∧ routed t h c f a S
    have hA : A.Nonempty := by
      refine ⟨{a}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self a, ?_⟩⟩
      intro v hv
      have hv' := mem_singleton.mp hv
      subst v
      exact ⟨f, hf, fun _ hn => (hn rfl).elim, fun _ => by omega⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image A Finset.card hA
    obtain ⟨ha, hr⟩ := (mem_filter.mp hS).2
    have block : ∀ v ∉ S, ¬routed t h c f a (insert v S) := by
      intro v hv hnew
      exact (not_le.mpr (card_lt_card (ssubset_insert hv)))
        (hmax _ (mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem ha, hnew⟩))
    refine ⟨S, ha, hr, ?_⟩
    unfold cap; rw [cut_balance, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨hl, hu, hm⟩ := hf e
    by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
    · simp [bd, ht, hh]
    · have hmin : f e = -c e := by
        by_contra hn
        exact block _ hh (routed_insert hr ht hh e (-2) (Or.inl ⟨rfl, rfl, rfl⟩)
          (by omega) (by omega))
      simp [bd, ht, hh, hmin]
    · have hmax' : f e = c e := by
        by_contra hn
        exact block _ ht (routed_insert hr hh ht e 2 (Or.inr ⟨rfl, rfl, rfl⟩)
          (by omega) (by omega))
      simp [bd, ht, hh, hmax']
    · simp [bd, ht, hh]

  -- Integer transshipment with symmetric edge bounds and prescribed parity.
  have realize (t h : E → V) (c : E → ℤ) (b : V → ℤ)
      (hc : ∀ i, 0 ≤ c i) (hb : ∑ x, b x = 0)
      (hp : ∀ x, b x % 2 = divg t h c x % 2)
      (hcut : ∀ S : Finset V, -cap t h c S ≤ ∑ x ∈ S, b x) :
      ∃ f, ok c f ∧ ∀ x, divg t h f x = b x := by
    classical
    let loss := fun f : E → ℤ => ∑ x, (divg t h f x - b x).toNat
    have hex : ∃ n : ℕ, ∃ f, ok c f ∧ loss f = n := by
      exact ⟨loss c, c, fun i => ⟨by have := hc i; omega, le_rfl, rfl⟩, rfl⟩
    obtain ⟨f, hf, heq⟩ := Nat.find_spec hex
    have hmin : ∀ g, ok c g → loss f ≤ loss g := by
      intro g hg
      rw [heq]
      exact Nat.find_min' hex ⟨g, hg, rfl⟩
    have hpar : ∀ x, divg t h f x % 2 = b x % 2 :=
      fun x => (divg_mod t h (fun e => (hf e).2.2) x).trans (hp x).symm
    have hle : ∀ a, divg t h f a ≤ b a := by
      intro a
      by_contra! hpos
      obtain ⟨S, ha, hr, hs⟩ := saturated t h hf a
      have hnonneg : ∀ v ∈ S, b v ≤ divg t h f v := by
        intro v hv
        by_contra! hneg
        have hva : v ≠ a := by rintro rfl; omega
        have ha2 : b a + 2 ≤ divg t h f a := by have := hpar a; omega
        have hv2 : divg t h f v + 2 ≤ b v := by have := hpar v; omega
        obtain ⟨g, hg, _, hgdiv⟩ := hr v hv
        apply (not_lt_of_ge (hmin g hg))
        unfold loss
        apply sum_lt_sum
        · intro x _
          rw [hgdiv]
          by_cases hvx : v = x
          · subst x
            simp only [if_true, if_neg hva.symm]
            omega
          · rw [if_neg hvx]
            split <;> omega
        · refine ⟨a, mem_univ _, ?_⟩
          rw [hgdiv, if_pos rfl, if_neg hva]
          omega
      have hlt := sum_lt_sum hnonneg ⟨a, ha, hpos⟩
      rw [hs] at hlt
      exact not_lt_of_ge (hcut S) hlt
    have hz : ∑ x, (divg t h f x - b x) = 0 := by
      rw [sum_sub_distrib, divg_univ, hb, sub_zero]
    have hzero := (sum_eq_zero_iff_of_nonpos
      (fun x (_ : x ∈ (univ : Finset V)) => sub_nonpos.mpr (hle x))).mp hz
    exact ⟨f, hf, fun x => sub_eq_zero.mp (hzero x (mem_univ _))⟩

  have divg_linear (t h : E → V) (f g z : E → ℤ) (k l : ℤ)
      (he : ∀ e, k * f e = g e + l * z e) (x : V) :
      k * divg t h f x = divg t h g x + l * divg t h z x := by
    unfold divg
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp [he, add_comm]

  let signedCuts (t h : E → V) (b : V → ℤ) : Prop :=
    (∀ x, b x % 2 = divg t h (fun _ => 1) x % 2) ∧
    ∀ S : Finset V, 5 * |∑ x ∈ S, b x| ≤ 3 * cap t h (fun _ => 1) S

  -- Realize b with unit bounds and -5b with bounds three. The two odd
  -- realizations give an integral circulation on taking (g + 5s)/2.
  have flow_of_signing (t h : E → V) (b : V → ℤ) (hs : signedCuts t h b) :
      ∃ f : E → ℤ, (∀ e, 0 < |f e| ∧ |f e| < 5) ∧ ∀ x, divg t h f x = 0 := by
    have hz : ∑ x, b x = 0 := by
      have := hs.2 univ
      simp only [cap, bd, mem_univ, if_true, sub_self, abs_zero, zero_mul, sum_const_zero,
        mul_zero] at this
      rw [abs_eq_max_neg] at this
      omega
    obtain ⟨s, hs1, hs2⟩ := realize t h (fun _ => 1) b (fun _ => by decide) hz hs.1
      (fun S => by have := hs.2 S; rw [abs_eq_max_neg] at this; omega)
    have hp3 : ∀ x, (-5 * b x) % 2 = divg t h (fun _ => 3) x % 2 := by
      intro x
      have h1 := hs.1 x
      have h3 := divg_mod t h (f := fun _ => 3) (g := fun _ => 1) (fun _ => by decide) x
      omega
    have hcut3 : ∀ S : Finset V, -cap t h (fun _ => 3) S ≤ ∑ x ∈ S, -5 * b x := by
      intro S
      have hc3 : cap t h (fun _ => 3) S = 3 * cap t h (fun _ => 1) S := by
        simp [cap, mul_sum, mul_comm]
      rw [hc3, ← mul_sum]
      have := hs.2 S
      rw [abs_eq_max_neg] at this
      omega
    obtain ⟨g, hg1, hg2⟩ := realize t h (fun _ => 3) (fun x => -5 * b x)
      (fun _ => by decide) (by rw [← mul_sum, hz, mul_zero]) hp3 hcut3
    let f : E → ℤ := fun e => (g e + 5 * s e) / 2
    have hf : ∀ e, 2 * f e = g e + 5 * s e := by
      intro e
      have h1 := (hs1 e).2.2
      have h3 := (hg1 e).2.2
      norm_num at h1 h3
      dsimp [f]
      omega
    refine ⟨f, ?_, ?_⟩
    · intro e
      have h1 := hs1 e
      have h3 := hg1 e
      have he := hf e
      norm_num at h1 h3
      rw [abs_eq_max_neg]
      omega
    · intro x
      have he := divg_linear t h f g s 2 5 hf x
      rw [hg2, hs2] at he
      omega

  have euler (t h : E → V) (p : E → ℤ) (hp : ∀ e, 0 ≤ p e)
      (heven : ∀ x, divg t h p x % 2 = 0) :
      ∃ f, ok p f ∧ ∀ x, divg t h f x = 0 := by
    refine realize t h p (fun _ => 0) hp (by simp) (fun x => (heven x).symm) ?_
    intro S
    unfold cap; rw [sum_const_zero, neg_nonpos]
    exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (hp e)

  have cut_bound (t h : E → V) (S : Finset V) (g p : E → ℤ) (hg : ∀ e, |g e| = p e) :
      |∑ x ∈ S, divg t h g x| ≤ cap t h p S := by
    rw [cut_balance]
    apply le_trans (abs_sum_le_sum_abs _ _)
    exact le_of_eq (sum_congr rfl fun i _ => by rw [abs_mul, hg])

  have cap_ne_one (t h : E → V) (hb : Bridgeless t h) (S : Finset V) :
      cap t h (fun _ => 1) S ≠ 1 := by
    classical
    let B := univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    have hcard : cap t h (fun _ => 1) S = (B.card : ℤ) := by
      have hB : (B.card : ℤ) = ∑ _e ∈ B, (1 : ℤ) := by simp
      unfold cap; rw [hB]
      unfold B
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S <;> simp [bd, h1, h2]
    intro hone
    have ho : B.card = 1 := by omega
    obtain ⟨e, he⟩ := card_eq_one.mp ho
    have aux : ∀ x y, AdjWithout t h e x y → (x ∈ S ↔ y ∈ S) := by
      rintro x y ⟨i, hi, ho⟩
      have hin : t i ∈ S ↔ h i ∈ S := by
        by_contra hn
        have : i ∈ B := mem_filter.mpr ⟨mem_univ _, hn⟩
        rw [he] at this
        exact hi (mem_singleton.mp this)
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hin
      · exact hin.symm
    have walk : ∀ y, Relation.ReflTransGen (AdjWithout t h e) (t e) y → (t e ∈ S ↔ y ∈ S) := by
      intro y hy
      induction hy with
      | refl => exact Iff.rfl
      | tail _ hxy ih => exact ih.trans (aux _ _ hxy)
    have heB : e ∈ B := by simp [he]
    exact (mem_filter.mp heB).2 (walk _ (hb e))

  let joinMask (t h : E → V) (p : E → ℤ) : Prop :=
    (∀ e, 0 ≤ p e ∧ p e ≤ 1) ∧
    ∀ x, divg t h p x % 2 = divg t h (fun _ => 1) x % 2

  -- Euler-orient two parity masks together. Splitting the orientation
  -- gives the same divergence on both masks after reversing one.
  have pair_signs (t h : E → V) (p q : E → ℤ)
      (hp : joinMask t h p) (hq : joinMask t h q) :
      ∃ b : V → ℤ, (∀ x, b x % 2 = divg t h (fun _ => 1) x % 2) ∧
        (∀ S : Finset V, |∑ x ∈ S, b x| ≤ min (cap t h p S) (cap t h q S)) := by
    let c : E → ℤ := fun e => p e + q e
    have hc : ∀ e, 0 ≤ c e := fun e => add_nonneg (hp.1 e).1 (hq.1 e).1
    have hpar : ∀ x, divg t h c x % 2 = 0 := by
      intro x
      have h := divg_linear t h c p q 1 1 (fun e => by simp [c]) x
      have h1 := hp.2 x
      have h2 := hq.2 x
      omega
    obtain ⟨f, hf, hf0⟩ := euler t h c hc hpar
    let g := fun e => if p e - q e ≤ f e then p e else -p e
    let r := fun e => g e - f e
    have hsplit : ∀ e, |g e| = p e ∧ |r e| = q e ∧ g e % 2 = p e % 2 := by
      intro e
      have h1 := hp.1 e
      have h2 := hq.1 e
      have h3 := hf e
      dsimp only [c] at h3
      dsimp only [g, r]
      simp only [abs_eq_max_neg]
      split_ifs <;> omega
    have hd : ∀ x, divg t h g x = divg t h r x := by
      intro x
      have hh := divg_linear t h g r f 1 1 (fun e => by dsimp [r]; ring) x
      simpa [hf0] using hh
    refine ⟨divg t h g, fun x =>
      (divg_mod t h (fun i => (hsplit i).2.2) x).trans (hp.2 x), ?_⟩
    intro S
    refine le_min (cut_bound t h S g p (fun e => (hsplit e).1)) ?_
    simp only [hd]
    exact cut_bound t h S r q fun e => (hsplit e).2.1

  have sparse_pair (t h : E → V) (p q : E → ℤ)
      (hp : joinMask t h p) (hq : joinMask t h q)
      (hs : ∀ S, 5 * min (cap t h p S) (cap t h q S) ≤ 3 * cap t h (fun _ => 1) S) :
      ∃ f : E → ℤ, (∀ e, 0 < |f e| ∧ |f e| < 5) ∧ ∀ x, divg t h f x = 0 := by
    obtain ⟨b, hb, hcut⟩ := pair_signs t h p q hp hq
    exact flow_of_signing t h b ⟨hb, fun S =>
      (mul_le_mul_of_nonneg_left (hcut S) (by decide : (0 : ℤ) ≤ 5)).trans (hs S)⟩

  let remDiv (t h : E → V) (f : E → ZMod 5) (x : V) : ZMod 5 :=
    ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))

  let modGood (t h : E → V) : Prop :=
    ∃ f : E → ZMod 5, (∀ e, f e ≠ 0) ∧ ∀ x, remDiv t h f x = 0

  have cast_divg (t h : E → V) (f : E → ℤ) (x : V) :
      (divg t h f x : ZMod 5) = remDiv t h (fun i => f i) x := by
    simp [divg, remDiv, Int.cast_ite]

  have mod_of_int (t h : E → V)
      (he : ∃ f : E → ℤ, (∀ e, 0 < |f e| ∧ |f e| < 5) ∧ ∀ x, divg t h f x = 0) :
      modGood t h := by
    obtain ⟨f, hf, hd⟩ := he
    refine ⟨fun e => f e, ?_, fun x => by rw [← cast_divg, hd, Int.cast_zero]⟩
    intro e hz
    have h1 := hf e
    rw [abs_eq_max_neg] at h1
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) 5).mp hz
    norm_num at h2
    omega

  -- For positive representatives z, the vector 2z - 5 has divergence
  -- divisible by five and absolute value at most three.
  have mod_to_int (t h : E → V) (hm : modGood t h) :
      ∃ f : E → ℤ, (∀ e, 0 < |f e| ∧ |f e| < 5) ∧ ∀ x, divg t h f x = 0 := by
    obtain ⟨z, hn, hd⟩ := hm
    let r := fun i => 2 * ((z i).val : ℤ) - 5
    have hr : ∀ i, |r i| ≤ 3 ∧ r i % 2 = 1 := by
      intro i
      have hl := (z i).val_lt
      have hz : (z i).val ≠ 0 := by simpa using hn i
      dsimp only [r]
      rw [abs_eq_max_neg]
      omega
    have hcast : ∀ i, (r i : ZMod 5) = 2 * z i := by
      intro i
      simp [r, show (5 : ZMod 5) = 0 by decide]
    let b := fun x => divg t h r x / 5
    have hb : ∀ x, 5 * b x = divg t h r x := by
      intro x
      apply Int.mul_ediv_cancel'
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      rw [cast_divg]
      have he : remDiv t h (fun i => (r i : ZMod 5)) x = 2 * remDiv t h z x := by
        unfold remDiv
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [hcast]
        split_ifs <;> ring
      rw [he, hd, mul_zero]
    refine flow_of_signing t h b ⟨?_, ?_⟩
    · intro x
      have hp := divg_mod t h (f := r) (g := fun _ => 1) (fun i => (hr i).2) x
      have he := hb x
      omega
    · intro S
      have h1 := cut_bound t h S r (fun e => |r e|) (fun _ => rfl)
      have h2 : cap t h (fun e => |r e|) S ≤ 3 * cap t h (fun _ => 1) S := by
        unfold cap
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_one, mul_comm (3 : ℤ)]
        exact mul_le_mul_of_nonneg_left (hr i).1 (abs_nonneg _)
      have he : 5 * (∑ x ∈ S, b x) = ∑ x ∈ S, divg t h r x := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => hb x
      rw [← he, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 5)] at h1
      exact h1.trans h2

  let cross (t h : E → V) (S : Finset V) : Finset E :=
    univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))

  have cap_card (t h : E → V) (S : Finset V) :
      cap t h (fun _ => 1) S = ((cross t h S).card : ℤ) := by
    have hB : ((cross t h S).card : ℤ) = ∑ _e ∈ cross t h S, (1 : ℤ) := by simp
    unfold cap; rw [hB]; unfold cross; rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S <;> simp [bd, h1, h2]

  have rem_balance (t h : E → V) (S : Finset V) (f : E → ZMod 5) :
      (∑ x ∈ S, remDiv t h f x) =
        ∑ e ∈ cross t h S, (if t e ∈ S then f e else -f e) := by
    unfold cross; rw [sum_filter]
    unfold remDiv
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_sub_distrib]
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S <;> simp [h1,h2]

  have rem_eq_local (t h : E → V) (x : V) (f g : E → ZMod 5)
      (he : ∀ e, t e = x ∨ h e = x → f e = g e) :
      remDiv t h f x = remDiv t h g x := by
    refine sum_congr rfl fun e _ => ?_
    by_cases ht : t e = x
    · rw [he e (.inl ht)]
    by_cases hh : h e = x
    · rw [he e (.inr hh)]
    simp [ht, hh]

  have rem_scale (t h : E → V) (x : V) (g : E → ZMod 5) (k : ZMod 5) :
      remDiv t h (fun i => k * g i) x = k * remDiv t h g x := by
    unfold remDiv
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

  -- On a two-edge boundary, matching the first value forces the other.
  have glue_scale (t h : E → V) (S : Finset V)
      (hsmall : (cross t h S).card ≤ 2) (hn : (cross t h S).card ≠ 1)
      (f g : E → ZMod 5) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
      (h1 : ∀ x ∈ S, remDiv t h f x = 0)
      (h2 : ∀ x ∉ S, remDiv t h g x = 0) :
      ∃ k : ZMod 5, k ≠ 0 ∧ ∀ e ∈ cross t h S, f e = k * g e := by
    classical
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    by_cases hempty : (cross t h S).card = 0
    · exact ⟨1, one_ne_zero, by simp [card_eq_zero.mp hempty]⟩
    obtain ⟨a, b, hne, hab⟩ := card_eq_two.mp (show (cross t h S).card = 2 by omega)
    let k := f a / g a
    have he : f a = k * g a := (div_mul_cancel₀ _ (hg a)).symm
    refine ⟨k, div_ne_zero (hf _) (hg _), ?_⟩
    let r := fun i => k * g i
    have hz : ∑ x, remDiv t h r x = 0 := by
      rw [rem_balance]
      simp [cross]
    have hrs : ∑ x ∈ univ \ S, remDiv t h r x = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [show r = (fun i => k * g i) from rfl, rem_scale, h2 x (mem_sdiff.mp hx).2, mul_zero]
    have hy := sum_sdiff (subset_univ S) (f := remDiv t h r)
    rw [hz, hrs, zero_add] at hy
    have heq : ∑ x ∈ S, remDiv t h f x = ∑ x ∈ S, remDiv t h r x :=
      (sum_eq_zero h1).trans hy.symm
    rw [rem_balance, rem_balance, hab, sum_pair hne, sum_pair hne] at heq
    have ha : f a = r a := he
    rw [ha, add_right_inj] at heq
    intro i hi
    rw [hab, mem_insert, mem_singleton] at hi
    rcases hi with ha' | hb'
    · rw [ha']; exact he
    · rw [hb']
      change f b = r b
      split_ifs at heq <;> simpa using heq

  have stitch (t h : E → V) (S : Finset V)
      (f g : E → ZMod 5) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
      (h1 : ∀ x ∈ S, remDiv t h f x = 0)
      (h2 : ∀ x ∉ S, remDiv t h g x = 0) (k : ZMod 5) (hk : k ≠ 0)
      (he : ∀ i ∈ cross t h S, f i = k * g i) : modGood t h := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let z := fun i => if t i ∈ S ∨ h i ∈ S then f i else k * g i
    refine ⟨z, fun i => ?_, fun x => ?_⟩
    · unfold z
      split
      · exact hf i
      · exact mul_ne_zero hk (hg i)
    · by_cases hx : x ∈ S
      · rw [← h1 x hx]
        apply rem_eq_local
        intro i hi
        exact if_pos (by rcases hi with h' | h' <;> simp [h', hx])
      · rw [rem_eq_local t h x z (fun i => k * g i), rem_scale, h2 x hx, mul_zero]
        intro i hi
        dsimp only [z]
        split
        · rename_i hmem
          apply he
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_⟩
          rcases hi with rfl | rfl <;> tauto
        · rfl

  have glue (t h : E → V) (S : Finset V)
      (hsmall : (cross t h S).card ≤ 2) (hn : (cross t h S).card ≠ 1)
      (f g : E → ZMod 5) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
      (h1 : ∀ x ∈ S, remDiv t h f x = 0)
      (h2 : ∀ x ∉ S, remDiv t h g x = 0) : modGood t h := by
    obtain ⟨k, hk, he⟩ := glue_scale t h S hsmall hn f g hf hg h1 h2
    exact stitch t h S f g hf hg h1 h2 k hk he

  let admiss (t h : E → V) : Prop :=
    (∀ S : Finset V, (cross t h S).card ≠ 1) ∧ (∀ x, (cross t h {x}).card ≤ 3)

  let live (t h : E → V) : Finset E := univ.filter fun i => t i ≠ h i

  let leastBad (t h : E → V) : Prop :=
    admiss t h ∧ ¬modGood t h ∧
      ∀ l r : E → V, admiss l r → (live l r).card < (live t h).card → modGood l r

  have minimal_bad (t h : E → V) (ha : admiss t h) (hb : ¬modGood t h) :
      ∃ l r : E → V, leastBad l r := by
    classical
    have hex : ∃ n, ∃ l r : E → V, admiss l r ∧ ¬modGood l r ∧ (live l r).card = n :=
      ⟨_, t, h, ha, hb, rfl⟩
    obtain ⟨l, r, hl, hr, he⟩ := Nat.find_spec hex
    refine ⟨l, r, hl, hr, ?_⟩
    intro l' r' ha' hlt
    by_contra hn
    rw [he] at hlt
    exact not_lt_of_ge (Nat.find_min' hex ⟨l', r', ha', hn, rfl⟩) hlt

  have shrink_live (t h : E → V) (w : V → V) (i : E)
      (hne : t i ≠ h i) (he : w (t i) = w (h i)) :
      (live (w ∘ t) (w ∘ h)).card < (live t h).card := by
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, fun eq => (mem_filter.mp hj).2 (congrArg w eq)⟩
    · intro hi
      exact (mem_filter.mp (hi (mem_filter.mpr ⟨mem_univ i, hne⟩))).2 he

  have map_cross (t h : E → V) (w : V → V) (S : Finset V) :
      cross (w ∘ t) (w ∘ h) S = cross t h (univ.filter fun x => w x ∈ S) := by
    ext i
    simp [cross]

  have map_div (t h : E → V) (w : V → V) (x : V) (hw : ∀ y, w y = x ↔ y = x)
      (f : E → ZMod 5) :
      remDiv t h f x = remDiv (w ∘ t) (w ∘ h) f x := by
    simp [remDiv, hw]

  -- Collapse the complementary shore. Preserve all labels so that the
  -- induction only needs a smaller number of nonloop edges.
  have shore_data (t h : E → V) (hm : leastBad t h) (S : Finset V)
      (hs : (cross t h S).card ≤ 3) (i : E) (he : t i ≠ h i)
      (ht : t i ∉ S) (hh : h i ∉ S) :
      ∃ (l r : E → V) (y : V), admiss l r ∧ modGood l r ∧
        cross l r {y} = cross t h S ∧
        (∀ A, ∃ B, cross l r A = cross t h B) ∧
        ∀ (f : E → ZMod 5) (x : V), x ∈ S → remDiv t h f x = remDiv l r f x := by
    let w := fun x => if x ∈ S then x else t i
    have hw : ∀ x, x ≠ t i → ∀ y, w y = x ↔ y = x ∧ x ∈ S := by
      intro x hn y
      by_cases hy : y ∈ S
      · simp [w, hy]
        rintro rfl
        exact hy
      · simp [w, hy, Ne.symm hn]
        rintro rfl hmem
        exact hy hmem
    have hcs : cross (w ∘ t) (w ∘ h) {t i} = cross t h S := by
      have hw' : ∀ y, w y = t i ↔ y ∉ S := by
        intro y
        by_cases hy : y ∈ S
        · have hne : y ≠ t i := by rintro rfl; exact ht hy
          simp [w, hy, hne]
        · simp [w, hy]
      ext j
      simp only [cross, mem_filter, mem_univ, true_and, Function.comp_apply,
        mem_singleton, hw', not_iff_not]
    have ha : admiss (w ∘ t) (w ∘ h) := by
      constructor
      · intro A
        rw [map_cross]
        exact hm.1.1 _
      · intro x
        by_cases hx : x = t i
        · subst x
          rw [hcs]
          omega
        · by_cases hin : x ∈ S
          · have hcs : cross (w ∘ t) (w ∘ h) {x} = cross t h {x} := by
              ext j
              simp [cross, hw x hx, hin]
            rw [hcs]
            exact hm.1.2 x
          · have hcs : cross (w ∘ t) (w ∘ h) {x} = ∅ := by
              ext j
              simp [cross, hw x hx, hin]
            simp [hcs]
    have hlt := shrink_live t h w i he (by simp [w, hh])
    refine ⟨w ∘ t, w ∘ h, t i, ha, hm.2.2 _ _ ha hlt, hcs, fun A => ⟨_, map_cross t h w A⟩, ?_⟩
    intro f x hx
    have hn : x ≠ t i := by rintro rfl; exact ht hx
    exact map_div t h w x (fun y => by simp [hw x hn, hx]) f

  have solve_shore (t h : E → V) (hm : leastBad t h) (S : Finset V)
      (hs : (cross t h S).card ≤ 2) (i : E) (he : t i ≠ h i)
      (ht : t i ∉ S) (hh : h i ∉ S) :
      ∃ f : E → ZMod 5, (∀ j, f j ≠ 0) ∧ ∀ x ∈ S, remDiv t h f x = 0 := by
    obtain ⟨l, r, y, _, ⟨f, hf, hf0⟩, _, _, hlocal⟩ :=
      shore_data t h hm S (by omega) i he ht hh
    exact ⟨f, hf, fun x hx => (hlocal f x hx).trans (hf0 x)⟩

  have large_split (t h : E → V) (hm : leastBad t h) (S : Finset V)
      (i j : E) (hi : t i ≠ h i) (hj : t j ≠ h j)
      (hi1 : t i ∈ S) (hi2 : h i ∈ S) (hj1 : t j ∉ S) (hj2 : h j ∉ S) :
      3 ≤ (cross t h S).card := by
    by_contra! hs
    have hs' : (cross t h S).card ≤ 2 := by omega
    obtain ⟨f, hf, h1⟩ := solve_shore t h hm S hs' j hj hj1 hj2
    have he : cross t h Sᶜ = cross t h S := by
      ext k
      simp [cross, not_iff_not]
    obtain ⟨g, hg, h2⟩ := solve_shore t h hm Sᶜ (by rwa [he]) i hi
      (by simp [hi1]) (by simp [hi2])
    exact hm.2.1 (glue t h S hs' (hm.1.1 S) f g hf hg h1 (fun x hx => h2 x (by simpa using hx)))

  have at_edge (t h : E → V) (v : V) (a : E) (ha : a ∈ cross t h {v}) :
      ∃ y, v ≠ y ∧ ((t a = v ∧ h a = y) ∨ (t a = y ∧ h a = v)) := by
    simp only [cross, mem_filter, mem_univ, true_and, mem_singleton] at ha
    by_cases ht : t a = v
    · exact ⟨h a, fun hv => ha (iff_of_true ht hv.symm), .inl ⟨ht,rfl⟩⟩
    · have hh : h a = v := by tauto
      exact ⟨t a, Ne.symm ht, .inr ⟨rfl,hh⟩⟩

  -- Merge a bivalent vertex into one neighbor. Its two incident values
  -- can then be made to cancel without affecting any other equation.
  have no_deg_two (t h : E → V) (hm : leastBad t h) (v : V) :
      (cross t h {v}).card ≠ 2 := by
    classical
    intro htwo
    obtain ⟨a, b, hab, hv⟩ := card_eq_two.mp htwo
    obtain ⟨y, hne, hor⟩ := at_edge t h v a (by simp [hv])
    let w := fun x => if x = v then y else x
    have hta : w (t a) = y ∧ w (h a) = y := by
      rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [w, ht, hh]
    have hdeg : (cross (w ∘ t) (w ∘ h) {y}).card ≤ 3 := by
      have sub : cross (w ∘ t) (w ∘ h) {y} ⊆ insert b ((cross t h {y}).erase a) := by
        intro i hi
        have hia : i ≠ a := by
          rintro rfl
          simp [cross, hta] at hi
        by_cases hib : i = b
        · exact mem_insert.mpr (Or.inl hib)
        refine mem_insert_of_mem (mem_erase.mpr ⟨hia, ?_⟩)
        have hlocal : t i = v ↔ h i = v := by
          by_contra hn
          have hi' : i ∈ cross t h {v} := by simpa [cross] using hn
          simp [hv, hia, hib] at hi'
        simp only [cross, mem_filter, mem_univ, true_and, mem_singleton,
          Function.comp_apply, w] at hi ⊢
        by_cases ht : t i = v
        · simp [ht, hlocal.mp ht] at hi
        · simpa [ht, mt hlocal.mpr ht] using hi
      have ha : a ∈ cross t h {y} := by
        rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [cross, ht, hh, hne]
      have hle := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_erase_of_mem ha] at hle
      have h3 := hm.1.2 y
      omega
    have hw : ∀ x, x ≠ v → x ≠ y → ∀ z, w z = x ↔ z = x := by
      intro x hx hy z
      by_cases hz : z = v
      · simp [w, hz, Ne.symm hy, Ne.symm hx]
      · simp [w, hz]
    have ha : admiss (w ∘ t) (w ∘ h) := by
      constructor
      · intro S
        rw [map_cross]
        exact hm.1.1 _
      intro x
      by_cases hy : x = y
      · rwa [hy]
      by_cases hx : x = v
      · have hem : cross (w ∘ t) (w ∘ h) {v} = ∅ := by
          have hv' : ∀ z, w z ≠ v := by
            intro z
            unfold w
            split
            · exact Ne.symm hne
            · assumption
          ext i
          simp [cross, hv']
        simp [hx, hem]
      · have heq : cross (w ∘ t) (w ∘ h) {x} = cross t h {x} := by
          ext i
          simp [cross, hw x hx hy]
        rw [heq]
        exact hm.1.2 x
    have hta' : t a ≠ h a := by
      rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hne, Ne.symm hne]
    obtain ⟨f, hf, hd⟩ := hm.2.2 _ _ ha
      (shrink_live t h w a hta' (hta.1.trans hta.2.symm))
    let z := if t b = v then f b else -f b
    let g := fun i => if i = a then (if t a = v then -z else z) else f i
    have hg : ∀ i, g i ≠ 0 := by
      intro i
      dsimp only [g,z]
      split_ifs <;> simp [hf]
    have hg0 : ∀ x, x ≠ y → remDiv t h g x = 0 := by
      intro x hy
      by_cases hx : x = v
      · subst x
        have he := rem_balance t h {v} g
        rw [sum_singleton, hv, sum_pair hab] at he
        rw [he]
        simp only [mem_singleton, g, Ne.symm hab, if_false, if_true, z]
        split_ifs <;> ring
      · rw [rem_eq_local t h x g f, map_div t h w x (hw x hx hy)]
        · exact hd x
        · intro i hi
          apply if_neg
          rintro rfl
          rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, Ne.symm hx, Ne.symm hy] at hi
    apply hm.2.1
    refine ⟨g, hg, fun x => ?_⟩
    by_cases hxy : x = y
    · subst x
      have he := rem_balance t h univ g
      rw [sum_eq_single y (fun i _ hi => hg0 i hi) (by simp)] at he
      simpa [cross] using he
    · exact hg0 x hxy

  have edge_inside (t h : E → V) (hm : leastBad t h) (S : Finset V)
      (hs : (cross t h S).card = 2) :
      ∃ i, t i ≠ h i ∧ t i ∈ S ∧ h i ∈ S := by
    classical
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (cross t h S).card)
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ S, a ∈ cross t h {x} := by
      have hn := (mem_filter.mp ha).2
      by_cases ht : t a ∈ S
      · have hh : h a ≠ t a := by rintro he; exact hn (by rw [he])
        exact ⟨t a, ht, by simp [cross, hh]⟩
      · have hh : h a ∈ S := by tauto
        have hne : t a ≠ h a := by rintro he; exact hn (by rw [he])
        exact ⟨h a, hh, by simp [cross, hne]⟩
    by_contra! hn
    have hsub : cross t h {x} ⊆ cross t h S := by
      intro i hi
      obtain ⟨y, hne, hor⟩ := at_edge t h x i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have he : t i ≠ h i := by
        rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hne,Ne.symm hne]
      intro heq
      have hmem : t i ∈ S ∨ h i ∈ S := by
        rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hx]
      exact hn i he (hmem.elim id heq.mpr) (hmem.elim heq.mp id)
    have hle := card_le_card hsub
    have h1 := hm.1.1 {x}
    have h2 := no_deg_two t h hm x
    have hp := card_pos.mpr (show (cross t h {x}).Nonempty from ⟨a,hax⟩)
    omega

  have no_two_split (t h : E → V) (hm : leastBad t h) (S : Finset V) :
      (cross t h S).card ≠ 2 := by
    intro hs
    have hc : cross t h Sᶜ = cross t h S := by ext e; simp [cross,not_iff_not]
    obtain ⟨i, hi, hi1, hi2⟩ := edge_inside t h hm S hs
    obtain ⟨j, hj, hj1, hj2⟩ := edge_inside t h hm Sᶜ (by rwa [hc])
    have h3 := large_split t h hm S i j hi hj hi1 hi2
      (by simpa using hj1) (by simpa using hj2)
    omega

  let flex : Prop :=
    ∀ t h : E → V, admiss t h → (∀ S, (cross t h S).card ≠ 2) → modGood t h → ∀ x, (cross t h {x}).card = 3 →
      ∀ a b, a ∈ cross t h {x} → b ∈ cross t h {x} → a ≠ b →
        ∃ f g : E → ZMod 5, (∀ i, f i ≠ 0) ∧ (∀ u, remDiv t h f u = 0) ∧
          (∀ i, g i ≠ 0) ∧ (∀ u, remDiv t h g u = 0) ∧ f a * g b ≠ g a * f b

  let onSide (t h : E → V) (S : Finset V) (f : E → ZMod 5) : Prop :=
    (∀ i, f i ≠ 0) ∧ ∀ x ∈ S, remDiv t h f x = 0

  have twoWays (t h : E → V) (hm : leastBad t h) (hf : flex) (S : Finset V)
      (hs : (cross t h S).card = 3) (i : E) (he : t i ≠ h i)
      (ht : t i ∉ S) (hh : h i ∉ S) (a b : E)
      (ha : a ∈ cross t h S) (hb : b ∈ cross t h S) (hne : a ≠ b) :
      ∃ f g, onSide t h S f ∧ onSide t h S g ∧ f a * g b ≠ g a * f b := by
    obtain ⟨l, r, y, hA, hG, hcs, hproj, hlocal⟩ := shore_data t h hm S hs.le i he ht hh
    have htwo : ∀ A, (cross l r A).card ≠ 2 := by
      intro A
      obtain ⟨B, hB⟩ := hproj A
      rw [hB]
      exact no_two_split t h hm B
    obtain ⟨f,g,h1,h2,h3,h4,h5⟩ := hf l r hA htwo hG y (by rwa [hcs]) a b
      (by rwa [hcs]) (by rwa [hcs]) hne
    exact ⟨f,g,⟨h1, fun x hx => (hlocal f x hx).trans (h2 x)⟩,
      ⟨h3, fun x hx => (hlocal g x hx).trans (h4 x)⟩, h5⟩

  have two_of_three : ∀ a b c d u : ZMod 5, u ≠ 0 →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ u → b ≠ u → c ≠ u → d ≠ u →
      a ≠ b → c ≠ d → (a = c ∨ a = d ∨ b = c ∨ b = d) := by
    intro a b c d u hu ha hb hc hd hau hbu hcu hdu hab hcd
    by_contra! hn
    obtain ⟨hac,had,hbc,hbd⟩ := hn
    have h6 : ({a,b,c,d,u,0} : Finset (ZMod 5)).card = 6 := by
      simp [card_insert_of_notMem, hab,hac,had,hau,ha,hbc,hbd,hbu,hb,hcd,hcu,hc,hdu,hd,hu]
    have h5 := card_le_univ ({a,b,c,d,u,0} : Finset (ZMod 5))
    rw [ZMod.card, h6] at h5
    omega

  have three_sum (t h : E → V) (S : Finset V) (a b c : E)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : cross t h S = {a,b,c})
      (f : E → ZMod 5) (hs : onSide t h S f ∨ onSide t h Sᶜ f) :
      let s := fun i => if t i ∈ S then (1 : ZMod 5) else -1
      s a * f a + (s b * f b + s c * f c) = 0 := by
    classical
    have hz : ∑ x ∈ S, remDiv t h f x = 0 := by
      rcases hs with hf | hf
      · exact sum_eq_zero hf.2
      have hall : ∑ x, remDiv t h f x = 0 := by rw [rem_balance]; simp [cross]
      have hr : ∑ x ∈ univ \ S, remDiv t h f x = 0 :=
        sum_eq_zero fun x hx => hf.2 x (by simpa using (mem_sdiff.mp hx).2)
      have hsum := sum_sdiff (subset_univ S) (f := remDiv t h f)
      rwa [hr, zero_add, hall] at hsum
    rw [rem_balance, ht, sum_insert (by simp [hab,hac]), sum_pair hbc] at hz
    simpa [ite_mul] using hz

  have forbidden (t h : E → V) (S : Finset V) (a b c : E)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : cross t h S = {a,b,c}) :
      ∃ u : ZMod 5, u ≠ 0 ∧ ∀ f, onSide t h S f ∨ onSide t h Sᶜ f → f a ≠ u * f b := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let s := fun i => if t i ∈ S then (1 : ZMod 5) else -1
    have hn : ∀ i, s i ≠ 0 := by intro i; unfold s; split <;> simp
    refine ⟨-s a * s b, mul_ne_zero (neg_ne_zero.mpr (hn a)) (hn b), ?_⟩
    intro f hf he
    have hz : s a * f a + (s b * f b + s c * f c) = 0 :=
      three_sum t h S a b c hab hac hbc ht f hf
    have he1 : s a * (-s a * s b) = -s b := by
      unfold s
      split_ifs <;> ring
    have hnz := mul_ne_zero (hn c) (hf.elim (fun h => h.1 c) (fun h => h.1 c))
    rw [he, ← mul_assoc, he1, neg_mul, neg_add_cancel_left] at hz
    exact hnz hz

  -- At a three-edge boundary one ratio is forbidden by conservation.
  -- Two pairs of the remaining three possibilities must intersect.
  have agree_pair (t h : E → V) (S : Finset V) (a b c : E)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : cross t h S = {a,b,c})
      (hl : ∃ f g, onSide t h S f ∧ onSide t h S g ∧ f a * g b ≠ g a * f b)
      (hr : ∃ f g, onSide t h Sᶜ f ∧ onSide t h Sᶜ g ∧ f a * g b ≠ g a * f b) :
      ∃ f g, onSide t h S f ∧ onSide t h Sᶜ g ∧ f a * g b = g a * f b := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨u,hu,hban⟩ := forbidden t h S a b c hab hac hbc ht
    obtain ⟨f,g,hf,hg,hl'⟩ := hl
    obtain ⟨p,q,hp,hq,hr'⟩ := hr
    let R := fun z : E → ZMod 5 => z a / z b
    have ne : ∀ z, onSide t h S z ∨ onSide t h Sᶜ z → R z ≠ 0 ∧ R z ≠ u := by
      intro z hz
      have hn := hz.elim (fun h => h.1) (fun h => h.1)
      exact ⟨div_ne_zero (hn a) (hn b), fun hh => hban z hz ((div_eq_iff (hn b)).mp hh)⟩
    have h1 := ne f (.inl hf)
    have h2 := ne g (.inl hg)
    have h3 := ne p (.inr hp)
    have h4 := ne q (.inr hq)
    have hfg : R f ≠ R g := fun e => hl' ((div_eq_div_iff (hf.1 b) (hg.1 b)).mp e)
    have hpq : R p ≠ R q := fun e => hr' ((div_eq_div_iff (hp.1 b) (hq.1 b)).mp e)
    rcases two_of_three _ _ _ _ _ hu h1.1 h2.1 h3.1 h4.1 h1.2 h2.2 h3.2 h4.2 hfg hpq with
      he | he | he | he
    · exact ⟨f,p,hf,hp,(div_eq_div_iff (hf.1 b) (hp.1 b)).mp he⟩
    · exact ⟨f,q,hf,hq,(div_eq_div_iff (hf.1 b) (hq.1 b)).mp he⟩
    · exact ⟨g,p,hg,hp,(div_eq_div_iff (hg.1 b) (hp.1 b)).mp he⟩
    · exact ⟨g,q,hg,hq,(div_eq_div_iff (hg.1 b) (hq.1 b)).mp he⟩

  have glue_three (t h : E → V) (S : Finset V) (a b c : E)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : cross t h S = {a,b,c})
      (f g : E → ZMod 5) (hf : onSide t h S f) (hg : onSide t h Sᶜ g)
      (he : f a * g b = g a * f b) : modGood t h := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let k := f b / g b
    have hk : k ≠ 0 := div_ne_zero (hf.1 b) (hg.1 b)
    let z := fun i => k * g i
    have hz : onSide t h Sᶜ z := by
      refine ⟨fun i => mul_ne_zero hk (hg.1 i), ?_⟩
      intro x hx
      rw [show z = (fun i => k * g i) from rfl, rem_scale, hg.2 _ hx, mul_zero]
    have ha : f a = z a := by
      apply (mul_right_cancel₀ (hg.1 b))
      rw [he]
      change g a * f b = f b / g b * g a * g b
      rw [mul_comm (f b / g b), mul_assoc, div_mul_cancel₀ _ (hg.1 b)]
    have hb : f b = z b := (div_mul_cancel₀ _ (hg.1 b)).symm
    have hl := three_sum t h S a b c hab hac hbc ht f (.inl hf)
    have hr := three_sum t h S a b c hab hac hbc ht z (.inr hz)
    dsimp only at hl hr
    rw [ha, hb] at hl
    have hc : f c = z c := by
      have heq := add_left_cancel (add_left_cancel (hl.trans hr.symm))
      split_ifs at heq <;> simpa using heq
    apply stitch t h S f g hf.1 hg.1 hf.2 (fun x hx => hg.2 x (by simpa using hx)) k hk
    intro i hi
    rw [ht, mem_insert, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc

  have no_three_split (t h : E → V) (hm : leastBad t h) (hf : flex)
      (S : Finset V) (i j : E) (hi : t i ≠ h i) (hj : t j ≠ h j)
      (hi1 : t i ∈ S) (hi2 : h i ∈ S) (hj1 : t j ∉ S) (hj2 : h j ∉ S) :
      4 ≤ (cross t h S).card := by
    have h3 := large_split t h hm S i j hi hj hi1 hi2 hj1 hj2
    by_contra! h4
    have hs : (cross t h S).card = 3 := by omega
    obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := card_eq_three.mp hs
    have hc : cross t h Sᶜ = cross t h S := by ext e; simp [cross, not_iff_not]
    have hl := twoWays t h hm hf S hs j hj hj1 hj2 a b (by simp [ht]) (by simp [ht]) hab
    have hr := twoWays t h hm hf Sᶜ (by rwa [hc]) i hi (by simp [hi1]) (by simp [hi2])
      a b (by simp [hc,ht]) (by simp [hc,ht]) hab
    obtain ⟨f,g,hf',hg,he⟩ := agree_pair t h S a b c hab hac hbc ht hl hr
    exact hm.2.1 (glue_three t h S a b c hab hac hbc ht f g hf' hg he)

  let edgeBit (p : E → Bool) (i : E) : ℤ := if p i then 1 else 0

  let tally (t h : E → V) (p : E → Bool) (S : Finset V) : ℕ :=
    ((cross t h S).filter fun i => p i = true).card

  have cap_tally (t h : E → V) (p : E → Bool) (S : Finset V) :
      cap t h (edgeBit p) S = (tally t h p S : ℤ) := by
    let A := (cross t h S).filter fun i => p i = true
    have hA : (tally t h p S : ℤ) = ∑ _i ∈ A, (1 : ℤ) := by simp [tally, A]
    rw [hA]
    unfold A cross cap
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : t i ∈ S <;> by_cases hy : h i ∈ S <;>
      simp [bd, hx, hy, edgeBit]

  have divg_card (t h : E → V) (x : V) (p : E → ℤ) :
      divg t h p x % 2 = cap t h p {x} % 2 := by
    have hc := cut_balance t h p {x}
    rw [sum_singleton] at hc
    rw [hc]
    unfold cap
    conv_lhs => rw [sum_int_mod]
    conv_rhs => rw [sum_int_mod]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold bd
    split_ifs <;> norm_num

  have mask_of_tally (t h : E → V) (p : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = (cross t h {x}).card % 2) :
      joinMask t h (edgeBit p) := by
    have hb : ∀ i, 0 ≤ edgeBit p i ∧ edgeBit p i ≤ 1 := by
      intro i
      unfold edgeBit
      split <;> omega
    refine ⟨hb, fun x => ?_⟩
    rw [divg_card t h x (edgeBit p), divg_card t h x (fun _ => 1),
      cap_tally, cap_card]
    have he := hp x
    omega

  -- Every pair of parity masks has a cut overloaded in both masks,
  -- since otherwise their common signing already gives a flow.
  have heavy (t h : E → V) (hm : leastBad t h) (p q : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = (cross t h {x}).card % 2)
      (hq : ∀ x, tally t h q {x} % 2 = (cross t h {x}).card % 2) :
      ∃ S, 3 * (cross t h S).card < 5 * min (tally t h p S) (tally t h q S) := by
    by_contra! hn
    apply hm.2.1
    apply mod_of_int
    refine sparse_pair t h _ _ (mask_of_tally t h p hp) (mask_of_tally t h q hq) ?_
    intro S
    rw [cap_tally, cap_tally, cap_card]
    have hS := hn S
    omega

  have input_admiss (t h : E → V) (hb : Bridgeless t h)
      (hdeg : ∀ v : V, (univ.filter (fun e => h e = v)).card +
        (univ.filter (fun e => t e = v)).card ≤ 3) : admiss t h := by
    constructor
    · intro S
      have hn := cap_ne_one t h hb S
      rw [cap_card] at hn
      omega
    · intro x
      have hsub : cross t h {x} ⊆ (univ.filter fun i => h i = x) ∪
          (univ.filter fun i => t i = x) := by
        intro i hi
        simp only [cross, mem_filter, mem_univ, true_and, mem_singleton, mem_union] at hi ⊢
        tauto
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (hdeg x))

  have even_orient (t h : E → V) (p : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = 0) :
      ∃ r : E → ℤ, (∀ e, |r e| = edgeBit p e) ∧ ∀ x, divg t h r x = 0 := by
    have he : ∀ e, 0 ≤ edgeBit p e ∧ edgeBit p e ≤ 1 := by
      intro e
      unfold edgeBit
      split <;> omega
    have hpar : ∀ x, divg t h (edgeBit p) x % 2 = 0 := by
      intro x
      rw [divg_card, cap_tally]
      have h0 := hp x
      omega
    obtain ⟨r, hr, hz⟩ := euler t h (edgeBit p) (fun i => (he i).1) hpar
    refine ⟨r, ?_, hz⟩
    intro i
    have h1 := hr i
    have h2 := he i
    rw [abs_eq_max_neg]
    omega

  have three_tally (t h : E → V) (p : E → Bool) (x : V) (a b : E)
      (ha : a ∈ cross t h {x}) (c : E)
      (hc : (cross t h {x}).erase a = {b,c}) (hbc : b ≠ c) :
      (tally t h p {x} : ℤ) = edgeBit p a + (edgeBit p b + edgeBit p c) := by
    have hc' : (tally t h p {x} : ℤ) = ∑ i ∈ cross t h {x}, edgeBit p i := by
      unfold tally edgeBit
      rw [← sum_filter]
      simp
    rw [hc', ← add_sum_erase _ _ ha, hc, sum_pair hbc]

  have colour_det (u v w z : ℤ)
      (hx : (|u| = 1 ∧ |z| = 1 ∧ (v = 0 ∨ w = 0)) ∨
        (|v| = 1 ∧ |w| = 1 ∧ (u = 0 ∨ z = 0))) :
      ((u + 2*v : ℤ) : ZMod 5) * ((w - 2*z : ℤ) : ZMod 5) ≠
        ((u - 2*v : ℤ) : ZMod 5) * ((w + 2*z : ℤ) : ZMod 5) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hu : ∀ r : ℤ, |r| = 1 → (r : ZMod 5) ≠ 0 := by
      intro r hr he
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r 5).mp he
      norm_num at h0
      rw [abs_eq_max_neg] at hr
      omega
    have hne : (v : ZMod 5) * w ≠ (u : ZMod 5) * z := by
      rcases hx with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
      · have hh := mul_ne_zero (hu u ha) (hu z hb)
        rcases hc with rfl | rfl <;> simpa using Ne.symm hh
      · have hh := mul_ne_zero (hu v ha) (hu w hb)
        rcases hc with rfl | rfl <;> simpa using hh
    intro he
    push_cast at he
    have hz : (4 : ZMod 5) * ((v : ZMod 5) * w - (u : ZMod 5) * z) = 0 := by
      linear_combination he
    exact (mul_ne_zero (by decide : (4 : ZMod 5) ≠ 0) (sub_ne_zero.mpr hne)) hz

  -- Two even masks covering every edge give two boundary ratios using
  -- the sum and difference of their Euler orientations at weights 1 and 2.
  have flexible_colours (t h : E → V) (p q : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = 0) (hq : ∀ x, tally t h q {x} % 2 = 0)
      (he : ∀ i, p i = true ∨ q i = true)
      (x : V) (hd : (cross t h {x}).card = 3) (a b : E)
      (ha : a ∈ cross t h {x}) (hb : b ∈ cross t h {x}) (hab : a ≠ b) :
      ∃ f g : E → ZMod 5, (∀ i, f i ≠ 0) ∧ (∀ u, remDiv t h f u = 0) ∧
        (∀ i, g i ≠ 0) ∧ (∀ u, remDiv t h g u = 0) ∧ f a * g b ≠ g a * f b := by
    obtain ⟨r, hr, hr0⟩ := even_orient t h p hp
    obtain ⟨s, hs, hs0⟩ := even_orient t h q hq
    have hbound : ∀ i, |r i| ≤ 1 ∧ |s i| ≤ 1 ∧ (|r i| = 1 ∨ |s i| = 1) := by
      intro i
      rw [hr, hs]
      unfold edgeBit
      have h1 := he i
      split_ifs <;> norm_num; tauto
    have hNZ : ∀ u : ℤ, 0 < |u| → |u| < 5 → (u : ZMod 5) ≠ 0 := by
      intro u h1 h2 hh
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp hh
      norm_num at h3
      rw [abs_eq_max_neg] at h1 h2
      omega
    let f := fun i => r i + 2 * s i
    let g := fun i => r i - 2 * s i
    refine ⟨fun i => f i, fun i => g i, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1 := hbound i
      apply hNZ <;> simp only [abs_eq_max_neg, f] at h1 ⊢ <;> omega
    · intro u
      rw [← cast_divg]
      have h1 := divg_linear t h f r s 1 2 (fun _ => one_mul _) u
      simp only [one_mul, hr0, hs0, mul_zero, add_zero] at h1
      rw [h1, Int.cast_zero]
    · intro i
      have h1 := hbound i
      apply hNZ <;> simp only [abs_eq_max_neg, g] at h1 ⊢ <;> omega
    · intro u
      rw [← cast_divg]
      have h1 := divg_linear t h g r s 1 (-2) (fun i => by dsimp [g]; ring) u
      simp only [one_mul, hr0, hs0, mul_zero, add_zero] at h1
      rw [h1, Int.cast_zero]
    · have hb' : b ∈ (cross t h {x}).erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
      have hc1 : (((cross t h {x}).erase a).erase b).card = 1 := by
        rw [card_erase_of_mem hb', card_erase_of_mem ha, hd]
      obtain ⟨c,hc⟩ := card_eq_one.mp hc1
      have hbc : b ≠ c := by
        have hnc := notMem_erase b ((cross t h {x}).erase a)
        rw [hc, mem_singleton] at hnc
        exact hnc
      have ht : (cross t h {x}).erase a = {b,c} := by
        have hi := insert_erase hb'
        rw [hc] at hi
        exact hi.symm
      have hr1 := three_tally t h p x a b ha c ht hbc
      have hs1 := three_tally t h q x a b ha c ht hbc
      simp only [← hr] at hr1
      simp only [← hs] at hs1
      have hp1 := hp x
      have hq1 := hq x
      have h1 := hbound a
      have h2 := hbound b
      have h3 := hbound c
      apply colour_det (r a) (s a) (r b) (s b)
      simp only [abs_eq_max_neg] at h1 h2 h3 hr1 hs1 ⊢
      omega

  -- A single deletion cannot create a one-edge cut.
  have one_zero (t h : E → V) (hm : leastBad t h) (a : E) (ha : t a ≠ h a) :
      ∃ f : E → ZMod 5, f a = 0 ∧ (∀ i, i ≠ a → f i ≠ 0) ∧ ∀ x, remDiv t h f x = 0 := by
    let l := fun i => if i = a then h i else t i
    have hc : ∀ S, cross l h S = (cross t h S).erase a := by
      intro S
      ext i
      by_cases hia : i = a <;> simp [l, cross, hia]
    have kad : admiss l h := by
      constructor
      · intro S
        have hn := hm.1.1 S
        have h2 := no_two_split t h hm S
        rw [hc]
        by_cases hi : a ∈ cross t h S
        · rw [card_erase_of_mem hi]
          omega
        · rw [erase_eq_of_notMem hi]
          exact hn
      · intro x
        rw [hc]
        exact (card_le_card (erase_subset _ _)).trans (hm.1.2 x)
    have he : live l h = (live t h).erase a := by
      ext i
      by_cases hia : i = a <;> simp [live, l, hia]
    have hlt : (live l h).card < (live t h).card := by
      rw [he]
      exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, ha⟩)
    obtain ⟨g, hg, hg0⟩ := hm.2.2 l h kad hlt
    let f := fun i => if i = a then (0 : ZMod 5) else g i
    refine ⟨f, by simp [f], fun i hi => by simpa [f,hi] using hg i, ?_⟩
    intro x
    rw [← hg0 x]
    refine sum_congr rfl fun i _ => ?_
    by_cases hia : i = a <;> simp [l, f, hia]

  -- Translate the flow with one zero on an oriented even set. Each edge
  -- excludes one residue, so at most four edges cannot prevent a lift.
  have no_short (t h : E → V) (hm : leastBad t h) (p : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = 0)
      (he : ∃ a, p a = true ∧ t a ≠ h a) :
      5 ≤ (univ.filter fun i => p i = true).card := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    by_contra! hsmall
    obtain ⟨a, hpa, ha⟩ := he
    obtain ⟨f, _, hf, hf0⟩ := one_zero t h hm a ha
    obtain ⟨r, hr, hr0⟩ := even_orient t h p hp
    let z := fun i => (r i : ZMod 5)
    let C := univ.filter fun i => p i = true
    let bad := C.image fun i => -f i / z i
    have hk : ∃ k : ZMod 5, k ∉ bad := by
      by_contra! hall
      have hle : Fintype.card (ZMod 5) ≤ C.card := by
        rw [← card_univ]
        exact (card_le_card (show univ ⊆ bad from fun k _ => hall k)).trans card_image_le
      rw [ZMod.card] at hle
      exact not_lt_of_ge hle hsmall
    obtain ⟨k,hk⟩ := hk
    apply hm.2.1
    refine ⟨fun i => f i + k * z i, ?_, ?_⟩
    · intro i
      have hi := hr i
      by_cases hpi : p i = true
      · have hzi : z i ≠ 0 := by
          intro hz
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i) 5).mp hz
          norm_num at h0
          rw [abs_eq_max_neg] at hi
          simp only [edgeBit, hpi, if_true] at hi
          omega
        intro hz
        apply hk
        apply mem_image.mpr
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hpi⟩,
          (div_eq_iff hzi).mpr (by linear_combination -hz)⟩
      · have hia : i ≠ a := by rintro rfl; exact hpi hpa
        have hrz : r i = 0 := by simpa [edgeBit, hpi] using hi
        simpa [z, hrz] using hf i hia
    · intro x
      have hz : remDiv t h z x = 0 := by
        unfold z
        rw [← cast_divg, hr0, Int.cast_zero]
      have hadd : remDiv t h (fun i => f i + k * z i) x =
          remDiv t h f x + k * remDiv t h z x := by
        unfold remDiv
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hadd, hf0, hz, mul_zero, add_zero]

  -- A cut of size three cannot contain two disjoint edges.
  have wide (t h : E → V) (hm : leastBad t h) (hf : flex)
      (S : Finset V) (a b : E) (ha : a ∈ cross t h S) (hb : b ∈ cross t h S)
      (hsep : ∀ x, a ∈ cross t h {x} → b ∉ cross t h {x}) :
      4 ≤ (cross t h S).card := by
    by_contra! hs
    have side : ∀ T : Finset V, cross t h T = cross t h S →
        ∃ i, t i ≠ h i ∧ t i ∈ T ∧ h i ∈ T := by
      intro T heqT
      have hat : a ∈ cross t h T := by rwa [heqT]
      obtain ⟨x, hx, hax⟩ : ∃ x ∈ T, a ∈ cross t h {x} := by
        have hn := (mem_filter.mp hat).2
        by_cases ht : t a ∈ T
        · have hh : h a ≠ t a := by rintro he; exact hn (by rw [he])
          exact ⟨t a, ht, by simp [cross, hh]⟩
        · have hh : h a ∈ T := by tauto
          have hne : t a ≠ h a := by rintro he; exact hn (by rw [he])
          exact ⟨h a, hh, by simp [cross, hne]⟩
      by_contra! hn
      have hsub : cross t h {x} ⊆ cross t h T := by
        intro i hi
        obtain ⟨y, hne, hor⟩ := at_edge t h x i hi
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have he : t i ≠ h i := by
          rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hne,Ne.symm hne]
        intro heq
        have hmem : t i ∈ T ∨ h i ∈ T := by
          rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hx]
        exact hn i he (hmem.elim id heq.mpr) (hmem.elim heq.mp id)
      have hle := card_le_card hsub
      have h1 := hm.1.1 {x}
      have h2 := no_deg_two t h hm x
      have hp := card_pos.mpr (show (cross t h {x}).Nonempty from ⟨a,hax⟩)
      have he : cross t h {x} = cross t h T := eq_of_subset_of_card_le hsub (by
        rw [heqT]
        omega)
      rw [heqT] at he
      exact hsep x hax (by rwa [he])
    obtain ⟨i, hi, hi1, hi2⟩ := side S rfl
    obtain ⟨j, hj, hj1, hj2⟩ := side Sᶜ (by ext e; simp [cross,not_iff_not])
    exact not_le.mpr hs (no_three_split t h hm hf S i j hi hj hi1 hi2
      (by simpa using hj1) (by simpa using hj2))

  have two_zero (t h : E → V) (hm : leastBad t h) (hf : flex) (a b : E)
      (ha : t a ≠ h a) (hsep : ∀ x, a ∈ cross t h {x} → b ∉ cross t h {x}) :
      ∃ f : E → ZMod 5, f a = 0 ∧ f b = 0 ∧
        (∀ i, i ≠ a → i ≠ b → f i ≠ 0) ∧ ∀ x, remDiv t h f x = 0 := by
    let l := fun i => if i = a ∨ i = b then h i else t i
    have hc : ∀ S, cross l h S = ((cross t h S).erase a).erase b := by
      intro S
      ext i
      by_cases hia : i = a <;> by_cases hib : i = b <;>
        simp only [cross, mem_filter, mem_univ, true_and, mem_erase, l] <;>
        split_ifs <;> tauto
    have kad : admiss l h := by
      constructor
      · intro S
        have hn := hm.1.1 S
        have h2 := no_two_split t h hm S
        rw [hc]
        by_cases hia : a ∈ cross t h S
        · by_cases hib : b ∈ (cross t h S).erase a
          · have h4 := wide t h hm hf S a b hia (mem_erase.mp hib).2 hsep
            rw [card_erase_of_mem hib, card_erase_of_mem hia]
            omega
          · rw [erase_eq_of_notMem hib, card_erase_of_mem hia]
            omega
        · rw [erase_eq_of_notMem hia]
          by_cases hib : b ∈ cross t h S
          · rw [card_erase_of_mem hib]
            omega
          · rwa [erase_eq_of_notMem hib]
      · intro x
        rw [hc]
        exact (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans (hm.1.2 x)
    have hlt : (live l h).card < (live t h).card := by
      apply card_lt_card
      refine ⟨?_, ?_⟩
      · intro i hi
        have hne := (mem_filter.mp hi).2
        unfold l at hne
        split at hne
        · exact (hne rfl).elim
        · exact mem_filter.mpr ⟨mem_univ _,hne⟩
      · intro hsub
        have hne := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ a, ha⟩))).2
        simp [l] at hne
    obtain ⟨g, hg, hg0⟩ := hm.2.2 l h kad hlt
    let f := fun i => if i = a ∨ i = b then (0 : ZMod 5) else g i
    refine ⟨f, by simp [f], by simp [f], fun i hi hj => by simpa [f,hi,hj] using hg i, ?_⟩
    intro x
    rw [← hg0 x]
    refine sum_congr rfl fun i _ => ?_
    by_cases hia : i = a ∨ i = b <;> simp [l, f, hia]

  -- At size five choose two disjoint edges and delete both. The two
  -- zero values now forbid the same residue, leaving a free translate.
  have no_five (t h : E → V) (hm : leastBad t h) (hflex : flex) (p : E → Bool)
      (hp : ∀ x, tally t h p {x} % 2 = 0)
      (he : ∃ a, p a = true ∧ t a ≠ h a) :
      6 ≤ (univ.filter fun i => p i = true).card := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let C := univ.filter fun i => p i = true
    have hlo : 5 ≤ C.card := no_short t h hm p hp he
    by_contra! hsmall
    obtain ⟨a,hpa,ha⟩ := he
    let B := fun x => (cross t h {x}).filter fun i => p i = true
    have htwo : ∀ x, (B x).card ≤ 2 := by
      intro x
      have h1 : (B x).card % 2 = 0 := hp x
      have h2 : (B x).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (hm.1.2 x)
      omega
    have hnot : ¬ C ⊆ B (t a) ∪ B (h a) := by
      intro hs
      have hle := (card_le_card hs).trans (card_union_le _ _)
      have h1 := htwo (t a)
      have h2 := htwo (h a)
      omega
    obtain ⟨b,hb,hout⟩ := not_subset.mp hnot
    have hpb : p b = true := (mem_filter.mp hb).2
    have hsep : ∀ x, a ∈ cross t h {x} → b ∉ cross t h {x} := by
      intro x hax hbx
      have hbx' : b ∈ B x := mem_filter.mpr ⟨hbx,hpb⟩
      apply hout
      rcases at_edge t h x a hax with ⟨y, _, ⟨ht,_⟩ | ⟨_,hh⟩⟩
      · exact mem_union.mpr (Or.inl (ht.symm ▸ hbx'))
      · exact mem_union.mpr (Or.inr (hh.symm ▸ hbx'))
    have hab : a ≠ b := by
      have ht : a ∈ cross t h {t a} := by simp [cross, Ne.symm ha]
      exact fun heq => hsep _ ht (heq ▸ ht)
    obtain ⟨f,hfa,hfb,hf,hf0⟩ := two_zero t h hm hflex a b ha hsep
    obtain ⟨r, hr, hr0⟩ := even_orient t h p hp
    let z := fun i => (r i : ZMod 5)
    let bad := (C.erase b).image fun i => -f i / z i
    have hk : ∃ k : ZMod 5, k ∉ bad := by
      by_contra! hall
      have hle : Fintype.card (ZMod 5) ≤ (C.erase b).card := by
        rw [← card_univ]
        exact (card_le_card (show univ ⊆ bad from fun k _ => hall k)).trans card_image_le
      rw [ZMod.card, card_erase_of_mem hb] at hle
      change C.card < 6 at hsmall
      omega
    obtain ⟨k,hk⟩ := hk
    apply hm.2.1
    refine ⟨fun i => f i + k * z i, ?_, ?_⟩
    · intro i
      have hi := hr i
      by_cases hpi : p i = true
      · have hzi : z i ≠ 0 := by
          intro hz
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i) 5).mp hz
          norm_num at h0
          rw [abs_eq_max_neg] at hi
          simp only [edgeBit, hpi, if_true] at hi
          omega
        intro hz
        have heq : -f i / z i = k := (div_eq_iff hzi).mpr (by linear_combination -hz)
        apply hk
        apply mem_image.mpr
        by_cases hi' : i = b
        · refine ⟨a, mem_erase.mpr ⟨hab, mem_filter.mpr ⟨mem_univ _, hpa⟩⟩, ?_⟩
          rw [← heq, hi', hfa,hfb]
          simp
        · exact ⟨i, mem_erase.mpr ⟨hi',mem_filter.mpr ⟨mem_univ _, hpi⟩⟩, heq⟩
      · have hia : i ≠ a := by rintro rfl; exact hpi hpa
        have hib : i ≠ b := by rintro rfl; exact hpi hpb
        have hrz : r i = 0 := by simpa [edgeBit, hpi] using hi
        simpa [z, hrz] using hf i hia hib
    · intro x
      have hz : remDiv t h z x = 0 := by
        unfold z
        rw [← cast_divg, hr0, Int.cast_zero]
      have hadd : remDiv t h (fun i => f i + k * z i) x =
          remDiv t h f x + k * remDiv t h z x := by
        unfold remDiv
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hadd, hf0, hz, mul_zero, add_zero]

  have matching_wide (t h : E → V) (hm : leastBad t h) (hf : flex)
      (S : Finset V) (A : Finset E)
      (hmch : ∀ x, (cross t h {x} ∩ A).card ≤ 1)
      (hge : 2 ≤ (cross t h S ∩ A).card) :
      4 ≤ (cross t h S).card := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hge
    apply wide t h hm hf S a b (mem_inter.mp ha).1 (mem_inter.mp hb).1
    intro x h1 h2
    have hgt : 1 < (cross t h {x} ∩ A).card := one_lt_card.mpr
      ⟨a, mem_inter.mpr ⟨h1,(mem_inter.mp ha).2⟩, b,
        mem_inter.mpr ⟨h2,(mem_inter.mp hb).2⟩, hab⟩
    exact not_lt_of_ge (hmch x) hgt

  -- Toggling a shared endpoint produces a smaller cut still containing
  -- two disjoint edges. This is impossible for a four-cut containing a
  -- matching of size three.
  have matching_four (t h : E → V) (hm : leastBad t h) (hf : flex)
      (S : Finset V) (A : Finset E)
      (hmch : ∀ x, (cross t h {x} ∩ A).card ≤ 1)
      (hA : (cross t h S ∩ A).card = 3) (h4 : (cross t h S).card = 4) (x : V) :
      (cross t h S ∩ cross t h {x}).card ≤ 1 := by
    by_contra! hbad
    let T := univ.filter fun y => ¬(y ∈ S ↔ y = x)
    have hdiff : cross t h T =
        (cross t h S \ cross t h {x}) ∪ (cross t h {x} \ cross t h S) := by
      ext i
      simp only [T, cross, mem_filter, mem_univ, true_and, mem_singleton, mem_sdiff, mem_union]
      tauto
    have hlt : (cross t h T).card < 4 := by
      rw [hdiff]
      refine lt_of_le_of_lt (card_union_le _ _) ?_
      rw [card_sdiff, card_sdiff, inter_comm (cross t h {x}) (cross t h S)]
      have hx := hm.1.2 x
      omega
    have hsub : ((cross t h S ∩ A) \ (cross t h {x} ∩ A)) ⊆ (cross t h T ∩ A) := by
      rw [hdiff]
      intro i hi
      simp only [mem_sdiff, mem_inter, mem_union] at hi ⊢
      tauto
    have hle := card_le_card hsub
    have h1 := hmch x
    have h2 := le_card_sdiff (cross t h {x} ∩ A) (cross t h S ∩ A)
    exact not_le.mpr hlt (matching_wide t h hm hf T A hmch (by omega))

  have cut_even (t h : E → V) (p : E → Bool) (S : Finset V)
      (hp : ∀ x, tally t h p {x} % 2 = 0) : tally t h p S % 2 = 0 := by
    have hz : ∀ x, divg t h (edgeBit p) x % 2 = 0 := by
      intro x
      rw [divg_card, cap_tally]
      have := hp x
      omega
    have he : (∑ x ∈ S, divg t h (edgeBit p) x) % 2 = 0 := by
      rw [sum_int_mod]
      simp [hz]
    rw [cut_balance] at he
    have hd : cap t h (edgeBit p) S % 2 = 0 := by
      rw [← he]
      unfold cap
      conv_lhs => rw [sum_int_mod]
      conv_rhs => rw [sum_int_mod]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold bd
      split_ifs <;> norm_num
    rw [cap_tally] at hd
    omega

  -- A bridge left after erasing three alternating edges would give
  -- precisely such a cut. Parity puts its fourth edge in the other
  -- matching, so two cut edges share an endpoint.
  have erase_alternating (t h : E → V) (hm : leastBad t h) (hf : flex)
      (A B : Finset E) (hA : A.card = 3)
      (hl : ∀ i ∈ A ∪ B, t i ≠ h i)
      (hdg : ∀ x, (cross t h {x} ∩ A).card = (cross t h {x} ∩ B).card ∧
        (cross t h {x} ∩ A).card ≤ 1)
      (p : E → Bool) (hp : ∀ i, p i = true ↔ i ∈ A ∪ B)
      (hp0 : ∀ x, tally t h p {x} % 2 = 0) (S : Finset V) :
      (cross t h S \ A).card ≠ 1 := by
    intro hone
    have hpos : 0 < (cross t h S).card :=
      lt_of_lt_of_le (show 0 < (cross t h S \ A).card by omega) (card_le_card sdiff_subset)
    have h1 := hm.1.1 S
    have h2 := no_two_split t h hm S
    have hsum : (cross t h S \ A).card + (cross t h S ∩ A).card = (cross t h S).card :=
      card_sdiff_add_card_inter _ _
    have h4 := matching_wide t h hm hf S A (fun x => (hdg x).2) (by omega)
    have hsub : cross t h S ∩ A ⊆ A := inter_subset_right
    have hle := card_le_card hsub
    have hfull := eq_of_subset_of_card_le hsub (by omega)
    have hAS : A ⊆ cross t h S := by
      intro i hi
      have he : i ∈ cross t h S ∩ A := by rwa [hfull]
      exact (mem_inter.mp he).1
    obtain ⟨b,hb⟩ := card_eq_one.mp hone
    have hbi : b ∈ cross t h S \ A := by rw [hb]; simp
    have hbB : b ∈ B := by
      by_contra hn
      have he : (cross t h S).filter (fun i => p i = true) = A := by
        ext i
        rw [mem_filter, hp, mem_union]
        constructor
        · rintro ⟨hi,hi' | hi'⟩
          · exact hi'
          · by_contra hn'
            have hi0 := mem_sdiff.mpr ⟨hi, hn'⟩
            rw [hb, mem_singleton] at hi0
            exact hn (hi0 ▸ hi')
        · exact fun hi => ⟨hAS hi, Or.inl hi⟩
      have hcut := cut_even t h p S hp0
      unfold tally at hcut
      rw [he, hA] at hcut
      omega
    have hne := hl b (mem_union.mpr (.inr hbB))
    have hbx : b ∈ cross t h {t b} := by simp [cross, Ne.symm hne]
    have hbpos : 0 < (cross t h {t b} ∩ B).card :=
      card_pos.mpr ⟨b, mem_inter.mpr ⟨hbx,hbB⟩⟩
    rw [← (hdg (t b)).1] at hbpos
    obtain ⟨a,ha⟩ := card_pos.mp hbpos
    have hgt : 1 < (cross t h S ∩ cross t h {t b}).card := by
      refine one_lt_card.mpr ⟨a,mem_inter.mpr ⟨hAS (mem_inter.mp ha).2,(mem_inter.mp ha).1⟩,
        b, mem_inter.mpr ⟨(mem_sdiff.mp hbi).1,hbx⟩,?_⟩
      exact fun he => (mem_sdiff.mp hbi).2 (he ▸ (mem_inter.mp ha).2)
    exact not_lt_of_ge (matching_four t h hm hf S A (fun x => (hdg x).2)
      (by omega) (by omega) (t b)) hgt

  -- Remove one alternating triple, then restore the six-cycle by adding
  -- a circulation. Only zero and three further residues can be forbidden.
  have no_six (t h : E → V) (hm : leastBad t h) (hf : flex)
      (A B : Finset E) (hA : A.card = 3) (hB : B.card = 3) (hd : Disjoint A B)
      (hl : ∀ i ∈ A ∪ B, t i ≠ h i)
      (hdg : ∀ x, (cross t h {x} ∩ A).card = (cross t h {x} ∩ B).card ∧
        (cross t h {x} ∩ A).card ≤ 1) : False := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let p := fun i => decide (i ∈ A ∪ B)
    have hp : ∀ i, p i = true ↔ i ∈ A ∪ B := by intro i; simp [p]
    have hp0 : ∀ x, tally t h p {x} % 2 = 0 := by
      intro x
      have he : (cross t h {x}).filter (fun i => p i = true) =
          (cross t h {x} ∩ A) ∪ (cross t h {x} ∩ B) := by
        ext i
        simp only [mem_filter, hp, mem_union, mem_inter]
        tauto
      have hd' : Disjoint (cross t h {x} ∩ A) (cross t h {x} ∩ B) :=
        hd.mono inter_subset_right inter_subset_right
      unfold tally
      rw [he, card_union_of_disjoint hd', (hdg x).1]
      omega
    let l := fun i => if i ∈ A then h i else t i
    have hc : ∀ S, cross l h S = cross t h S \ A := by
      intro S
      ext i
      by_cases hi : i ∈ A <;> simp [cross,l,hi]
    have hnew : admiss l h := by
      constructor
      · intro S
        rw [hc]
        exact erase_alternating t h hm hf A B hA hl hdg p hp hp0 S
      · intro x
        rw [hc]
        exact (card_le_card sdiff_subset).trans (hm.1.2 x)
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
    have hlt : (live l h).card < (live t h).card := by
      apply card_lt_card
      refine ⟨?_, ?_⟩
      · intro i hi
        have hne := (mem_filter.mp hi).2
        unfold l at hne
        split at hne
        · exact (hne rfl).elim
        · exact mem_filter.mpr ⟨mem_univ _,hne⟩
      · intro hsub
        have hne := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ a,
          hl a (mem_union.mpr (.inl ha))⟩))).2
        simp [l,ha] at hne
    obtain ⟨g,hg,hg0⟩ := hm.2.2 _ _ hnew hlt
    let f := fun i => if i ∈ A then (0 : ZMod 5) else g i
    have hf0 : ∀ x, remDiv t h f x = 0 := by
      intro x
      rw [← hg0 x]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [f,l,hi]
    obtain ⟨r, hr, hr0⟩ := even_orient t h p hp0
    let z := fun i => (r i : ZMod 5)
    let bad := insert (0 : ZMod 5) (B.image fun i => -f i / z i)
    have hk : ∃ k : ZMod 5, k ∉ bad := by
      by_contra! hall
      have hle : Fintype.card (ZMod 5) ≤ B.card + 1 := by
        rw [← card_univ]
        exact (card_le_card (show univ ⊆ bad from fun k _ => hall k)).trans
          ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
      rw [ZMod.card] at hle
      omega
    obtain ⟨k,hk⟩ := hk
    apply hm.2.1
    refine ⟨fun i => f i + k * z i, ?_, ?_⟩
    · intro i
      have hi := hr i
      by_cases hpi : p i = true
      · have hzi : z i ≠ 0 := by
          intro hz
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i) 5).mp hz
          norm_num at h0
          rw [abs_eq_max_neg] at hi
          simp only [edgeBit, hpi, if_true] at hi
          omega
        intro hz
        have heq : -f i / z i = k := (div_eq_iff hzi).mpr (by linear_combination -hz)
        apply hk
        rcases mem_union.mp ((hp i).mp hpi) with hiA | hiB
        · rw [← heq]
          simp [f, hiA, bad]
        · exact mem_insert_of_mem (mem_image.mpr ⟨i,hiB,heq⟩)
      · have hiA : i ∉ A := fun hA' => hpi ((hp i).mpr (mem_union.mpr (.inl hA')))
        have hrz : r i = 0 := by simpa [edgeBit, hpi] using hi
        simpa [z, hrz, f, hiA] using hg i
    · intro x
      have hz : remDiv t h z x = 0 := by
        unfold z
        rw [← cast_divg, hr0, Int.cast_zero]
      have hadd : remDiv t h (fun i => f i + k * z i) x =
          remDiv t h f x + k * remDiv t h z x := by
        unfold remDiv
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hadd, hf0, hz, mul_zero, add_zero]

  -- Apply the first hypothesis only after excluding an even cover.
  have hflex : flex := by
    intro l r had htwo hgood x hdeg a b ha hb hne
    have hcuts : ∀ S, (cross l r S).card = 0 ∨ 3 ≤ (cross l r S).card := by
      intro S
      have h1 := had.1 S
      have h2 := htwo S
      omega
    by_cases hcover : ∃ p q : E → Bool, (∀ v, tally l r p {v} % 2 = 0) ∧
        (∀ v, tally l r q {v} % 2 = 0) ∧ ∀ i, p i = true ∨ q i = true
    · obtain ⟨p,q,hp,hq,he⟩ := hcover
      exact flexible_colours l r p q hp hq he x hdeg a b ha hb hne
    obtain ⟨f, g, ⟨hf, hf'⟩, ⟨hg, hg'⟩, hn⟩ :=
      hyp1 V E hsize l r hcuts had.2 hgood hcover x hdeg a b ha hb hne
    exact ⟨f, g, hf, hf', hg, hg', hn⟩

  -- A smallest failure now meets every premise of the second hypothesis.
  have hsol : modGood t h := by
    by_contra hn
    obtain ⟨l, r, hm⟩ := minimal_bad t h (input_admiss t h hbr hdegree) hn
    have hcuts : ∀ S, (cross l r S).card = 0 ∨ 3 ≤ (cross l r S).card := by
      intro S
      have h1 := hm.1.1 S
      have h2 := no_two_split l r hm S
      omega
    obtain ⟨b, hb, hcut⟩ := hyp2 V E hsize l r hcuts hm.1.2
      (no_three_split l r hm hflex) (no_five l r hm hflex)
      (no_six l r hm hflex) (heavy l r hm)
    apply hm.2.1
    apply mod_of_int
    refine flow_of_signing l r b ⟨?_, ?_⟩
    · intro x
      have he : |b x| = if (cross l r {x}).card = 3 then 1 else 0 := hb x
      have hs := hcuts {x}
      have hd := hm.1.2 x
      rw [divg_card l r x (fun _ => 1), cap_card]
      rw [abs_eq_max_neg] at he
      split_ifs at he <;> omega
    · intro S
      rw [cap_card]
      exact hcut S
  obtain ⟨f, hf, hf0⟩ := mod_to_int t h hsol
  refine ⟨f, hf, ?_⟩
  intro x
  have he := hf0 x
  unfold divg at he
  rw [sum_sub_distrib, sub_eq_zero] at he
  rw [sum_filter, sum_filter]
  exact he.symm

end OMA.R_opg_5_flow_conjecture_R1_H1_R1_H2_R1
