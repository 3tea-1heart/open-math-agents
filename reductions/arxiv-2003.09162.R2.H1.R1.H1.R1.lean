import OMAReductions.R_arxiv_2003_09162_R2_H1_R1

-- Credit: @kumagi
/-!
Li, Ma, Shi, Wang and Wu, arXiv:2003.09162, Conjecture 1.3, small orders.
We prove Tutte lifting by a maximal transferable set, without encoding paths.
See also the residual path proof by @Oceanswave for opg-3-flow-conjecture.R2.H2.R1.H1.
-/

namespace OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1
open Finset OMA.S_arxiv_2003_09162

section
variable {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (B : (E → ℤ) → V → ℤ)

private theorem cut
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, B f v = ∑ e, ((if h e ∈ S then f e else 0) - (if t e ∈ S then f e else 0)) := by
  simp_rw [hb]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [sum_sub_distrib]

private theorem changeEdge [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (g : E → ℤ) (e : E) (d : ℤ) (w : V) :
    B (fun i => g i + if e = i then d else 0) w =
      B g w + ((if h e = w then d else 0) - (if t e = w then d else 0)) := by
  rw [hb, hb]
  let z := (if h e = w then d else 0) - (if t e = w then d else 0)
  have hh : z = ∑ i : E, if e = i then z else 0 := by simp
  change _ = _ + z
  rw [hh, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : e = i
  · subst i
    simp only [z, if_true]
    split_ifs <;> omega
  · simp [hi]

set_option maxHeartbeats 1600000 in
private theorem lift3 [Fintype V] [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (f₀ : E → ℤ) (hf₀ : ∀ e, 0 < |f₀ e| ∧ |f₀ e| < 3)
    (h₀ : ∀ v, 3 ∣ B f₀ v) : ∃ f, IsNowhereZeroFlow t h 3 f := by
  classical
  let ok (f : E → ℤ) := ∀ e, 0 < |f e| ∧ |f e| < 3
  let P (f : E → ℤ) := ∑ v, (B f v).toNat
  let Q (k : ℕ) := ∃ f, ok f ∧ (∀ v, 3 ∣ B f v) ∧ P f = k
  have hex : ∃ k, Q k := ⟨_, f₀, hf₀, h₀, rfl⟩
  obtain ⟨f, hf, hm, he⟩ := Nat.find_spec hex
  have hmin (g) (hg : ok g) (hd : ∀ v, 3 ∣ B g v) : P f ≤ P g := by
    rw [he]
    exact Nat.find_min' hex ⟨g, hg, hd, rfl⟩
  refine ⟨f, by simpa [ok] using hf, ?_⟩
  suffices hz : ∀ v, B f v = 0 by
    intro v
    simpa [hb, sum_sub_distrib, ← sum_filter, sub_eq_zero] using hz v
  have hzero : ∑ v, B f v = 0 := by rw [cut t h B hb]; simp
  by_contra! hn
  obtain ⟨a, ha⟩ : ∃ a, 0 < B f a := by
    by_contra! hs
    obtain ⟨w, hw⟩ := hn
    exact (sum_neg' (fun v _ => hs v) ⟨w, mem_univ w, lt_of_le_of_ne (hs w) hw⟩).ne hzero
  have ha3 : 3 ≤ B f a := by have := hm a; omega
  let good (S : Finset V) := ∀ v ∈ S, ∃ g, ok g ∧
    (∀ w, B g w = B f w - (if a = w then 3 else 0) + (if v = w then 3 else 0)) ∧
    (∀ e, h e ∉ S ∨ t e ∉ S → g e = f e)
  let F := (univ : Finset V).powerset.filter fun S => a ∈ S ∧ good S
  have hstart : ({a} : Finset V) ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by simp, ?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨f, hf, by simp, fun _ _ => rfl⟩
  obtain ⟨S, hs, hmax⟩ := exists_max_image F card ⟨_, hstart⟩
  obtain ⟨has, reach⟩ := (mem_filter.mp hs).2
  have nonneg : ∀ v ∈ S, 0 ≤ B f v := by
    intro v hv
    by_contra! hneg
    obtain ⟨g, hg, eqn, _⟩ := reach v hv
    have m := hmin g hg (by
      intro w
      have := hm w
      specialize eqn w
      split_ifs at eqn <;> omega)
    have hp : P g + 3 = P f := by
      have hx : (∑ w, ((B g w).toNat + (if a = w then 3 else 0))) = P f := by
        refine sum_congr rfl ?_
        intro w _
        specialize eqn w
        have := hm v
        split_ifs at eqn ⊢ <;> subst_vars <;> omega
      simpa [P, sum_add_distrib] using hx
    omega
  have pos : 0 < ∑ v ∈ S, B f v := sum_pos' nonneg ⟨a, has, ha⟩
  rw [cut t h B hb] at pos
  obtain ⟨e, pe⟩ : ∃ e, 0 < (if h e ∈ S then f e else 0) - (if t e ∈ S then f e else 0) := by
    by_contra! hc
    exact pos.not_ge (sum_nonpos fun e _ => hc e)
  obtain ⟨u, v, d, hu, hv, bound, shift, touch⟩ :
      ∃ (u v : V) (d : ℤ), u ∈ S ∧ v ∉ S ∧
        (0 < |f e + d| ∧ |f e + d| < 3) ∧
        (∀ w, (if h e = w then d else 0) - (if t e = w then d else 0) =
          (if v = w then 3 else 0) - (if u = w then 3 else 0)) ∧
        ((h e = v ∧ t e = u) ∨ (t e = v ∧ h e = u)) := by
    have := hf e
    split_ifs at pe with hh ht ht
    · omega
    · exact ⟨h e, t e, -3, hh, ht, by simp only [abs_lt] at this ⊢; rw [abs_pos]; omega, by intro w; split_ifs <;> omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨t e, h e, 3, ht, hh, by simp only [abs_lt] at this ⊢; rw [abs_pos]; omega, by intro w; split_ifs <;> omega, Or.inl ⟨rfl, rfl⟩⟩
    · omega
  obtain ⟨g, hg, eqn, fixed⟩ := reach u hu
  have fix : g e = f e := fixed e (by rcases touch with ⟨he', _⟩|⟨he', _⟩ <;> simp [he', hv])
  have hbig : insert v S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_of_mem has, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine ⟨fun i => g i + if e = i then d else 0, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : e = i
        · subst i; simpa [fix] using bound
        · simpa [hi] using hg i
      · intro w
        rw [changeEdge t h B hb, shift, eqn]
        omega
      · intro i hi
        have hie : e ≠ i := by
          rintro rfl
          simp only [mem_insert, not_or] at hi
          grind
        simpa [hie] using fixed i (by simp only [mem_insert, not_or] at hi; tauto)
    · obtain ⟨k, hk, bk, fk⟩ := reach x hx
      exact ⟨k, hk, bk, fun i hi => fk i (by simp only [mem_insert, not_or] at hi; tauto)⟩
  have := hmax _ hbig
  rw [card_insert_of_notMem hv] at this
  omega

-- Extending a contracted flow by zero leaves defects only at the two ends.
private theorem puncture [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (e : E) (hc : ContractionHasFlow t h e) :
    ∃ g : E → ℤ, g e = 0 ∧ (∀ i, i ≠ e → 0 < |g i| ∧ |g i| < 3) ∧
      ∀ w, t e ≠ w → h e ≠ w → B g w = 0 := by
  obtain ⟨f, hf, bal⟩ := hc
  let g (i : E) := if hi : i ≠ e then f ⟨i, hi⟩ else 0
  refine ⟨g, by simp [g], fun i hi => by simpa [g, hi] using hf ⟨i, hi⟩, ?_⟩
  intro w ht hh
  have me (v : V) : merge t h e v = w ↔ v = w := by
    unfold merge
    split <;> grind
  rw [hb]
  let U (i : E) := (if h i = w then g i else 0) - (if t i = w then g i else 0)
  change ∑ i, U i = 0
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ e)]
  have z : ∑ i : {i : E // ¬ i ≠ e}, U i = 0 := by
    apply sum_eq_zero
    intro i _
    have ie := not_not.mp i.property
    simp [U, ie, g]
  rw [z, add_zero]
  specialize bal w
  rw [sum_filter, sum_filter, ← sub_eq_zero, ← sum_sub_distrib] at bal
  convert bal using 1
  apply sum_congr rfl
  intro i _
  simp [U, g, i.property, me]

-- Nonzero defect mod 3 could be repaired on the deleted edge.
set_option maxHeartbeats 800000 in
private theorem deletion [Fintype V] [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (loopless : ∀ e, t e ≠ h e) (hc : IsThreeFlowCritical t h) (e : E) :
    ∃ g : E → ℤ, g e = 0 ∧ (∀ i, i ≠ e → 0 < |g i| ∧ |g i| < 3) ∧ ∀ w, 3 ∣ B g w := by
  obtain ⟨g, ge, hg, away⟩ := puncture t h B hb e (hc.2.2 e)
  refine ⟨g, ge, hg, ?_⟩
  have ne := loopless e
  have cancel : B g (t e) + B g (h e) = 0 := by
    have z : ∑ w, B g w = 0 := by rw [cut t h B hb]; simp
    rw [← sum_erase_add _ _ (mem_univ (h e)), sum_eq_single (t e)] at z
    · exact z
    · intro w hw hw'
      exact away w (Ne.symm hw') (Ne.symm (mem_erase.mp hw).1)
    · simp [ne]
  have ht : 3 ∣ B g (t e) := by
    by_contra bad
    obtain ⟨d, hd, mod⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ 3 ∣ B g (t e) - d := by
      by_cases hi : 3 ∣ B g (t e) - 1
      · exact ⟨1, Or.inl rfl, hi⟩
      · exact ⟨-1, Or.inr rfl, by omega⟩
    apply hc.2.1
    apply lift3 t h B hb (fun i => g i + if e = i then d else 0)
    · intro i
      by_cases hi : e = i
      · subst i; rcases hd with rfl | rfl <;> norm_num [ge]
      · simpa [hi] using hg i (Ne.symm hi)
    · intro w
      rw [changeEdge t h B hb]
      by_cases hw : t e = w
      · subst w; simpa [Ne.symm ne, sub_eq_add_neg] using mod
      by_cases hw' : h e = w
      · subst w; simp only [if_true, if_neg ne]; omega
      simp [hw, hw', away w hw hw']
  intro w
  by_cases hw : t e = w
  · subst w; exact ht
  by_cases hw' : h e = w
  · subst w; omega
  simp [away w hw hw']

-- Flip a parallel edge and fill the gap. The total change along the pair
-- is a multiple of three for either reference orientation.
set_option maxHeartbeats 800000 in
private theorem simple [Fintype V] [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (loopless : ∀ e, t e ≠ h e) (hc : IsThreeFlowCritical t h) :
    Function.Injective (fun e => s(t e, h e)) := by
  intro e i hi
  by_contra ne
  obtain ⟨g, ge, hg, hm⟩ := deletion t h B hb loopless hc e
  have gi := hg i (Ne.symm ne)
  change s(t e, h e) = s(t i, h i) at hi
  obtain ⟨d, hd, delta⟩ : ∃ d : ℤ, (0 < |d| ∧ |d| < 3) ∧
      ∀ w, 3 ∣ ((if h i = w then -2 * g i else 0) - (if t i = w then -2 * g i else 0)) +
        ((if h e = w then d else 0) - (if t e = w then d else 0)) := by
    rcases Sym2.eq_iff.mp hi with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · refine ⟨-g i, by simpa using gi, ?_⟩
      intro w
      rw [ht, hh]
      split_ifs <;> omega
    · refine ⟨g i, gi, ?_⟩
      intro w
      rw [ht, hh]
      split_ifs <;> omega
  apply hc.2.1
  apply lift3 t h B hb (fun j => (g j + if i = j then -2 * g i else 0) + if e = j then d else 0)
  · intro j
    by_cases he : e = j
    · subst j; simpa [Ne.symm ne, ge] using hd
    by_cases hj : i = j
    · subst j
      simp only [if_true, if_neg ne, add_zero, show g i + -2 * g i = -g i by ring, abs_neg]
      exact gi
    simpa [he, hj] using hg j (Ne.symm he)
  · intro w
    rw [changeEdge t h B hb, changeEdge t h B hb, add_assoc]
    exact dvd_add (hm w) (delta w)

private theorem binaryDeletion [Fintype V] [DecidableEq E]
    (hb : ∀ f v, B f v = ∑ e, ((if h e = v then f e else 0) - (if t e = v then f e else 0)))
    (loopless : ∀ e, t e ≠ h e) (hc : IsThreeFlowCritical t h) (e : E) :
    ∃ o : E → Bool, ∀ w, 3 ∣ B (fun i => if e = i then 0 else if o i then 1 else -1) w := by
  obtain ⟨g, ge, hg, hm⟩ := deletion t h B hb loopless hc e
  let o (i : E) := decide (3 ∣ g i - 1)
  let z (i : E) : ℤ := if e = i then 0 else if o i then 1 else -1
  have diff (i : E) : 3 ∣ g i - z i := by
    by_cases hi : e = i
    · subst i; simp [z, ge]
    simp only [z, if_neg hi, o, decide_eq_true_eq]
    have hp := hg i (Ne.symm hi)
    rw [abs_pos, abs_lt] at hp
    split <;> omega
  refine ⟨o, fun w => ?_⟩
  have D : 3 ∣ B g w - B z w := by
    rw [hb, hb, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have := diff i
    split_ifs <;> omega
  change 3 ∣ B z w
  have := hm w
  omega

end

/-- Strictly above the 3n−7 bound of Jafari (arXiv:2610.07034).
The only flow tests in either remaining problem are Boolean orientation tests. -/
def H1 : Prop :=
  ∀ n m : ℕ, 7 ≤ n → n ≤ 12 → 3 * n - 7 < m → m ≤ n.choose 2 →
    ∀ t h : Fin m → Fin n, (∀ e, t e ≠ h e) → Function.Injective (fun e => s(t e, h e)) →
    (∀ e, ∃ o : Fin m → Bool, ∀ w,
      3 ∣ ∑ i, ((if h i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0) -
        (if t i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0))) →
    ∃ o : Fin m → Bool, ∀ w,
      3 ∣ ∑ i, ((if h i = w then (if o i then (1 : ℤ) else -1) else 0) -
        (if t i = w then (if o i then (1 : ℤ) else -1) else 0))

/-- The boundary case, where the stronger conjecture matters. -/
def H2 : Prop :=
  ∀ n m : ℕ, 7 ≤ n → n ≤ 12 → m = 3 * n - 7 → m ≤ n.choose 2 →
    ∀ t h : Fin m → Fin n, (∀ e, t e ≠ h e) → Function.Injective (fun e => s(t e, h e)) →
    (∀ e, ∃ o : Fin m → Bool, ∀ w,
      3 ∣ ∑ i, ((if h i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0) -
        (if t i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0))) →
    ∃ o : Fin m → Bool, ∀ w,
      3 ∣ ∑ i, ((if h i = w then (if o i then (1 : ℤ) else -1) else 0) -
        (if t i = w then (if o i then (1 : ℤ) else -1) else 0))

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R2_H1_R1.H1 := by
  intro h₁ h₂ n m _ t h h7 h12 loopless hc
  let B (f : Fin m → ℤ) (w : Fin n) :=
    ∑ i, ((if h i = w then f i else 0) - (if t i = w then f i else 0))
  have inj := simple t h B (fun _ _ => rfl) loopless hc
  have cap : m ≤ n.choose 2 := by
    let F : Fin m → {p : Sym2 (Fin n) // ¬ p.IsDiag} :=
      fun e => ⟨s(t e, h e), fun hh => loopless e (Sym2.mk_isDiag_iff.mp hh)⟩
    have hf : Function.Injective F := fun _ _ eq => inj (congrArg Subtype.val eq)
    simpa only [Sym2.card_subtype_not_diag, Fintype.card_fin] using Fintype.card_le_of_injective F hf
  have del := binaryDeletion t h B (fun _ _ => rfl) loopless hc
  by_contra! big
  obtain ⟨o, ho⟩ : ∃ o : Fin m → Bool, ∀ w, 3 ∣ B (fun i => if o i then 1 else -1) w := by
    by_cases hx : 3 * n - 7 < m
    · exact h₁ n m h7 h12 hx cap t h loopless inj del
    · exact h₂ n m h7 h12 (by omega) cap t h loopless inj del
  exact hc.2.1 (lift3 t h B (fun _ _ => rfl) (fun i => if o i then 1 else -1)
    (by intro i; split <;> norm_num) ho)

end OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1
