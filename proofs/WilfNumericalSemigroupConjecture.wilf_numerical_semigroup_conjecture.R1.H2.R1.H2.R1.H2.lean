import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R1.H2.R1.H2
-- Credit: @benfavre
-- Three-generator Froberg-Gottlieb-Haggkvist proof adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three.lean (Apache-2.0).

namespace OMA.Proof_Wilf_e3

open AddSubmonoid WilfNumericalSemigroupConjecture

private def Atm (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma aind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ Atm S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def Pk (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma cpk {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, Pk S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bd (x : ℕ) (hx : x ∉ S) : x < S.conductor :=
    lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    let Q s := s ∈ S ∧ g + s ∉ S
    let m := Nat.findGreatest Q S.conductor
    have hm : m ∈ S ∧ g + m ∉ S :=
      Nat.findGreatest_spec (P := Q) (Nat.zero_le _)
        ⟨S.zero_mem, by simpa using (Finset.mem_filter.1 hg).2⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2
      ⟨hP _ ⟨hm.2, fun s hs hpos => by_contra fun hbad =>
        Nat.findGreatest_is_greatest (by omega : m < m + s) (by have := bd _ hbad; omega)
          ⟨S.add_mem hm.1 hs, by rwa [← Nat.add_assoc]⟩⟩,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bd _ hm.2; omega), hm.1⟩⟩, by simp⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

private def Cor (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)

private def Nch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma cbd (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, Nch D i j → Nch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, Cor D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : Cor D i j) (h' : Cor D i l) : j = l :=
    le_antisymm (not_lt.1 fun hlt => h'.2.2 (down le_rfl hlt h.1))
      (not_lt.1 fun hlt => h.2.2 (down le_rfl hlt h'.1))
  have step {i j k l} (h : Cor D i j) (h' : Cor D k l) (hlt : i < k) : ∃ u, Nch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex :=
      Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1, of_not_not (Nat.find_min hex (by omega))⟩
  by_cases h : ∃ i j, Cor D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hmin {k l} (hk : Cor D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ Cor D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : Cor D t v) (hw : Cor D s w) : s ≤ t :=
        not_lt.1 fun hts => (step hv hw hts).elim fun _ hu' => ht.ne (unique hu hu')
      refine ⟨{(i, j), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hw => ?_⟩
      by_cases his : i = s
      · subst s; simp [height hj hw]
      · have hs : i < s := lt_of_le_of_ne (hmin hw) his
        have : s = k := le_antisymm (last hik hl hw) (last hs hw hl)
        subst s; simp [height hl hw]
    · refine ⟨{(i, j)}, by simp, fun s w hw => ?_⟩
      have : i = s := by by_contra hne; exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s; simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i, j, hj⟩).elim⟩

private def Std (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma sdn {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : Std a b c k l) : Std a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma nun {a b c i j k l : ℕ}
    (h : Nch (Std a b c) i j) (h' : Nch (Std a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : Nch (Std a b c) x y) : ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u => exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero => cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v =>
        exact (hn.2.2 ⟨t, 0, v, by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega,
          by omega⟩).elim
  have noright {x y z w : ℕ} (hx : Nch (Std a b c) x y) (hz : Nch (Std a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra! hle; exact hx.1 (sdn (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx; obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs; rw [hq] at ht; simp only [Nat.add_mul, Nat.one_mul] at ht hs; omega
    have hpb := sdn (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := sdn (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
      rw [hd, Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  exact le_antisymm (not_lt.1 (noright h' h)) (not_lt.1 (noright h h'))

private lemma mulm {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

private lemma gcz {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_mul] at he
    exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mulm ha k) hz)).elim

end OMA.Proof_Wilf_e3

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1.H2]
  intro S hS _ _ he3
  have hatm : (OMA.Proof_Wilf_e3.Atm S).ncard = 3 := he3
  obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.1 hatm
  have ha : a ∈ OMA.Proof_Wilf_e3.Atm S := by simp [habc]
  have hb : b ∈ OMA.Proof_Wilf_e3.Atm S := by simp [habc]
  have hc : c ∈ OMA.Proof_Wilf_e3.Atm S := by simp [habc]
  have gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c :=
    OMA.Proof_Wilf_e3.aind ⟨0, 0, 0, by simp⟩
      (fun x hx => by
        rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩])
      fun _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩ => ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
  obtain ⟨T, hcard, hT⟩ := OMA.Proof_Wilf_e3.cbd (OMA.Proof_Wilf_e3.Std a b c)
    OMA.Proof_Wilf_e3.sdn OMA.Proof_Wilf_e3.nun
  let val (p : ℕ × ℕ) := p.1 * b + p.2 * c - a
  have hpk := OMA.Proof_Wilf_e3.cpk hS (T.image val) fun f hf => by
    have hex : ∃ i j, f + a = i * b + j * c := by
      obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1); rw [Nat.add_assoc] at he
      exact ⟨i, j, by
        simpa [OMA.Proof_Wilf_e3.gcz hf.1 ha.2.1
          (S.add_mem (OMA.Proof_Wilf_e3.mulm hb.2.1 i) (OMA.Proof_Wilf_e3.mulm hc.2.1 j)) he] using he⟩
    obtain ⟨j, he⟩ := Nat.find_spec hex
    set i := Nat.find hex
    have K x (hx : x ∈ OMA.Proof_Wilf_e3.Atm S) p q (h : p * b + q * c = f + a + x) :
        ¬ OMA.Proof_Wilf_e3.Std a b c p q := fun h1 => by
      obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hx.2.1 hx.1)
      exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩
    have hcor : OMA.Proof_Wilf_e3.Cor (OMA.Proof_Wilf_e3.Std a b c) i j := ⟨
      fun ⟨t, u, v, eqn, ht⟩ => by
        rw [Nat.add_assoc] at eqn
        have hz := OMA.Proof_Wilf_e3.gcz hf.1 ha.2.1
          (S.add_mem (OMA.Proof_Wilf_e3.mulm hb.2.1 u) (OMA.Proof_Wilf_e3.mulm hc.2.1 v)) (he.trans eqn)
        have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩; omega,
      K b hb _ _ (by simp only [Nat.succ_mul]; omega),
      K c hc _ _ (by simp only [Nat.succ_mul]; omega)⟩
    exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
  exact hpk.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := val); omega))
