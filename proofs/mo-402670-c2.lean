import OMAStatements.S_mo_402670_c2
import Mathlib

namespace OMA.MO402670C2Aux
open OMA.S_mo_402670_c2

lemma hookBase_add (Q P : Multiset ℕ) (p c : ℕ) (hQ : ∀ q ∈ Q, p ≤ q) :
    hookBase (Q + P) p c = hookBase P p c := by
  unfold hookBase
  rw [Multiset.filter_add, Multiset.card_add]
  have : Multiset.filter (fun q => c ≤ q ∧ q < p) Q = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha h; have := hQ a ha; omega
  rw [this]; simp

lemma count_add_large (Q P : Multiset ℕ) (p : ℕ) (hQ : ∀ q ∈ Q, p < q) :
    (Q + P).count p = P.count p := by
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr]
  · simp
  · intro h; have := hQ p h; omega

lemma isCore_of_add (s : ℕ) (Q P : Multiset ℕ) (hQP : ∀ q ∈ Q, ∀ x ∈ P, x < q)
    (h : IsCore s (Q + P)) : IsCore s P := by
  intro x hx c hc1 hc2 r hr
  have hQ : ∀ q ∈ Q, x < q := fun q hq => hQP q hq x hx
  have := h x (Multiset.mem_add.mpr (Or.inr hx)) c hc1 hc2 r
    (by rw [count_add_large Q P x hQ]; exact hr)
  rwa [hookBase_add Q P x c (fun q hq => (hQ q hq).le)] at this

lemma hookBase_self (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  unfold hookBase
  rw [Multiset.card_eq_zero.mpr]
  · omega
  · rw [Multiset.filter_eq_nil]; intro a _ ha; omega

def maskOf (s p : ℕ) (P : Multiset ℕ) : Mask s :=
  fun r => (List.range p).all (fun j =>
    decide (hookBase P p (j + 1) + r.val ≠ s ∧ hookBase P p (j + 1) + r.val ≠ s + 1))

lemma maskOf_eq_true (s p : ℕ) (P : Multiset ℕ) (r : Fin (s - 1)) :
    maskOf s p P r = true ↔
      ∀ c, 1 ≤ c → c ≤ p → hookBase P p c + r.val ≠ s ∧ hookBase P p c + r.val ≠ s + 1 := by
  unfold maskOf
  rw [List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h c hc1 hc2
    have h1 := h (c - 1) (by omega)
    rw [decide_eq_true_iff] at h1
    rwa [show c - 1 + 1 = c by omega] at h1
  · intro h j hj
    rw [decide_eq_true_iff]
    exact h (j + 1) (by omega) (by omega)

lemma mem_choices_maskOf (s p m : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    m ∈ choices s (maskOf s p P) ↔
      ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m →
        hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1 := by
  unfold choices
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hms, h⟩ c hc1 hc2 r hr
    have hrm : r ∈ Finset.range m := Finset.mem_range.mpr hr
    have htb := h r hrm
    have hrs : r < s - 1 := by omega
    simp only [testBit, dif_pos hrs] at htb
    rw [maskOf_eq_true] at htb
    exact htb c hc1 hc2
  · intro h
    have hms : m < s := by
      by_contra hc
      have h1 := h p hp le_rfl (s - 1) (by omega)
      rw [hookBase_self] at h1
      omega
    refine ⟨hms, ?_⟩
    intro r hr
    rw [Finset.mem_range] at hr
    have hrs : r < s - 1 := by omega
    simp only [testBit, dif_pos hrs]
    rw [maskOf_eq_true]
    intro c hc1 hc2
    exact h c hc1 hc2 r hr

lemma core_rep_iff (s p m : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hP : ∀ x ∈ P, x < p) (hc : IsCore s P) :
    IsCore s (Multiset.replicate m p + P) ↔ m ∈ choices s (maskOf s p P) := by
  rw [mem_choices_maskOf s p m P hs hp]
  have hpP : P.count p = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hP p h; omega)
  have hhb : ∀ c, hookBase (Multiset.replicate m p + P) p c = hookBase P p c := by
    intro c; apply hookBase_add
    intro q hq; rw [Multiset.eq_of_mem_replicate hq]
  have hcnt : (Multiset.replicate m p + P).count p = m := by
    rw [Multiset.count_add, Multiset.count_replicate_self, hpP]; rfl
  constructor
  · intro h c hc1 hc2 r hr
    have hm : m ≠ 0 := by omega
    have := h p (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm, rfl⟩)))
      c hc1 hc2 r (by rw [hcnt]; exact hr)
    rwa [hhb] at this
  · intro h x hx c hc1 hc2 r hr
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain rfl := Multiset.eq_of_mem_replicate hx
      rw [hcnt] at hr
      rw [hhb]; exact h c hc1 hc2 r hr
    · have hxp := hP x hx
      have hQ : ∀ q ∈ Multiset.replicate m p, x < q := by
        intro q hq; rw [Multiset.eq_of_mem_replicate hq]; exact hxp
      rw [count_add_large _ _ _ hQ] at hr
      rw [hookBase_add _ _ _ _ (fun q hq => (hQ q hq).le)]
      exact hc x hx c hc1 hc2 r hr

lemma hookBase_double_hi (p m c : ℕ) (P : Multiset ℕ) (hP : ∀ x ∈ P, x < p) (hc : p + 1 ≤ c) :
    hookBase (Multiset.replicate m p + P) (2 * p) c = 2 * p - c + 1 := by
  unfold hookBase
  have hf : Multiset.filter (fun q => c ≤ q ∧ q < 2 * p) (Multiset.replicate m p + P) = 0 := by
    rw [Multiset.filter_add, add_eq_zero, Multiset.filter_eq_nil, Multiset.filter_eq_nil]
    refine ⟨?_, ?_⟩
    · intro q hq hq2; rw [Multiset.eq_of_mem_replicate hq] at hq2; omega
    · intro q hq hq2; have := hP q hq; omega
  rw [hf, Multiset.card_zero, add_zero]

lemma hookBase_double_lo (p m c : ℕ) (P : Multiset ℕ) (hP : ∀ x ∈ P, x < p)
    (hc1 : 1 ≤ c) (hc2 : c ≤ p) :
    hookBase (Multiset.replicate m p + P) (2 * p) c = p + m + hookBase P p c := by
  unfold hookBase
  rw [Multiset.filter_add, Multiset.card_add]
  have hf1 : Multiset.filter (fun q => c ≤ q ∧ q < 2 * p) (Multiset.replicate m p) =
      Multiset.replicate m p := by
    rw [Multiset.filter_eq_self]
    intro q hq
    rw [Multiset.eq_of_mem_replicate hq]
    omega
  have hf2 : Multiset.filter (fun q => c ≤ q ∧ q < 2 * p) P =
      Multiset.filter (fun q => c ≤ q ∧ q < p) P := by
    apply Multiset.filter_congr
    intro q hq
    have := hP q hq
    simp [show q < 2 * p by omega, this]
  rw [hf1, hf2, Multiset.card_replicate]
  omega

lemma advance_maskOf (s p m : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hP : ∀ x ∈ P, x < p) :
    advance s p m (maskOf s p P) = maskOf s (2 * p) (Multiset.replicate m p + P) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [advance, Bool.and_eq_true]
  rw [decide_eq_true_iff, maskOf_eq_true]
  have hr : r.val < s - 1 := r.isLt
  constructor
  · rintro ⟨hpr, htb⟩ c hc1 hc2
    by_cases hcp : p + 1 ≤ c
    · rw [hookBase_double_hi p m c P hP hcp]
      omega
    · have hc2' : c ≤ p := by omega
      rw [hookBase_double_lo p m c P hP hc1 hc2']
      have hhb1 : 1 ≤ hookBase P p c := by unfold hookBase; omega
      by_cases hk : p + m + r.val < s - 1
      · simp only [testBit, dif_pos hk] at htb
        rw [maskOf_eq_true] at htb
        have := htb c hc1 hc2'
        dsimp only at this
        omega
      · simp only [testBit, dif_neg hk] at htb
        rw [decide_eq_true_iff] at htb
        omega
  · intro H
    have hpr : p + r.val < s := by
      by_contra hge
      set c := 2 * p + 1 + r.val - s
      have hc1 : 1 ≤ c := by omega
      have hc2 : c ≤ 2 * p := by omega
      have hcp : p + 1 ≤ c := by omega
      have hH := H c hc1 hc2
      rw [hookBase_double_hi p m c P hP hcp] at hH
      omega
    refine ⟨hpr, ?_⟩
    by_cases hk : p + m + r.val < s - 1
    · simp only [testBit, dif_pos hk]
      rw [maskOf_eq_true]
      intro c hc1 hc2
      have hH := H c hc1 (by omega)
      rw [hookBase_double_lo p m c P hP hc1 hc2] at hH
      dsimp only
      omega
    · simp only [testBit, dif_neg hk]
      rw [decide_eq_true_iff]
      by_contra hle
      have hks : p + m + r.val = s - 1 ∨ p + m + r.val = s := by omega
      have hH := H p hp (by omega)
      rw [hookBase_double_lo p m p P hP hp le_rfl, hookBase_self] at hH
      omega

lemma maskOf_one_zero (s : ℕ) : maskOf s 1 0 = fun _ => true := by
  funext r
  rw [maskOf_eq_true]
  intro c hc1 hc2
  have hrc : c = 1 := by omega
  subst hrc
  rw [hookBase_self]
  have hr : r.val < s - 1 := r.isLt
  omega

def S (s k i : ℕ) (P : Multiset ℕ) : Set (Multiset ℕ) :=
  {Q | (∀ q ∈ Q, ∃ j, i ≤ j ∧ j < i + k ∧ q = 2 ^ j) ∧ IsCore s (Q + P)}

def T (s : ℕ) : ℕ → ℕ → Multiset ℕ → Finset (Multiset ℕ)
  | 0, _, _ => {0}
  | k + 1, i, P => (choices s (maskOf s (2 ^ i) P)).biUnion (fun m =>
      (T s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).image
        (fun Q => Multiset.replicate m (2 ^ i) + Q))

lemma count_S (s k i : ℕ) (P Q : Multiset ℕ) (hQ : Q ∈ S s k (i + 1) P) :
    Q.count (2 ^ i) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  obtain ⟨j, hj1, -, hj⟩ := hQ.1 _ h
  have := Nat.pow_right_injective (le_refl 2) hj
  omega

noncomputable def matProd (s : ℕ) {R : Type} [CommSemiring R] (w : ℕ → R) (i k : ℕ) :
    Matrix (Mask s) (Mask s) R :=
  ((List.range' i k).map (fun j => transfer s (2 ^ j) w)).prod

lemma mulVec_transfer (s p : ℕ) {R : Type} [CommSemiring R] (w : ℕ → R)
    (v : Mask s → R) (a : Mask s) :
    ((transfer s p w).mulVec v) a = ∑ m ∈ choices s a, w p ^ m * v (advance s p m a) := by
  simp only [Matrix.mulVec, dotProduct, transfer, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_eq_single (advance s p m a)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma key (s : ℕ) (hs : 1 ≤ s) : ∀ k i P, IsCore s P → (∀ x ∈ P, x < 2 ^ i) →
    (∀ Q, Q ∈ T s k i P ↔ Q ∈ S s k i P) ∧
    ∀ (R : Type) [CommSemiring R] (w : ℕ → R),
      (∑ Q ∈ T s k i P, (Q.map w).prod) =
        (matProd s w i k).mulVec (fun _ => 1) (maskOf s (2 ^ i) P) := by
  intro k
  induction k with
  | zero =>
    intro i P hc _
    refine ⟨?_, ?_⟩
    · intro Q
      simp only [T, Finset.mem_singleton, S, Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        refine ⟨by simp, by simpa using hc⟩
      · rintro ⟨h1, -⟩
        apply Multiset.eq_zero_of_forall_notMem
        intro q hq
        obtain ⟨j, hj1, hj2, -⟩ := h1 q hq
        omega
    · intro R _ w
      simp [T, matProd, Matrix.one_mulVec]
  | succ k ih =>
    intro i P hc hP
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hP' : ∀ m, ∀ x ∈ Multiset.replicate m (2 ^ i) + P, x < 2 ^ (i + 1) := by
      intro m x hx
      rw [pow_succ]
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]; omega
      · have := hP x hx; omega
    have hcm : ∀ m, m ∈ choices s (maskOf s (2 ^ i) P) →
        IsCore s (Multiset.replicate m (2 ^ i) + P) :=
      fun m hm => (core_rep_iff s _ m P hs hp hP hc).mpr hm
    have IH : ∀ m, m ∈ choices s (maskOf s (2 ^ i) P) →
        (∀ Q, Q ∈ T s k (i + 1) (Multiset.replicate m (2 ^ i) + P) ↔
          Q ∈ S s k (i + 1) (Multiset.replicate m (2 ^ i) + P)) ∧
        ∀ (R : Type) [CommSemiring R] (w : ℕ → R),
          (∑ Q ∈ T s k (i + 1) (Multiset.replicate m (2 ^ i) + P), (Q.map w).prod) =
            (matProd s w (i + 1) k).mulVec (fun _ => 1)
              (maskOf s (2 ^ (i + 1)) (Multiset.replicate m (2 ^ i) + P)) :=
      fun m hm => ih (i + 1) _ (hcm m hm) (hP' m)
    have hdisj : (↑(choices s (maskOf s (2 ^ i) P)) : Set ℕ).PairwiseDisjoint
        (fun m => (T s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).image
          (fun Q => Multiset.replicate m (2 ^ i) + Q)) := by
      intro m1 hm1 m2 hm2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ1 hQ2
      rw [Finset.mem_image] at hQ1 hQ2
      obtain ⟨Q1, hQ1, rfl⟩ := hQ1
      obtain ⟨Q2, hQ2, he⟩ := hQ2
      have c1 := count_S s k i _ _ (((IH m1 hm1).1 Q1).mp hQ1)
      have c2 := count_S s k i _ _ (((IH m2 hm2).1 Q2).mp hQ2)
      have := congrArg (Multiset.count (2 ^ i)) he
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_replicate_self, c1, c2] at this
      exact hne this.symm
    constructor
    · intro Q
      simp only [T, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨m, hm, Q', hQ', rfl⟩
        have hQ'S := ((IH m hm).1 Q').mp hQ'
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases Multiset.mem_add.mp hq with hq | hq
          · exact ⟨i, le_rfl, by omega, Multiset.eq_of_mem_replicate hq⟩
          · obtain ⟨j, hj1, hj2, hj⟩ := hQ'S.1 q hq
            exact ⟨j, by omega, by omega, hj⟩
        · have e : Multiset.replicate m (2 ^ i) + Q' + P =
              Q' + (Multiset.replicate m (2 ^ i) + P) := by abel
          rw [e]; exact hQ'S.2
      · rintro ⟨h1, h2⟩
        set m := Q.count (2 ^ i)
        set Q' := Q.filter (fun q => ¬ q = 2 ^ i)
        have hQ : Multiset.replicate m (2 ^ i) + Q' = Q := by
          rw [← Multiset.filter_eq' Q (2 ^ i)]
          exact Multiset.filter_add_not _ Q
        have hQ'parts : ∀ q ∈ Q', ∃ j, i + 1 ≤ j ∧ j < i + 1 + k ∧ q = 2 ^ j := by
          intro q hq
          rw [Multiset.mem_filter] at hq
          obtain ⟨j, hj1, hj2, hj⟩ := h1 q hq.1
          refine ⟨j, ?_, by omega, hj⟩
          by_contra hc'
          exact hq.2 (by rw [hj, show j = i by omega])
        have hcore : IsCore s (Q' + (Multiset.replicate m (2 ^ i) + P)) := by
          rw [← add_assoc, add_comm Q', hQ]; exact h2
        have hcP : IsCore s (Multiset.replicate m (2 ^ i) + P) := by
          apply isCore_of_add s Q' _ _ hcore
          intro q hq x hx
          obtain ⟨j, hj1, -, rfl⟩ := hQ'parts q hq
          have := hP' m x hx
          have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          omega
        have hm : m ∈ choices s (maskOf s (2 ^ i) P) :=
          (core_rep_iff s _ m P hs hp hP hc).mp hcP
        refine ⟨m, hm, Q', ((IH m hm).1 Q').mpr ⟨hQ'parts, hcore⟩, hQ⟩
    · intro R _ w
      simp only [T]
      rw [Finset.sum_biUnion hdisj]
      have hsum : ∀ m ∈ choices s (maskOf s (2 ^ i) P),
          (∑ Q ∈ (T s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).image
            (fun Q => Multiset.replicate m (2 ^ i) + Q), (Q.map w).prod) =
            w (2 ^ i) ^ m * (matProd s w (i + 1) k).mulVec (fun _ => 1)
              (advance s (2 ^ i) m (maskOf s (2 ^ i) P)) := by
        intro m hm
        rw [Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)]
        have hprod : ∀ Q : Multiset ℕ,
            ((Multiset.replicate m (2 ^ i) + Q).map w).prod =
              w (2 ^ i) ^ m * (Q.map w).prod := by
          intro Q
          rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate]
        simp_rw [hprod, ← Finset.mul_sum]
        rw [(IH m hm).2 R w]
        have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
        rw [hpow, advance_maskOf s (2 ^ i) m P hs hp hP]
      rw [Finset.sum_congr rfl hsum]
      rw [← mulVec_transfer s (2 ^ i) w _ (maskOf s (2 ^ i) P)]
      rw [Matrix.mulVec_mulVec]
      rfl

lemma part_lt (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) (h : IsBinaryCore s Q) (j : ℕ)
    (hp : 2 ^ j ∈ Q) : 2 ^ j < 2 * s := by
  by_contra hc
  have := (h.2 (2 ^ j) hp (2 ^ j - s + 1) (by omega) (by omega) 0
    (Multiset.count_pos.mpr hp)).1
  apply this
  unfold hookBase
  rw [Multiset.card_eq_zero.mpr]
  · omega
  · rw [Multiset.filter_eq_nil]
    rintro q hq ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := h.1 q hq
    have ha : a < j := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ] at this
    omega

lemma binary_iff (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) :
    IsBinaryCore s Q ↔ Q ∈ S s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
  simp only [S, Set.mem_ofPred_eq, add_zero, zero_add, zero_le, true_and]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro q hq
    obtain ⟨j, rfl⟩ := h.1 q hq
    have := part_lt s hs Q h j hq
    exact ⟨j, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (by omega)), rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro q hq
    obtain ⟨j, -, hj⟩ := h1 q hq
    exact ⟨j, hj⟩

end OMA.MO402670C2Aux

open OMA.S_mo_402670_c2 OMA.MO402670C2Aux in
theorem OMA.solution : type_of% @OMA.S_mo_402670_c2.main := by
  intro s hs
  have hc0 : IsCore s 0 := by
    intro p hp; simp at hp
  have K := key s hs (Nat.log 2 (2 * s - 1) + 1) 0 0 hc0 (by simp)
  have hmem : ∀ P, P ∈ T s (Nat.log 2 (2 * s - 1) + 1) 0 0 ↔ IsBinaryCore s P := by
    intro P
    rw [K.1 P, ← binary_iff s hs P]
  have hform : ∀ (R : Type) [CommSemiring R] (w : ℕ → R),
      (∑ P ∈ T s (Nat.log 2 (2 * s - 1) + 1) 0 0, (P.map w).prod) = formula s w := by
    intro R _ w
    have hK := K.2 R w
    simp only [pow_zero, maskOf_one_zero] at hK
    exact hK
  refine ⟨?_, T s (Nat.log 2 (2 * s - 1) + 1) 0 0, hmem, hform⟩
  have hset : {P : Multiset ℕ | IsBinaryCore s P} =
      (T s (Nat.log 2 (2 * s - 1) + 1) 0 0 : Set (Multiset ℕ)) := by
    ext P
    rw [Finset.mem_coe, hmem P]
    rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_ones]
  have h1 := hform ℕ (fun _ => 1)
  simpa using h1
