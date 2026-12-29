import OMAStatements.S_mo_185330_c2
import Mathlib
open Finset
namespace OMA.P_mo_185330_c2

noncomputable def B (a b : ℕ) : ℝ := (a.factorial * b.factorial : ℝ) / (a + b + 1).factorial

lemma B_pos (a b : ℕ) : 0 < B a b := by unfold B; positivity

lemma B_add (a b : ℕ) : B (a+1) b + B a (b+1) = B a b := by
  unfold B
  have h1 : a + 1 + b + 1 = (a + b + 1) + 1 := by ring
  have h2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by ring
  rw [h1, h2, Nat.factorial_succ (a+b+1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  field_simp
  ring

lemma B_sum (m : ℕ) : ∀ p q : ℕ, m ≤ p →
    ∑ w ∈ range (m+1), (m.choose w : ℝ) * B (p-w) (q+w) = B (p-m) q := by
  induction m with
  | zero => intro p q _; simp
  | succ m ih =>
    intro p q h
    rw [sum_range_succ']
    have e1 : ∀ w ∈ range (m+1), ((m+1).choose (w+1) : ℝ) * B (p-(w+1)) (q+(w+1)) =
        (m.choose w : ℝ) * B (p-1-w) (q+1+w) + (m.choose (w+1) : ℝ) * B (p-(w+1)) (q+(w+1)) := by
      intro w _
      rw [Nat.choose_succ_succ]
      have : p - 1 - w = p - (w+1) := by omega
      have h2 : q + 1 + w = q + (w+1) := by ring
      rw [this, h2]; push_cast; ring
    rw [sum_congr rfl e1, sum_add_distrib, ih (p-1) (q+1) (by omega), add_assoc]
    have e2 := ih p q (by omega)
    have e3 := sum_range_succ' (fun w => (m.choose w : ℝ) * B (p-w) (q+w)) (m+1)
    rw [sum_range_succ] at e3
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at e3
    simp only [Nat.choose_zero_right, Nat.cast_one, add_zero] at e3 ⊢
    rw [← e3, e2]
    have : p - m = (p - (m+1)) + 1 := by omega
    have h3 : p - 1 - m = p - (m+1) := by omega
    rw [this, h3, add_comm, B_add]

lemma B_zero_right (a : ℕ) : B a 0 = 1 / (a + 1 : ℝ) := by
  unfold B; rw [add_zero, Nat.factorial_succ]; push_cast
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  simp; field_simp

lemma B_zero_left (a : ℕ) : B 0 a = 1 / (a + 1 : ℝ) := by
  unfold B; rw [zero_add, Nat.factorial_succ]; push_cast
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  simp; field_simp

variable {ι : Type*} [DecidableEq ι]

/-- elementary symmetric function on a finset -/
def e (s : Finset ι) (k : ℕ) (x : ι → ℝ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

lemma ker (k : ℕ) (S T : Finset ι) (hS : S.card = k) :
    ∑ w ∈ range (k+1), ((S ∩ T).card.choose w : ℝ) * B (k-w) w = 1 / ((S \ T).card + 1 : ℝ) := by
  have hm : (S ∩ T).card + (S \ T).card = k := by rw [card_inter_add_card_sdiff, hS]
  have h := B_sum (S ∩ T).card k 0 (by omega)
  have : k - (S ∩ T).card = (S \ T).card := by omega
  rw [this, B_zero_right] at h
  rw [← h]
  symm
  simp only [zero_add]
  apply sum_subset
  · intro w; simp; omega
  · intro w _ hw
    rw [Nat.choose_eq_zero_of_lt (by simpa using hw)]; simp

lemma gram (s : Finset ι) (k w : ℕ) (x : ι → ℝ) :
    ∑ S ∈ s.powersetCard k, ∑ T ∈ s.powersetCard k,
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) * ((S ∩ T).card.choose w : ℝ) =
    ∑ W ∈ s.powersetCard w, (∑ S ∈ s.powersetCard k, if W ⊆ S then ∏ i ∈ S, x i else 0) ^ 2 := by
  have h : ∀ S ∈ s.powersetCard k, ∀ T : Finset ι, ((S ∩ T).card.choose w : ℝ) =
      ∑ W ∈ s.powersetCard w, if W ⊆ S ∧ W ⊆ T then (1:ℝ) else 0 := by
    intro S hS T
    rw [← card_powersetCard, sum_boole]
    congr 2
    ext W
    simp only [mem_powersetCard, mem_filter, subset_inter_iff] at hS ⊢
    constructor
    · rintro ⟨h, h2⟩; exact ⟨⟨h.1.trans hS.1, h2⟩, h⟩
    · rintro ⟨h, h2⟩; exact ⟨h2, h.2⟩
  calc _ = ∑ S ∈ s.powersetCard k, ∑ T ∈ s.powersetCard k, ∑ W ∈ s.powersetCard w,
        (if W ⊆ S then ∏ i ∈ S, x i else 0) * (if W ⊆ T then ∏ i ∈ T, x i else 0) := by
        refine sum_congr rfl fun S hS => sum_congr rfl fun T _ => ?_
        rw [h S hS T, mul_sum]
        refine sum_congr rfl fun W _ => ?_
        by_cases h1 : W ⊆ S <;> by_cases h2 : W ⊆ T <;> simp [h1, h2]
    _ = _ := by
        rw [sum_congr rfl fun S _ => sum_comm, sum_comm]
        refine sum_congr rfl fun W _ => ?_
        rw [sq, sum_mul_sum]

lemma cross (s : Finset ι) (l : ℕ) (x : ι → ℝ) :
    e s l x * e s (l+2) x = ∑ S ∈ s.powersetCard (l+1), ∑ T ∈ s.powersetCard (l+1),
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) * ((S \ T).card / ((S \ T).card + 1 : ℝ)) := by
  have hL : e s l x * e s (l+2) x = ∑ p ∈ s.powersetCard l ×ˢ s.powersetCard (l+2),
      ∑ v ∈ p.2 \ p.1, (∏ i ∈ p.1, x i) * (∏ i ∈ p.2, x i) * (1 / ((p.2 \ p.1).card : ℝ)) := by
    unfold e
    rw [sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_product, mem_powersetCard] at hp
    have : 0 < (p.2 \ p.1).card := by
      have := le_card_sdiff p.1 p.2; omega
    rw [sum_const, nsmul_eq_mul]
    field_simp
  have hR : ∑ S ∈ s.powersetCard (l+1), ∑ T ∈ s.powersetCard (l+1),
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) * ((S \ T).card / ((S \ T).card + 1 : ℝ)) =
      ∑ p ∈ s.powersetCard (l+1) ×ˢ s.powersetCard (l+1), ∑ v ∈ p.1 \ p.2,
        (∏ i ∈ p.1, x i) * (∏ i ∈ p.2, x i) * (1 / ((p.1 \ p.2).card + 1 : ℝ)) := by
    rw [← sum_product']
    refine sum_congr rfl fun p _ => ?_
    rw [sum_const, nsmul_eq_mul]; ring
  rw [hL, hR, sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨(insert a.2 a.1.1, a.1.2.erase a.2), a.2⟩)
    (fun a _ => ⟨(a.1.1.erase a.2, insert a.2 a.1.2), a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨S, T⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, mem_sdiff] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
    refine ⟨⟨⟨insert_subset (h3 h5) h1, by rw [card_insert_of_notMem h6, h2]⟩,
      (erase_subset _ _).trans h3, by rw [card_erase_of_mem h5, h4]; rfl⟩, by simp, by simp⟩
  · rintro ⟨⟨S, T⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, mem_sdiff] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
    refine ⟨⟨⟨(erase_subset _ _).trans h1, by rw [card_erase_of_mem h5, h2]; rfl⟩,
      insert_subset (h1 h5) h3, by rw [card_insert_of_notMem h6, h4]⟩, by simp, by simp⟩
  · rintro ⟨⟨S, T⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, mem_sdiff] at h
    simp [erase_insert h.2.2, insert_erase h.2.1]
  · rintro ⟨⟨S, T⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, mem_sdiff] at h
    simp [erase_insert h.2.2, insert_erase h.2.1]
  · rintro ⟨⟨S, T⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, mem_sdiff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
    dsimp only
    have hc : ((insert v S) \ (T.erase v)).card + 1 = (T \ S).card := by
      have a1 := card_inter_add_card_sdiff (insert v S) (T.erase v)
      have a2 := card_inter_add_card_sdiff T S
      have a3 : insert v S ∩ T.erase v = T ∩ S := by
        ext i; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd h h'.1
          · exact ⟨h'.2, h⟩
        · rintro ⟨h, h'⟩
          exact ⟨Or.inr h', fun hh => h6 (hh ▸ h'), h⟩
      rw [a3, card_insert_of_notMem h6] at a1
      omega
    rw [prod_insert h6, ← mul_prod_erase T x h5, ← hc]
    push_cast; ring

/-- key inequality -/
lemma key (s : Finset ι) (l : ℕ) (x : ι → ℝ) :
    ∑ S ∈ s.powersetCard (l+1), (∏ i ∈ S, x i) ^ 2 ≤
      (l + 2) * (e s (l+1) x ^ 2 - e s l x * e s (l+2) x) := by
  have h1 : e s (l+1) x ^ 2 - e s l x * e s (l+2) x =
      ∑ w ∈ range (l+1+1), B (l+1-w) w * ∑ W ∈ s.powersetCard w,
        (∑ S ∈ s.powersetCard (l+1), if W ⊆ S then ∏ i ∈ S, x i else 0) ^ 2 := by
    rw [cross, e, sq, sum_mul_sum, ← sum_sub_distrib]
    simp_rw [← gram, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    have h := ker (l+1) S T (mem_powersetCard.1 hS).2
    have h' : ∑ w ∈ range (l+1+1), B (l+1-w) w * ((∏ i ∈ S, x i) * (∏ i ∈ T, x i) *
        ((S ∩ T).card.choose w : ℝ)) = (∏ i ∈ S, x i) * (∏ i ∈ T, x i) *
        (1 / ((S \ T).card + 1 : ℝ)) := by
      rw [← h, mul_sum]; exact sum_congr rfl fun w _ => by ring
    rw [h']; field_simp; ring
  have h2 : ∑ S ∈ s.powersetCard (l+1), (∏ i ∈ S, x i) ^ 2 =
      ∑ W ∈ s.powersetCard (l+1),
        (∑ S ∈ s.powersetCard (l+1), if W ⊆ S then ∏ i ∈ S, x i else 0) ^ 2 := by
    refine sum_congr rfl fun W hW => ?_
    congr 1
    rw [sum_eq_single_of_mem W hW]
    · simp
    · intro S hS hne
      rw [if_neg]
      intro hsub
      rw [mem_powersetCard] at hS hW
      exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
  have h3 : B (l+1-(l+1)) (l+1) * ∑ W ∈ s.powersetCard (l+1),
        (∑ S ∈ s.powersetCard (l+1), if W ⊆ S then ∏ i ∈ S, x i else 0) ^ 2 ≤
        e s (l+1) x ^ 2 - e s l x * e s (l+2) x := by
    rw [h1]
    exact single_le_sum (f := fun w => B (l+1-w) w * ∑ W ∈ s.powersetCard w,
        (∑ S ∈ s.powersetCard (l+1), if W ⊆ S then ∏ i ∈ S, x i else 0) ^ 2)
      (fun w _ => mul_nonneg (B_pos _ _).le (sum_nonneg fun _ _ => sq_nonneg _))
      (mem_range.2 (Nat.lt_succ_self _))
  rw [← h2, Nat.sub_self, B_zero_left] at h3
  push_cast at h3
  have : (0:ℝ) < l + 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 this.le
  calc _ = (l+2:ℝ) * (1 / (l + 1 + 1) * ∑ S ∈ s.powersetCard (l+1), (∏ i ∈ S, x i) ^ 2) := by
        field_simp; ring
    _ ≤ _ := h4

open OMA.S_mo_185330_c2

lemma sigma_eq {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : sigma k x = e univ k x := by
  unfold sigma e; exact Finset.esymm_map_val _ _ _

/-- the analytic core: more than `n - k` large coordinates are impossible -/
lemma core (n l : ℕ) (hn : l + 2 < n) (f ε₁ ε₂ : ℝ) (hf : 0 < f) (h1 : 2 * n * ε₁ ≤ f ^ (l+1))
    (h2 : 2 * n ^ 2 * (n.choose (l+1)) * ε₂ ≤ f ^ (l+2)) (x : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hs1 : |e univ (l+2) x| < ε₁) (hs2 : |e univ (l+3) x| < ε₂)
    (hL : l + 2 ≤ (univ.filter fun i => f < |x i|).card) : False := by
  set L := univ.filter fun i => f < |x i| with hLdef
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmem : ∀ i, i ∈ L ↔ f < |x i| := by intro i; simp [hLdef]
  -- the maximal product
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.powersetCard (l+2)) (fun S : Finset (Fin n) => |∏ i ∈ S, x i|)
    (powersetCard_nonempty.2 (by simp; omega))
  set M := |∏ i ∈ S, x i| with hM
  -- bound for the products with one factor less
  have hR : ∀ R ∈ (univ : Finset (Fin n)).powersetCard (l+1), |∏ i ∈ R, x i| * f ≤ M := by
    intro R hR
    have hRc := (mem_powersetCard.1 hR).2
    obtain ⟨i, hi, hiR⟩ := exists_mem_notMem_of_card_lt_card (s := R) (t := L) (by omega)
    have := hmax (insert i R) (by simp [mem_powersetCard, card_insert_of_notMem hiR, hRc])
    simp only [prod_insert hiR, abs_mul] at this
    have h3 := (hmem i).1 hi
    calc |∏ i ∈ R, x i| * f ≤ |∏ i ∈ R, x i| * |x i| := by gcongr
      _ = |x i| * |∏ i ∈ R, x i| := mul_comm _ _
      _ ≤ M := this
  have hsig : |e univ (l+1) x| * f ≤ (n.choose (l+1)) * M := by
    calc |e univ (l+1) x| * f ≤ (∑ R ∈ (univ : Finset (Fin n)).powersetCard (l+1), |∏ i ∈ R, x i|) * f := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ R ∈ (univ : Finset (Fin n)).powersetCard (l+1), |∏ i ∈ R, x i| * f := by rw [sum_mul]
      _ ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard (l+1), M := sum_le_sum hR
      _ = _ := by simp
  -- lower bound for M
  have hMlow : f ^ (l+1) ≤ n * M ∧ f ^ (2 * (l+1)) ≤ n * M ^ 2 := by
    obtain ⟨j, _, hj⟩ : ∃ j ∈ (univ : Finset (Fin n)), 1 / (n:ℝ) ≤ x j ^ 2 := by
      apply exists_le_of_sum_le (by exact ⟨⟨0, by omega⟩, mem_univ _⟩)
      rw [hx]; simp [hn0.ne']
    obtain ⟨R, hRL, hRc⟩ := exists_subset_card_eq (s := L.erase j) (n := l+1)
      (by have := pred_card_le_card_erase (s := L) (a := j); omega)
    have hjR : j ∉ R := fun h => by simpa using hRL h
    have := hmax (insert j R) (by simp [mem_powersetCard, card_insert_of_notMem hjR, hRc])
    simp only [prod_insert hjR, abs_mul] at this
    have hP : f ^ (l+1) ≤ |∏ i ∈ R, x i| := by
      rw [abs_prod, ← hRc, ← prod_const]
      exact prod_le_prod (fun _ _ => hf.le) fun i hi => ((hmem i).1 (mem_of_mem_erase (hRL hi))).le
    have h4 : |x j| * f ^ (l+1) ≤ M := le_trans (by gcongr) this
    have h5 : 1 ≤ n * x j ^ 2 := by
      rw [div_le_iff₀ hn0] at hj; linarith
    have hp : 0 < f ^ (l+1) := by positivity
    have h6 : f ^ (2 * (l+1)) ≤ n * M ^ 2 := by
      have : (|x j| * f ^ (l+1)) ^ 2 ≤ M ^ 2 := by gcongr
      rw [mul_pow, sq_abs] at this
      rw [mul_comm 2, pow_mul]
      calc (f ^ (l+1)) ^ 2 ≤ (n * x j ^ 2) * (f ^ (l+1)) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h5
        _ = n * (x j ^ 2 * (f ^ (l+1)) ^ 2) := by ring
        _ ≤ n * M ^ 2 := by gcongr
    refine ⟨?_, h6⟩
    have h7 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, mul_comm (l+1) 2]
    calc _ ≤ n * M ^ 2 := h6
      _ ≤ n ^ 2 * M ^ 2 := by gcongr; exact le_self_pow₀ h7 two_ne_zero
  have hMpos : 0 < M := by
    have : 0 < f ^ (l+1) := by positivity
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hn0.le (not_lt.1 h)
    linarith [hMlow.1]
  have hk := key univ (l+1) x
  have hk1 : M ^ 2 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard (l+1+1), (∏ i ∈ S, x i) ^ 2 := by
    rw [hM, sq_abs]
    exact single_le_sum (f := fun S : Finset (Fin n) => (∏ i ∈ S, x i) ^ 2) (fun _ _ => sq_nonneg _) hS
  have hk2 := hk1.trans hk
  push_cast at hk2
  have e1 : l + 1 + 1 = l + 2 := rfl
  have e2 : l + 1 + 2 = l + 3 := rfl
  rw [e1, e2] at hk2
  have hl : ((l:ℝ) + 1 + 2) ≤ n := by exact_mod_cast (by omega : l + 1 + 2 ≤ n)
  have hε₁ : 0 < ε₁ := (abs_nonneg _).trans_lt hs1
  have hε₂ : 0 < ε₂ := (abs_nonneg _).trans_lt hs2
  -- first half
  have c1 : 4 * n * e univ (l+2) x ^ 2 < M ^ 2 := by
    have q1 : (2 * n * ε₁) ^ 2 ≤ n * M ^ 2 := by
      calc _ ≤ (f ^ (l+1)) ^ 2 := by gcongr
        _ = f ^ (2 * (l+1)) := by rw [← pow_mul, mul_comm]
        _ ≤ _ := hMlow.2
    have q2 : e univ (l+2) x ^ 2 < ε₁ ^ 2 := by
      rw [← sq_abs]; gcongr
    have q3 : n * (4 * n * ε₁ ^ 2) ≤ n * M ^ 2 := by
      linarith [show n * (4 * n * ε₁ ^ 2) = (2 * n * ε₁) ^ 2 by ring]
    have q4 := le_of_mul_le_mul_left q3 hn0
    exact (mul_lt_mul_of_pos_left q2 (by positivity)).trans_le q4
  have c2 : 2 * n * (|e univ (l+1) x| * |e univ (l+3) x|) ≤ M ^ 2 := by
    have q1 : 2 * n ^ 2 * (n.choose (l+1)) * ε₂ ≤ n * (M * f) := by
      calc _ ≤ f ^ (l+2) := h2
        _ = f ^ (l+1) * f := by ring
        _ ≤ (n * M) * f := by gcongr; exact hMlow.1
        _ = _ := by ring
    have q2 : 2 * n * (n.choose (l+1)) * ε₂ ≤ M * f :=
      le_of_mul_le_mul_left (by linarith : (n:ℝ) * (2 * n * (n.choose (l+1)) * ε₂) ≤ n * (M * f)) hn0
    have q3 : 2 * n * (|e univ (l+1) x| * |e univ (l+3) x|) * f ≤ M ^ 2 * f := by
      calc _ = 2 * n * ((|e univ (l+1) x| * f) * |e univ (l+3) x|) := by ring
        _ ≤ 2 * n * (((n.choose (l+1)) * M) * ε₂) := by gcongr
        _ = (2 * n * (n.choose (l+1)) * ε₂) * M := by ring
        _ ≤ (M * f) * M := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right q3 hf
  have c3 : -(e univ (l+1) x * e univ (l+3) x) ≤ |e univ (l+1) x| * |e univ (l+3) x| := by
    rw [← abs_mul]; exact neg_le_abs _
  have c4 : M ^ 2 ≤ n * (e univ (l+2) x ^ 2 + |e univ (l+1) x| * |e univ (l+3) x|) := by
    refine hk2.trans ?_
    calc _ ≤ ((l:ℝ) + 1 + 2) * (e univ (l+2) x ^ 2 + |e univ (l+1) x| * |e univ (l+3) x|) := by
          gcongr; linarith
      _ ≤ _ := by gcongr
  have : 0 < M ^ 2 := by positivity
  rw [mul_add] at c4
  linarith

lemma part1 (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (ε₁ ε₂ : ℝ) (x : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (h1 : |sigma k x| < ε₁) (h2 : |sigma (k+1) x| < ε₂) :
    ∃ I : Finset (Fin n), I.card = n - k + 1 ∧ ∀ i ∈ I, |x i| ≤ bound n k ε₁ ε₂ := by
  rw [sigma_eq] at h1 h2
  have hε₁ : 0 < ε₁ := (abs_nonneg _).trans_lt h1
  have hε₂ : 0 < ε₂ := (abs_nonneg _).trans_lt h2
  obtain rfl | hk2 := hk.eq_or_lt
  · refine ⟨univ, by simp; omega, fun i _ => ?_⟩
    simp only [bound, if_true]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hi : x i ^ 2 ≤ 1 := by
      rw [← hx]; exact single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have hq := key univ 0 x
    have e0 : e univ 0 x = 1 := by simp [e]
    have e1 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard (0+1), (∏ i ∈ S, x i) ^ 2 = 1 := by
      rw [← hx, zero_add, powersetCard_one]; simp
    rw [e0, e1] at hq
    have : e univ (0+1) x ^ 2 < ε₁ ^ 2 := by rw [← sq_abs]; gcongr
    have h3 : -e univ (0+2) x < ε₂ := (neg_le_abs _).trans_lt h2
    push_cast at hq
    linarith
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN : (0:ℝ) < n.choose (l+1) := by exact_mod_cast Nat.choose_pos (by omega)
  set f := bound n (l+2) ε₁ ε₂ with hf
  have hfd : f = max ((2 * n * ε₁) ^ (1 / ((l + 1 : ℕ) : ℝ)))
      ((2 * n ^ 2 * (n.choose (l+1)) * ε₂) ^ (1 / ((l + 2 : ℕ) : ℝ))) := by
    rw [hf, bound, if_neg (by omega)]
    congr 3
    push_cast; ring
  have hfpos : 0 < f := by
    rw [hfd]; exact lt_max_of_lt_left (by positivity)
  have p1 : 2 * n * ε₁ ≤ f ^ (l+1) := by
    calc _ = ((2 * n * ε₁) ^ (1 / ((l + 1 : ℕ) : ℝ))) ^ (l+1) := by
          rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      _ ≤ _ := by gcongr; rw [hfd]; exact le_max_left _ _
  have p2 : 2 * n ^ 2 * (n.choose (l+1)) * ε₂ ≤ f ^ (l+2) := by
    calc _ = ((2 * n ^ 2 * (n.choose (l+1)) * ε₂) ^ (1 / ((l + 2 : ℕ) : ℝ))) ^ (l+2) := by
          rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      _ ≤ _ := by gcongr; rw [hfd]; exact le_max_right _ _
  have hL : ¬ (l + 2 ≤ (univ.filter fun i => f < |x i|).card) := fun h =>
    core n l hkn f ε₁ ε₂ hfpos p1 p2 x hx h1 h2 h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => f < |x i|)
  rw [card_univ, Fintype.card_fin] at hc
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ f < |x i|)
    (n := n - (l+2) + 1) (by omega)
  exact ⟨I, hIc, fun i hi => not_lt.1 (mem_filter.1 (hI hi)).2⟩

lemma part2 (n k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun p : ℝ × ℝ => bound n k p.1 p.2) (nhds (0, 0)) (nhds 0) := by
  have h0 : bound n k (0, 0).1 (0, 0).2 = 0 := by
    obtain rfl | hk2 := hk.eq_or_lt
    · simp [bound]
    · have a : (1:ℝ) < k := by exact_mod_cast hk2
      have a1 : 1 / ((k:ℝ) - 1) ≠ 0 := by apply one_div_ne_zero; linarith
      have a2 : 1 / (k:ℝ) ≠ 0 := by apply one_div_ne_zero; linarith
      simp only [bound, if_neg hk2.ne', mul_zero, Real.zero_rpow a1, Real.zero_rpow a2, max_self]
  have hc : Continuous (fun p : ℝ × ℝ => bound n k p.1 p.2) := by
    obtain rfl | hk2 := hk.eq_or_lt
    · simp only [bound, if_true]; fun_prop
    · have a : (1:ℝ) < k := by exact_mod_cast hk2
      simp only [bound, if_neg hk2.ne']
      refine Continuous.max ?_ ?_
      · exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by
          apply one_div_nonneg.2; linarith)
      · exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
  have := hc.tendsto (0, 0)
  rwa [h0] at this

/-! ### Optimality -/

lemma e_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (ha : a ∉ s) (k : ℕ) (x : ι → ℝ) :
    e (insert a s) (k+1) x = e s (k+1) x + x a * e s k x := by
  unfold e
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [prod_insert fun h => ha ((mem_powersetCard.1 ht).1 h)]
  · intro t ht t' ht' h
    have h1 : a ∉ t := fun h => ha ((mem_powersetCard.1 ht).1 h)
    have h2 : a ∉ t' := fun h => ha ((mem_powersetCard.1 ht').1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.1 ht'
    exact ha ((mem_powersetCard.1 ht).1 (mem_insert_self _ _))

lemma e_const {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (x : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ s, x i = d) : e s k x = (s.card.choose k) * d ^ k := by
  unfold e
  rw [sum_congr rfl fun t ht => ?_, sum_const, card_powersetCard, nsmul_eq_mul]
  rw [mem_powersetCard] at ht
  rw [prod_congr rfl fun i hi => h i (ht.1 hi), prod_const, ht.2]

lemma e_zero {ι : Type*} [DecidableEq ι] (s u : Finset ι) (hsu : s ⊆ u) (k : ℕ) (x : ι → ℝ)
    (h : ∀ i ∈ u, i ∉ s → x i = 0) : e u k x = e s k x := by
  unfold e
  symm
  apply sum_subset (powersetCard_mono hsu)
  intro t ht hts
  rw [mem_powersetCard] at ht hts
  have : ¬ t ⊆ s := fun h => hts ⟨h, ht.2⟩
  obtain ⟨i, hi, his⟩ := not_subset.1 this
  exact prod_eq_zero hi (h i (ht.1 hi) his)

lemma e_smul {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (x : ι → ℝ) (r : ℝ) :
    e s k (fun i => r * x i) = r ^ k * e s k x := by
  unfold e
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 ht).2]

/-- the test vectors -/
lemma vec (n l : ℕ) (hn : l + 2 < n) (d s : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hs : |s| ≤ 1) :
    ∃ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 ∧
      |sigma (l+2) x| ≤ |d ^ (l+1) * (1 + (l + 1) * s + d * s)| ∧
      |sigma (l+3) x| ≤ |d ^ (l+2) * s| ∧
      ∀ I : Finset (Fin n), I.card = n - (l+2) + 1 → ∃ i ∈ I, d / n ≤ |x i| := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let T : Finset (Fin n) := univ.filter fun i => 2 ≤ i.val ∧ i.val ≤ l + 2
  let v : Fin n → ℝ := fun i => if i.val = 0 then 1 else if i.val = 1 then d * s else
    if i.val ≤ l + 2 then d else 0
  have hT : T.card = l + 1 := by
    have : T = (Finset.Icc (⟨2, by omega⟩ : Fin n) ⟨l+2, by omega⟩) := by
      ext i; simp [T, Fin.le_def]
    rw [this, Fin.card_Icc]
    change l + 2 + 1 - 2 = l + 1
    omega
  have hvT : ∀ i ∈ T, v i = d := by
    intro i hi
    simp only [T, mem_filter, mem_univ, true_and] at hi
    simp only [v]
    rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]
  have v0 : v i0 = 1 := by simp [v, i0]
  have v1 : v i1 = d * s := by simp [v, i1]
  have h1T : i1 ∉ T := by simp [T, i1]
  have h0T : i0 ∉ T := by simp [T, i0]
  have h01 : i0 ∉ insert i1 T := by simp [T, i0, i1]
  have hz : ∀ j, e univ j v = e (insert i0 (insert i1 T)) j v := by
    intro j
    apply e_zero _ _ (subset_univ _)
    intro i _ hi
    simp only [mem_insert, T, mem_filter, mem_univ, true_and, i0, i1, Fin.ext_iff, not_or] at hi
    simp only [v]
    rw [if_neg hi.1, if_neg hi.2.1, if_neg (by omega)]
  have E1 : e univ (l+2) v = d ^ (l+1) * (1 + (l + 1) * s + d * s) := by
    rw [hz, e_insert _ _ h01, e_insert _ _ h1T, e_insert _ _ h1T, v0, v1,
      e_const T _ v d hvT, e_const T _ v d hvT, e_const T _ v d hvT, hT,
      Nat.choose_succ_self, Nat.choose_self, Nat.choose_symm_of_eq_add (rfl : l + 1 = l + 1),
      Nat.choose_one_right]
    push_cast; ring
  have E2 : e univ (l+3) v = d ^ (l+2) * s := by
    rw [hz, e_insert _ _ h01, e_insert _ _ h1T, e_insert _ _ h1T, v0, v1,
      e_const T _ v d hvT, e_const T _ v d hvT, e_const T _ v d hvT, hT,
      Nat.choose_succ_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : l + 1 < l + 2 + 1)]
    push_cast; ring
  have hv1 : ∀ i, v i ^ 2 ≤ 1 := by
    intro i
    rw [sq_le_one_iff_abs_le_one]
    simp only [v]
    split_ifs
    · simp
    · rw [abs_mul, abs_of_pos hd]; exact mul_le_one₀ hd1 (abs_nonneg _) hs
    · rw [abs_of_pos hd]; exact hd1
    · simp
  set N := ∑ i, v i ^ 2 with hN
  have N1 : 1 ≤ N := by
    have := single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i0)
    simpa [v0] using this
  have N2 : N ≤ n := by
    calc N ≤ ∑ i : Fin n, (1:ℝ) := sum_le_sum fun i _ => hv1 i
      _ = n := by simp
  have hq1 : 1 ≤ √N := Real.one_le_sqrt.2 N1
  have hq2 : √N ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, N2.trans (le_self_pow₀ hn1 two_ne_zero)⟩
  have hr0 : 0 < (√N)⁻¹ := by positivity
  have hr1 : (√N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hr2 : 1 / (n:ℝ) ≤ (√N)⁻¹ := by rw [one_div]; gcongr
  refine ⟨fun i => (√N)⁻¹ * v i, ?_, ?_, ?_, ?_⟩
  · simp_rw [mul_pow, ← mul_sum]
    rw [← hN, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  · rw [sigma_eq, e_smul, E1, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr1)
  · rw [sigma_eq, e_smul, E2, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr1)
  · intro I hI
    have hnd : ¬ Disjoint I (insert i0 T) := by
      intro h
      have h1 := card_union_of_disjoint h
      have h2 := card_le_univ (I ∪ insert i0 T)
      rw [h1, card_insert_of_notMem h0T, hT, hI, Fintype.card_fin] at h2
      omega
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 hnd
    refine ⟨i, hi, ?_⟩
    have : d ≤ v i := by
      rcases mem_insert.1 hi' with rfl | h
      · rw [v0]; exact hd1
      · rw [hvT i h]
    rw [abs_mul, abs_of_pos hr0, abs_of_pos (hd.trans_le this), div_eq_mul_one_div, mul_comm]
    gcongr

lemma rpow_scale (A ε : ℝ) (m : ℕ) (hA : 1 ≤ A) (hε : 0 < ε) :
    (A * ε) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ 2 * A * (ε / 2) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
  have : A * ε = (2 * A) * (ε / 2) := by ring
  rw [this, Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  apply Real.rpow_le_self_of_one_le (by linarith)
  rw [div_le_one (by positivity)]
  push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma part3 (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ 1 → 0 < ε₂ → ε₂ ≤ 1 →
      ∃ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 ∧ |sigma k x| < ε₁ ∧ |sigma (k + 1) x| < ε₂ ∧
        ∀ I : Finset (Fin n), I.card = n - k + 1 → ∃ i ∈ I, c * bound n k ε₁ ε₂ ≤ |x i| := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hN : (1:ℝ) ≤ n.choose (l+1) := by exact_mod_cast Nat.choose_pos (by omega)
  set C : ℝ := 2 * (2 * n ^ 2 * (n.choose (l+1))) with hC
  have hCpos : 0 < C := by positivity
  have hsq : (1:ℝ) ≤ n ^ 2 := one_le_pow₀ hn1
  have hC1 : 2 * (2 * (n:ℝ)) ≤ C := by
    have : (n:ℝ) ≤ n ^ 2 * (n.choose (l+1)) :=
      (le_self_pow₀ hn1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity) hN)
    rw [hC]; linarith
  refine ⟨1 / (C * n), by positivity, fun ε₁ ε₂ h1 h1' h2 h2' => ?_⟩
  have hfd : bound n (l+2) ε₁ ε₂ = max ((2 * n * ε₁) ^ (1 / ((l + 1 : ℕ) : ℝ)))
      ((2 * n ^ 2 * (n.choose (l+1)) * ε₂) ^ (1 / ((l + 1 + 1 : ℕ) : ℝ))) := by
    rw [bound, if_neg (by omega)]
    congr 3
    push_cast; ring
  have fin : ∀ d : ℝ, bound n (l+2) ε₁ ε₂ ≤ C * d → 1 / (C * n) * bound n (l+2) ε₁ ε₂ ≤ d / n := by
    intro d hd
    calc _ ≤ 1 / (C * n) * (C * d) := by gcongr
      _ = _ := by field_simp
  rcases le_total ((2 * n ^ 2 * (n.choose (l+1)) * ε₂) ^ (1 / ((l + 1 + 1 : ℕ) : ℝ)))
    ((2 * n * ε₁) ^ (1 / ((l + 1 : ℕ) : ℝ))) with h | h
  · rw [max_eq_left h] at hfd
    set d := (ε₁ / 2) ^ (1 / ((l + 1 : ℕ) : ℝ)) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by positivity)
    have hdp : d ^ (l+1) = ε₁ / 2 := by
      rw [hd, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    obtain ⟨x, a1, a2, a3, a4⟩ := vec n l hkn d 0 hd0 hd1 (by simp)
    refine ⟨x, a1, a2.trans_lt ?_, a3.trans_lt (by simpa using h2), fun I hI => ?_⟩
    · rw [hdp]; simp only [mul_zero, add_zero, mul_one]
      rw [abs_of_pos (by positivity)]; linarith
    · obtain ⟨i, hi, hi'⟩ := a4 I hI
      refine ⟨i, hi, (fin d ?_).trans hi'⟩
      rw [hfd]
      exact (rpow_scale (2 * n) ε₁ l (by linarith) h1).trans (by gcongr)
  · rw [max_eq_right h] at hfd
    set d := (ε₂ / 2) ^ (1 / ((l + 1 + 1 : ℕ) : ℝ)) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by positivity)
    have hdp : d ^ (l+2) = ε₂ / 2 := by
      rw [hd, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have hs : |(-(1 / (l + 1 + d)) : ℝ)| ≤ 1 := by
      rw [abs_neg, abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    obtain ⟨x, a1, a2, a3, a4⟩ := vec n l hkn d (-(1 / (l + 1 + d))) hd0 hd1 hs
    refine ⟨x, a1, a2.trans_lt ?_, a3.trans_lt ?_, fun I hI => ?_⟩
    · have : 1 + ((l:ℝ) + 1) * (-(1 / (l + 1 + d))) + d * (-(1 / (l + 1 + d))) = 0 := by
        have : (l:ℝ) + 1 + d ≠ 0 := by positivity
        field_simp; ring
      rw [this]; simpa using h1
    · rw [hdp, abs_mul, abs_of_pos (by positivity : 0 < ε₂ / 2)]
      have := mul_le_of_le_one_right (by positivity : 0 ≤ ε₂ / 2) hs
      linarith
    · obtain ⟨i, hi, hi'⟩ := a4 I hI
      refine ⟨i, hi, (fin d ?_).trans hi'⟩
      rw [hfd]
      exact rpow_scale (2 * n ^ 2 * (n.choose (l+1))) ε₂ (l+1)
        (by linarith [one_le_mul_of_one_le_of_one_le hsq hN]) h2

end OMA.P_mo_185330_c2

theorem OMA.solution : type_of% @OMA.S_mo_185330_c2.main := by
  intro n k hk hkn
  exact ⟨fun ε₁ ε₂ x hx h1 h2 => OMA.P_mo_185330_c2.part1 n k hk hkn ε₁ ε₂ x hx h1 h2,
    OMA.P_mo_185330_c2.part2 n k hk, fun h => OMA.P_mo_185330_c2.part3 n k h hkn⟩
