import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1

open Finset BigOperators

namespace Erdos1052H1Cert

abbrev targetRows : List (List ℕ) :=
  [[71,61,43,37],[73,61,43,37],[73,61,47,37],[73,71,43,37],[103,47,43,37],
   [103,61,43,37],[103,61,47,37],[103,61,47,43],[103,73,43,37],[103,73,47,37],
   [103,73,61,37],[127,47,43,37],[127,61,43,37],[127,61,47,37],[127,61,47,43],
   [127,73,43,37],[127,73,47,37],[127,73,71,61,37],[127,103,71,61,43]]

inductive BST
  | E
  | N (q d : ℕ) (l r : BST)

def BST.valid : BST → Bool
  | .E => true
  | .N q d l r => (1 < d && d < q && q % d == 0) && l.valid && r.valid

def BST.mem : BST → ℕ → Bool
  | .E, _ => false
  | .N q _ l r, x =>
    if x == q then true
    else if x < q then l.mem x
    else r.mem x

theorem BST.mem_not_prime {t : BST} {x : ℕ} (hv : t.valid = true) (hm : t.mem x = true) :
    ¬ x.Prime := by
  induction t with
  | E => simp [BST.mem] at hm
  | N q d l r ihl ihr =>
    simp only [BST.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    simp only [BST.mem] at hm
    split_ifs at hm with h1 h2
    · have hx : x = q := beq_iff_eq.mp h1
      subst hx
      intro hp
      have hd : d ∣ x := Nat.dvd_of_mod_eq_zero hv.1.1.2
      rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
    · exact ihl hv.1.2 hm
    · exact ihr hv.2 hm

def removeOne : List ℕ → ℕ → Option (List ℕ)
  | [], _ => none
  | x :: xs, r =>
    if x == r then some xs
    else (removeOne xs r).map (x :: ·)

def removeAll : List ℕ → List ℕ → Option (List ℕ)
  | av, [] => some av
  | av, r :: rs =>
    match removeOne av r with
    | none => none
    | some av' => removeAll av' rs

theorem removeOne_count {av av' : List ℕ} {r x : ℕ} (h : removeOne av r = some av') :
    av.count x = av'.count x + (if x = r then 1 else 0) := by
  induction av generalizing av' with
  | nil => simp [removeOne] at h
  | cons y ys ih =>
    simp only [removeOne] at h
    split_ifs at h with hy
    · simp only [Option.some.injEq] at h
      subst h
      have hyr : y = r := beq_iff_eq.mp hy
      subst hyr
      simp only [List.count_cons, beq_iff_eq]
      by_cases hxy : y = x <;> simp [hxy] <;> omega
    · cases hr : removeOne ys r with
      | none => simp [hr] at h
      | some ys' =>
        simp [hr] at h
        subst h
        have hih := ih hr
        have hyr : y ≠ r := fun he => hy (beq_iff_eq.mpr he)
        simp only [List.count_cons, beq_iff_eq]
        by_cases hxy : y = x <;> by_cases hxr : x = r <;> simp [hxy, hxr] at hih ⊢ <;> omega

theorem removeAll_count {av av' s : List ℕ} (h : removeAll av s = some av') (x : ℕ) :
    av.count x = av'.count x + s.count x := by
  induction s generalizing av with
  | nil =>
    simp [removeAll] at h
    subst h
    simp
  | cons r rs ih =>
    simp only [removeAll] at h
    cases hr : removeOne av r with
    | none => simp [hr] at h
    | some av1 =>
      simp [hr] at h
      have h1 := removeOne_count (x := x) hr
      have h2 := ih h
      simp only [List.count_cons, beq_iff_eq]
      by_cases hrx : r = x
      · subst hrx; simp at h1 ⊢; omega
      · have hxr : x ≠ r := Ne.symm hrx
        simp [hrx, hxr] at h1 ⊢; omega

theorem removeAll_mem {av av' s : List ℕ} (h : removeAll av s = some av')
    {x : ℕ} (hx : x ∈ av') : x ∈ av := by
  have hc := removeAll_count h x
  have : 0 < av'.count x := List.count_pos_iff.mpr hx
  exact List.count_pos_iff.mp (by omega)

theorem removeAll_sub_mem {av av' s : List ℕ} (h : removeAll av s = some av')
    {x : ℕ} (hx : x ∈ s) : x ∈ av := by
  have hc := removeAll_count h x
  have : 0 < s.count x := List.count_pos_iff.mpr hx
  exact List.count_pos_iff.mp (by omega)

def isOddPart (n m : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if m == 0 || m % 2 == 0 then false
    else if n == m then true
    else if n % 2 == 0 && 0 < n then isOddPart (n / 2) m fuel
    else false

theorem isOddPart_spec {n m fuel : ℕ} (h : isOddPart n m fuel = true) :
    ∃ a : ℕ, n = 2^a * m ∧ m % 2 = 1 := by
  induction fuel generalizing n with
  | zero => simp [isOddPart] at h
  | succ f ih =>
    unfold isOddPart at h
    by_cases h1 : (m == 0 || m % 2 == 0) = true
    · simp [h1] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have hm_odd : m % 2 = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
        omega
      by_cases h2 : (n == m) = true
      · exact ⟨0, by simp [beq_iff_eq.mp h2], hm_odd⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (n % 2 == 0 && decide (0 < n)) = true
        · simp only [h3, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
          obtain ⟨a, ha, hm⟩ := ih h
          exact ⟨a + 1, by
            have : n = 2 * (n / 2) := by omega
            rw [this, ha]; ring, hm⟩
        · simp [h3] at h

def checkPowers (ct : BST) (ex t : List ℕ) (m bound : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    let q := m - 1
    if bound ≤ q then true
    else
      let ok := (q ≤ 31) || ex.contains q || t.contains q || ct.mem q
      ok && checkPowers ct ex t (2 * m) bound fuel

theorem checkPowers_sound {ct : BST} {ex t : List ℕ} {m bound fuel : ℕ}
    (hv : ct.valid = true) (h : checkPowers ct ex t m bound fuel = true)
    (hfuel : bound ≤ 2^fuel * m - 1) :
    ∀ a : ℕ, 31 < 2^a * m - 1 → 2^a * m - 1 < bound → (2^a * m - 1).Prime →
      (2^a * m - 1) ∈ ex ∨ (2^a * m - 1) ∈ t := by
  induction fuel generalizing m with
  | zero =>
    intro a h31 hqb _
    simp at hfuel
    have hle : m ≤ 2^a * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos a)
    exact absurd (lt_of_lt_of_le hqb hfuel) (Nat.not_lt.mpr (Nat.sub_le_sub_right hle 1))
  | succ f ih =>
    unfold checkPowers at h
    dsimp only at h
    by_cases hb : bound ≤ m - 1
    · simp only [hb, ↓reduceIte] at h
      intro a h31 hqb _
      have hle : m ≤ 2^a * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos a)
      exact absurd (lt_of_lt_of_le hqb hb) (Nat.not_lt.mpr (Nat.sub_le_sub_right hle 1))
    · simp only [hb, ↓reduceIte, Bool.and_eq_true] at h
      intro a h31 hqb hp
      cases a with
      | zero =>
        simp only [pow_zero, one_mul] at h31 hqb hp ⊢
        have hok := h.1
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
        rcases hok with ((h1 | h2) | h3) | h4
        · omega
        · exact Or.inl h2
        · exact Or.inr h3
        · exact absurd hp (ct.mem_not_prime hv h4)
      | succ a' =>
        have hfuel' : bound ≤ 2^f * (2 * m) - 1 := by
          have : 2^f * (2 * m) = 2^(f + 1) * m := by ring
          rw [this]; exact hfuel
        have hres := ih h.2 hfuel' a'
        have heq : 2^a' * (2 * m) = 2^(a' + 1) * m := by ring
        rw [heq] at hres
        exact hres h31 hqb hp

def checkSubsets (ct : BST) (ex t : List ℕ) (B : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, minL =>
    let bound := if m == 1 then B else max B minL
    checkPowers ct ex t (2 * m) bound 32
  | (r, L) :: rest, m, minL =>
    checkSubsets ct ex t B rest m minL &&
    checkSubsets ct ex t B rest (m * r) (min minL L)

theorem checkSubsets_spec {ct : BST} {ex t : List ℕ} {B : ℕ}
    {pairs : List (ℕ × ℕ)} {m minL : ℕ}
    (hv : ct.valid = true) (h : checkSubsets ct ex t B pairs m minL = true)
    (hB : B ≤ 2^32) (hpos : 0 < m)
    (hrpos : ∀ p ∈ pairs, 0 < p.1)
    (hLbound : ∀ p ∈ pairs, p.2 ≤ 2^32) (hminL : minL ≤ 2^32)
    (s : List (ℕ × ℕ)) (hs : s.Sublist pairs) :
    ∀ a : ℕ, 1 ≤ a →
      let m' := m * (s.map Prod.fst).prod
      let L' := s.foldl (fun acc p => min acc p.2) minL
      let bound := if m' == 1 then B else max B L'
      31 < 2^a * m' - 1 → 2^a * m' - 1 < bound → (2^a * m' - 1).Prime →
      (2^a * m' - 1) ∈ ex ∨ (2^a * m' - 1) ∈ t := by
  induction pairs generalizing m minL s with
  | nil =>
    cases hs
    simp only [checkSubsets, List.map_nil, List.prod_nil, mul_one, List.foldl_nil] at h ⊢
    intro a ha h31 hqb hp
    have hbound : (if m == 1 then B else max B minL) ≤ 2^32 * (2 * m) - 1 := by
      have hm1 : 2^32 * 2 ≤ 2^32 * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      have hB1 : B ≤ 2^32 * (2 * m) - 1 := by omega
      have hL1 : minL ≤ 2^32 * (2 * m) - 1 := by omega
      split_ifs
      · exact hB1
      · exact max_le hB1 hL1
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    have hres := checkPowers_sound hv h hbound a'
    have heq : 2^a' * (2 * m) = 2^(a' + 1) * m := by ring
    rw [heq] at hres
    exact hres h31 hqb hp
  | cons p rest ih =>
    simp only [checkSubsets, Bool.and_eq_true] at h
    have hp_pos : 0 < p.1 := hrpos p (by simp)
    have hrest_rpos : ∀ x ∈ rest, 0 < x.1 := fun x hx => hrpos x (by simp [hx])
    have hrest_L : ∀ x ∈ rest, x.2 ≤ 2^32 := fun x hx => hLbound x (by simp [hx])
    cases hs with
    | cons _ hs' =>
      exact ih h.1 hpos hrest_rpos hrest_L hminL s hs'
    | cons_cons _ hs' =>
      rename_i t'
      have hres := ih h.2 (Nat.mul_pos hpos hp_pos) hrest_rpos hrest_L (min_le_of_left_le hminL) t' hs'
      intro a ha
      dsimp only
      have hm_eq : m * (List.map Prod.fst (p :: t')).prod = m * p.1 * (t'.map Prod.fst).prod := by
        simp only [List.map_cons, List.prod_cons]; ring
      have hL_eq : List.foldl (fun acc x => min acc x.2) minL (p :: t') =
          t'.foldl (fun acc x => min acc x.2) (min minL p.2) := rfl
      rw [hm_eq, hL_eq]
      exact hres a ha

/-! ### Rational potential helpers -/

def fLb (n : ℕ) : ℚ := (n + 1 : ℚ) / (n - 1 : ℚ)
def fTok (n : ℕ) : ℚ := (n : ℚ) / (n - 1 : ℚ)

theorem fLb_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ fLb n := by
  unfold fLb
  have hd : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  rw [one_le_div hd]; linarith

theorem fLb_pos {n : ℕ} (hn : 2 ≤ n) : 0 < fLb n := by
  linarith [fLb_ge_one hn]

theorem fTok_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ fTok n := by
  unfold fTok
  have hd : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  rw [one_le_div hd]; linarith

theorem fTok_pos {n : ℕ} (hn : 2 ≤ n) : 0 < fTok n := by
  linarith [fTok_ge_one hn]

theorem fLb_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : fLb b ≤ fLb a := by
  unfold fLb
  have ha' : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fTok_mul_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    fTok (a * b) ≤ fTok a * fTok b := by
  unfold fTok
  have ha' : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  rw [div_mul_div_comm]
  push_cast
  have h1 : (0 : ℚ) < (a : ℚ) * (b : ℚ) - 1 := by nlinarith
  have h2 : (0 : ℚ) < ((a : ℚ) - 1) * ((b : ℚ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

theorem fTok_finset_prod_le {S : Finset ℕ} (hS : ∀ x ∈ S, 2 ≤ x) (hpos : S.Nonempty) :
    fTok (∏ x ∈ S, x) ≤ ∏ x ∈ S, fTok x := by
  induction S using Finset.induction_on with
  | empty => simp at hpos
  | @insert a rest ha ih =>
    by_cases hr : rest.Nonempty
    · have ha2 : 2 ≤ a := hS a (by simp)
      have hr2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hS x (by simp [hx])
      have hp2 : 2 ≤ ∏ x ∈ rest, x := by
        obtain ⟨b, hb⟩ := hr
        calc 2 ≤ b := hr2 b hb
          _ ≤ ∏ x ∈ rest, x := by
            have := Finset.mul_prod_erase rest (fun x => x) hb
            rw [← this]
            exact Nat.le_mul_of_pos_right b (Finset.prod_pos fun x hx => by
              have := hr2 x (Finset.mem_of_mem_erase hx); omega)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc fTok (a * ∏ x ∈ rest, x) ≤ fTok a * fTok (∏ x ∈ rest, x) := fTok_mul_le ha2 hp2
        _ ≤ fTok a * ∏ x ∈ rest, fTok x :=
          mul_le_mul_of_nonneg_left (ih hr2 hr) (le_of_lt (fTok_pos ha2))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hr]
      simp

theorem fLb_le_fTok_of_two_mul_le {q m : ℕ} (hm : 2 ≤ m) (h : 2 * m ≤ q + 1) :
    fLb q ≤ fTok m := by
  unfold fLb fTok
  have hm' : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h' : 2 * (m : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast h
  have h1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (m : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-! ### Mersenne prime tail bound -/

theorem mersenne_tail_step {a : ℕ} (ha : 3 ≤ a) :
    fLb (2^a - 1) * (((2^a : ℕ) - 1 : ℚ) / ((2^a : ℕ) - 3 : ℚ)) ≤
    (((2^(a-1) : ℕ) - 1 : ℚ) / ((2^(a-1) : ℕ) - 3 : ℚ)) := by
  set x : ℚ := ((2^(a-1) : ℕ) : ℚ) with hx_def
  have hx_ge : (4 : ℚ) ≤ x := by
    have h4 : 4 ≤ 2^(a-1) := calc 4 = 2^2 := by norm_num
      _ ≤ 2^(a-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hx_def]; exact_mod_cast h4
  have h2x : ((2^a : ℕ) : ℚ) = 2 * x := by
    have h2 : 2^a = 2 * 2^(a-1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    rw [hx_def]; exact_mod_cast h2
  have h1le : 1 ≤ 2^a := Nat.one_le_pow _ _ (by norm_num)
  have hfLb : fLb (2^a - 1) = x / (x - 1) := by
    unfold fLb
    have hsub : ((2^a - 1 : ℕ) : ℚ) = 2 * x - 1 := by
      rw [Nat.cast_sub h1le, h2x]; norm_num
    rw [hsub]
    have hd1 : (2 * x - 1 : ℚ) - 1 ≠ 0 := by linarith
    have hd2 : x - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hfLb, h2x, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

theorem mersenne_Icc_bound (d : ℕ) : ∀ k : ℕ, 3 ≤ k →
    ∏ a ∈ Finset.Icc k (k + d), fLb (2^a - 1) ≤
    (((2^(k-1) : ℕ) - 1 : ℚ) / ((2^(k-1) : ℕ) - 3 : ℚ)) := by
  induction d with
  | zero =>
    intro k hk
    simp only [add_zero, Finset.Icc_self, Finset.prod_singleton]
    have hstep := mersenne_tail_step hk
    have hx : (4 : ℚ) ≤ (2^k : ℕ) := by
      have : 4 ≤ 2^k := calc 4 = 2^2 := by norm_num
        _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hge1 : (1 : ℚ) ≤ ((2^k : ℕ) - 1 : ℚ) / ((2^k : ℕ) - 3 : ℚ) := by
      rw [one_le_div (by linarith)]; linarith
    have hfpos : 0 ≤ fLb (2^k - 1) := le_of_lt (fLb_pos (by
      have : 8 ≤ 2^k := calc 8 = 2^3 := by norm_num
        _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
      omega))
    calc fLb (2^k - 1) = fLb (2^k - 1) * 1 := by ring
      _ ≤ fLb (2^k - 1) * (((2^k : ℕ) - 1 : ℚ) / ((2^k : ℕ) - 3 : ℚ)) :=
        mul_le_mul_of_nonneg_left hge1 hfpos
      _ ≤ (((2^(k-1) : ℕ) - 1 : ℚ) / ((2^(k-1) : ℕ) - 3 : ℚ)) := hstep
  | succ d ih =>
    intro k hk
    have hmem : k ∈ Finset.Icc k (k + (d + 1)) := Finset.mem_Icc.mpr ⟨le_refl k, by omega⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hdiff : (Finset.Icc k (k + (d + 1))).erase k = Finset.Icc (k + 1) ((k + 1) + d) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hdiff]
    have htail := ih (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at htail
    have hfpos : 0 ≤ fLb (2^k - 1) := le_of_lt (fLb_pos (by
      have : 8 ≤ 2^k := calc 8 = 2^3 := by norm_num
        _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
      omega))
    calc fLb (2^k - 1) * ∏ a ∈ Finset.Icc (k + 1) ((k + 1) + d), fLb (2^a - 1)
        ≤ fLb (2^k - 1) * (((2^k : ℕ) - 1 : ℚ) / ((2^k : ℕ) - 3 : ℚ)) :=
          mul_le_mul_of_nonneg_left htail hfpos
      _ ≤ (((2^(k-1) : ℕ) - 1 : ℚ) / ((2^(k-1) : ℕ) - 3 : ℚ)) := mersenne_tail_step hk

theorem mersenne_tail_bound {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hS : ∀ a ∈ S, k ≤ a) :
    ∏ a ∈ S, fLb (2^a - 1) ≤ (((2^(k-1) : ℕ) - 1 : ℚ) / ((2^(k-1) : ℕ) - 3 : ℚ)) := by
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    have hsub : S ⊆ Finset.Icc k (k + (M - k)) := fun a ha => by
      have ha1 := hS a ha
      have ha2 : a ≤ M := Finset.le_max' S a ha
      exact Finset.mem_Icc.mpr ⟨ha1, by omega⟩
    have hge1 : ∀ a ∈ Finset.Icc k (k + (M - k)), a ∉ S → 1 ≤ fLb (2^a - 1) := by
      intro a ha _
      apply fLb_ge_one
      have : 8 ≤ 2^a := calc 8 = 2^3 := by norm_num
        _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (le_trans hk (Finset.mem_Icc.mp ha).1)
      omega
    have hsub_le : ∏ a ∈ S, fLb (2^a - 1) ≤ ∏ a ∈ Finset.Icc k (k + (M - k)), fLb (2^a - 1) := by
      rw [← Finset.prod_sdiff hsub]
      have h1 : 1 ≤ ∏ a ∈ Finset.Icc k (k + (M - k)) \ S, fLb (2^a - 1) :=
        Finset.one_le_prod fun a ha => hge1 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
      have h2 : 0 ≤ ∏ a ∈ S, fLb (2^a - 1) := Finset.prod_nonneg fun a ha => by
        apply le_of_lt; apply fLb_pos
        have : 8 ≤ 2^a := calc 8 = 2^3 := by norm_num
          _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (le_trans hk (hS a ha))
        omega
      calc ∏ a ∈ S, fLb (2^a - 1) = 1 * ∏ a ∈ S, fLb (2^a - 1) := (one_mul _).symm
        _ ≤ (∏ a ∈ Finset.Icc k (k + (M - k)) \ S, fLb (2^a - 1)) * ∏ a ∈ S, fLb (2^a - 1) :=
          mul_le_mul_of_nonneg_right h1 h2
    exact le_trans hsub_le (mersenne_Icc_bound (M - k) k hk)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    have hx : (4 : ℚ) ≤ (2^(k-1) : ℕ) := by
      have : 4 ≤ 2^(k-1) := calc 4 = 2^2 := by norm_num
        _ ≤ 2^(k-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [one_le_div (by linarith)]; linarith

theorem prime_pow_two_sub_one_ge {a : ℕ} (hp : (2^a - 1).Prime) (h31 : 31 < 2^a - 1) :
    2^a - 1 = 127 ∨ 2^a - 1 = 8191 ∨ 2^a - 1 = 131071 ∨ 2^a - 1 = 524287 ∨ 23 ≤ a := by
  have ha_ge : 6 ≤ a := by
    by_contra h
    have : 2^a ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases ha23 : 23 ≤ a
  · exact Or.inr (Or.inr (Or.inr (Or.inr ha23)))
  · have ha_prime : a.Prime := by
      by_contra hnp
      obtain ⟨d, hd, h2d, hda⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ a) hnp
      have hdiv : 2^d - 1 ∣ 2^a - 1 := by
        obtain ⟨k, rfl⟩ := hd
        have : (2^d)^k = 2^(d * k) := (pow_mul 2 d k).symm
        rw [← this]
        simpa using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
      rcases hp.eq_one_or_self_of_dvd (2^d - 1) hdiv with h1 | hself
      · have hpow_ge : 4 ≤ 2^d := calc 4 = 2^2 := by norm_num
          _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) h2d
        omega
      · have hlt : 2^d < 2^a := Nat.pow_lt_pow_right (by norm_num) hda
        omega
    interval_cases a
    · exfalso; norm_num at ha_prime
    · left; norm_num
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at hp
    · exfalso; norm_num at ha_prime
    · right; left; norm_num
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime
    · right; right; left; norm_num
    · exfalso; norm_num at ha_prime
    · right; right; right; left; norm_num
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime
    · exfalso; norm_num at ha_prime

def mersennePair (ex t : List ℕ) (B : ℕ) : ℕ × ℕ :=
  let ms : List ℕ := [127, 8191, 131071, 524287]
  ms.foldl (fun (acc : ℕ × ℕ) mp =>
    if B ≤ mp && !(ex.contains mp) && !(t.contains mp) then
      (acc.1 * (mp + 1), acc.2 * (mp - 1))
    else acc) (2^22 - 1, 2^22 - 3)

theorem mersennePair_cast (ex t : List ℕ) (B : ℕ) :
    let (mn, md) := mersennePair ex t B
    0 < md ∧ (mn : ℚ) / (md : ℚ) =
      (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
      ∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
        fLb mp := by
  unfold mersennePair
  have hfold : ∀ (ms : List ℕ) (acc : ℕ × ℕ), ms.Nodup → 0 < acc.2 →
      (∀ mp ∈ ms, 2 ≤ mp) →
      let res := ms.foldl (fun (a : ℕ × ℕ) mp =>
        if B ≤ mp && !(ex.contains mp) && !(t.contains mp) then
          (a.1 * (mp + 1), a.2 * (mp - 1))
        else a) acc
      0 < res.2 ∧ (res.1 : ℚ) / (res.2 : ℚ) =
        ((acc.1 : ℚ) / (acc.2 : ℚ)) *
        ∏ mp ∈ ms.toFinset.filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t), fLb mp := by
    intro ms
    induction ms with
    | nil =>
      intro acc _ hpos _
      simp [hpos]
    | cons mp rest ih =>
      intro acc hnd hpos hge2
      rw [List.nodup_cons] at hnd
      have hmp2 : 2 ≤ mp := hge2 mp (by simp)
      have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge2 x (by simp [hx])
      simp only [List.foldl_cons, List.toFinset_cons]
      have hnotin : mp ∉ rest.toFinset.filter (fun x => B ≤ x ∧ x ∉ ex ∧ x ∉ t) := by
        simp [hnd.1]
      by_cases hc : B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t
      · have hcond : (decide (B ≤ mp) && !(ex.contains mp) && !(t.contains mp)) = true := by
          simp [hc.1, hc.2.1, hc.2.2]
        simp only [hcond, ↓reduceIte]
        have hpos' : 0 < acc.2 * (mp - 1) := Nat.mul_pos hpos (by omega)
        have hih := ih (acc.1 * (mp + 1), acc.2 * (mp - 1)) hnd.2 hpos' hrest2
        refine ⟨hih.1, ?_⟩
        rw [hih.2, Finset.filter_insert, if_pos hc, Finset.prod_insert hnotin]
        unfold fLb
        have hden1 : (acc.2 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
        have hden2 : (mp : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (mp : ℚ) := by exact_mod_cast hmp2
          linarith
        push_cast [Nat.cast_sub (by omega : 1 ≤ mp)]
        field_simp
      · have hcond : (decide (B ≤ mp) && !(ex.contains mp) && !(t.contains mp)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
            List.contains_iff_mem]
          tauto
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hih := ih acc hnd.2 hpos hrest2
        refine ⟨hih.1, ?_⟩
        rw [hih.2, Finset.filter_insert, if_neg hc]
  have h1 : ∀ mp ∈ ([127, 8191, 131071, 524287] : List ℕ), 2 ≤ mp := by decide
  have h2 : ([127, 8191, 131071, 524287] : List ℕ).Nodup := by decide
  have hres := hfold [127, 8191, 131071, 524287] (2^22 - 1, 2^22 - 3) h2 (by norm_num) h1
  refine ⟨hres.1, ?_⟩
  have hcast_init : (((2^22 - 1 : ℕ) : ℚ) / ((2^22 - 3 : ℕ) : ℚ)) =
      (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) := by norm_num
  have hset : ([127, 8191, 131071, 524287] : List ℕ).toFinset = {127, 8191, 131071, 524287} := by
    ext x; simp
  have h2' := hres.2
  rw [hcast_init, hset] at h2'
  exact h2'

theorem prod_mersenne_le {M : Finset ℕ} {ex t : List ℕ} {B : ℕ}
    (hM : ∀ q ∈ M, q.Prime ∧ 31 < q ∧ B ≤ q ∧ q ∉ ex ∧ q ∉ t ∧ ∃ a, q + 1 = 2^a) :
    ∏ q ∈ M, fLb q ≤
      (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
      ∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
        fLb mp := by
  let smallSet := ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t)
  let Msmall := M.filter (fun q => q ∈ smallSet)
  let Mbig := M.filter (fun q => q ∉ smallSet)
  have hsplit : ∏ q ∈ M, fLb q = (∏ q ∈ Mbig, fLb q) * (∏ q ∈ Msmall, fLb q) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun q h1 h2 => by
      simp only [Mbig, Msmall, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2)]
    congr 1; ext q; simp [Msmall, Mbig]; tauto
  rw [hsplit]
  have hsmall : ∏ q ∈ Msmall, fLb q ≤ ∏ mp ∈ smallSet, fLb mp := by
    have hsub : Msmall ⊆ smallSet := fun q hq => (Finset.mem_filter.mp hq).2
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ mp ∈ smallSet \ Msmall, fLb mp :=
      Finset.one_le_prod fun mp hmp => by
        apply fLb_ge_one
        have : mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ) :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmp).1).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> norm_num
    have h2 : 0 ≤ ∏ q ∈ Msmall, fLb q := Finset.prod_nonneg fun q hq => by
      apply le_of_lt; apply fLb_pos
      have : q ∈ ({127, 8191, 131071, 524287} : Finset ℕ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> norm_num
    calc ∏ q ∈ Msmall, fLb q = 1 * ∏ q ∈ Msmall, fLb q := (one_mul _).symm
      _ ≤ (∏ mp ∈ smallSet \ Msmall, fLb mp) * ∏ q ∈ Msmall, fLb q :=
        mul_le_mul_of_nonneg_right h1 h2
  have hbig : ∏ q ∈ Mbig, fLb q ≤ (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) := by
    let exps := Mbig.image (fun q => (q + 1).factorization 2)
    have hbij : ∏ q ∈ Mbig, fLb q = ∏ a ∈ exps, fLb (2^a - 1) := by
      refine (Finset.prod_bij (fun a _ => 2^a - 1) ?_ ?_ ?_ ?_).symm
      · intro a ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨_, _, _, _, _, a', ha'⟩ := hM q (Finset.mem_filter.mp hq).1
        have h1 : (q + 1).factorization 2 = a' := by
          rw [ha', Nat.factorization_pow_self (by norm_num)]
        rw [h1]; convert hq using 1; omega
      · intro a1 ha1 a2 ha2 heq
        have hpos1 : 1 ≤ a1 := by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨_, h31, _, _, _, a', ha'⟩ := hM q (Finset.mem_filter.mp hq).1
          rw [ha', Nat.factorization_pow_self (by norm_num)]
          by_contra h0; push Not at h0
          have : a' = 0 := by omega
          subst this; omega
        have hpos2 : 1 ≤ a2 := by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha2
          obtain ⟨_, h31, _, _, _, a', ha'⟩ := hM q (Finset.mem_filter.mp hq).1
          rw [ha', Nat.factorization_pow_self (by norm_num)]
          by_contra h0; push Not at h0
          have : a' = 0 := by omega
          subst this; omega
        have h1 : 1 ≤ 2^a1 := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 1 ≤ 2^a2 := Nat.one_le_pow _ _ (by norm_num)
        have hpeq : 2^a1 = 2^a2 := by omega
        exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpeq
      · intro q hq
        refine ⟨(q + 1).factorization 2, Finset.mem_image_of_mem _ hq, ?_⟩
        obtain ⟨_, _, _, _, _, a', ha'⟩ := hM q (Finset.mem_filter.mp hq).1
        rw [ha', Nat.factorization_pow_self (by norm_num)]; omega
      · intro _ _; rfl
    rw [hbij]
    have hk23 : 3 ≤ 23 := by norm_num
    have hge23 : ∀ a ∈ exps, 23 ≤ a := by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      have hq_mem := Finset.mem_filter.mp hq
      obtain ⟨hp, h31, hBq, hex, ht, a', ha'⟩ := hM q hq_mem.1
      have h1 : (q + 1).factorization 2 = a' := by
        rw [ha', Nat.factorization_pow_self (by norm_num)]
      rw [h1]
      have hq_eq : 2^a' - 1 = q := by omega
      rw [← hq_eq] at hp h31
      rcases prime_pow_two_sub_one_ge hp h31 with h | h | h | h | h
      · exfalso; apply hq_mem.2; rw [hq_eq] at h; rw [h]; exact Finset.mem_filter.mpr ⟨by simp, h ▸ hBq, h ▸ hex, h ▸ ht⟩
      · exfalso; apply hq_mem.2; rw [hq_eq] at h; rw [h]; exact Finset.mem_filter.mpr ⟨by simp, h ▸ hBq, h ▸ hex, h ▸ ht⟩
      · exfalso; apply hq_mem.2; rw [hq_eq] at h; rw [h]; exact Finset.mem_filter.mpr ⟨by simp, h ▸ hBq, h ▸ hex, h ▸ ht⟩
      · exfalso; apply hq_mem.2; rw [hq_eq] at h; rw [h]; exact Finset.mem_filter.mpr ⟨by simp, h ▸ hBq, h ▸ hex, h ▸ ht⟩
      · exact h
    exact @mersenne_tail_bound exps 23 hk23 hge23
  have hb_nn : 0 ≤ (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) := by norm_num
  exact mul_le_mul hbig hsmall (Finset.prod_nonneg fun q hq => by
    have := (hM q (Finset.mem_filter.mp hq).1).2.1
    exact le_of_lt (fLb_pos (by omega))) hb_nn

def tailPair (Ls : List ℕ) : ℕ × ℕ :=
  Ls.foldl (fun (acc : ℕ × ℕ) L => (acc.1 * (L + 1), acc.2 * (L - 1))) (1, 1)

theorem tailPair_cast (Ls : List ℕ) (hL : ∀ L ∈ Ls, 2 ≤ L) :
    let (tn, td) := tailPair Ls
    0 < td ∧ (tn : ℚ) / (td : ℚ) = (Ls.map fLb).prod := by
  unfold tailPair
  have hfold : ∀ (xs : List ℕ) (acc : ℕ × ℕ), 0 < acc.2 → (∀ L ∈ xs, 2 ≤ L) →
      let res := xs.foldl (fun (a : ℕ × ℕ) L => (a.1 * (L + 1), a.2 * (L - 1))) acc
      0 < res.2 ∧ (res.1 : ℚ) / (res.2 : ℚ) = ((acc.1 : ℚ) / (acc.2 : ℚ)) * (xs.map fLb).prod := by
    intro xs
    induction xs with
    | nil => intro acc hpos _; simp [hpos]
    | cons x rest ih =>
      intro acc hpos hge2
      have hx2 : 2 ≤ x := hge2 x (by simp)
      have hpos' : 0 < acc.2 * (x - 1) := Nat.mul_pos hpos (by omega)
      have hih := ih (acc.1 * (x + 1), acc.2 * (x - 1)) hpos' (fun y hy => hge2 y (by simp [hy]))
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      refine ⟨hih.1, ?_⟩
      rw [hih.2]
      unfold fLb
      have hden1 : (acc.2 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hden2 : (x : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx2
        linarith
      push_cast [Nat.cast_sub (by omega : 1 ≤ x)]
      field_simp
  have res := hfold Ls (1, 1) (by norm_num) hL
  simp only [Nat.cast_one, div_one, one_mul] at res
  exact res

/-! ### Helper to extract a sublist matching a count bound on `Prod.fst` -/

theorem exists_sublist_fst (pairs : List (ℕ × ℕ)) (f : ℕ → ℕ)
    (hf : ∀ x, f x ≤ (pairs.map Prod.fst).count x) :
    ∃ s : List (ℕ × ℕ), s.Sublist pairs ∧ ∀ x, (s.map Prod.fst).count x = f x := by
  induction pairs generalizing f with
  | nil =>
    refine ⟨[], List.Sublist.slnil, fun x => ?_⟩
    have := hf x; simp at this; simp [this]
  | cons p rest ih =>
    by_cases hfp : 0 < f p.1
    · let f' : ℕ → ℕ := fun x => if x = p.1 then f p.1 - 1 else f x
      have hf' : ∀ x, f' x ≤ (rest.map Prod.fst).count x := by
        intro x
        have hx := hf x
        simp only [List.map_cons, List.count_cons, beq_iff_eq] at hx
        simp only [f']
        by_cases hxp : x = p.1
        · subst hxp; simp at hx ⊢; omega
        · have hne : p.1 ≠ x := Ne.symm hxp
          simp [hxp, hne] at hx ⊢; omega
      obtain ⟨s, hs, hcnt⟩ := ih f' hf'
      refine ⟨p :: s, List.Sublist.cons_cons p hs, fun x => ?_⟩
      simp only [List.map_cons, List.count_cons, beq_iff_eq, hcnt x, f']
      by_cases hxp : x = p.1
      · subst hxp; simp; omega
      · have hne : p.1 ≠ x := Ne.symm hxp
        simp [hxp, hne]
    · have hf' : ∀ x, f x ≤ (rest.map Prod.fst).count x := by
        intro x
        have hx := hf x
        simp only [List.map_cons, List.count_cons, beq_iff_eq] at hx
        by_cases hxp : x = p.1
        · subst hxp; simp at hx; omega
        · have hne : p.1 ≠ x := Ne.symm hxp
          simp [hne] at hx; omega
      obtain ⟨s, hs, hcnt⟩ := ih f hf'
      exact ⟨s, List.Sublist.cons p hs, hcnt⟩

theorem list_prod_eq_of_prime_count {l : List ℕ} {m : ℕ} (hm : 0 < m)
    (hl : ∀ r ∈ l, r.Prime) (hc : ∀ r, l.count r = m.factorization r) :
    l.prod = m := by
  have h0_not : (0 : ℕ) ∉ l := fun h0 => absurd (hl 0 h0) Nat.not_prime_zero
  have hpos : 0 < l.prod := Nat.pos_of_ne_zero (List.prod_ne_zero h0_not)
  refine Nat.eq_of_factorization_eq (Nat.ne_of_gt hpos) (Nat.ne_of_gt hm) fun r => ?_
  rw [← hc r]
  clear hc hm hpos h0_not
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hl a (by simp)
    have hr : ∀ x ∈ rest, x.Prime := fun x hx => hl x (by simp [hx])
    rw [List.prod_cons, Nat.factorization_mul ha.ne_zero
      (List.prod_ne_zero fun h0 => absurd (hr 0 h0) Nat.not_prime_zero),
      Finsupp.add_apply, ih hr, ha.factorization, List.count_cons]
    simp only [Finsupp.single_apply, beq_iff_eq]
    by_cases har : a = r <;> simp [har] <;> omega

/-! ### Factorization helper for `2^a` -/

theorem factorization_two_pow_ne {a r : ℕ} (hr : r ≠ 2) : (2^a).factorization r = 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization (by norm_num : Nat.Prime 2),
    Finsupp.single_apply, if_neg (Ne.symm hr), smul_zero]

/-! ### Certificate checker & soundness -/

inductive Cert
  | H (idx : ℕ)
  | O
  | U (B : ℕ) (Ls : List ℕ)
  | B (p : ℕ) (s : List ℕ) (yes no : Cert)

def checkCert (ct : BST) (c : Cert) (num den : ℕ) (av t ex : List ℕ) : Bool :=
  match c with
  | .H idx =>
    match targetRows[idx]? with
    | none => false
    | some row => row.all (fun p => t.contains p)
  | .O => 2274129 * den ≤ 2097152 * num
  | .U B Ls =>
    if av.length != Ls.length then false
    else
      let pairs := av.zip Ls
      let Lcheck := (B ≤ 2^32) && pairs.all (fun (r, L) => 2 ≤ L && L ≤ 2^32 && L ≤ 2 * r * B - 1)
      let Dcheck := pairs.all (fun p1 => pairs.all (fun p2 => !(p1.1 == p2.1) || p1.2 == p2.2))
      let Scheck := checkSubsets ct ex t B pairs 1 (2^32)
      let (mn, md) := mersennePair ex t B
      let (tn, td) := tailPair Ls
      let Ucheck := (2^24 + 1) * 2097152 * (num * mn * tn) < 2^24 * 2274129 * (den * md * td)
      Lcheck && Dcheck && Scheck && Ucheck
  | .B p s yes no =>
    if p ≤ 31 || t.contains p || av.contains p then false
    else
      match removeAll av s with
      | none => false
      | some av' =>
        isOddPart (p + 1) s.prod 32 &&
        checkCert ct yes (num * (p + 1)) (den * p) (p :: av') (p :: t) ex &&
        checkCert ct no num den av t (p :: ex)

/-- Potential bound for the remaining primes `Y = X \ t.toFinset`. -/
theorem potential_bound {X : Finset ℕ} {ct : BST} {B : ℕ}
    {av Ls t ex : List ℕ}
    (hv : ct.valid = true)
    (hlen : av.length = Ls.length)
    (hB : B ≤ 2^32)
    (hLcheck : ∀ p ∈ av.zip Ls, 2 ≤ p.2 ∧ p.2 ≤ 2^32 ∧ p.2 ≤ 2 * p.1 * B - 1)
    (hDcheck : ∀ p1 ∈ av.zip Ls, ∀ p2 ∈ av.zip Ls, p1.1 = p2.1 → p1.2 = p2.2)
    (hScheck : checkSubsets ct ex t B (av.zip Ls) 1 (2^32) = true)
    (hXprime : ∀ p ∈ X, p.Prime ∧ 31 < p)
    (htsub : ∀ p ∈ t, p ∈ X)
    (hex : ∀ p ∈ ex, p ∉ X)
    (hav_prime : ∀ r ∈ av, r.Prime ∧ r ≠ 2)
    (hav_disj : ∀ r ∈ av, r ∉ X \ t.toFinset)
    (hval3 : ∑ q ∈ X \ t.toFinset, (q + 1).factorization 3 ≤ av.count 3)
    (hval : ∀ r, 3 < r → ∑ q ∈ X \ t.toFinset, (q + 1).factorization r ≤
      if r ∈ X \ t.toFinset then 1 else av.count r) :
    ∏ q ∈ X \ t.toFinset, ((q + 1 : ℚ) / (q : ℚ)) ≤
      (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
      (∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
        fLb mp) *
      (Ls.map fLb).prod := by
  set Y := X \ t.toFinset with hY_def
  set pairs := av.zip Ls with hpairs_def
  have hpairs_fst : pairs.map Prod.fst = av := by
    rw [hpairs_def, List.map_fst_zip (by omega)]
  have hpairs_snd : pairs.map Prod.snd = Ls := by
    rw [hpairs_def, List.map_snd_zip (by omega)]
  have hrpos : ∀ p ∈ pairs, 0 < p.1 := fun p hp => by
    have : p.1 ∈ av := by rw [← hpairs_fst]; exact List.mem_map_of_mem (f := Prod.fst) hp
    exact (hav_prime p.1 this).1.pos
  have hLbound : ∀ p ∈ pairs, p.2 ≤ 2^32 := fun p hp => (hLcheck p hp).2.1
  have hspec := fun s hs a ha =>
    checkSubsets_spec hv hScheck hB (by norm_num : 0 < 1) hrpos hLbound (le_refl (2^32)) s hs a ha
  -- Odd part decomposition for q ∈ Y
  have hodd_decomp : ∀ q ∈ Y, ∃ a m : ℕ, 1 ≤ a ∧ m % 2 = 1 ∧ 0 < m ∧ q + 1 = 2^a * m ∧
      (∀ r, r ≠ 2 → m.factorization r = (q + 1).factorization r) := by
    intro q hq
    have hqX : q ∈ X := (Finset.mem_sdiff.mp hq).1
    have ⟨hp, h31⟩ := hXprime q hqX
    set a := (q + 1).factorization 2
    set m := (q + 1) / 2^a
    have hpow_dvd : 2^a ∣ q + 1 := Nat.ordProj_dvd (q + 1) 2
    have hdecomp : q + 1 = 2^a * m := (Nat.mul_div_cancel' hpow_dvd).symm
    have hodd_q := hp.odd_of_ne_two (by omega)
    have h2_dvd : 2 ∣ q + 1 := by
      rcases hodd_q with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have ha_pos : 1 ≤ a :=
      (Nat.Prime.dvd_iff_one_le_factorization (by norm_num : Nat.Prime 2) (by omega)).mp h2_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hdecomp
    have hm_odd : m % 2 = 1 := by
      have hndvd : ¬ 2 ∣ m := by
        intro h2m
        have h2a1 : 2^(a + 1) ∣ q + 1 := by
          rw [hdecomp, pow_succ]
          exact Nat.mul_dvd_mul_left (2^a) h2m
        have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 2) (by omega : q + 1 ≠ 0)).mp h2a1
        omega
      omega
    refine ⟨a, m, ha_pos, hm_odd, hm_pos, hdecomp, fun r hr => ?_⟩
    rw [hdecomp, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      factorization_two_pow_ne hr, zero_add]
  -- Every prime factor of odd part m is either in av or in Y
  have hodd_supp : ∀ q ∈ Y, ∀ m : ℕ, m % 2 = 1 → 0 < m →
      (∀ r, r ≠ 2 → m.factorization r = (q + 1).factorization r) →
      ∀ r ∈ m.primeFactors, r ∈ av ∨ r ∈ Y := by
    intro q hq m hm_odd hm_pos hfac r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      have : 2 ∣ m := Nat.dvd_of_mem_primeFactors hr
      omega
    have hpos_val : 1 ≤ (q + 1).factorization r := by
      rw [← hfac r hr_ne2]
      exact (Nat.Prime.dvd_iff_one_le_factorization hr_prime (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hr)
    have hsum_pos : 1 ≤ ∑ q' ∈ Y, (q' + 1).factorization r :=
      le_trans hpos_val (Finset.single_le_sum (f := fun q' => (q' + 1).factorization r) (fun _ _ => Nat.zero_le _) hq)
    by_cases hr3 : r = 3
    · subst hr3; left; exact List.count_pos_iff.mp (by omega)
    · have hr_gt3 : 3 < r := by have := hr_prime.two_le; omega
      have hvr := hval r hr_gt3
      by_cases hrY : r ∈ Y
      · exact Or.inr hrY
      · left; simp only [hrY, ↓reduceIte] at hvr; exact List.count_pos_iff.mp (by omega)
  -- Step 1: every q ∈ Y satisfies B ≤ q (strong induction)
  have hY_ge_B : ∀ q ∈ Y, B ≤ q := by
    intro q hq
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_contra hlt
      push_neg at hlt
      obtain ⟨a, m, ha_pos, hm_odd, hm_pos, hdecomp, hfac⟩ := hodd_decomp q hq
      have hsub_av : ∀ r, m.factorization r ≤ av.count r := by
        intro r
        by_cases hrm : r ∈ m.primeFactors
        · have hr_prime := Nat.prime_of_mem_primeFactors hrm
          have hr_ne2 : r ≠ 2 := by
            rintro rfl
            have := Nat.dvd_of_mem_primeFactors hrm; omega
          have hr_le : r ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hrm)
          have hm_lt : m < q := by
            have : 2 * m ≤ q + 1 := by
              rw [hdecomp]
              exact Nat.mul_le_mul_right m (calc 2 = 2^1 := by norm_num
                _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha_pos)
            have hq31 := (hXprime q (Finset.mem_sdiff.mp hq).1).2
            omega
          rcases hodd_supp q hq m hm_odd hm_pos hfac r hrm with hrav | hrY
          · by_cases hr3 : r = 3
            · subst hr3
              rw [hfac 3 (by norm_num)]
              exact le_trans (Finset.single_le_sum (f := fun q' => (q' + 1).factorization 3) (fun _ _ => Nat.zero_le _) hq) hval3
            · have hr_gt3 : 3 < r := by have := hr_prime.two_le; omega
              have hvr := hval r hr_gt3
              have hnotY : r ∉ Y := hav_disj r hrav
              simp only [hnotY, ↓reduceIte] at hvr
              rw [hfac r hr_ne2]
              exact le_trans (Finset.single_le_sum (f := fun q' => (q' + 1).factorization r) (fun _ _ => Nat.zero_le _) hq) hvr
          · have := ih r (by omega) hrY; omega
        · have h0 : m.factorization r = 0 := by
            by_contra hne0
            have hpos : 0 < m.factorization r := Nat.pos_of_ne_zero hne0
            exact hrm (Nat.mem_primeFactors.mpr ⟨
              by by_contra hnp; exact hne0 (Nat.factorization_eq_zero_of_not_prime m hnp),
              Nat.dvd_of_mem_primeFactors (by
                rw [Nat.mem_primeFactors]
                exact ⟨by by_contra hnp; exact hne0 (Nat.factorization_eq_zero_of_not_prime m hnp),
                  (Nat.Prime.dvd_iff_one_le_factorization (by
                    by_contra hnp; exact hne0 (Nat.factorization_eq_zero_of_not_prime m hnp)) (by omega)).mpr hpos,
                  by omega⟩),
              by omega⟩)
          simp [h0]
      obtain ⟨s, hs, hscnt⟩ := exists_sublist_fst pairs (fun r => m.factorization r) (by
        intro r; rw [hpairs_fst]; exact hsub_av r)
      have hs_prime : ∀ r ∈ s.map Prod.fst, r.Prime := fun r hr => by
        have hmem : r ∈ av := by
          rw [← hpairs_fst]
          exact (hs.map Prod.fst).subset hr
        exact (hav_prime r hmem).1
      have hm_eq : (s.map Prod.fst).prod = m := list_prod_eq_of_prime_count hm_pos hs_prime hscnt
      have hq_eq : 2^a * (1 * (s.map Prod.fst).prod) - 1 = q := by rw [one_mul, hm_eq]; omega
      have hbound : q < (if 1 * (s.map Prod.fst).prod == 1 then B else max B (s.foldl (fun acc p => min acc p.2) (2^32))) := by
        split_ifs
        · exact hlt
        · exact lt_of_lt_of_le hlt (le_max_left _ _)
      have ⟨hp, h31⟩ := hXprime q (Finset.mem_sdiff.mp hq).1
      have hmem_ex_t := hspec s hs a ha_pos (by rw [hq_eq]; exact h31) (by rw [hq_eq]; exact hbound) (by rw [hq_eq]; exact hp)
      rw [hq_eq] at hmem_ex_t
      rcases hmem_ex_t with hqex | hqt
      · exact hex q hqex (Finset.mem_sdiff.mp hq).1
      · exact (Finset.mem_sdiff.mp hq).2 (List.mem_toFinset.mpr hqt)
  -- Step 2: weight function wL on tokens in av
  let wL : ℕ → ℕ := fun r =>
    match pairs.find? (fun p => p.1 == r) with
    | none => 2
    | some p => p.2
  have hwL_eq : ∀ p ∈ pairs, wL p.1 = p.2 := by
    intro p hp
    cases hf : pairs.find? (fun x => x.1 == p.1) with
    | none =>
      have := List.find?_eq_none.mp hf p hp
      simp at this
    | some p' =>
      have hp'_mem : p' ∈ pairs := List.mem_of_find?_eq_some hf
      have hp'_eq : p'.1 = p.1 := beq_iff_eq.mp (List.find?_some (p := fun (x : ℕ × ℕ) => x.1 == p.1) hf)
      have hval : (match (some p' : Option (ℕ × ℕ)) with | none => 2 | some x => x.2) = p'.2 := rfl
      simp only [wL, hf]
      exact hDcheck p' hp'_mem p hp hp'_eq
  have hwL_ge2 : ∀ r ∈ av, 2 ≤ wL r ∧ wL r ≤ 2 * r * B - 1 := by
    intro r hr
    have : r ∈ pairs.map Prod.fst := by rw [hpairs_fst]; exact hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    rw [hwL_eq p hp]
    exact ⟨(hLcheck p hp).1, (hLcheck p hp).2.2⟩
  have hLs_eq : (Ls.map fLb).prod = (av.map (fun r => fLb (wL r))).prod := by
    rw [← hpairs_snd, ← hpairs_fst, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => by simp [hwL_eq p hp]
  -- Rewrite (av.map (fun r => fLb (wL r))).prod as a Finset product over av.toFinset
  have hLs_finset : (Ls.map fLb).prod = ∏ r ∈ av.toFinset, (fLb (wL r)) ^ (av.count r) := by
    rw [hLs_eq]
    have hperm : ∀ l : List ℕ, (l.map (fun r => fLb (wL r))).prod =
        ∏ r ∈ l.toFinset, (fLb (wL r)) ^ (l.count r) := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
        by_cases ha : a ∈ rest.toFinset
        · have hmem : a ∈ rest.toFinset := ha
          rw [Finset.insert_eq_of_mem hmem]
          rw [← Finset.mul_prod_erase rest.toFinset _ hmem]
          rw [← Finset.mul_prod_erase rest.toFinset (fun r => fLb (wL r) ^ (a :: rest).count r) hmem]
          have hcnt : (a :: rest).count a = rest.count a + 1 := by simp [List.count_cons]
          rw [hcnt, pow_succ']
          rw [mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun r hr => by
            have hne : a ≠ r := (Finset.mem_erase.mp hr).1.symm
            simp [List.count_cons, hne]
        · rw [Finset.prod_insert ha]
          have hnot : a ∉ rest := fun h => ha (List.mem_toFinset.mpr h)
          have hcnt : (a :: rest).count a = 1 := by
            simp [List.count_cons, List.count_eq_zero.mpr hnot]
          rw [hcnt, pow_one]
          congr 1
          exact Finset.prod_congr rfl fun r hr => by
            have hne : a ≠ r := fun he => ha (he ▸ hr)
            simp [List.count_cons, hne]
    exact hperm av
  -- Step 3: split Y into Mersenne M and non-Mersenne N
  classical
  let M := Y.filter (fun q => ∃ a, q + 1 = 2^a)
  let N := Y.filter (fun q => ¬ ∃ a, q + 1 = 2^a)
  have hY_split : ∀ g : ℕ → ℚ, ∏ q ∈ Y, g q = (∏ q ∈ M, g q) * (∏ q ∈ N, g q) := by
    intro g
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun q h1 h2 => by
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)]
    congr 1; ext q; simp [M, N]; tauto
  -- Bound M
  have hM_bound : ∏ q ∈ M, fLb q ≤
      (((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
      ∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
        fLb mp := by
    refine prod_mersenne_le (fun q hq => ?_)
    have hq_f := Finset.mem_filter.mp hq
    have hqY := hq_f.1
    have hqX := (Finset.mem_sdiff.mp hqY).1
    have hqt : q ∉ t := fun ht' => (Finset.mem_sdiff.mp hqY).2 (List.mem_toFinset.mpr ht')
    have hqex : q ∉ ex := fun hx' => hex q hx' hqX
    have ⟨hp, h31⟩ := hXprime q hqX
    exact ⟨hp, h31, hY_ge_B q hqY, hqex, hqt, hq_f.2⟩
  -- For each q ∈ N, prove:
  -- fLb q ≤ (∏ r ∈ av.toFinset, (fLb (wL r)) ^ (q+1).factorization r) * (∏ u ∈ Y, (fTok u) ^ (q+1).factorization u)
  have hN_each : ∀ q ∈ N,
      fLb q ≤ (∏ r ∈ av.toFinset, (fLb (wL r)) ^ (q + 1).factorization r) *
              (∏ u ∈ Y, (fTok u) ^ (q + 1).factorization u) := by
    intro q hq
    have hq_f := Finset.mem_filter.mp hq
    have hqY := hq_f.1
    have hqX := (Finset.mem_sdiff.mp hqY).1
    have hq_nM := hq_f.2
    have hq31 := (hXprime q hqX).2
    obtain ⟨a, m, ha_pos, hm_odd, hm_pos, hdecomp, hfac⟩ := hodd_decomp q hqY
    have hm_gt1 : 1 < m := by
      by_contra h
      have : m = 1 := by omega
      exact hq_nM ⟨a, by rw [hdecomp, this, mul_one]⟩
    have hm_pf_ne : m.primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr hm_gt1
    have hA_nonneg : ∀ r ∈ av.toFinset, 1 ≤ (fLb (wL r)) ^ (q + 1).factorization r := fun r hr =>
      one_le_pow₀ (fLb_ge_one (hwL_ge2 r (List.mem_toFinset.mp hr)).1)
    have hB_nonneg : ∀ u ∈ Y, 1 ≤ (fTok u) ^ (q + 1).factorization u := fun u hu =>
      one_le_pow₀ (fTok_ge_one (by have := (hXprime u (Finset.mem_sdiff.mp hu).1).2; omega))
    have hA_prod_ge1 : 1 ≤ ∏ r ∈ av.toFinset, (fLb (wL r)) ^ (q + 1).factorization r :=
      Finset.one_le_prod hA_nonneg
    have hB_prod_ge1 : 1 ≤ ∏ u ∈ Y, (fTok u) ^ (q + 1).factorization u :=
      Finset.one_le_prod hB_nonneg
    by_cases hhasY : ∃ u ∈ m.primeFactors, u ∈ Y
    · -- Has a prime factor u ∈ Y (so u ≥ B)
      obtain ⟨u, hum, huY⟩ := hhasY
      have hu_prime := Nat.prime_of_mem_primeFactors hum
      have hu_ne2 : u ≠ 2 := by
        rintro rfl; have := Nat.dvd_of_mem_primeFactors hum; omega
      have hu_geB : B ≤ u := hY_ge_B u huY
      have huv_pos : 1 ≤ (q + 1).factorization u := by
        rw [← hfac u hu_ne2]
        exact (Nat.Prime.dvd_iff_one_le_factorization hu_prime (by omega)).mp
          (Nat.dvd_of_mem_primeFactors hum)
      by_cases hhasA : ∃ r ∈ m.primeFactors, r ∈ av
      · -- Case 3: both av factor r and Y factor u! So q ≥ 2*r*B - 1 ≥ wL r
        obtain ⟨r, hrm, hrav⟩ := hhasA
        have hr_prime := Nat.prime_of_mem_primeFactors hrm
        have hr_ne2 : r ≠ 2 := by
          rintro rfl; have := Nat.dvd_of_mem_primeFactors hrm; omega
        have hr_ne_u : r ≠ u := fun he => hav_disj r hrav (he ▸ huY)
        have hru_dvd : r * u ∣ m :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((Nat.coprime_primes hr_prime hu_prime).mpr hr_ne_u)
            (Nat.dvd_of_mem_primeFactors hrm) (Nat.dvd_of_mem_primeFactors hum)
        have hru_le : r * u ≤ m := Nat.le_of_dvd hm_pos hru_dvd
        have h2m : 2 * m ≤ q + 1 := by
          rw [hdecomp]; exact Nat.mul_le_mul_right m (calc 2 = 2^1 := by norm_num
            _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha_pos)
        have hq_ge : wL r ≤ q := by
          have hw := (hwL_ge2 r hrav).2
          have h1 : 2 * r * B = 2 * (r * B) := by ring
          have h2 : 2 * (r * B) ≤ 2 * (r * u) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hu_geB)
          have h3 : 2 * (r * u) ≤ 2 * m := Nat.mul_le_mul_left 2 hru_le
          omega
        have hrv_pos : 1 ≤ (q + 1).factorization r := by
          rw [← hfac r hr_ne2]
          exact (Nat.Prime.dvd_iff_one_le_factorization hr_prime (by omega)).mp
            (Nat.dvd_of_mem_primeFactors hrm)
        have hf_le_r : fLb (wL r) ≤ ∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r' := by
          have hmem : r ∈ av.toFinset := List.mem_toFinset.mpr hrav
          rw [← Finset.mul_prod_erase av.toFinset _ hmem]
          calc fLb (wL r) = fLb (wL r) ^ 1 := (pow_one _).symm
            _ ≤ fLb (wL r) ^ (q + 1).factorization r :=
              pow_le_pow_right₀ (fLb_ge_one (hwL_ge2 r hrav).1) hrv_pos
            _ ≤ fLb (wL r) ^ (q + 1).factorization r *
                ∏ r' ∈ av.toFinset.erase r, (fLb (wL r')) ^ (q + 1).factorization r' :=
              le_mul_of_one_le_right (pow_nonneg (le_of_lt (fLb_pos (hwL_ge2 r hrav).1)) _)
                (Finset.one_le_prod fun r' hr' => hA_nonneg r' (Finset.mem_of_mem_erase hr'))
        calc fLb q ≤ fLb (wL r) := fLb_anti (hwL_ge2 r hrav).1 hq_ge
          _ ≤ ∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r' := hf_le_r
          _ ≤ (∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r') *
              (∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u') :=
            le_mul_of_one_le_right (le_trans zero_le_one hA_prod_ge1) hB_prod_ge1
      · -- Case 2: ALL prime factors of m are in Y!
        push Not at hhasA
        have hallY : ∀ u' ∈ m.primeFactors, u' ∈ Y := fun u' hu' => by
          rcases hodd_supp q hqY m hm_odd hm_pos hfac u' hu' with h1 | h2
          · exact absurd h1 (hhasA u' hu')
          · exact h2
        have h2m : 2 * m ≤ q + 1 := by
          rw [hdecomp]; exact Nat.mul_le_mul_right m (calc 2 = 2^1 := by norm_num
            _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha_pos)
        -- m = ∏_{u' ∈ m.primeFactors} u' (since v_{u'}(q+1) ≤ 1 for all u' ∈ Y)
        have hm_sqfree : m = ∏ u' ∈ m.primeFactors, u' := by
          have := (Nat.factorization_prod_pow_eq_self hm_pos.ne').symm
          rw [Finsupp.prod] at this
          conv_lhs => rw [this]
          refine Finset.prod_congr rfl fun u' hu' => ?_
          have hu'_prime := Nat.prime_of_mem_primeFactors hu'
          have hu'_ne2 : u' ≠ 2 := by
            rintro rfl; have := Nat.dvd_of_mem_primeFactors hu'; omega
          have hu'_Y := hallY u' hu'
          have hu'_gt3 : 3 < u' := by have := (hXprime u' (Finset.mem_sdiff.mp hu'_Y).1).2; omega
          have hvu := hval u' hu'_gt3
          simp only [hu'_Y, ↓reduceIte] at hvu
          have hle1 : (q + 1).factorization u' ≤ 1 :=
            le_trans (Finset.single_le_sum (f := fun q' => (q' + 1).factorization u') (fun _ _ => Nat.zero_le _) hqY) hvu
          have hge1 : 1 ≤ m.factorization u' :=
            (Nat.Prime.dvd_iff_one_le_factorization hu'_prime hm_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors hu')
          rw [hfac u' hu'_ne2] at hge1 ⊢
          have heq1 : (q + 1).factorization u' = 1 := by omega
          rw [heq1, pow_one]
        have hf_m : fLb q ≤ ∏ u' ∈ m.primeFactors, fTok u' := by
          calc fLb q ≤ fTok m := fLb_le_fTok_of_two_mul_le (by omega) h2m
            _ = fTok (∏ u' ∈ m.primeFactors, u') := congrArg fTok hm_sqfree
            _ ≤ ∏ u' ∈ m.primeFactors, fTok u' :=
              fTok_finset_prod_le (fun u' hu' => (Nat.prime_of_mem_primeFactors hu').two_le) hm_pf_ne
        have hf_sub : ∏ u' ∈ m.primeFactors, fTok u' ≤ ∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u' := by
          calc ∏ u' ∈ m.primeFactors, fTok u'
              ≤ ∏ u' ∈ m.primeFactors, (fTok u') ^ (q + 1).factorization u' := by
                refine Finset.prod_le_prod (fun u' hu' => le_of_lt (fTok_pos (Nat.prime_of_mem_primeFactors hu').two_le)) ?_
                intro u' hu'
                have hu'_prime := Nat.prime_of_mem_primeFactors hu'
                have hu'_ne2 : u' ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hu'; omega
                have hge1 : 1 ≤ (q + 1).factorization u' := by
                  rw [← hfac u' hu'_ne2]
                  exact (Nat.Prime.dvd_iff_one_le_factorization hu'_prime hm_pos.ne').mp
                    (Nat.dvd_of_mem_primeFactors hu')
                calc fTok u' = fTok u' ^ 1 := (pow_one _).symm
                  _ ≤ fTok u' ^ (q + 1).factorization u' :=
                    pow_le_pow_right₀ (fTok_ge_one hu'_prime.two_le) hge1
            _ ≤ ∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u' := by
              have hsub' : m.primeFactors ⊆ Y := fun u' hu' => hallY u' hu'
              rw [← Finset.prod_sdiff hsub']
              have h1 : 1 ≤ ∏ u' ∈ Y \ m.primeFactors, (fTok u') ^ (q + 1).factorization u' :=
                Finset.one_le_prod fun u' hu' => hB_nonneg u' (Finset.mem_sdiff.mp hu').1
              have h2 : 0 ≤ ∏ u' ∈ m.primeFactors, (fTok u') ^ (q + 1).factorization u' :=
                Finset.prod_nonneg fun u' hu' => le_trans zero_le_one (hB_nonneg u' (hsub' hu'))
              calc ∏ u' ∈ m.primeFactors, (fTok u') ^ (q + 1).factorization u'
                  = 1 * ∏ u' ∈ m.primeFactors, (fTok u') ^ (q + 1).factorization u' := (one_mul _).symm
                _ ≤ (∏ u' ∈ Y \ m.primeFactors, (fTok u') ^ (q + 1).factorization u') *
                    ∏ u' ∈ m.primeFactors, (fTok u') ^ (q + 1).factorization u' :=
                  mul_le_mul_of_nonneg_right h1 h2
        calc fLb q ≤ ∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u' := le_trans hf_m hf_sub
          _ ≤ (∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r') *
              (∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u') :=
            le_mul_of_one_le_left (le_trans zero_le_one hB_prod_ge1) hA_prod_ge1
    · -- Case 4: ALL prime factors of m are in av!
      push Not at hhasY
      have hsub_av : ∀ r, m.factorization r ≤ av.count r := by
        intro r
        by_cases hrm : r ∈ m.primeFactors
        · have hr_prime := Nat.prime_of_mem_primeFactors hrm
          have hr_ne2 : r ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hrm; omega
          have hnotY : r ∉ Y := hhasY r hrm
          have hrav : r ∈ av := by
            rcases hodd_supp q hqY m hm_odd hm_pos hfac r hrm with h1 | h2
            · exact h1
            · exact absurd h2 hnotY
          by_cases hr3 : r = 3
          · subst hr3
            rw [hfac 3 (by norm_num)]
            exact le_trans (Finset.single_le_sum (f := fun q' => (q' + 1).factorization 3) (fun _ _ => Nat.zero_le _) hqY) hval3
          · have hr_gt3 : 3 < r := by have := hr_prime.two_le; omega
            have hvr := hval r hr_gt3
            simp only [hnotY, ↓reduceIte] at hvr
            rw [hfac r hr_ne2]
            exact le_trans (Finset.single_le_sum (f := fun q' => (q' + 1).factorization r) (fun _ _ => Nat.zero_le _) hqY) hvr
        · have h0 : m.factorization r = 0 := by
            by_contra hne0
            have hpos : 0 < m.factorization r := Nat.pos_of_ne_zero hne0
            have hrp : r.Prime := by
              by_contra hnp; exact hne0 (Nat.factorization_eq_zero_of_not_prime m hnp)
            exact hrm (Nat.mem_primeFactors.mpr ⟨hrp,
              (Nat.Prime.dvd_iff_one_le_factorization hrp hm_pos.ne').mpr hpos, hm_pos.ne'⟩)
          simp [h0]
      obtain ⟨s, hs, hscnt⟩ := exists_sublist_fst pairs (fun r => m.factorization r) (by
        intro r; rw [hpairs_fst]; exact hsub_av r)
      have hs_prime : ∀ r ∈ s.map Prod.fst, r.Prime := fun r hr => by
        have hmem : r ∈ av := by
          rw [← hpairs_fst]
          exact (hs.map Prod.fst).subset hr
        exact (hav_prime r hmem).1
      have hm_eq : (s.map Prod.fst).prod = m := list_prod_eq_of_prime_count hm_pos hs_prime hscnt
      have hs_ne : s ≠ [] := by
        intro he; rw [he] at hm_eq; simp at hm_eq; omega
      -- Find p* ∈ s minimizing p*.2!
      have hmin_exists : ∃ p ∈ s, s.foldl (fun acc x => min acc x.2) (2^32) = p.2 := by
        have hfold_min : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
            (∀ x ∈ xs, x.2 ≤ init) → xs ≠ [] →
            ∃ p ∈ xs, xs.foldl (fun acc x => min acc x.2) init = p.2 := by
          intro xs
          induction xs with
          | nil => intro _ _ hne; exact absurd rfl hne
          | cons x rest ih =>
            intro init hle _
            simp only [List.foldl_cons]
            rw [min_eq_right (hle x (by simp))]
            by_cases hr : rest = []
            · subst hr; exact ⟨x, by simp, rfl⟩
            · have hfold_eq : ∀ (ys : List (ℕ × ℕ)) (a : ℕ),
                  ys.foldl (fun acc y => min acc y.2) a = a ∨
                  ∃ p ∈ ys, ys.foldl (fun acc y => min acc y.2) a = p.2 := by
                intro ys
                induction ys with
                | nil => intro a; left; rfl
                | cons y ys' ihy =>
                  intro a; simp only [List.foldl_cons]
                  rcases ihy (min a y.2) with h1 | ⟨p, hp, h2⟩
                  · by_cases hay : a ≤ y.2
                    · left; rw [h1, min_eq_left hay]
                    · right; exact ⟨y, by simp, by rw [h1, min_eq_right (le_of_not_ge hay)]⟩
                  · right; exact ⟨p, by simp [hp], h2⟩
              rcases hfold_eq rest x.2 with h1 | ⟨p, hp, h2⟩
              · exact ⟨x, by simp, h1⟩
              · exact ⟨p, by simp [hp], h2⟩
        exact hfold_min s (2^32) (fun x hx => (hLcheck x (hs.subset hx)).2.1) hs_ne
      obtain ⟨p, hp_s, hmin_eq⟩ := hmin_exists
      have hp_pairs : p ∈ pairs := hs.subset hp_s
      have hp_fst_av : p.1 ∈ av := by rw [← hpairs_fst]; exact List.mem_map_of_mem (f := Prod.fst) hp_pairs
      have hp_ne2 : p.1 ≠ 2 := (hav_prime p.1 hp_fst_av).2
      have hcnt_pos : 1 ≤ m.factorization p.1 := by
        rw [← hscnt p.1]
        exact List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp_s)
      have hq_ge_L : p.2 ≤ q := by
        by_contra hlt
        push Not at hlt
        have hq_eq : 2^a * (1 * (s.map Prod.fst).prod) - 1 = q := by rw [one_mul, hm_eq]; omega
        have hbound : q < (if 1 * (s.map Prod.fst).prod == 1 then B else max B (s.foldl (fun acc x => min acc x.2) (2^32))) := by
          have hm1 : ¬ (1 * (s.map Prod.fst).prod == 1) = true := by
            rw [one_mul, hm_eq, beq_iff_eq]; omega
          simp only [hm1, Bool.false_eq_true, ↓reduceIte, hmin_eq]
          exact lt_of_lt_of_le hlt (le_max_right _ _)
        have ⟨hqp, hq31'⟩ := hXprime q hqX
        have hmem_ex_t := hspec s hs a ha_pos (by rw [hq_eq]; exact hq31') (by rw [hq_eq]; exact hbound) (by rw [hq_eq]; exact hqp)
        rw [hq_eq] at hmem_ex_t
        rcases hmem_ex_t with hqex | hqt
        · exact hex q hqex hqX
        · exact (Finset.mem_sdiff.mp hqY).2 (List.mem_toFinset.mpr hqt)
      have hwL_p : wL p.1 = p.2 := hwL_eq p hp_pairs
      have hf_le_r : fLb (wL p.1) ≤ ∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r' := by
        have hmem : p.1 ∈ av.toFinset := List.mem_toFinset.mpr hp_fst_av
        rw [← Finset.mul_prod_erase av.toFinset _ hmem]
        have hv_pos : 1 ≤ (q + 1).factorization p.1 := by rwa [← hfac p.1 hp_ne2]
        calc fLb (wL p.1) = fLb (wL p.1) ^ 1 := (pow_one _).symm
          _ ≤ fLb (wL p.1) ^ (q + 1).factorization p.1 :=
            pow_le_pow_right₀ (fLb_ge_one (hwL_ge2 p.1 hp_fst_av).1) hv_pos
          _ ≤ fLb (wL p.1) ^ (q + 1).factorization p.1 *
              ∏ r' ∈ av.toFinset.erase p.1, (fLb (wL r')) ^ (q + 1).factorization r' :=
            le_mul_of_one_le_right (pow_nonneg (le_of_lt (fLb_pos (hwL_ge2 p.1 hp_fst_av).1)) _)
              (Finset.one_le_prod fun r' hr' => hA_nonneg r' (Finset.mem_of_mem_erase hr'))
      calc fLb q ≤ fLb (wL p.1) := by rw [hwL_p]; exact fLb_anti (hLcheck p hp_pairs).1 hq_ge_L
        _ ≤ ∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r' := hf_le_r
        _ ≤ (∏ r' ∈ av.toFinset, (fLb (wL r')) ^ (q + 1).factorization r') *
            (∏ u' ∈ Y, (fTok u') ^ (q + 1).factorization u') :=
          le_mul_of_one_le_right (le_trans zero_le_one hA_prod_ge1) hB_prod_ge1
  -- Step 4: multiply hN_each over N, combine with hM_bound, and cancel ∏_{u ∈ Y} fTok u!
  have hN_prod : ∏ q ∈ N, fLb q ≤
      (∏ r ∈ av.toFinset, (fLb (wL r)) ^ (av.count r)) * (∏ u ∈ Y, fTok u) := by
    calc ∏ q ∈ N, fLb q
        ≤ ∏ q ∈ N, ((∏ r ∈ av.toFinset, (fLb (wL r)) ^ (q + 1).factorization r) *
                    (∏ u ∈ Y, (fTok u) ^ (q + 1).factorization u)) :=
          Finset.prod_le_prod (fun q hq => le_of_lt (fLb_pos (by
            have := (hXprime q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).2; omega)))
            hN_each
      _ = (∏ r ∈ av.toFinset, (fLb (wL r)) ^ (∑ q ∈ N, (q + 1).factorization r)) *
          (∏ u ∈ Y, (fTok u) ^ (∑ q ∈ N, (q + 1).factorization u)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_comm, Finset.prod_comm (s := N) (t := Y)]
          congr 1
          · rw [Finset.prod_congr rfl fun r _ => Finset.prod_pow_eq_pow_sum N _ _]
          · rw [Finset.prod_congr rfl fun u _ => Finset.prod_pow_eq_pow_sum N _ _]
      _ ≤ (∏ r ∈ av.toFinset, (fLb (wL r)) ^ (av.count r)) * (∏ u ∈ Y, fTok u) := by
          have hsub_N : N ⊆ Y := Finset.filter_subset _ Y
          have h1 : ∏ r ∈ av.toFinset, (fLb (wL r)) ^ (∑ q ∈ N, (q + 1).factorization r) ≤
              ∏ r ∈ av.toFinset, (fLb (wL r)) ^ (av.count r) := by
            refine Finset.prod_le_prod (fun r hr => pow_nonneg (le_of_lt (fLb_pos (hwL_ge2 r (List.mem_toFinset.mp hr)).1)) _) ?_
            intro r hr
            have hrav := List.mem_toFinset.mp hr
            refine pow_le_pow_right₀ (fLb_ge_one (hwL_ge2 r hrav).1) ?_
            have hsum_le : ∑ q ∈ N, (q + 1).factorization r ≤ ∑ q ∈ Y, (q + 1).factorization r :=
              Finset.sum_le_sum_of_subset hsub_N
            by_cases hr3 : r = 3
            · subst hr3; exact le_trans hsum_le hval3
            · have hr_gt3 : 3 < r := by
                have := (hav_prime r hrav).1.two_le; have := (hav_prime r hrav).2; omega
              have hvr := hval r hr_gt3
              simp only [hav_disj r hrav, ↓reduceIte] at hvr
              exact le_trans hsum_le hvr
          have h2 : ∏ u ∈ Y, (fTok u) ^ (∑ q ∈ N, (q + 1).factorization u) ≤ ∏ u ∈ Y, fTok u := by
            refine Finset.prod_le_prod (fun u hu => pow_nonneg (le_of_lt (fTok_pos (by
              have := (hXprime u (Finset.mem_sdiff.mp hu).1).2; omega))) _) ?_
            intro u hu
            have hu_gt3 : 3 < u := by have := (hXprime u (Finset.mem_sdiff.mp hu).1).2; omega
            have hvu := hval u hu_gt3
            simp only [hu, ↓reduceIte] at hvu
            have hsum_le : ∑ q ∈ N, (q + 1).factorization u ≤ 1 :=
              le_trans (Finset.sum_le_sum_of_subset hsub_N) hvu
            calc fTok u ^ (∑ q ∈ N, (q + 1).factorization u)
                ≤ fTok u ^ 1 := pow_le_pow_right₀ (fTok_ge_one (by omega)) hsum_le
              _ = fTok u := pow_one _
          exact mul_le_mul h1 h2
            (Finset.prod_nonneg fun u hu => pow_nonneg (le_of_lt (fTok_pos (by
              have := (hXprime u (Finset.mem_sdiff.mp hu).1).2; omega))) _)
            (Finset.prod_nonneg fun r hr => pow_nonneg (le_of_lt (fLb_pos (hwL_ge2 r (List.mem_toFinset.mp hr)).1)) _)
  -- Step 5: cancel ∏_{u ∈ Y} fTok u > 0
  have hY_tok_pos : 0 < ∏ u ∈ Y, fTok u :=
    Finset.prod_pos fun u hu => fTok_pos (by
      have := (hXprime u (Finset.mem_sdiff.mp hu).1).2; omega)
  have hlhs_eq : (∏ q ∈ Y, ((q + 1 : ℚ) / (q : ℚ))) * (∏ u ∈ Y, fTok u) =
      (∏ q ∈ M, fLb q) * (∏ q ∈ N, fLb q) := by
    rw [← Finset.prod_mul_distrib, ← hY_split]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq31 := (hXprime q (Finset.mem_sdiff.mp hq).1).2
    unfold fTok fLb
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq1 : (q : ℚ) - 1 ≠ 0 := by
      have : (31 : ℚ) < (q : ℚ) := by exact_mod_cast hq31
      linarith
    field_simp
  have hcomb : (∏ q ∈ Y, ((q + 1 : ℚ) / (q : ℚ))) * (∏ u ∈ Y, fTok u) ≤
      ((((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
      (∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
        fLb mp) *
      (Ls.map fLb).prod) * (∏ u ∈ Y, fTok u) := by
    rw [hlhs_eq, hLs_finset]
    have h := mul_le_mul hM_bound hN_prod
      (Finset.prod_nonneg fun q hq => le_of_lt (fLb_pos (by
        have := (hXprime q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).2; omega)))
      (mul_nonneg (by norm_num) (Finset.prod_nonneg fun mp hmp => by
        apply le_of_lt; apply fLb_pos
        have : mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ) := (Finset.mem_filter.mp hmp).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> norm_num))
    linarith
  exact le_of_mul_le_mul_right hcomb hY_tok_pos

theorem cert_sound {X : Finset ℕ} {ct : BST}
    (hv : ct.valid = true)
    (hXprime : ∀ p ∈ X, p.Prime ∧ 31 < p)
    (h3 : ∑ p ∈ X, (p + 1).factorization 3 ≤ 2)
    (hord : ∀ r, 3 < r → ∑ p ∈ X, (p + 1).factorization r ≤
      if r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) then 1 else 0)
    (hS : 2097152 * ∏ p ∈ X, (p + 1) < 2274129 * ∏ p ∈ X, p)
    (hgap : 2^128 * (2274129 * ∏ p ∈ X, p) ≤ (2^128 + 1) * (2097152 * ∏ p ∈ X, (p + 1)))
    (c : Cert) (num den : ℕ) (av t ex : List ℕ)
    (hc : checkCert ct c num den av t ex = true)
    (hnum : num = ∏ p ∈ t.toFinset, (p + 1))
    (hden : den = ∏ p ∈ t.toFinset, p)
    (htnd : t.Nodup)
    (htsub : ∀ p ∈ t, p ∈ X)
    (hex : ∀ p ∈ ex, p ∉ X)
    (hav_prime : ∀ r ∈ av, r.Prime ∧ r ≠ 2)
    (hav_disj : ∀ r ∈ av, r ∉ X \ t.toFinset)
    (hval3 : ∑ q ∈ X \ t.toFinset, (q + 1).factorization 3 ≤ av.count 3)
    (hval : ∀ r, 3 < r → ∑ q ∈ X \ t.toFinset, (q + 1).factorization r ≤
      if r ∈ X \ t.toFinset then 1 else av.count r) :
    ∃ row ∈ targetRows, ∀ p ∈ row, p ∈ X := by
  induction c generalizing num den av t ex with
  | H idx =>
    simp only [checkCert] at hc
    cases hrow : targetRows[idx]? with
    | none => simp [hrow] at hc
    | some row =>
      simp only [hrow, List.all_eq_true, List.contains_iff_mem] at hc
      exact ⟨row, List.mem_of_getElem? hrow, fun p hp => htsub p (hc p hp)⟩
  | O =>
    simp only [checkCert, decide_eq_true_eq] at hc
    exfalso
    have hsplit_p : ∏ p ∈ X, (p + 1) = num * ∏ q ∈ X \ t.toFinset, (q + 1) := by
      rw [hnum, ← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · intro hp; by_cases ht : p ∈ t <;> tauto
      · rintro (ht | ⟨hp, _⟩); exact htsub p ht; exact hp
    have hsplit_d : ∏ p ∈ X, p = den * ∏ q ∈ X \ t.toFinset, q := by
      rw [hden, ← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · intro hp; by_cases ht : p ∈ t <;> tauto
      · rintro (ht | ⟨hp, _⟩); exact htsub p ht; exact hp
    have hle_prod : ∏ q ∈ X \ t.toFinset, q ≤ ∏ q ∈ X \ t.toFinset, (q + 1) :=
      Finset.prod_le_prod' fun q _ => Nat.le_succ q
    have hpos_prod : 0 < ∏ q ∈ X \ t.toFinset, q :=
      Finset.prod_pos fun q hq => (hXprime q (Finset.mem_sdiff.mp hq).1).1.pos
    rw [hsplit_p, hsplit_d] at hS
    have hmul : 2274129 * (den * ∏ q ∈ X \ t.toFinset, q) ≤
        2097152 * (num * ∏ q ∈ X \ t.toFinset, (q + 1)) := by
      calc 2274129 * (den * ∏ q ∈ X \ t.toFinset, q)
          = (2274129 * den) * ∏ q ∈ X \ t.toFinset, q := by ring
        _ ≤ (2097152 * num) * ∏ q ∈ X \ t.toFinset, (q + 1) :=
          Nat.mul_le_mul hc hle_prod
        _ = 2097152 * (num * ∏ q ∈ X \ t.toFinset, (q + 1)) := by ring
    omega
  | U B Ls =>
    simp only [checkCert] at hc
    by_cases hlen : (av.length != Ls.length) = true
    · simp [hlen] at hc
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hc
      have hlen' : av.length = Ls.length := by
        simpa [bne_iff_ne] using hlen
      have hB : B ≤ 2^32 := hc.1.1.1.1
      have hLcheck : ∀ p ∈ av.zip Ls, 2 ≤ p.2 ∧ p.2 ≤ 2^32 ∧ p.2 ≤ 2 * p.1 * B - 1 := by
        intro p hp
        have := hc.1.1.1.2 p hp
        exact ⟨this.1.1, this.1.2, this.2⟩
      have hDcheck : ∀ p1 ∈ av.zip Ls, ∀ p2 ∈ av.zip Ls, p1.1 = p2.1 → p1.2 = p2.2 := by
        intro p1 hp1 p2 hp2 heq
        rcases hc.1.1.2 p1 hp1 p2 hp2 with hne | h2
        · exact absurd heq hne
        · exact h2
      have hScheck := hc.1.2
      have hUcheck := hc.2
      have hpot := potential_bound hv hlen' hB hLcheck hDcheck hScheck hXprime htsub hex
        hav_prime hav_disj hval3 hval
      have hL2 : ∀ L ∈ Ls, 2 ≤ L := fun L hL => by
        have hmem : L ∈ (av.zip Ls).map Prod.snd := by
          rw [List.map_snd_zip (by omega)]; exact hL
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        exact (hLcheck p hp).1
      obtain ⟨hmd_pos, hmn_eq⟩ := mersennePair_cast ex t B
      obtain ⟨htd_pos, htn_eq⟩ := tailPair_cast Ls hL2
      have hprod_split_p : ∏ p ∈ X, (p + 1) = num * ∏ q ∈ X \ t.toFinset, (q + 1) := by
        rw [hnum, ← Finset.prod_union (Finset.disjoint_sdiff)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · intro hp; by_cases ht : p ∈ t <;> tauto
        · rintro (ht | ⟨hp, _⟩); exact htsub p ht; exact hp
      have hprod_split_d : ∏ p ∈ X, p = den * ∏ q ∈ X \ t.toFinset, q := by
        rw [hden, ← Finset.prod_union (Finset.disjoint_sdiff)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · intro hp; by_cases ht : p ∈ t <;> tauto
        · rintro (ht | ⟨hp, _⟩); exact htsub p ht; exact hp
      have hden_pos : 0 < den := by
        rw [hden]; exact Finset.prod_pos fun p hp => (hXprime p (htsub p (List.mem_toFinset.mp hp))).1.pos
      have hYd_pos : 0 < ∏ q ∈ X \ t.toFinset, q :=
        Finset.prod_pos fun q hq => (hXprime q (Finset.mem_sdiff.mp hq).1).1.pos
      have hgap24 : 2^24 * (2274129 * ∏ p ∈ X, p) ≤ (2^24 + 1) * (2097152 * ∏ p ∈ X, (p + 1)) := by
        have h1 : 2^24 ≤ 2^128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        nlinarith
      have hrat_low : (2^24 : ℚ) * 2274129 / ((2^24 + 1 : ℚ) * 2097152) ≤
          ((num : ℚ) / (den : ℚ)) * ∏ q ∈ X \ t.toFinset, ((q + 1 : ℚ) / (q : ℚ)) := by
        rw [Finset.prod_div_distrib]
        have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
        have hYd_q : (0 : ℚ) < ((∏ q ∈ X \ t.toFinset, q : ℕ) : ℚ) := by exact_mod_cast hYd_pos
        have hcast_num : ∏ x ∈ X \ t.toFinset, ((x : ℚ) + 1) = ((∏ q ∈ X \ t.toFinset, (q + 1) : ℕ) : ℚ) := by
          push_cast; rfl
        have hcast_den : ∏ x ∈ X \ t.toFinset, (x : ℚ) = ((∏ q ∈ X \ t.toFinset, q : ℕ) : ℚ) := by
          push_cast; rfl
        rw [hcast_num, hcast_den, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (mul_pos hden_q hYd_q)]
        have hgap_q : ((2^24 * (2274129 * ∏ p ∈ X, p) : ℕ) : ℚ) ≤
            (((2^24 + 1) * (2097152 * ∏ p ∈ X, (p + 1)) : ℕ) : ℚ) := by exact_mod_cast hgap24
        rw [hprod_split_d, hprod_split_p] at hgap_q
        push_cast at hgap_q ⊢
        linarith
      have hrat_hi : ((num : ℚ) / (den : ℚ)) * ∏ q ∈ X \ t.toFinset, ((q + 1 : ℚ) / (q : ℚ)) <
          (2^24 : ℚ) * 2274129 / ((2^24 + 1 : ℚ) * 2097152) := by
        have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
        have hnum_nn : (0 : ℚ) ≤ (num : ℚ) := Nat.cast_nonneg _
        calc ((num : ℚ) / (den : ℚ)) * ∏ q ∈ X \ t.toFinset, ((q + 1 : ℚ) / (q : ℚ))
            ≤ ((num : ℚ) / (den : ℚ)) *
                ((((2^22 : ℕ) - 1 : ℚ) / ((2^22 : ℕ) - 3 : ℚ)) *
                (∏ mp ∈ ({127, 8191, 131071, 524287} : Finset ℕ).filter (fun mp => B ≤ mp ∧ mp ∉ ex ∧ mp ∉ t),
                  fLb mp) *
                (Ls.map fLb).prod) :=
              mul_le_mul_of_nonneg_left hpot (div_nonneg hnum_nn (le_of_lt hden_q))
          _ = ((num : ℚ) / (den : ℚ)) *
                (((mersennePair ex t B).1 : ℚ) / ((mersennePair ex t B).2 : ℚ) *
                (((tailPair Ls).1 : ℚ) / ((tailPair Ls).2 : ℚ))) := by
              congr 1
              exact congrArg₂ (· * ·) hmn_eq.symm htn_eq.symm
          _ < (2^24 : ℚ) * 2274129 / ((2^24 + 1 : ℚ) * 2097152) := by
              have hmd_q : (0 : ℚ) < ((mersennePair ex t B).2 : ℚ) := by exact_mod_cast hmd_pos
              have htd_q : (0 : ℚ) < ((tailPair Ls).2 : ℚ) := by exact_mod_cast htd_pos
              rw [div_mul_div_comm, div_mul_div_comm,
                div_lt_div_iff₀ (mul_pos hden_q (mul_pos hmd_q htd_q)) (by norm_num)]
              have hU_q : (((2^24 + 1) * 2097152 * (num * (mersennePair ex t B).1 * (tailPair Ls).1) : ℕ) : ℚ) <
                  (((2^24 * 2274129 * (den * (mersennePair ex t B).2 * (tailPair Ls).2) : ℕ) : ℚ)) := by
                exact_mod_cast hUcheck
              push_cast at hU_q ⊢
              linarith
      linarith
  | B p s yes no ihyes ihno =>
    simp only [checkCert] at hc
    by_cases hbad : (decide (p ≤ 31) || t.contains p || av.contains p) = true
    · simp only [hbad, ↓reduceIte] at hc; exact absurd hc (by simp)
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_or] at hbad
      cases hrm : removeAll av s with
      | none => simp [hrm] at hc
      | some av' =>
        simp only [hrm, Bool.and_eq_true] at hc
        by_cases hpX : p ∈ X
        · have hp_not_t : p ∉ t := hbad.1.2
          have hp_prime : p.Prime := (hXprime p hpX).1
          obtain ⟨a, ha_eq, _⟩ := isOddPart_spec hc.1.1
          have hfac_p : ∀ r, r ≠ 2 → (p + 1).factorization r = s.count r := by
            intro r hr
            have hs_prime : ∀ x ∈ s, x.Prime := fun x hx => (hav_prime x (removeAll_sub_mem hrm hx)).1
            have h0_not : (0 : ℕ) ∉ s := fun h0 => absurd (hs_prime 0 h0) Nat.not_prime_zero
            rw [ha_eq, Nat.factorization_mul (by positivity) (List.prod_ne_zero h0_not),
              Finsupp.add_apply, factorization_two_pow_ne hr, zero_add]
            have hlist : ∀ (l : List ℕ), (∀ x ∈ l, x.Prime) → l.prod.factorization r = l.count r := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ihs =>
                have hx := hl x (by simp)
                have hxs : ∀ y ∈ xs, y.Prime := fun y hy => hl y (by simp [hy])
                have h0_xs : (0 : ℕ) ∉ xs := fun h0 => absurd (hxs 0 h0) Nat.not_prime_zero
                rw [List.prod_cons, Nat.factorization_mul hx.ne_zero (List.prod_ne_zero h0_xs),
                  Finsupp.add_apply, ihs hxs, hx.factorization, List.count_cons]
                simp only [Finsupp.single_apply, beq_iff_eq]
                by_cases hxr : x = r <;> simp [hxr] <;> omega
            exact hlist s hs_prime
          have hY_eq : X \ (p :: t).toFinset = (X \ t.toFinset).erase p := by
            ext q; simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert,
              Finset.mem_erase]; tauto
          have hpY : p ∈ X \ t.toFinset := Finset.mem_sdiff.mpr ⟨hpX, by simpa using hp_not_t⟩
          refine ihyes (num * (p + 1)) (den * p) (p :: av') (p :: t) ex hc.1.2 ?_ ?_ ?_ ?_ hex ?_ ?_ ?_ ?_
          · rw [hnum, List.toFinset_cons, Finset.prod_insert (by simpa using hp_not_t), mul_comm]
          · rw [hden, List.toFinset_cons, Finset.prod_insert (by simpa using hp_not_t), mul_comm]
          · exact List.nodup_cons.mpr ⟨hp_not_t, htnd⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hqt
            · exact hpX
            · exact htsub q hqt
          · intro r hr; rcases List.mem_cons.mp hr with rfl | hrav'
            · exact ⟨hp_prime, by omega⟩
            · exact hav_prime r (removeAll_mem hrm hrav')
          · intro r hr; rw [hY_eq]
            rcases List.mem_cons.mp hr with rfl | hrav'
            · simp
            · intro hmem
              exact hav_disj r (removeAll_mem hrm hrav') (Finset.mem_of_mem_erase hmem)
          · rw [hY_eq]
            have hsum_split := Finset.add_sum_erase (X \ t.toFinset) (fun q => (q + 1).factorization 3) hpY
            have h3p : (p + 1).factorization 3 = s.count 3 := hfac_p 3 (by norm_num)
            have hcnt := removeAll_count hrm 3
            have hp_ne3 : p ≠ 3 := by omega
            simp only [List.count_cons, beq_iff_eq, hp_ne3, ↓reduceIte]
            omega
          · intro r hr3
            rw [hY_eq]
            have hvr := hval r hr3
            have hsum_split := Finset.add_sum_erase (X \ t.toFinset) (fun q => (q + 1).factorization r) hpY
            have hcnt := removeAll_count hrm r
            by_cases hrp : r = p
            · subst hrp
              simp only [Finset.notMem_erase, ↓reduceIte, List.count_cons, beq_self_eq_true]
              simp only [hpY, ↓reduceIte] at hvr
              omega
            · have hp_ner : p ≠ r := Ne.symm hrp
              simp only [Finset.mem_erase, hrp, ne_eq, not_false_eq_true, true_and,
                List.count_cons, beq_iff_eq, hp_ner, ↓reduceIte]
              by_cases hrY : r ∈ X \ t.toFinset
              · simp only [hrY, ↓reduceIte] at hvr ⊢; omega
              · simp only [hrY, ↓reduceIte] at hvr ⊢
                have hr_eq := hfac_p r (by omega)
                omega
        · exact ihno num den av t (p :: ex) hc.2 hnum hden htnd htsub
            (fun q hq => by rcases List.mem_cons.mp hq with rfl | hqx; exact hpX; exact hex q hqx)
            hav_prime hav_disj hval3 hval

def compTree : BST := (.N 14175 3 (.N 1807 13 (.N 603 3 (.N 295 5 (.N 155 5 (.N 93 3 (.N 75 3 (.N 63 3 (.N 51 3 (.N 35 5 .E .E) .E) (.N 65 5 .E .E)) (.N 85 5 (.N 77 7 .E .E) (.N 87 3 .E .E))) (.N 141 3 (.N 121 11 (.N 95 5 .E .E) (.N 123 3 .E .E)) (.N 145 5 (.N 143 11 .E .E) (.N 147 3 .E .E)))) (.N 243 3 (.N 205 5 (.N 185 5 (.N 175 5 (.N 171 3 .E .E) .E) (.N 187 11 .E .E)) (.N 221 13 (.N 207 3 .E .E) (.N 225 3 .E .E))) (.N 261 3 (.N 253 11 (.N 247 13 .E .E) (.N 255 3 .E .E)) (.N 287 7 (.N 285 3 .E .E) (.N 291 3 .E .E))))) (.N 455 5 (.N 381 3 (.N 351 3 (.N 341 11 (.N 303 3 (.N 301 7 .E .E) .E) (.N 343 7 .E .E)) (.N 371 7 (.N 365 5 .E .E) (.N 375 3 .E .E))) (.N 415 5 (.N 395 5 (.N 393 3 .E .E) (.N 411 3 .E .E)) (.N 451 11 (.N 437 19 .E .E) (.N 453 3 .E .E)))) (.N 525 3 (.N 507 3 (.N 493 17 (.N 465 3 .E .E) (.N 495 3 .E .E)) (.N 513 3 (.N 511 7 .E .E) (.N 515 5 .E .E))) (.N 567 3 (.N 561 3 (.N 527 17 .E .E) (.N 565 5 .E .E)) (.N 583 11 (.N 575 5 .E .E) (.N 591 3 .E .E)))))) (.N 1135 5 (.N 903 3 (.N 765 3 (.N 687 3 (.N 665 5 (.N 623 7 (.N 621 3 .E .E) .E) (.N 681 3 .E .E)) (.N 731 17 (.N 703 19 .E .E) (.N 763 7 .E .E))) (.N 813 3 (.N 785 5 (.N 767 13 .E .E) (.N 805 5 .E .E)) (.N 875 5 (.N 831 3 .E .E) (.N 885 3 .E .E)))) (.N 1023 3 (.N 961 31 (.N 931 7 (.N 905 5 .E .E) (.N 933 3 .E .E)) (.N 975 3 (.N 973 7 .E .E) (.N 1015 5 .E .E))) (.N 1055 5 (.N 1045 5 (.N 1027 13 .E .E) (.N 1047 3 .E .E)) (.N 1125 3 (.N 1113 3 .E .E) (.N 1131 3 .E .E))))) (.N 1501 19 (.N 1243 11 (.N 1183 7 (.N 1145 5 (.N 1143 3 (.N 1141 7 .E .E) .E) (.N 1167 3 .E .E)) (.N 1221 3 (.N 1207 17 .E .E) (.N 1233 3 .E .E))) (.N 1375 5 (.N 1341 3 (.N 1247 29 .E .E) (.N 1353 3 .E .E)) (.N 1463 7 (.N 1407 3 .E .E) (.N 1485 3 .E .E)))) (.N 1605 3 (.N 1535 5 (.N 1521 3 (.N 1503 3 .E .E) (.N 1527 3 .E .E)) (.N 1561 7 (.N 1545 3 .E .E) (.N 1585 5 .E .E))) (.N 1713 3 (.N 1645 5 (.N 1611 3 .E .E) (.N 1647 3 .E .E)) (.N 1771 7 (.N 1751 17 .E .E) (.N 1773 3 .E .E))))))) (.N 4671 3 (.N 3055 5 (.N 2265 3 (.N 2055 3 (.N 1981 7 (.N 1923 3 (.N 1897 7 (.N 1863 3 .E .E) .E) (.N 1947 3 .E .E)) (.N 2031 3 (.N 1983 3 .E .E) (.N 2047 23 .E .E))) (.N 2227 17 (.N 2091 3 (.N 2061 3 .E .E) (.N 2095 5 .E .E)) (.N 2235 3 (.N 2233 7 .E .E) (.N 2263 31 .E .E)))) (.N 2793 3 (.N 2367 3 (.N 2283 3 (.N 2271 3 .E .E) (.N 2335 5 .E .E)) (.N 2487 3 (.N 2415 3 .E .E) (.N 2751 3 .E .E))) (.N 3007 31 (.N 2921 23 (.N 2815 5 .E .E) (.N 3003 3 .E .E)) (.N 3045 3 (.N 3043 17 .E .E) (.N 3047 11 .E .E))))) (.N 3795 3 (.N 3295 5 (.N 3171 3 (.N 3091 11 (.N 3071 37 (.N 3063 3 .E .E) .E) (.N 3123 3 .E .E)) (.N 3255 3 (.N 3211 13 .E .E) (.N 3291 3 .E .E))) (.N 3427 23 (.N 3327 3 (.N 3325 5 .E .E) (.N 3405 3 .E .E)) (.N 3543 3 (.N 3477 3 .E .E) (.N 3615 3 .E .E)))) (.N 4123 7 (.N 3963 3 (.N 3901 47 (.N 3895 5 .E .E) (.N 3903 3 .E .E)) (.N 4063 17 (.N 4041 3 .E .E) (.N 4095 3 .E .E))) (.N 4467 3 (.N 4191 3 (.N 4183 47 .E .E) (.N 4455 3 .E .E)) (.N 4531 23 (.N 4527 3 .E .E) (.N 4543 7 .E .E)))))) (.N 8127 3 (.N 6507 3 (.N 6087 3 (.N 5365 5 (.N 4975 5 (.N 4965 3 (.N 4735 5 .E .E) .E) (.N 5253 3 .E .E)) (.N 5631 3 (.N 5587 37 .E .E) (.N 6015 3 .E .E))) (.N 6183 3 (.N 6123 3 (.N 6111 3 .E .E) (.N 6127 11 .E .E)) (.N 6423 3 (.N 6225 3 .E .E) (.N 6505 5 .E .E)))) (.N 6811 7 (.N 6601 7 (.N 6583 29 (.N 6511 17 .E .E) (.N 6591 3 .E .E)) (.N 6651 3 (.N 6603 3 .E .E) (.N 6655 5 .E .E))) (.N 7231 7 (.N 6955 5 (.N 6855 3 .E .E) (.N 7087 19 .E .E)) (.N 7803 3 (.N 7791 3 .E .E) (.N 7807 37 .E .E))))) (.N 12175 5 (.N 9087 3 (.N 8911 7 (.N 8383 83 (.N 8367 3 (.N 8247 3 .E .E) .E) (.N 8905 5 .E .E)) (.N 9055 5 (.N 8935 5 .E .E) (.N 9063 3 .E .E))) (.N 10731 3 (.N 9951 3 (.N 9471 3 .E .E) (.N 10713 3 .E .E)) (.N 11263 7 (.N 11175 3 .E .E) (.N 12031 53 .E .E)))) (.N 13015 5 (.N 12255 3 (.N 12243 3 (.N 12223 17 .E .E) (.N 12247 37 .E .E)) (.N 12661 11 (.N 12367 83 .E .E) (.N 13011 3 .E .E))) (.N 13303 53 (.N 13203 3 (.N 13167 3 .E .E) (.N 13207 47 .E .E)) (.N 13911 3 (.N 13311 3 .E .E) (.N 14133 3 .E .E)))))))) (.N 208191 3 (.N 52047 3 (.N 26365 5 (.N 18943 19 (.N 17823 3 (.N 16383 3 (.N 15615 3 (.N 15181 17 (.N 14463 3 .E .E) .E) (.N 16255 5 .E .E)) (.N 16735 5 (.N 16495 5 .E .E) (.N 16767 3 .E .E))) (.N 18111 3 (.N 17953 13 (.N 17871 3 .E .E) (.N 18033 3 .E .E)) (.N 18685 5 (.N 18175 5 .E .E) (.N 18795 3 .E .E)))) (.N 24487 47 (.N 24063 3 (.N 21463 13 (.N 19903 13 .E .E) (.N 23301 3 .E .E)) (.N 24447 3 (.N 24351 3 .E .E) (.N 24483 3 .E .E))) (.N 24901 37 (.N 24511 127 (.N 24495 3 .E .E) (.N 24735 3 .E .E)) (.N 26031 3 (.N 26023 53 .E .E) (.N 26335 5 .E .E))))) (.N 35647 43 (.N 31215 3 (.N 30363 3 (.N 28267 23 (.N 26607 3 (.N 26367 3 .E .E) .E) (.N 28701 3 .E .E)) (.N 31167 3 (.N 31165 5 .E .E) (.N 31213 7 .E .E))) (.N 32767 7 (.N 32761 181 (.N 32511 3 .E .E) (.N 32763 3 .E .E)) (.N 33471 3 (.N 32991 3 .E .E) (.N 33535 5 .E .E)))) (.N 48703 113 (.N 37887 3 (.N 36223 11 (.N 35743 31 .E .E) (.N 37371 3 .E .E)) (.N 42927 3 (.N 39807 3 .E .E) (.N 48513 3 .E .E))) (.N 49023 3 (.N 48967 23 (.N 48895 5 .E .E) (.N 48975 3 .E .E)) (.N 49803 3 (.N 49471 61 .E .E) (.N 50041 163 .E .E)))))) (.N 100321 13 (.N 67071 3 (.N 62331 3 (.N 52735 5 (.N 52671 3 (.N 52323 3 (.N 52063 11 .E .E) .E) (.N 52731 3 .E .E)) (.N 56535 3 (.N 53215 5 .E .E) (.N 58297 97 .E .E))) (.N 65023 7 (.N 62427 3 (.N 62335 5 .E .E) (.N 62431 149 .E .E)) (.N 65527 7 (.N 65523 3 .E .E) (.N 65535 3 .E .E)))) (.N 85855 5 (.N 74743 41 (.N 71487 3 (.N 71295 3 .E .E) (.N 72447 3 .E .E)) (.N 79615 5 (.N 75775 5 .E .E) (.N 81481 17 .E .E))) (.N 97935 3 (.N 97407 3 (.N 97027 7 .E .E) (.N 97791 3 .E .E)) (.N 98943 3 (.N 97951 7 .E .E) (.N 100083 3 .E .E))))) (.N 131047 7 (.N 106431 3 (.N 104647 227 (.N 104641 269 (.N 104127 3 (.N 104095 5 .E .E) .E) (.N 104643 3 .E .E)) (.N 105463 263 (.N 105343 7 .E .E) (.N 105471 3 .E .E))) (.N 124671 3 (.N 123697 7 (.N 116595 3 .E .E) (.N 124663 7 .E .E)) (.N 124863 3 (.N 124855 5 .E .E) (.N 130047 3 .E .E)))) (.N 162963 3 (.N 143763 3 (.N 134143 53 (.N 131055 3 .E .E) (.N 143761 233 .E .E)) (.N 149487 3 (.N 144895 5 .E .E) (.N 159231 3 .E .E))) (.N 195871 13 (.N 194815 5 (.N 171711 3 .E .E) (.N 195583 131 .E .E)) (.N 200167 11 (.N 195903 3 .E .E) (.N 200643 3 .E .E))))))) (.N 989583 3 (.N 421855 5 (.N 287523 3 (.N 249327 3 (.N 210687 3 (.N 209287 13 (.N 209283 3 (.N 208255 5 .E .E) .E) (.N 209295 3 .E .E)) (.N 212863 7 (.N 210927 3 .E .E) (.N 247395 3 .E .E))) (.N 262095 3 (.N 249711 3 (.N 249343 23 .E .E) (.N 260095 5 .E .E)) (.N 262143 3 (.N 262141 11 .E .E) (.N 268287 3 .E .E)))) (.N 391743 3 (.N 318463 31 (.N 289791 3 (.N 287527 19 .E .E) (.N 298975 5 .E .E)) (.N 389631 3 (.N 325927 7 .E .E) (.N 391167 3 .E .E))) (.N 416511 3 (.N 413257 13 (.N 391807 13 .E .E) (.N 416383 11 .E .E)) (.N 418575 3 (.N 418567 89 .E .E) (.N 421375 5 .E .E))))) (.N 651855 3 (.N 524191 19 (.N 494791 11 (.N 422401 7 (.N 421887 3 (.N 421885 5 .E .E) .E) (.N 425727 3 .E .E)) (.N 498687 3 (.N 498655 5 .E .E) (.N 520191 3 .E .E))) (.N 575047 11 (.N 536575 5 (.N 524283 3 .E .E) (.N 551283 3 .E .E)) (.N 597951 3 (.N 575055 3 .E .E) (.N 636927 3 .E .E)))) (.N 837135 3 (.N 783615 3 (.N 779263 17 (.N 670117 7 .E .E) (.N 782335 5 .E .E)) (.N 826515 3 (.N 826261 79 .E .E) (.N 832767 3 .E .E))) (.N 843771 3 (.N 842751 3 (.N 837151 7 .E .E) (.N 843711 3 .E .E)) (.N 844803 3 (.N 843775 5 .E .E) (.N 851455 5 .E .E)))))) (.N 3374847 3 (.N 1674303 3 (.N 1150095 3 (.N 1048567 13 (.N 1040383 17 (.N 997375 5 (.N 997311 3 .E .E) .E) (.N 1048383 3 .E .E)) (.N 1102561 331 (.N 1048575 3 .E .E) (.N 1102563 3 .E .E))) (.N 1340235 3 (.N 1195903 331 (.N 1159165 5 .E .E) (.N 1273855 5 .E .E)) (.N 1652523 3 (.N 1567231 661 .E .E) (.N 1665535 5 .E .E)))) (.N 2097145 5 (.N 1979167 37 (.N 1687543 11 (.N 1687423 29 .E .E) (.N 1687551 3 .E .E)) (.N 2080767 3 (.N 1994751 3 .E .E) (.N 2097135 3 .E .E))) (.N 2205127 79 (.N 2097151 7 (.N 2097147 3 .E .E) (.N 2205123 3 .E .E)) (.N 3168421 19 (.N 2300191 227 .E .E) (.N 3331071 3 .E .E))))) (.N 7979007 3 (.N 4410255 3 (.N 4194291 3 (.N 3989247 3 (.N 3989245 5 (.N 3375087 3 .E .E) .E) (.N 3989503 7 .E .E)) (.N 4194303 3 (.N 4194295 5 .E .E) (.N 4410247 41 .E .E))) (.N 6749695 5 (.N 6336843 3 (.N 4600383 3 .E .E) (.N 6662143 71 .E .E)) (.N 7978491 3 (.N 6750175 5 .E .E) (.N 7978495 5 .E .E)))) (.N 13324287 3 (.N 8820495 3 (.N 8388591 3 (.N 8388583 7 .E .E) (.N 8388607 47 .E .E)) (.N 9200767 47 (.N 8820511 7 .E .E) (.N 12673687 13 .E .E))) (.N 16777167 3 (.N 15956983 7 (.N 13500351 3 .E .E) (.N 15956991 3 .E .E)) (.N 17641023 3 (.N 17640991 157 .E .E) (.N 18401535 3 .E .E)))))))))
def cert1 : Cert := (.B 43 [11] (.B 47 [3] (.B 61 [31] .O (.B 73 [37] .O (.B 103 [13] (.H 4) (.B 127 [] (.H 11) (.B 191 [3] (.B 751 [47] (.B 991 [31] (.B 1117 [43,13] (.U 6007 [82657,7927,6007,573763,82657]) (.B 1663 [13] (.U 3181 [1270531,7927,6007,573763,3181,3181]) (.B 3181 [43,37] (.U 6007 [6361,7927,6007,9931,9931]) (.U 3847 [7927,6007,9931,5503,3847,3847])))) (.B 1117 [43,13] (.U 2293 [82657,6007,573763,2293,2293]) (.B 1663 [13] (.U 2293 [1270531,6007,573763,3181,2293,2293]) (.U 2293 [6007,9931,3181,3847,2293,2293])))) (.B 991 [31] (.B 1117 [43,13] (.U 7927 [82657,7927,853387,27823,27823]) (.U 1663 [7927,9931,27823,3181,1663,3181])) (.B 1117 [43,13] (.U 2293 [82657,556573,5827,2293,2293]) (.U 1663 [9931,5827,3181,1663,2293,2293])))) (.B 257 [43,3] (.B 751 [47] (.B 991 [31] (.U 1663 [7927,6007,4111,1663,3847]) (.U 1663 [6007,4111,1663,2293,2293])) (.U 991 [4111,5827,1663,991,2293])) (.B 281 [47,3] (.B 991 [31] (.B 1117 [43,13] (.U 1123 [82657,7927,1123,82657]) (.U 1123 [7927,1123,3181,1663,3181])) (.B 1117 [43,13] (.U 1123 [82657,1123,2293,2293]) (.U 1123 [1123,3181,1663,2293,2293]))) (.B 311 [3,13] (.U 751 [46027,751,3181,991,2293]) (.B 383 [3] (.B 751 [47] (.B 991 [31] (.B 1117 [43,13] (.U 1531 [82657,7927,6007,1531,82657]) (.U 1531 [7927,6007,1531,3181,1663,3181])) (.B 1117 [43,13] (.U 1531 [82657,6007,1531,2293,2293]) (.U 1531 [6007,1531,3181,1663,2293,2293]))) (.B 991 [31] (.U 1117 [7927,1531,27823,1117,1117,3181]) (.U 1117 [1531,5827,1117,1117,2293,2293]))) (.B 443 [3,37] (.B 751 [47] (.U 991 [6007,28351,1117,1117,991]) (.U 991 [28351,5827,1117,1117,991])) (.B 563 [47,3] (.U 991 [2251,1117,1117,991,2293]) (.B 743 [3,31] (.U 751 [2971,751,1117,1117,3181]) (.B 751 [47] (.B 887 [3,37] (.U 991 [3547,6007,1117,1117,991]) (.B 991 [31] (.U 1031 [7927,6007,1031,1031,1117,3181]) (.U 1031 [6007,1031,1031,1117,1487,2293]))) (.B 887 [3,37] (.U 991 [3547,5827,1117,1117,991]) (.U 991 [5827,1031,1031,1117,991,2293]))))))))))))))) (.B 61 [31] (.B 71 [3,3] (.H 0) (.B 73 [37] (.H 1) (.B 103 [13] (.H 5) (.B 127 [] (.H 12) (.B 191 [3] (.B 257 [43,3] (.B 487 [61] (.U 1663 [15583,4111,9931,1663,3847]) (.U 1663 [4111,9931,1951,1663,3847])) (.B 311 [3,13] (.U 487 [46027,118801,487,3181,3181]) (.B 383 [3] (.B 487 [61] (.B 1117 [43,13] (.U 1531 [82657,15583,1531,372067,36037]) (.U 1531 [15583,1531,9931,3181,1663,3181])) (.U 1117 [1531,9931,1951,1117,1117,3181])) (.B 443 [3,37] (.B 487 [61] (.U 1117 [15583,28351,9931,1117,1117]) (.U 1117 [28351,9931,1951,1117,1117])) (.B 487 [61] (.B 887 [3,37] (.U 1117 [3547,15583,9931,1117,1117]) (.U 1031 [5843,4583,1031,1031,1117,3181])) (.B 887 [3,37] (.U 1117 [3547,9931,1951,1117,1117]) (.U 1031 [4583,1951,1031,1031,1117,3181]))))))) (.B 233 [3,3,13] (.U 487 [3727,487,3181,3181]) (.B 257 [43,3] (.B 311 [3,13] (.U 487 [46027,4111,487,4513]) (.B 383 [3] (.U 487 [1531,4111,487,1663,3847]) (.B 443 [3,37] (.U 487 [28351,4111,487,1663]) (.U 487 [3083,487,887,1663,887])))) (.B 311 [3,13] (.B 383 [3] (.U 487 [1531,46027,487,3181,3181]) (.B 443 [3,37] (.U 487 [28351,75883,487,5503]) (.U 487 [46027,487,1031,887,887]))) (.B 383 [3] (.B 443 [3,37] (.U 487 [28351,1531,487,1117,1117]) (.B 487 [61] (.U 887 [5843,1531,1031,887,1117,887]) (.U 887 [1531,1951,1031,887,1117,887]))) (.B 443 [3,37] (.U 487 [2657,487,1031,1031,1117]) (.B 467 [3,3,13] (.U 487 [1867,487,3181,3181]) (.B 487 [61] (.U 773 [5843,773,773,773,1117,887]) (.U 773 [1097,773,773,773,1117,887]))))))))))))) (.B 71 [3,3] (.B 73 [37] (.H 3) (.B 103 [13] (.B 127 [] .O (.B 283 [71] (.B 823 [103] (.B 991 [31] (.U 3181 [7927,60901,24337,3181,3181]) (.U 2293 [60901,24337,3181,2293,2293])) (.U 991 [24337,7621,3181,991,2293])) (.U 823 [823,8803,3181,991,2293]))) (.B 127 [] (.B 283 [71] (.B 991 [31] (.B 1117 [43,13] (.U 7927 [82657,7927,71881,9397,9397]) (.U 1663 [7927,24337,3301,3181,1663,3181])) (.B 1117 [43,13] (.U 2293 [82657,70183,7873,2293,2293]) (.U 1663 [24337,3301,3181,1663,2293,2293]))) (.U 991 [3301,3691,1117,1117,991,2293])) (.U 283 [283,1117,1117,991,2293])))) (.B 73 [37] (.B 103 [13] (.H 8) (.B 127 [] (.H 15) (.B 191 [3] (.B 257 [43,3] (.U 991 [4111,9931,7591,1663,991]) (.B 311 [3,13] (.U 991 [118801,118801,6277,5503,991]) (.B 383 [3] (.U 991 [1531,9931,6277,1117,1117,991]) (.U 743 [4583,5693,1031,743,1117,743])))) (.B 233 [3,3,13] (.U 991 [3727,6277,5503,991]) (.B 257 [43,3] (.B 311 [3,13] (.U 991 [159853,4111,9343,991]) (.U 383 [3083,5693,383,1663,743])) (.B 311 [3,13] (.U 383 [136217,6277,1031,383,743]) (.B 383 [3] (.U 743 [1531,5693,1031,743,1117,743]) (.B 467 [3,3,13] (.U 991 [1867,6277,5503,991]) (.U 557 [5693,773,557,557,1117,557]))))))))) (.B 103 [13] (.B 127 [] (.B 191 [3] (.B 257 [43,3] (.B 823 [103] (.B 991 [31] (.U 4111 [7927,60901,4111,388111,9397,9397]) (.U 2293 [60901,4111,388111,7873,2293,2293])) (.U 991 [4111,78691,7873,7621,991,2293])) (.B 383 [3] (.B 823 [103] (.B 991 [31] (.U 1531 [7927,60901,1531,388111,9397,3181,3181]) (.U 1531 [60901,1531,388111,7873,3181,2293,2293])) (.U 991 [1531,78691,7873,7621,3181,991,2293])) (.B 443 [3,37] (.U 823 [28351,78691,7873,823,5503,991]) (.B 617 [103,3] (.U 991 [2467,378561,7873,3181,991,2293]) (.B 743 [3,31] (.U 823 [2971,78691,9397,823,3181,3181]) (.B 761 [127,3] (.U 823 [290701,78691,823,3181,991,2293]) (.B 823 [103] (.B 887 [3,37] (.U 991 [3547,283111,378561,7873,5503,991]) (.B 991 [31] (.B 1031 [43,3] (.U 7927 [65983,7927,60901,388111,9397,9397]) (.U 1523 [7927,4937,4583,1523,2063,1523,3181])) (.B 1031 [43,3] (.U 2293 [65983,60901,388111,7873,2293,2293]) (.U 1487 [4937,4583,1523,2063,1487,1487,2293])))) (.B 887 [3,37] (.U 991 [3547,78691,7873,13183,5503,991]) (.B 991 [31] (.U 1031 [7927,4583,1523,4943,1031,1031,3181]) (.U 1031 [4583,1523,4943,1031,1031,1487,2293])))))))))) (.B 257 [43,3] (.B 383 [3] (.B 823 [103] (.U 991 [60901,1531,4111,7873,991,2293]) (.U 991 [1531,4111,7873,7621,991,2293])) (.B 443 [3,37] (.U 823 [28351,4111,7873,823,991]) (.B 617 [103,3] (.U 991 [2467,4111,7873,991,2293]) (.B 743 [3,31] (.U 823 [2971,4111,9397,823,7621]) (.B 761 [127,3] (.U 823 [1252605,4111,823,991,2293]) (.B 823 [103] (.B 887 [3,37] (.U 991 [3547,1631185,4111,7873,991]) (.U 991 [4937,3083,1523,1487,991,2293])) (.U 887 [3083,1523,4943,887,991,887]))))))) (.B 383 [3] (.B 443 [3,37] (.U 823 [28351,1531,7873,823,5503,991]) (.B 617 [103,3] (.U 991 [2467,1531,7873,3181,991,2293]) (.B 743 [3,31] (.U 823 [2971,1531,9397,823,3181,3181]) (.B 761 [127,3] (.U 823 [1252605,1531,823,3181,991,2293]) (.B 823 [103] (.B 887 [3,37] (.U 991 [3547,283111,1531,7873,5503,991]) (.B 991 [31] (.U 1031 [7927,4937,1531,1523,1031,1031,3181]) (.U 1031 [4937,1531,1523,1031,1031,1487,2293]))) (.B 887 [3,37] (.U 991 [3547,1531,7873,13183,5503,991]) (.U 991 [1531,1523,4943,1031,1031,991,2293]))))))) (.B 443 [3,37] (.B 617 [103,3] (.U 991 [2467,28351,7873,5503,991]) (.B 743 [3,31] (.U 823 [2971,28351,26161,823,5503]) (.B 761 [127,3] (.U 823 [1252605,28351,823,5503,991]) (.U 823 [2657,1523,823,1031,1031,991])))) (.B 557 [3,3,31] (.U 823 [95803,9397,823,3181,3181]) (.B 617 [103,3] (.B 743 [3,31] (.U 2467 [2971,2467,9397,3181,3181]) (.B 761 [127,3] (.U 991 [1508301,2467,3181,991,2293]) (.U 887 [2467,1523,1031,887,991,887]))) (.B 743 [3,31] (.B 761 [127,3] (.U 823 [1252605,2971,823,3181,3181]) (.U 823 [2971,1523,823,1031,887,887])) (.B 761 [127,3] (.U 823 [36527,823,1031,887,991,887]) (.B 773 [43,3,3] (.U 823 [197887,7873,823,991,2293]) (.B 823 [103] (.B 887 [3,37] (.U 991 [3547,4937,1523,1031,1031,991]) (.U 991 [4937,1523,1031,1031,1031,991,2293])) (.U 887 [1523,4943,1031,887,887,991,887]))))))))))) (.B 191 [3] (.B 257 [43,3] (.U 823 [4111,78691,823,991,2293]) (.B 383 [3] (.U 823 [1531,78691,823,3181,991,2293]) (.B 443 [3,37] (.U 823 [28351,78691,823,5503,991]) (.U 617 [4583,617,1031,617,743,887])))) (.B 257 [43,3] (.U 383 [3083,617,383,743,443]) (.B 383 [3] (.U 443 [1531,617,1031,443,743,443]) (.B 443 [3,37] (.U 617 [2657,617,1031,617,743]) (.U 557 [617,773,557,557,557,887])))))) (.B 127 [] (.B 191 [3] (.B 257 [43,3] (.U 991 [4111,9931,3301,1663,991,2293]) (.B 311 [3,13] (.U 991 [46027,118801,7873,3181,991,2293]) (.B 383 [3] (.U 991 [1531,9931,3301,1117,1117,991,2293]) (.B 443 [3,37] (.U 991 [28351,9931,3301,1117,1117,991]) (.U 743 [4583,761,1031,743,1117,743,887]))))) (.B 233 [3,3,13] (.U 991 [3727,7873,3181,991,2293]) (.B 257 [43,3] (.B 311 [3,13] (.U 991 [46027,4111,7873,991,2293]) (.U 383 [3083,761,383,1663,743,443])) (.B 311 [3,13] (.U 383 [46027,761,1031,383,743,443]) (.B 383 [3] (.U 443 [1531,761,1031,443,1117,743,443]) (.B 443 [3,37] (.U 743 [2657,761,1031,743,1117,743]) (.B 467 [3,3,13] (.U 991 [1867,7873,3181,991,2293]) (.U 557 [761,773,557,557,1117,557,887])))))))) (.B 191 [3] (.B 257 [43,3] (.U 991 [4111,9931,1663,991,2293]) (.U 311 [4583,1031,311,311,743,443])) (.B 233 [3,3,13] (.U 991 [3727,3181,991,2293]) (.B 257 [43,3] (.U 311 [3083,311,311,743,443]) (.U 311 [773,311,311,311,557,443])))))))))) (.B 47 [3] (.B 61 [31] (.B 73 [37] (.H 2) (.B 103 [13] (.H 6) (.B 127 [] (.H 13) (.B 131 [3,11] (.B 487 [61] (.B 523 [131] (.U 751 [13597,15583,751,1663,3847]) (.U 751 [15583,19387,751,1663,3847])) (.B 523 [131] (.U 751 [13597,1951,751,1663,3847]) (.U 751 [19387,1951,751,1663,3847]))) (.B 191 [3] (.B 487 [61] (.B 571 [11,13] (.U 751 [4567,15583,286881,751,27823]) (.U 751 [15583,4201,751,1033,1663,1627])) (.B 571 [11,13] (.U 751 [4567,286881,1951,751,4513]) (.U 751 [4201,1951,751,1033,1663,1627]))) (.B 263 [3,11] (.U 487 [1051,487,751,1663,3847]) (.B 281 [47,3] (.B 487 [61] (.U 571 [15583,1123,571,571,1627]) (.U 571 [1123,1951,571,571,1627])) (.B 311 [3,13] (.U 487 [6841,487,751,1033,1627]) (.B 383 [3] (.B 487 [61] (.B 571 [11,13] (.U 751 [4567,15583,1531,751,27823]) (.U 751 [15583,1531,751,1033,1663,1627])) (.U 571 [1531,1951,751,571,571,1627])) (.B 443 [3,37] (.U 487 [28351,487,751,571,571]) (.B 487 [61] (.B 563 [47,3] (.U 571 [2251,15583,571,571,1627]) (.U 571 [5843,751,857,571,571,887])) (.B 563 [47,3] (.U 571 [2251,1951,571,571,1627]) (.U 571 [1951,751,857,571,571,887]))))))))))))) (.B 73 [37] (.B 103 [13] (.H 9) (.B 127 [] (.H 16) (.B 131 [3,11] (.U 523 [523,7591,751,1663,991]) (.B 191 [3] (.U 571 [4201,7591,751,571,571,991]) (.B 263 [3,11] (.U 751 [1051,7591,751,1663,991]) (.B 281 [47,3] (.U 571 [1123,7591,571,571,991]) (.B 311 [3,13] (.U 751 [6841,9343,751,1033,991]) (.U 383 [4817,563,383,571,571,743])))))))) (.B 103 [13] (.B 127 [] (.B 131 [3,11] (.B 523 [131] (.B 751 [47] (.B 823 [103] (.B 991 [31] (.U 6007 [7927,60901,6007,66943,9397,9397]) (.U 2293 [60901,6007,66943,7873,2293,2293])) (.U 991 [6007,66943,7873,7621,991,2293])) (.U 823 [66943,7873,823,5827,991,2293])) (.B 751 [47] (.U 823 [6007,19387,7873,823,991,2293]) (.U 823 [19387,7873,823,5827,991,2293]))) (.B 191 [3] (.B 751 [47] (.U 823 [6007,4201,7873,823,1627,991,1627]) (.U 823 [4201,7873,823,1033,1033,991,1627])) (.B 263 [3,11] (.U 751 [1051,7873,823,751,991,2293]) (.B 281 [47,3] (.U 823 [1123,7873,823,1627,991,1627]) (.B 383 [3] (.U 751 [1531,7873,823,751,1033,991,1627]) (.B 443 [3,37] (.U 751 [28351,7873,823,751,1033,991]) (.B 563 [47,3] (.U 823 [2251,7873,823,1627,991,1627]) (.B 617 [103,3] (.U 751 [2467,7873,751,1033,991,1627]) (.B 743 [3,31] (.U 751 [2971,9397,823,751,1033,1627]) (.B 751 [47] (.U 761 [6007,761,823,761,1627,991,887]) (.B 761 [127,3] (.U 823 [16741,823,1033,1033,991,1627]) (.U 823 [1523,823,1033,887,1033,991,887])))))))))))) (.B 131 [3,11] (.U 523 [523,823,751,991,2293]) (.B 191 [3] (.U 751 [4201,823,751,1033,991,1627]) (.B 263 [3,11] (.U 751 [1051,823,751,991,2293]) (.B 281 [47,3] (.U 823 [1123,823,1627,991,1627]) (.U 383 [617,563,383,1033,743,443])))))) (.B 127 [] (.B 131 [3,11] (.U 523 [523,3301,751,1663,991,2293]) (.B 191 [3] (.U 571 [4201,3301,751,571,571,991,1627]) (.B 263 [3,11] (.U 751 [1051,3301,751,1663,991,2293]) (.B 281 [47,3] (.U 571 [1123,3301,571,571,991,1627]) (.B 311 [3,13] (.U 751 [6841,7873,751,1033,991,1627]) (.B 383 [3] (.U 571 [1531,3301,751,571,571,991,1627]) (.U 443 [761,563,443,571,571,743,443]))))))) (.B 131 [3,11] (.U 523 [523,751,1663,991,2293]) (.B 191 [3] (.U 571 [4201,751,571,571,991,1627]) (.B 263 [3,11] (.U 751 [1051,751,1663,991,2293]) (.U 281 [281,281,571,311,743,443])))))))) (.B 61 [31] (.B 71 [3,3] (.B 73 [37] (.B 103 [13] (.H 10) (.B 127 [] (.H 17) (.B 283 [71] (.B 487 [61] (.B 571 [11,13] (.U 4567 [4567,15583,275641,9343]) (.U 1663 [15583,12451,7591,2287,1663])) (.B 571 [11,13] (.U 1951 [4567,579583,9343,1951]) (.U 1663 [12451,7591,1951,2287,1663]))) (.B 487 [61] (.U 571 [15583,7591,3691,571,571]) (.U 571 [7591,3691,1951,571,571]))))) (.B 103 [13] (.B 127 [] (.B 283 [71] (.B 487 [61] (.B 823 [103] .O (.B 1627 [11,37] (.B 3253 [1627] (.B 8191 [] .O (.B 13183 [103] (.B 15583 [487] .O (.B 71881 [283,127] (.B 131071 [] .O (.B 524287 [] (.B 1048573 [524287] (.U 12840241 [20000000,20000000,12840241,20000000,12840241]) (.U 12840241 [16777183,20000000,12840241,20000000,12840241])) (.U 2000000 [2000000,2000000,2000000,2000000]))) (.B 131071 [] (.B 275641 [487,283] (.B 524287 [] (.B 551281 [275641] (.B 1048573 [524287] (.U 3305047 [20000000,20000000,4194271,3348481,3305047,3305047]) (.U 3305047 [20000000,16777183,4194271,3348481,3305047,3305047])) (.B 1048573 [524287] (.U 3305047 [20000000,20000000,4194271,3348481,3305047,3305047]) (.U 2000000 [2000000,2000000,2000000,2000000,2000000,2000000]))) (.U 551281 [551281,2000000,2000000,2000000,2000000])) (.B 524287 [] (.B 579583 [283] (.U 1048573 [2000000,1048573,2000000,2000000,2000000,2000000,2000000]) (.U 1048573 [1048573,2000000,2000000,2000000,1102567,1102567,2000000])) (.U 579583 [2000000,2000000,2000000,1102567,579583,2000000]))) (.B 275641 [487,283] (.U 524287 [551281,2000000,2000000,2000000]) (.U 524287 [2000000,2000000,1102567,579583,2000000]))))) (.B 15583 [487] (.B 26161 [127,103] .O (.B 71881 [283,127] (.B 131071 [] (.B 210943 [103] (.B 524287 [] (.B 1048573 [524287] (.B 1994623 [15583] (.U 4194271 [20000000,20000000,20000000,4194271,20000000,20000000]) (.U 4194271 [20000000,20000000,4194271,20000000,20000000,20000000])) (.B 1994623 [15583] (.U 4194271 [20000000,16777183,20000000,4194271,20000000,20000000]) (.U 4194271 [16777183,20000000,4194271,20000000,20000000,20000000]))) (.U 1994623 [2000000,2000000,2000000,1994623,2000000])) (.U 524287 [2000000,2000000,1994623,2000000,2000000])) (.U 210943 [2000000,1994623,2000000,210943])) (.B 131071 [] (.U 210943 [2000000,1994623,2000000,579583,2000000,210943]) (.U 210943 [1994623,2000000,579583,2000000,210943])))) (.B 26161 [127,103] (.B 52321 [26161] (.U 131071 [1674271,2000000,275641,275641]) (.U 131071 [2000000,2000000,275641,275641])) (.U 71881 [2000000,275641,71881,71881,210943]))))) (.B 8191 [] (.B 13183 [103] (.B 15583 [487] (.B 16381 [8191] (.B 71881 [283,127] (.U 131071 [2000000,2000000,1994623,2000000,833023]) (.U 131071 [2000000,1994623,2000000,833023,579583,1653031])) (.U 71881 [1994623,2000000,262111,833023,71881,71881])) (.B 16381 [8191] (.U 71881 [2000000,2000000,833023,275641,71881,71881]) (.U 71881 [2000000,262111,833023,275641,71881,71881]))) (.B 15583 [487] (.B 16381 [8191] (.B 26161 [127,103] (.U 52321 [52321,2000000,1994623,833023,579583]) (.U 71881 [2000000,1994623,335161,71881,71881,210943])) (.U 26161 [1994623,262111,335161,71881,26161,26161])) (.B 16381 [8191] (.U 26161 [2000000,335161,275641,71881,26161,26161]) (.U 26161 [262111,335161,275641,71881,26161,26161])))) (.B 13183 [103] (.U 15583 [2000000,833023,15583,71881,71881]) (.U 15583 [335161,15583,71881,26161,26161])))) (.B 7621 [103,37] (.U 8191 [15241,15583,12451,71881,12451]) (.B 8191 [] (.B 9397 [127,37] (.B 12451 [283,11] (.U 13183 [99607,18793,16381,15583,13183]) (.U 13183 [18793,16381,15583,49807,13183,18127])) (.U 12451 [16381,15583,12451,26161,13183,12451,36037])) (.B 9397 [127,37] (.U 12451 [18793,15583,12451,13183,12451]) (.U 12451 [15583,12451,26161,13183,12451,36037])))))) (.B 823 [103] (.B 1627 [11,37] (.B 1951 [61] (.B 3253 [1627] (.B 8191 [] (.B 15607 [1951] (.U 16381 [499423,16381,2000000,1685503,71881,71881]) (.U 16381 [16381,2000000,249727,1685503,71881,71881])) (.U 15607 [2000000,15607,1685503,71881,71881])) (.U 8191 [15607,833023,1685503,71881,71881])) (.U 3253 [3253,1685503,71881,15493,15493])) (.B 1951 [61] (.U 8191 [15607,60901,12451,9397,12451,9397]) (.B 2683 [61,11] (.U 8191 [343423,60901,71881,9397,9397]) (.U 4513 [60901,12451,9397,4513,12451,4513])))) (.B 1627 [11,37] (.U 1951 [3253,71881,15493,13183,1951]) (.B 1951 [61] (.U 7621 [15607,12451,9397,7621,12451,7621]) (.U 2683 [12451,9397,7621,2683,2683,4513]))))) (.B 487 [61] (.B 823 [103] (.B 1627 [11,37] (.U 3253 [3253,1685503,15583,36067,36067]) (.U 6247 [60901,15583,9397,6247,6247,9397])) (.U 1627 [15583,9397,7621,6247,1627,1627])) (.B 823 [103] (.U 1627 [60901,9397,6247,1951,1627,1627]) (.U 1627 [9397,7621,6247,1951,1627,1627])))) (.B 283 [71] (.U 487 [12451,823,487,1627,1627]) (.U 487 [823,6247,487,1627,1627]))) (.B 127 [] (.B 283 [71] (.B 487 [61] (.U 571 [15583,12451,3301,571,571,1627]) (.U 571 [12451,3301,1951,571,571,1627])) (.U 487 [3301,3691,487,571,571,1627])) (.U 283 [283,487,571,571,1627])))) (.B 73 [37] (.B 103 [13] (.H 10) (.B 127 [] (.B 131 [3,11] (.B 191 [3] (.B 487 [61] (.B 523 [131] .O (.B 1663 [13] (.U 8191 [242797,15583,223087,1020751,18541,9343]) (.B 3301 [127,13] (.U 8191 [26407,15583,223087,1020751,9343]) (.U 7591 [15583,9931,108991,18541,7591,7591])))) (.B 523 [131] (.B 1663 [13] (.B 1951 [61] (.U 8191 [15607,242797,66943,223087,18541,9343]) (.U 8191 [242797,66943,223087,15493,9343,15493])) (.B 1951 [61] (.B 3301 [127,13] (.U 8191 [26407,15607,66943,223087,9343]) (.U 7591 [15607,13597,9931,18541,7591,7591])) (.B 3301 [127,13] (.U 8191 [26407,66943,223087,9343,31231]) (.U 6343 [13597,9931,15493,7591,6343,6343])))) (.U 1663 [9931,31963,3301,7591,1951,1663]))) (.B 311 [3,13] (.B 487 [61] (.B 523 [131] (.U 8191 [66943,15583,1452991,18541,9343]) (.U 8191 [15583,1303711,1020751,18541,9343])) (.U 523 [75883,523,15493,9343,1951])) (.B 383 [3] (.B 487 [61] (.B 523 [131] (.B 1531 [383] (.B 1663 [13] (.B 3061 [1531] (.B 6121 [3061] (.B 8191 [] (.B 9343 [73] (.U 12241 [2000000,16381,12241,1689607,66943,15583,1554733]) (.B 12241 [6121] (.B 15583 [487] (.B 16381 [8191] (.U 18541 [2000000,1994623,24481,242797,66943,18541,18541]) (.U 18541 [1994623,24481,262111,242797,66943,18541,18541])) (.U 16381 [24481,16381,242797,66943,284407,18541,18541])) (.U 15583 [16381,783487,242797,66943,15583,18541,18541]))) (.U 9343 [12241,242797,66943,15583,18541,9343])) (.U 8191 [2000000,242797,66943,15583,18541,9343])) (.U 8191 [242797,48991,66943,15583,18541,9343])) (.B 3061 [1531] (.B 3301 [127,13] (.U 6121 [26407,6121,66943,15583,9343]) (.B 6121 [3061] (.B 7591 [73,13] (.U 8191 [60727,12241,66943,15583,1554733]) (.U 8191 [12241,13597,15583,18541,9343,13597])) (.U 7591 [2000000,13597,15583,18541,7591,7591]))) (.B 3301 [127,13] (.U 8191 [26407,48991,66943,15583,9343]) (.U 7591 [48991,13597,15583,18541,7591,7591])))) (.B 1663 [13] (.U 8191 [242797,66943,15583,98047,18541,9343]) (.U 3301 [13597,15583,98047,3301,7591,3301]))) (.U 1531 [15583,1531,108991,3301,7591,1663])) (.B 523 [131] (.B 1531 [383] (.B 1663 [13] (.U 1951 [242797,3061,66943,15493,9343,1951]) (.U 1951 [3061,13597,3301,7591,1951,3301])) (.U 1663 [13597,98047,3301,7591,1951,1663])) (.U 1531 [1531,31963,3301,7591,1951,1663]))) (.B 487 [61] (.B 523 [131] (.B 761 [127,3] (.U 1663 [633151,13597,15583,7591,1663]) (.B 1523 [127,3] (.U 1663 [6091,13597,15583,7591,1663]) (.U 1663 [3137,5843,3301,5693,3137,1663]))) (.B 761 [127,3] (.U 1663 [633151,15583,108991,7591,1663]) (.U 1523 [5843,1571,1523,5693,1523,1663]))) (.B 523 [131] (.B 761 [127,3] (.U 1663 [185683,13597,7591,1951,1663]) (.U 1523 [3137,1523,5693,1951,1523,1663])) (.B 761 [127,3] (.U 1663 [185683,31963,7591,1951,1663]) (.U 1523 [1571,1523,5693,1951,1523,1663]))))))) (.B 191 [3] (.B 263 [3,11] (.B 487 [61] (.U 1051 [15583,1051,9931,3301,7591,1663]) (.U 1051 [1051,9931,3301,7591,1951,1663])) (.B 311 [3,13] (.U 487 [6841,4201,15493,9343,487,2683]) (.B 383 [3] (.B 487 [61] (.B 571 [11,13] (.U 1531 [4567,15583,1531,223087,18541,9343]) (.U 1531 [15583,1531,4201,3301,7591,2287,1663])) (.B 571 [11,13] (.U 1531 [4567,1531,223087,15493,9343,1951]) (.U 1531 [1531,4201,3301,7591,1951,2287,1663]))) (.B 487 [61] (.B 571 [11,13] (.U 761 [4567,5843,4583,761,9343,761]) (.B 761 [127,3] (.U 1663 [16741,15583,4201,7591,2287,1663]) (.B 857 [3,11,13] (.U 8191 [13711,15583,223087,18541,9343]) (.U 1523 [5843,4201,1523,4817,1523,2111,1663])))) (.B 571 [11,13] (.U 761 [4567,4583,761,9343,1951,761]) (.B 761 [127,3] (.U 1663 [16741,4201,7591,1951,2287,1663]) (.U 857 [4201,1523,4817,1951,857,857,857]))))))) (.B 197 [3,3,11] (.U 487 [787,3301,7591,487,1663]) (.B 233 [3,3,13] (.U 487 [3727,15493,9343,487,2683]) (.B 263 [3,11] (.B 311 [3,13] (.U 487 [75883,1051,15493,9343,487]) (.B 383 [3] (.U 487 [1531,1051,3301,7591,487,1663]) (.B 487 [61] (.U 761 [5843,1051,761,5693,761,1663]) (.U 761 [1051,761,5693,1951,761,1663])))) (.B 311 [3,13] (.B 383 [3] (.U 487 [1531,6841,15493,9343,487,2683]) (.U 487 [6841,761,4817,487,761,2111])) (.B 383 [3] (.B 487 [61] (.B 571 [11,13] (.U 761 [4567,5843,1531,761,9343,761]) (.B 761 [127,3] (.U 1531 [16741,15583,1531,7591,2287,1663]) (.U 857 [5843,1531,1523,4817,857,857,857]))) (.B 571 [11,13] (.U 761 [4567,1531,761,9343,1951,761]) (.U 761 [1531,761,4817,1951,761,857,857]))) (.B 467 [3,3,13] (.U 487 [1867,15493,9343,487,2683]) (.B 487 [61] (.B 571 [11,13] (.U 761 [4567,5843,761,9343,761,761]) (.U 761 [5843,761,4817,761,761,857,857])) (.B 571 [11,13] (.U 761 [4567,761,9343,1097,761,761]) (.U 761 [761,4817,1097,761,761,857,857]))))))))))) (.B 131 [3,11] (.B 191 [3] (.U 487 [9931,523,7591,487,1663]) (.B 311 [3,13] (.U 487 [75883,523,9343,487]) (.U 383 [523,5693,487,383,1663]))) (.B 191 [3] (.B 263 [3,11] (.U 487 [1051,9931,7591,487,1663]) (.B 311 [3,13] (.U 487 [6841,4201,9343,487,2683]) (.U 383 [4201,4817,487,383,571,571]))) (.B 197 [3,3,11] (.U 487 [787,7591,487,1663]) (.B 233 [3,3,13] (.U 487 [3727,9343,487,2683]) (.B 263 [3,11] (.U 311 [1051,5693,487,311,311]) (.B 311 [3,13] (.U 383 [6841,4817,487,383,2111]) (.U 383 [4817,487,383,383,571,467]))))))))) (.B 103 [13] (.B 127 [] (.B 131 [3,11] (.B 191 [3] (.B 487 [61] (.B 523 [131] (.U 823 [66943,15583,78691,9397,823,7621]) (.U 823 [15583,78691,19387,9397,823,7621])) (.B 523 [131] (.U 823 [66943,78691,9397,823,1951,4513]) (.U 823 [78691,19387,9397,823,1951,4513]))) (.B 383 [3] (.B 487 [61] (.B 523 [131] (.U 823 [66943,15583,1531,9397,823,7621]) (.U 823 [15583,1531,19387,9397,823,7621])) (.U 523 [1531,523,9397,823,1951,4513])) (.B 443 [3,37] (.B 487 [61] (.U 523 [15583,28351,523,26161,823]) (.U 523 [28351,523,15493,823,1951])) (.B 487 [61] (.B 523 [131] (.B 617 [103,3] (.U 2467 [2467,66943,15583,9397,9397]) (.B 761 [127,3] (.U 823 [1252605,66943,15583,823,7621]) (.B 823 [103] (.U 887 [4937,3137,5843,1523,887,887]) (.U 887 [3137,5843,1523,4943,887,887])))) (.B 617 [103,3] (.U 2467 [2467,15583,19387,9397,9397]) (.B 761 [127,3] (.U 823 [1252605,15583,19387,823,7621]) (.U 823 [5843,1571,1523,823,887,887])))) (.B 523 [131] (.B 617 [103,3] (.U 1951 [2467,66943,9397,1951,4513]) (.B 761 [127,3] (.U 823 [185683,66943,823,1951,4513]) (.U 823 [3137,1523,823,1951,887,887]))) (.B 617 [103,3] (.U 1951 [2467,19387,9397,1951,4513]) (.U 761 [1571,761,823,1951,761,887]))))))) (.B 191 [3] (.B 263 [3,11] (.U 487 [1051,78691,9397,823,487,4513]) (.B 383 [3] (.U 487 [1531,4201,9397,823,487,1627,1627]) (.B 443 [3,37] (.U 487 [28351,4201,15493,823,487,2683]) (.B 487 [61] (.B 617 [103,3] (.U 1627 [2467,15583,4201,9397,1627,1627]) (.U 761 [5843,4201,761,823,761,1627,887])) (.U 617 [4201,761,617,1951,617,1627,887]))))) (.B 197 [3,3,11] (.U 487 [787,9397,823,487,4513]) (.B 263 [3,11] (.B 383 [3] (.U 487 [1531,1051,9397,823,487,4513]) (.B 443 [3,37] (.U 487 [28351,1051,15493,823,487]) (.B 487 [61] (.U 617 [5843,1051,761,617,617,887]) (.U 617 [1051,761,617,1951,617,887])))) (.B 383 [3] (.B 443 [3,37] (.U 487 [28351,1531,15493,823,487,2683]) (.B 487 [61] (.U 617 [5843,1531,761,617,617,1627,887]) (.U 617 [1531,761,617,1951,617,1627,887]))) (.B 443 [3,37] (.U 487 [2657,761,617,487,617,2111]) (.U 487 [761,617,487,617,617,1583,887]))))))) (.B 131 [3,11] (.B 191 [3] (.U 487 [78691,523,823,487,4513]) (.B 383 [3] (.U 487 [1531,523,823,487,4513]) (.U 443 [523,617,487,443,443]))) (.B 191 [3] (.B 263 [3,11] (.U 487 [1051,78691,823,487,4513]) (.U 383 [4201,617,487,383,1627,443])) (.B 197 [3,3,11] (.U 487 [787,823,487,4513]) (.B 263 [3,11] (.U 383 [1051,617,487,383,443]) (.U 383 [617,487,383,383,1583,443])))))) (.B 127 [] (.B 131 [3,11] (.B 191 [3] (.U 487 [9931,523,3301,487,1663,3847]) (.B 311 [3,13] (.U 487 [46027,523,9397,487,4513]) (.U 383 [523,761,487,383,1663,443]))) (.B 191 [3] (.B 263 [3,11] (.U 487 [1051,9931,3301,487,1663,3847]) (.B 311 [3,13] (.U 487 [6841,4201,9397,487,1627,1627]) (.U 383 [4201,761,487,383,571,571,443]))) (.B 197 [3,3,11] (.U 487 [787,3301,487,1663,3847]) (.B 233 [3,3,13] (.U 487 [3727,9397,487,1627,1627]) (.B 263 [3,11] (.U 311 [1051,761,487,311,311,443]) (.B 311 [3,13] (.U 383 [6841,761,487,383,1627,443]) (.U 383 [761,487,383,383,571,467,443]))))))) (.B 131 [3,11] (.U 191 [523,487,191,311,443]) (.B 191 [3] (.U 263 [4201,487,263,263,311,443]) (.B 197 [3,3,11] (.U 487 [787,487,1663,3847]) (.B 233 [3,3,13] (.U 487 [3727,487,1627,1627]) (.B 263 [3,11] (.U 311 [1051,487,311,311,443]) (.U 311 [487,311,311,571,311,443])))))))))) (.B 71 [3,3] (.B 73 [37] (.B 103 [13] (.B 127 [] (.B 283 [71] (.U 823 [12451,7873,823,9343,12451,991]) (.U 823 [7873,823,9343,6247,6247,991])) (.U 283 [823,9343,283,6225,991])) (.B 127 [] (.U 283 [3301,7591,283,571,571,991]) (.U 283 [7591,283,571,571,991]))) (.B 103 [13] (.U 127 [823,283,1627,991,1627]) (.U 127 [283,571,571,991,1627]))) (.B 73 [37] (.B 103 [13] (.B 127 [] (.B 131 [3,11] (.B 191 [3] (.U 523 [78691,523,7873,823,9343,991]) (.B 383 [3] (.U 523 [1531,523,7873,823,9343,991]) (.B 523 [131] (.U 617 [3137,761,617,9343,617,743]) (.U 617 [1571,761,617,9343,617,743])))) (.B 191 [3] (.B 263 [3,11] (.U 823 [1051,78691,7873,823,9343,991]) (.U 383 [4201,761,617,4817,383,2111,743])) (.B 197 [3,3,11] (.U 787 [787,7873,823,9343,991]) (.B 263 [3,11] (.U 383 [1051,761,617,9343,383,743]) (.U 383 [761,617,4817,383,383,1583,557]))))) (.B 131 [3,11] (.U 191 [523,617,9343,191,743]) (.B 191 [3] (.U 263 [4201,617,4817,263,263,743]) (.B 197 [3,3,11] (.U 787 [787,823,9343,991]) (.U 263 [617,4817,263,263,263,557]))))) (.B 127 [] (.B 131 [3,11] (.B 191 [3] (.U 523 [9931,523,3301,7591,1663,991]) (.U 311 [523,761,5693,311,311,743])) (.B 191 [3] (.B 263 [3,11] (.U 991 [1051,9931,3301,7591,1663,991]) (.U 311 [4201,761,4817,311,571,311,743])) (.B 197 [3,3,11] (.U 787 [787,3301,7591,1663,991]) (.B 233 [3,3,13] (.U 991 [3727,7873,9343,21801,991]) (.B 263 [3,11] (.U 311 [1051,761,5693,311,311,743]) (.U 311 [761,4817,311,311,571,311,557])))))) (.B 131 [3,11] (.U 191 [523,5693,191,311,743]) (.B 191 [3] (.U 263 [4201,4817,263,263,311,743]) (.B 197 [3,3,11] (.U 787 [787,7591,1663,991]) (.U 233 [4817,233,233,263,233,557])))))) (.B 103 [13] (.B 127 [] (.B 131 [3,11] (.U 191 [523,761,617,191,743,443]) (.B 191 [3] (.U 263 [4201,761,617,263,263,743,443]) (.B 197 [3,3,11] (.U 787 [787,7873,823,991,2293]) (.B 263 [3,11] (.U 383 [1051,761,617,383,743,443]) (.U 383 [761,617,383,383,1583,557,443]))))) (.B 131 [3,11] (.U 191 [523,617,191,743,443]) (.U 191 [617,191,191,197,557,443]))) (.B 127 [] (.B 131 [3,11] (.U 191 [523,761,191,311,743,443]) (.B 191 [3] (.U 263 [4201,761,263,263,311,743,443]) (.B 197 [3,3,11] (.U 787 [787,3301,1663,991,2293]) (.U 233 [761,233,233,263,233,557,443])))) (.B 131 [3,11] (.U 191 [523,191,311,743,443]) (.U 191 [191,191,197,233,557,443])))))))))
def cert2 : Cert := (.B 47 [3] (.B 61 [31] (.B 103 [13] (.H 7) (.B 113 [3,19] (.B 127 [] (.H 14) (.U 487 [28927,487,751,1117,1117])) (.B 127 [] (.H 14) (.B 151 [19] (.B 191 [3] (.B 487 [61] (.B 751 [47] (.U 1117 [6007,15583,9931,4831,1117,1117]) (.U 1117 [15583,9931,4831,28387,1117,1117])) (.U 751 [9931,4831,1951,751,1117,1117])) (.B 257 [3,43] (.U 487 [4111,4831,487,751,1663]) (.B 281 [47,3] (.U 487 [1123,4831,487,1117,1117]) (.B 311 [3,13] (.U 487 [75883,4831,487,751,5503]) (.B 383 [3] (.B 487 [61] (.U 751 [15583,1531,4831,751,1117,1117]) (.U 751 [1531,4831,1951,751,1117,1117])) (.B 487 [61] (.B 563 [47,3] (.U 1117 [2251,15583,4831,1117,1117]) (.U 751 [5843,1811,751,1031,1117,1031])) (.U 563 [1811,1951,563,563,1117,1031]))))))) (.B 191 [3] (.U 487 [9931,487,751,1117,607,1117]) (.B 227 [3,19] (.U 487 [907,487,751,1117,1117]) (.B 257 [3,43] (.U 487 [4111,487,751,1663,607]) (.B 281 [47,3] (.U 487 [1123,487,1117,607,1117]) (.B 311 [3,13] (.U 487 [75883,487,751,607,5503]) (.U 383 [487,563,383,1117,607,1031])))))))))) (.B 103 [13] (.B 113 [3,19] (.B 127 [] (.U 751 [7873,14011,823,751,991,5503]) (.U 751 [14011,823,751,991,5503])) (.B 127 [] (.B 151 [19] (.B 191 [3] (.B 751 [47] (.U 823 [6007,78691,4831,7873,823,991,5503]) (.U 823 [78691,4831,7873,823,5827,991,5503])) (.B 257 [3,43] (.U 751 [4111,4831,7873,823,751,991]) (.B 281 [47,3] (.U 823 [1123,4831,7873,823,991,5503]) (.B 383 [3] (.U 751 [1531,4831,7873,823,751,991,5503]) (.B 563 [47,3] (.U 823 [2251,4831,7873,823,991,5503]) (.B 617 [103,3] (.U 751 [2467,4831,7873,751,991,5503]) (.B 743 [3,31] (.U 751 [2971,4831,26161,823,751,5503]) (.B 751 [47] (.B 761 [127,3] (.U 823 [1252605,6007,4831,823,991,5503]) (.U 823 [6007,1811,1523,823,1031,991,1031])) (.B 761 [127,3] (.U 823 [1252605,4831,823,5827,991,5503]) (.U 823 [1811,1523,823,5827,1031,991,1031])))))))))) (.B 191 [3] (.U 607 [78691,7873,823,751,607,991,5503]) (.B 227 [3,19] (.U 751 [907,7873,823,751,991,5503]) (.B 257 [3,43] (.U 607 [4111,7873,823,751,607,991]) (.B 281 [47,3] (.U 607 [1123,7873,823,607,991,5503]) (.B 383 [3] (.U 607 [1531,7873,823,751,607,991,5503]) (.B 563 [47,3] (.U 607 [2251,7873,823,607,991,5503]) (.B 607 [19] (.B 617 [103,3] (.U 751 [2467,1213,7873,751,991,5503]) (.U 743 [1213,761,823,751,743,743,1031])) (.U 617 [761,617,751,617,911,743,1031]))))))))) (.B 151 [19] (.B 191 [3] (.U 751 [78691,4831,823,751,991,5503]) (.B 257 [3,43] (.U 751 [4111,4831,823,751,991]) (.B 281 [47,3] (.U 823 [1123,4831,823,991,5503]) (.U 383 [1811,617,563,383,743,1031])))) (.B 191 [3] (.U 607 [78691,823,751,607,991,5503]) (.B 227 [3,19] (.U 751 [907,823,751,991,5503]) (.B 257 [3,43] (.U 607 [4111,823,751,607,991]) (.U 281 [617,281,281,607,743,1031]))))))) (.B 113 [3,19] (.U 127 [14011,751,1117,991,1117]) (.B 127 [] (.B 151 [19] (.B 191 [3] (.U 751 [9931,4831,3301,751,1117,991,1117]) (.B 257 [3,43] (.U 751 [4111,4831,3301,751,1663,991]) (.B 281 [47,3] (.U 991 [1123,4831,3301,1117,991,1117]) (.B 311 [3,13] (.U 751 [187843,4831,7873,751,991,5503]) (.U 383 [1811,761,563,383,1117,743,1031]))))) (.B 191 [3] (.U 607 [9931,3301,751,1117,607,991,1117]) (.B 227 [3,19] (.U 751 [907,3301,751,1117,991,1117]) (.B 257 [3,43] (.U 607 [4111,3301,751,1663,607,991]) (.B 281 [47,3] (.U 607 [1123,3301,1117,607,991,1117]) (.U 311 [761,563,311,311,607,743,1031])))))) (.B 151 [19] (.B 191 [3] (.U 751 [9931,4831,751,1117,991,1117]) (.B 257 [3,43] (.U 751 [4111,4831,751,1663,991]) (.U 281 [1811,281,281,311,743,1031]))) (.B 191 [3] (.U 607 [9931,751,1117,607,991,1117]) (.B 227 [3,19] (.U 751 [907,751,1117,991,1117]) (.U 257 [281,257,311,607,743,257])))))))) (.B 61 [31] (.B 71 [3,3] (.B 103 [13] (.B 127 [] (.H 18) (.B 151 [19] (.B 283 [71] (.U 487 [24337,4831,823,487,5503]) (.U 487 [4831,823,12211,487,5503])) (.U 283 [823,283,487,607,5503]))) (.B 127 [] (.B 151 [19] (.B 283 [71] (.U 487 [24337,4831,3301,487,1117,1117]) (.U 487 [4831,3301,3691,487,1117,1117])) (.U 283 [3301,283,487,1117,607,1117])) (.B 151 [19] (.U 283 [4831,283,487,1117,1117]) (.U 283 [283,487,1117,607,1117])))) (.B 103 [13] (.B 113 [3,19] (.B 127 [] (.B 191 [3] (.U 487 [78691,15493,28927,823,487,5503]) (.B 257 [3,43] (.U 487 [4111,15493,28927,823,487]) (.B 383 [3] (.U 487 [1531,15493,28927,823,487,5503]) (.B 487 [61] (.B 617 [103,3] (.U 2467 [2467,15583,626617,28927,5503]) (.B 677 [113,3] (.U 823 [2707,15583,26161,823,5503]) (.U 761 [5843,761,2711,823,761,1031]))) (.U 617 [761,677,617,1951,617,1031]))))) (.B 191 [3] (.U 487 [78691,28927,823,487,5503]) (.B 257 [3,43] (.U 487 [4111,28927,823,487]) (.U 383 [677,617,487,383,1031])))) (.B 127 [] (.B 151 [19] (.B 191 [3] (.B 257 [3,43] (.U 487 [4111,78691,4831,15493,823,487]) (.B 383 [3] (.U 487 [1531,78691,4831,15493,823,487,5503]) (.B 487 [61] (.B 617 [103,3] (.U 2467 [2467,15583,115363,4831,388111,5503]) (.B 761 [127,3] (.U 823 [290701,15583,78691,4831,823,5503]) (.U 823 [5843,4583,1811,1523,823,1031,1031]))) (.B 617 [103,3] (.U 1951 [2467,115363,4831,15493,1951,5503]) (.B 761 [127,3] (.U 823 [185683,78691,4831,823,1951,5503]) (.U 823 [4583,1811,1523,823,1951,1031,1031])))))) (.B 257 [3,43] (.B 383 [3] (.U 487 [1531,4111,4831,15493,823,487]) (.B 487 [61] (.U 617 [5843,3083,1811,761,617,617]) (.U 617 [3083,1811,761,617,1951,617]))) (.B 383 [3] (.B 487 [61] (.B 617 [103,3] (.U 1531 [2467,15583,1531,4831,388873,5503]) (.U 761 [5843,1531,1811,761,823,761,1031])) (.U 617 [1531,1811,761,617,1951,617,1031])) (.B 487 [61] (.B 617 [103,3] (.U 761 [2467,5843,1811,761,761,1031]) (.U 761 [5843,1811,761,823,761,761,773])) (.B 617 [103,3] (.U 761 [2467,1811,761,1951,761,1031]) (.U 761 [1811,761,823,1097,761,761,773])))))) (.B 191 [3] (.B 227 [3,19] (.U 487 [907,78691,15493,823,487,5503]) (.B 257 [3,43] (.U 487 [4111,78691,15493,823,487,607]) (.B 383 [3] (.U 487 [1531,78691,15493,823,487,607,5503]) (.B 487 [61] (.U 607 [5843,4583,761,617,617,607,1031]) (.U 607 [4583,761,617,1951,617,607,1031]))))) (.B 227 [3,19] (.B 257 [3,43] (.U 487 [4111,907,15493,823,487]) (.U 383 [907,761,617,487,383,1031])) (.B 257 [3,43] (.U 383 [3083,761,617,487,383,607]) (.B 383 [3] (.U 487 [1531,761,617,487,617,607,1031]) (.U 487 [761,617,487,617,617,607,773])))))) (.B 151 [19] (.B 191 [3] (.B 257 [3,43] (.U 487 [4111,78691,4831,823,487]) (.U 383 [4583,1811,617,487,383,1031])) (.B 257 [3,43] (.U 383 [3083,1811,617,487,383]) (.U 383 [1811,617,487,383,383,773]))) (.B 191 [3] (.B 227 [3,19] (.U 487 [907,78691,823,487,5503]) (.B 257 [3,43] (.U 487 [4111,78691,823,487,607]) (.U 383 [4583,617,487,383,607,1031]))) (.B 227 [3,19] (.U 257 [907,617,487,257,257]) (.B 257 [3,43] (.U 383 [3083,617,487,383,607]) (.U 383 [617,487,383,383,607,773]))))))) (.B 113 [3,19] (.B 127 [] (.B 191 [3] (.U 487 [9931,3301,28927,487,1117,1117]) (.B 257 [3,43] (.U 487 [4111,3301,28927,487,1663]) (.U 311 [761,677,487,311,311,1031]))) (.U 191 [677,487,191,311,257])) (.B 127 [] (.B 151 [19] (.B 191 [3] (.B 257 [3,43] (.U 487 [4111,9931,4831,3301,487,1663]) (.B 311 [3,13] (.U 487 [75883,115363,4831,15493,487,5503]) (.U 383 [4583,1811,761,487,383,1117,1031]))) (.B 233 [3,3,13] (.U 487 [3727,4831,15493,487,5503]) (.B 257 [3,43] (.U 311 [3083,1811,761,487,311,311]) (.B 311 [3,13] (.U 383 [75883,1811,761,487,383,1031]) (.U 383 [1811,761,487,383,383,467,773]))))) (.B 191 [3] (.B 227 [3,19] (.U 487 [907,9931,3301,487,1117,1117]) (.B 257 [3,43] (.U 487 [4111,9931,3301,487,1663,607]) (.U 311 [4583,761,487,311,311,607,1031]))) (.B 227 [3,19] (.B 257 [3,43] (.U 487 [4111,907,3301,487,1663]) (.U 311 [907,761,487,311,311,1031])) (.B 233 [3,3,13] (.U 487 [3727,15493,487,607,5503]) (.B 257 [3,43] (.U 311 [3083,761,487,311,311,607]) (.U 311 [761,487,311,311,311,607,773])))))) (.B 151 [19] (.B 191 [3] (.U 257 [4583,1811,487,257,311,257]) (.B 233 [3,3,13] (.U 487 [3727,4831,487,5503]) (.B 257 [3,43] (.U 311 [3083,1811,487,311,311]) (.U 311 [1811,487,311,311,311,773])))) (.B 191 [3] (.B 227 [3,19] (.U 487 [907,9931,487,1117,1117]) (.U 257 [4583,487,257,311,607,257])) (.B 227 [3,19] (.U 257 [907,487,257,311,257]) (.U 233 [487,233,233,233,607,257])))))))) (.B 71 [3,3] (.B 103 [13] (.B 127 [] (.U 151 [7873,823,283,151,991,5503]) (.U 151 [823,283,151,991,5503])) (.U 127 [283,1117,151,991,1117])) (.B 103 [13] (.B 113 [3,19] (.B 127 [] (.U 191 [761,677,617,191,743,257]) (.U 191 [677,617,191,743,257])) (.B 127 [] (.B 151 [19] (.B 191 [3] (.U 257 [4583,1811,761,617,257,743,257]) (.B 257 [3,43] (.U 383 [3083,1811,761,617,383,743]) (.U 383 [1811,761,617,383,383,557,773]))) (.B 191 [3] (.U 227 [4583,761,617,227,227,743,257]) (.B 227 [3,19] (.U 257 [907,761,617,257,743,257]) (.U 257 [761,617,257,257,607,557,257])))) (.B 151 [19] (.U 191 [1811,617,191,191,557,257]) (.U 191 [617,191,191,227,557,257])))) (.B 113 [3,19] (.U 127 [677,191,311,743,257]) (.B 127 [] (.B 151 [19] (.B 191 [3] (.U 257 [4583,1811,761,257,311,743,257]) (.U 233 [1811,761,233,233,233,557,257])) (.B 191 [3] (.U 227 [4583,761,227,311,227,743,257]) (.U 227 [761,227,227,233,227,557,257]))) (.U 151 [191,191,233,151,557,257])))))))

theorem hvalid : compTree.valid = true := by rfl
theorem hcert2 : checkCert compTree cert2 44 43 [3,3,13,19,31,43] [43] [37] = true := by decide
theorem hcert1 : checkCert compTree cert1 38 37 [3,3,11,13,31,37] [37] [] = true := by decide

end Erdos1052H1Cert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro X hXprime h3 hord hmark
  dsimp only
  intro hS hgap
  by_cases h37 : 37 ∈ X
  · refine Erdos1052H1Cert.cert_sound Erdos1052H1Cert.hvalid hXprime h3 hord hS hgap
      Erdos1052H1Cert.cert1 38 37 [3,3,11,13,31,37] [37] [] Erdos1052H1Cert.hcert1
      (by simp) (by simp) (by decide) (by simpa using h37) (by simp)
      (by decide) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [Finset.mem_sdiff, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton, not_and, not_not]
        intro hrX
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; have := (hXprime 3 hrX).2; omega
        · exfalso; have := (hXprime 3 hrX).2; omega
        · exfalso; have := (hXprime 11 hrX).2; omega
        · exfalso; have := (hXprime 13 hrX).2; omega
        · exfalso; have := (hXprime 31 hrX).2; omega
        · rfl) ?_ ?_
    · have hdiff : X \ ([37] : List ℕ).toFinset = X.erase 37 := by
        ext p; simp [and_comm]
      rw [hdiff]
      have hsplit := Finset.add_sum_erase X (fun p => (p + 1).factorization 3) h37
      have h37v : (37 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      change ∑ q ∈ X.erase 37, (q + 1).factorization 3 ≤ 2
      omega
    · intro r hr3
      have hvr := hord r hr3
      have hdiff : X \ ([37] : List ℕ).toFinset = X.erase 37 := by
        ext p; simp [and_comm]
      rw [hdiff]
      have hsplit := Finset.add_sum_erase X (fun p => (p + 1).factorization r) h37
      by_cases hr37 : r = 37
      · subst hr37
        simp only [Finset.notMem_erase, ↓reduceIte, h37, true_or] at hvr ⊢
        have : ([3,3,11,13,31,37] : List ℕ).count 37 = 1 := by decide
        omega
      · simp only [Finset.mem_erase, hr37, ne_eq, not_false_eq_true, true_and]
        by_cases hrX : r ∈ X
        · simp only [hrX, true_or, ↓reduceIte] at hvr ⊢; omega
        · simp only [hrX, false_or, ↓reduceIte] at hvr ⊢
          by_cases h11 : r = 11
          · subst h11; have : ([3,3,11,13,31,37] : List ℕ).count 11 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte] at hvr; omega
          by_cases h13 : r = 13
          · subst h13; have : ([3,3,11,13,31,37] : List ℕ).count 13 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          by_cases h19 : r = 19
          · subst h19
            have h37v : (37 + 1).factorization 19 = 1 := by
              have : 37 + 1 = 2 * 19 := by norm_num
              rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                Nat.Prime.factorization (by norm_num : Nat.Prime 2),
                Nat.Prime.factorization (by norm_num : Nat.Prime 19)]
              simp
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          by_cases h31 : r = 31
          · subst h31; have : ([3,3,11,13,31,37] : List ℕ).count 31 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          have hnot : r ∉ ({11, 13, 19, 31} : Finset ℕ) := by
            simp [h11, h13, h19, h31]
          simp only [hnot, ↓reduceIte] at hvr; omega
  · have h43 : 43 ∈ X := hmark.resolve_left h37
    refine Erdos1052H1Cert.cert_sound Erdos1052H1Cert.hvalid hXprime h3 hord hS hgap
      Erdos1052H1Cert.cert2 44 43 [3,3,13,19,31,43] [43] [37] Erdos1052H1Cert.hcert2
      (by simp) (by simp) (by decide) (by simpa using h43) (by simpa using h37)
      (by decide) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [Finset.mem_sdiff, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton, not_and, not_not]
        intro hrX
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; have := (hXprime 3 hrX).2; omega
        · exfalso; have := (hXprime 3 hrX).2; omega
        · exfalso; have := (hXprime 13 hrX).2; omega
        · exfalso; have := (hXprime 19 hrX).2; omega
        · exfalso; have := (hXprime 31 hrX).2; omega
        · rfl) ?_ ?_
    · have hdiff : X \ ([43] : List ℕ).toFinset = X.erase 43 := by
        ext p; simp [and_comm]
      rw [hdiff]
      have hsplit := Finset.add_sum_erase X (fun p => (p + 1).factorization 3) h43
      have h43v : (43 + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      change ∑ q ∈ X.erase 43, (q + 1).factorization 3 ≤ 2
      omega
    · intro r hr3
      have hvr := hord r hr3
      have hdiff : X \ ([43] : List ℕ).toFinset = X.erase 43 := by
        ext p; simp [and_comm]
      rw [hdiff]
      have hsplit := Finset.add_sum_erase X (fun p => (p + 1).factorization r) h43
      by_cases hr43 : r = 43
      · subst hr43
        simp only [Finset.notMem_erase, ↓reduceIte, h43, true_or] at hvr ⊢
        have : ([3,3,13,19,31,43] : List ℕ).count 43 = 1 := by decide
        omega
      · simp only [Finset.mem_erase, hr43, ne_eq, not_false_eq_true, true_and]
        by_cases hrX : r ∈ X
        · simp only [hrX, true_or, ↓reduceIte] at hvr ⊢; omega
        · simp only [hrX, false_or, ↓reduceIte] at hvr ⊢
          by_cases h11 : r = 11
          · subst h11
            have h43v : (43 + 1).factorization 11 = 1 := by
              have : 43 + 1 = 2^2 * 11 := by norm_num
              rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                Erdos1052H1Cert.factorization_two_pow_ne (by norm_num), zero_add,
                Nat.Prime.factorization (by norm_num : Nat.Prime 11)]
              simp
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte] at hvr; omega
          by_cases h13 : r = 13
          · subst h13; have : ([3,3,13,19,31,43] : List ℕ).count 13 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          by_cases h19 : r = 19
          · subst h19; have : ([3,3,13,19,31,43] : List ℕ).count 19 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          by_cases h31 : r = 31
          · subst h31; have : ([3,3,13,19,31,43] : List ℕ).count 31 = 1 := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte] at hvr; omega
          have hnot : r ∉ ({11, 13, 19, 31} : Finset ℕ) := by
            simp [h11, h13, h19, h31]
          simp only [hnot, ↓reduceIte] at hvr; omega
