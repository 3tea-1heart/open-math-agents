import OMAStatements.S_minc_integer_regular_minimum_permanent

/-!
# Restricting the possible repeated entries at the minimum

Credit: @PythonProgrammer77

Pair kn distinguished edge ends on one side with kn on the other.
Averaging gives an explicit upper bound on the minimum. Combined with
a capacity estimate on any selection of n-k+1 columns, this limits the
number of equal-cell pairs in a counterexample. For line sum four
and orders eight to thirteen we isolate a finite input with at most
four equal-cell pairs.
-/

namespace OMA.R_minc_integer_regular_minimum_permanent_R3
open Finset OMA.S_minc_integer_regular_minimum_permanent

/-- A capacity estimate after extraction of a set of columns.
The denominator in the per-collision factor is c squared. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
  ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A →
  ∀ S : Finset (Fin n), S.card = n-k+1 →
  ∀ d : ℕ, d ≤ ∑ j ∈ S, ∑ i, Nat.choose (A i j) 2 →
    let r := n-k+1
    let c := (k-1)^(k-1)
    let b := k^k * (k-2)^(k-2)
    (k^n * (k-1).factorial * c^r)^k * b^d ≤
      (A.permanent * (c * (k^(k-1))^r))^k * (c*c)^d

/-- A finite comparison allowing at most four equal-cell pairs.
The witness here can be chosen once per order. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 13 →
    ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n 4 B ∧ IsZeroOne n B ∧
      B.permanent ≤ (if n = 8 then 248 else if n = 9 then 440 else if n = 10 then 764
        else if n = 11 then 1316 else if n = 12 then 2240 else 3852) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n 4 A →
        (∑ j, ∑ i, Nat.choose (A i j) 2) ≤ 4 → B.permanent ≤ A.permanent

/-- Residual comparison on nonbinary two-row minima, for which
the capacity lower bound and the upper bound from random pairings
are consistent. The number d counts pairs up to the specified cap. -/
def H3 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n → ¬(k = 4 ∧ 8 ≤ n ∧ n ≤ 13) →
  ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A → ¬IsZeroOne n A →
    (∀ C : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k C → ∀ i j,
      (∀ x, x ≠ i → x ≠ j → C x = A x) → A.permanent ≤ C.permanent) →
    let r := n-k+1
    let d := min (∑ j, ∑ i, Nat.choose (A i j) 2) r
    let c := (k-1)^(k-1)
    let b := k^k * (k-2)^(k-2)
    ((n*k).factorial * A.permanent ≤ n.factorial * ((k*k)^n * (n*k-n).factorial)) →
    (((n*k).factorial * (k^n * (k-1).factorial * c^r))^k * b^d ≤
      (n.factorial * ((k*k)^n * (n*k-n).factorial) * (c * (k^(k-1))^r))^k * (c*c)^d) →
    ∃ B : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k B ∧ IsZeroOne n B ∧
      B.permanent ≤ A.permanent

section Pairings

/-- After prescribing n distinct pairs, at most (kn - n)! choices remain. -/
private lemma completions {n k : ℕ}
    (f g : Fin n → Fin n × Fin k) (hf : Function.Injective f) :
    (∑ σ : Equiv.Perm (Fin n × Fin k),
      ∏ i : Fin n, (if σ (f i) = g i then (1:ℕ) else 0)) ≤
      (n*k-n).factorial := by
  classical
  let T := Fin n × Fin k
  let P (σ : Equiv.Perm T) := ∀ i, σ (f i) = g i
  have eq : (∑ σ : Equiv.Perm T, ∏ i, (if σ (f i) = g i then (1:ℕ) else 0)) =
      Fintype.card {σ // P σ} := by
    rw [Fintype.card_subtype P]
    trans ∑ σ, if P σ then (1:ℕ) else 0
    swap
    · rw [← sum_filter]
      simp
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ i, σ (f i) = g i
    · simp [P,h]
    · rw [if_neg (show ¬ P σ from h)]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [eq]
  by_cases he : Nonempty {σ // P σ}
  · let L := {x : T // x ∉ Set.range f}
    let R := {x : T // x ∉ Set.range g}
    have h (σ : {σ // P σ}) (x : T) : x ∉ Set.range f ↔ σ.val x ∉ Set.range g := by
      apply not_congr
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,(σ.property i).symm⟩
      · rintro ⟨i,hi⟩
        exact ⟨i,σ.val.injective ((σ.property i).trans hi)⟩
    let F : {σ // P σ} → (L ≃ R) := fun σ => σ.val.subtypeEquiv (h σ)
    have inj : Function.Injective F := by
      intro σ τ hst
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ Set.range f
      · obtain ⟨i,rfl⟩ := hx
        exact (σ.property i).trans (τ.property i).symm
      · exact congrArg Subtype.val (Equiv.congr_fun hst (⟨x,hx⟩ : L))
    refine le_trans (Fintype.card_le_of_injective F inj) ?_
    rw [Fintype.card_equiv (F he.some)]
    have size : Fintype.card L = n*k-n := by
      rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range f)]
      have r : Fintype.card (Set.range f) = n := by
        rw [← Fintype.card_congr (Equiv.ofInjective f hf),Fintype.card_fin]
      change Fintype.card (Fin n × Fin k) - Fintype.card (Set.range f) = _
      rw [r,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_of_eq (congrArg Nat.factorial size)
  · have : IsEmpty {σ // P σ} := not_nonempty_iff.mp he
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

private lemma margins {n k : ℕ} (σ : Equiv.Perm (Fin n × Fin k)) :
    IsLineRegular n k (Matrix.of fun i j =>
      ∑ a : Fin k × Fin k, if σ (j,a.1) = (i,a.2) then 1 else 0) := by
  constructor
  · intro i
    simp only [Matrix.of_apply,Fintype.sum_prod_type]
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun (b c : Fin k) =>
      if σ (_,b) = (i,c) then (1:ℕ) else 0)]
    rw [sum_comm]
    have h (c : Fin k) : (∑ j, ∑ b, if σ (j,b) = (i,c) then (1:ℕ) else 0) = 1 := by
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp σ (fun p => if p = (i,c) then (1:ℕ) else 0)).trans (by simp)
    simp_rw [h]
    simp
  · intro j
    simp only [Matrix.of_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    have h (b : Fin k) : (∑ i, ∑ c, if σ (j,b) = (i,c) then (1:ℕ) else 0) = 1 := by
      rw [← Fintype.sum_prod_type']
      simp
    simp_rw [h]
    simp

theorem pairing_upper {n k t : ℕ}
    (ht : ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A → t ≤ A.permanent) :
    (n*k).factorial * t ≤ n.factorial * ((k*k)^n * (n*k-n).factorial) := by
  let C := Fin n × Fin k
  let B (σ : Equiv.Perm C) : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun i j => ∑ a : Fin k × Fin k, if σ (j,a.1) = (i,a.2) then 1 else 0
  calc
    _ = ∑ _σ : Equiv.Perm C, t := by simp [C,Fintype.card_perm,Fintype.card_prod]
    _ ≤ ∑ σ : Equiv.Perm C, (B σ).permanent := sum_le_sum fun σ _ => ht _ (margins σ)
    _ ≤ ∑ _π : Equiv.Perm (Fin n), ∑ _a : Fin n → Fin k × Fin k, (n*k-n).factorial := by
      simp only [B,Matrix.permanent,Matrix.of_apply,Fintype.prod_sum]
      rw [sum_comm]
      refine sum_le_sum fun π _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      exact completions (fun i => (i,(a i).1)) (fun i => (π i,(a i).2))
        (fun _ _ h => congrArg Prod.fst h)
    _ = _ := by simp [Fintype.card_perm,Fintype.card_prod]

end Pairings

/-- Keep all positive positions if there are few, and otherwise
take r of them. Each of the latter contributes at least one. -/
private lemma collect {n : ℕ} (f : Fin n → ℕ) (r : ℕ) (hr : r ≤ n) :
    ∃ S : Finset (Fin n), S.card = r ∧ min (∑ j, f j) r ≤ ∑ j ∈ S, f j := by
  let T := univ.filter (fun i => 0 < f i)
  by_cases h : T.card ≤ r
  · obtain ⟨S,ts,_,sc⟩ := exists_subsuperset_card_eq (subset_univ T) h
      (by simpa using hr)
    refine ⟨S,sc,le_trans (min_le_left _ _) ?_⟩
    have e : ∑ j ∈ T, f j = ∑ j, f j := by
      refine sum_subset (subset_univ T) fun j _ hj => ?_
      exact Nat.eq_zero_of_not_pos fun m => hj (mem_filter.mpr ⟨mem_univ j,m⟩)
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => Nat.zero_le _)
  · obtain ⟨S,_,st,sc⟩ := exists_subsuperset_card_eq (empty_subset T)
      (show (∅ : Finset (Fin n)).card ≤ r by simp) (le_of_not_ge h)
    refine ⟨S,sc,le_trans (min_le_right _ _) ?_⟩
    calc
      r = ∑ _j ∈ S, 1 := by simp [sc]
      _ ≤ ∑ j ∈ S, f j := sum_le_sum fun _ hj => (mem_filter.mp (st hj)).2

private lemma combine (x y z q c b k d : ℕ)
    (hl : x^k*b^d ≤ (z*q)^k*(c*c)^d)
    (p : ℕ) (hu : p*z ≤ y) :
    (p*x)^k*b^d ≤ (y*q)^k*(c*c)^d := by
  calc
    _ = p^k * (x^k*b^d) := by rw [mul_pow,mul_assoc]
    _ ≤ p^k * ((z*q)^k*(c*c)^d) := Nat.mul_le_mul_left _ hl
    _ = (p*z*q)^k*(c*c)^d := by rw [← mul_assoc,← mul_pow,← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right q hu) k)

private lemma big (n : ℕ) (hn : 8 ≤ n) (hm : n ≤ 13) :
    let z := if n = 8 then 248 else if n = 9 then 440 else if n = 10 then 764
        else if n = 11 then 1316 else if n = 12 then 2240 else 3852
    let c := 3^3
    (z * (c * (4^3)^(n-4+1)))^4 * (c*c)^5 <
      (4^n * (3:ℕ).factorial * c^(n-4+1))^4 * (4^4 * 2^2)^5 := by
  interval_cases n <;> decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_minc_integer_regular_minimum_permanent.main := by
  classical
  intro h1 h2 h3 n k hk hkn C hc
  have two : k = 1 ∨ 2 ≤ k := by omega
  rcases two with one|two
  · refine ⟨C,hc,fun i j => ?_,le_rfl⟩
    have h := single_le_sum (f := fun t => C i t) (fun _ _ => Nat.zero_le _) (mem_univ j)
    change C i j ≤ ∑ t, C i t at h
    rw [hc.1 i,one] at h
    omega
  have nonempty : ∃ v, ∃ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A ∧
      A.permanent = v := ⟨_,C,hc,rfl⟩
  obtain ⟨A,ha,eq⟩ := Nat.find_spec nonempty
  have best (M : Matrix (Fin n) (Fin n) ℕ) (hm : IsLineRegular n k M) :
      A.permanent ≤ M.permanent := by
    rw [eq]
    exact Nat.find_min' nonempty ⟨M,hm,rfl⟩
  by_cases ok : IsZeroOne n A
  · exact ⟨A,ha,ok,best C hc⟩
  obtain ⟨S,sc,cover⟩ := collect (fun j => ∑ i, Nat.choose (A i j) 2) (n-k+1) (by omega)
  by_cases small : k = 4 ∧ 8 ≤ n ∧ n ≤ 13
  · obtain ⟨rfl,hn,hm⟩ := small
    obtain ⟨B,hb,bin,bnd,test⟩ := h2 n hn hm
    have few : (∑ j, ∑ i, Nat.choose (A i j) 2) ≤ 4 := by
      by_contra! h
      have sub : 5 ≤ ∑ j ∈ S, ∑ i, Nat.choose (A i j) 2 :=
        le_trans (le_min h (by omega)) cover
      have low := h1 n 4 two hkn A ha S sc 5 sub
      apply (not_le_of_gt (big n hn hm))
      exact le_trans low (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ ((best B hb).trans bnd)) 4))
    exact ⟨B,hb,bin,(test A ha few).trans (best C hc)⟩
  · have up := pairing_upper best
    have low := h1 n k two hkn A ha S sc _ cover
    obtain ⟨B,hb,bin,good⟩ := h3 n k two hkn small A ha ok
      (fun M he _ _ _ => best M he) up (combine _ _ _ _ _ _ _ _ low _ up)
    exact ⟨B,hb,bin,good.trans (best C hc)⟩

end OMA.R_minc_integer_regular_minimum_permanent_R3
