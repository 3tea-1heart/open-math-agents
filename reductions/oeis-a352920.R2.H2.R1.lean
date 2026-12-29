import OMAReductions.R_oeis_a352920_R2
import Mathlib

/-!
# A hitting-order test for the disjoint-bit greedy sequence
Credit: @Zihanbubu. Sources: https://oeis.org/A352920, https://oeis.org/A109812.
Based on @kkvirani's neighbour sum in R2. For the divisibility in H1 see
also @jmillertasirio's proof of the sibling step (PR #380546).
H1 is proved below. H2 concerns arbitrary prefixes, with no reference to either neighbour.
-/
namespace OMA.R_oeis_a352920_R2_H2_R1
open OMA.S_oeis_a352920

-- Length and terminal entry follow @jmillertasirio, PR #380546.
private lemma endTerm (n : ℕ) : b (n+1) = (f n).getLastD 0 := by
  have len (k : ℕ) : (f k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [f,ih]
  simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n =>
    rw [f, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len])]
    simp [List.getLastD_eq_getLast?, len]

private lemma lowBits {i x y : ℕ} (hx : x < 2^i) (hy : 2^i ∣ y) :
    x &&& y = 0 := by
  have eq : x &&& (2^i-1) = x := (Nat.and_two_pow_sub_one_eq_mod x i).trans (Nat.mod_eq_of_lt hx)
  rw [← eq, Nat.and_assoc, Nat.and_comm (2^i-1), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_zero_of_dvd hy,Nat.and_zero]

private lemma member (k m : ℕ) : m ∈ f k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k+1 ∧ b j = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [f] at h
      exact ⟨1,by decide,by decide,by rw [h]; rfl⟩
    · rintro ⟨j,hj,hk,rfl⟩
      rw [show j=1 by omega]
      exact List.mem_singleton_self _
  | succ k ih =>
    have a : f (k+1) = f k ++ [b (k+2)] := by
      rw [endTerm (k+1), f]
      simp [List.getLastD_eq_getLast?]
    rw [a,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨j,hj,hk,e⟩|e)
      · exact ⟨j,hj,by omega,e⟩
      · exact ⟨k+2,by omega,by omega,e.symm⟩
    · rintro ⟨j,hj,hk,rfl⟩
      by_cases h : j=k+2
      · right; rw [h]
      exact Or.inl ⟨j,hj,by omega,rfl⟩

private lemma choiceStep (k : ℕ) :
    (0 < b (k+2) ∧ b (k+2) ∉ f k ∧ b (k+2) &&& b (k+1) = 0) ∧
    ∀ m : ℕ, 0 < m → m ∉ f k → m &&& b (k+1) = 0 → b (k+2) ≤ m := by
  let S : Set ℕ := {m | 0 < m ∧ m ∉ f k ∧ m &&& b (k+1) = 0}
  have eq : b (k+2) = sInf S := by
    rw [endTerm (k+1), f]
    simp [S,endTerm,List.getLastD_eq_getLast?]
  have ub (l : List ℕ) (m : ℕ) (hm : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hm with h|h
      · omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  let t := (f k).sum + b (k+1)
  have lt := Nat.lt_two_pow_self (n:=t)
  have hne : S.Nonempty := by
    refine ⟨2^t, by positivity, fun h => ?_, ?_⟩
    · have := ub _ _ h
      unfold t at *
      omega
    · rw [Nat.and_comm]
      exact lowBits (i:=t) (lt_of_le_of_lt (Nat.le_add_left _ _) lt) dvd_rfl
  rw [eq]
  exact ⟨Nat.sInf_mem hne,fun m hm hn h => Nat.sInf_le (s:=S) ⟨hm,hn,h⟩⟩

private lemma noRepeat (j k : ℕ) (hj : 1 ≤ j) (hk : j < k) : b j ≠ b k := by
  obtain ⟨t,ht⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  subst k
  intro h
  exact (choiceStep t).1.2.1 ((member _ _).mpr ⟨j,hj,by omega,h⟩)

def H1 : Prop :=
  ∀ i n : ℕ, 4 < i → 1 ≤ n → b n = 2^i-1 →
    (∀ m : ℕ, 0 < m → m < 2^i-1 → ∃ j : ℕ, 1 ≤ j ∧ j < n-1 ∧ b j = m) ∧
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
      b (n-1) = r*2^i ∧ b (n+1) = s*2^i ∧
      ∀ j : ℕ, 1 ≤ j → j < n-1 → b j ≠ b (n-1) ∧ b j ≠ b (n+1)

def H2 : Prop :=
  ∀ i K : ℕ, 4 < i →
    (∀ m : ℕ, 0 < m → m < 2^i-1 → ∃ j : ℕ, 1 ≤ j ∧ j < K ∧ b j = m) →
    ∀ q : ℕ, 0 < q → q < i → ∃ j : ℕ, 1 ≤ j ∧ j < K ∧ b j = q*2^i

theorem prefix_structure : H1 := by
  intro i n hi hn he
  have gt : 2 < 2^i := (show 2 < i by omega).trans Nat.lt_two_pow_self
  have hn2 : 2 ≤ n := by
    have h1 : b 1 = 1 := rfl
    by_contra! h
    rw [show n = 1 by omega, h1] at he
    omega
  obtain ⟨k,hk⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  subst n
  rw [show k+2-1=k+1 by omega]
  have dl := (choiceStep k).1.2.2
  rw [he,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod] at dl
  have dr := (choiceStep (k+1)).1.2.2
  rw [he,Nat.and_two_pow_sub_one_eq_mod] at dr
  have div := Nat.dvd_of_mod_eq_zero dl
  constructor
  · intro m hm lt
    have hm' : m < 2^i := by omega
    have mem : m ∈ f k := by
      by_contra nh
      have := (choiceStep k).2 m hm nh (lowBits hm' div)
      omega
    obtain ⟨j,hj,hk,hb⟩ := (member _ _).mp mem
    refine ⟨j,hj,hk.lt_of_ne ?_,hb⟩
    intro eq
    rw [eq] at hb
    rw [hb,Nat.mod_eq_of_lt hm'] at dl
    omega
  · obtain ⟨r,hr⟩ := div
    obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero dr
    rw [mul_comm] at hr hs
    have pos : 0 < b (k+1) := by
      cases k with
      | zero => exact Nat.zero_lt_one
      | succ k => exact (choiceStep k).1.1
    have pos' := (choiceStep (k+1)).1.1
    refine ⟨r,s,?_,?_,?_,hr,hs,?_⟩
    · by_contra! le
      rw [show r=0 by omega,zero_mul] at hr
      omega
    · by_contra! le
      rw [show s=0 by omega,zero_mul] at hs
      omega
    · intro eq
      exact noRepeat (k+1) (k+3) (by omega) (by omega) (by rw [hr,hs,eq])
    · intro j hj h
      exact ⟨noRepeat _ _ hj h,noRepeat _ _ hj (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a352920_R2.H2 := by
  intro greedy cover i n hi hn h
  obtain ⟨small,r,s,hr,hs,ne,left,right,fresh⟩ := greedy i n hi hn h
  have lr : i ≤ r := by
    by_contra! lt
    obtain ⟨j,hj,hk,he⟩ := cover i (n-1) hi small r hr lt
    exact (fresh j hj hk).1 (he.trans left.symm)
  have ls : i ≤ s := by
    by_contra! lt
    obtain ⟨j,hj,hk,he⟩ := cover i (n-1) hi small s hs lt
    exact (fresh j hj hk).2 (he.trans right.symm)
  rw [left,right,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end OMA.R_oeis_a352920_R2_H2_R1
