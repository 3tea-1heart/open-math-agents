import OMAReductions.R_oeis_a373998_R1_H3_R1
import Mathlib

/-!
# Reaching prime powers and a two-term criterion
Credit: @Zihanbubu.
Scott R. Shannon's sequence https://oeis.org/A373998.
I use the forward properties proved by @Marwangasser1 and
the observation in @asieke's order proof (#167441) that the
minimum can be tested on any unused eligible integer.
The proof of coverage of every prime power below does not
assume the roughness criterion.
-/

namespace OMA.R_oeis_a373998_R1_H3_R1_H2_R1
open OMA.S_oeis_a373998

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d694702c1320017dce371fb66013487cfac14217/proofs/oeis-a373998.R1.H3.R1.H1.lean
-- Credit: @Marwangasser1, #345973. Adapted through forward, with
-- the list invariant inlined and the statement written out.
private lemma le_list_sum : ∀ {x : ℕ} {L : List ℕ}, x ∈ L → x ≤ L.sum
  | _, [], h => by cases h
  | _, _ :: _, List.Mem.head _ => Nat.le_add_right _ _
  | _, _ :: _, List.Mem.tail _ h => le_trans (le_list_sum h) (Nat.le_add_left _ _)

private lemma inv_terms (k : ℕ) :
  (terms k).length = k + 4 ∧
  (terms k).Nodup ∧
  (∀ x ∈ (terms k), 0 < x) ∧
  1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 ∧ 1 < (terms k).getD 2 0 ∧
  Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 1 0) ∧
  Nat.Coprime ((terms k).getD 0 0) ((terms k).getD 2 0) ∧
  Nat.Coprime ((terms k).getD 1 0) ((terms k).getD 2 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
    intro x hx
    simp [terms] at hx
    omega
  | succ k ih =>
    rcases ih with ⟨hlen, hnod, hpos, h0, h1, h2, hc01, hc02, hc12⟩
    have hshape : ∃ u v w rest, terms k = u :: v :: w :: rest := by
      rcases h : terms k with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
      · simp [h] at hlen
      · simp [h] at hlen
      · simp [h] at hlen
      · exact ⟨u, v, w, rest, rfl⟩
    obtain ⟨u, v, w, rest, hL⟩ := hshape
    rw [hL] at hlen hnod hpos h0 h1 h2 hc01 hc02 hc12
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 hc01 hc02 hc12
    let S : Set ℕ :=
      {m : ℕ | 0 < m ∧ m ∉ u :: v :: w :: rest ∧
        Nat.Coprime m u ∧ Nat.Coprime m v ∧
        ∃ x ∈ rest.cons w, 1 < Nat.gcd m x}
    have hS_ne : S.Nonempty := by
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((u :: v :: w :: rest).sum + 1)
      have hq_pos : 0 < q := hq_prime.pos
      have hu_lt : u < q := by
        have := le_list_sum (L := u :: v :: w :: rest) (x := u) (by simp)
        omega
      have hv_lt : v < q := by
        have := le_list_sum (L := u :: v :: w :: rest) (x := v) (by simp)
        omega
      have hq_cu : Nat.Coprime q u :=
        hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      have hq_cv : Nat.Coprime q v :=
        hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      refine ⟨w * q, ?_, ?_, ?_, ?_, w, by simp, ?_⟩
      · exact Nat.mul_pos (by omega) hq_pos
      · intro hmem
        have hle := le_list_sum hmem
        have hwq : q ≤ w * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      · exact Nat.Coprime.mul_left hc02.symm hq_cu
      · exact Nat.Coprime.mul_left hc12.symm hq_cv
      · rw [Nat.gcd_eq_right (dvd_mul_right w q)]
        exact h2
    have hmem_next : «next» (terms k) ∈ S := by
      have heq : «next» (terms k) = sInf S := by
        simp [«next», hL, S]
      rw [heq]
      exact Nat.sInf_mem hS_ne
    obtain ⟨hm_pos, hm_notmem, hm_cu, hm_cv, x, _, hx_gcd⟩ := hmem_next
    have hm_gt : 1 < «next» (terms k) :=
      lt_of_lt_of_le hx_gcd (Nat.gcd_le_left x hm_pos)
    rw [hL] at hm_pos hm_notmem hm_cu hm_cv hm_gt
    rw [terms, hL]
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hm_notmem, hnod⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hm_pos
      · exact hpos y hy'
    · simpa using hm_gt
    · simpa using h0
    · simpa using h1
    · simpa using hm_cu
    · simpa using hm_cv
    · simpa using hc01

private lemma a_eq_getElem (k n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k + 4) :
    a n = (terms k)[k + 4 - n]'(by have := (inv_terms k).1; omega) := by
  induction k with
  | zero =>
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [a, terms]
  | succ k ih =>
    by_cases htop : n = k + 5
    · subst htop
      have hn4 : ¬ (k + 5 ≤ 4) := by omega
      have hsub : k + 5 - 4 = k + 1 := by omega
      simp [a, hn4, hsub, terms]
    · have hle : n ≤ k + 4 := by omega
      have hidx : k + 1 + 4 - n = (k + 4 - n) + 1 := by omega
      rw [ih hle]
      simp [terms, hidx]

private lemma forward : Set.MapsTo a {n : ℕ | 1 ≤ n} {n | 1 ≤ n} ∧
    Set.InjOn a {n : ℕ | 1 ≤ n} := by
  constructor
  · intro n hn
    change 1 ≤ n at hn
    have heq := a_eq_getElem n n hn (by omega)
    have hlen : n + 4 - n < (terms n).length := by have := (inv_terms n).1; omega
    have hmem : (terms n)[n + 4 - n]'hlen ∈ terms n := List.getElem_mem hlen
    have hpos : 0 < a n := by
      rw [heq]
      exact (inv_terms n).2.2.1 _ hmem
    change 1 ≤ a n
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    change 1 ≤ n₁ at hn₁
    change 1 ≤ n₂ at hn₂
    let k := max n₁ n₂
    have hk1 : n₁ ≤ k + 4 := by omega
    have hk2 : n₂ ≤ k + 4 := by omega
    have hlen1 : k + 4 - n₁ < (terms k).length := by have := (inv_terms k).1; omega
    have hlen2 : k + 4 - n₂ < (terms k).length := by have := (inv_terms k).1; omega
    have h1 := a_eq_getElem k n₁ hn₁ hk1
    have h2 := a_eq_getElem k n₂ hn₂ hk2
    have hget : (terms k)[k + 4 - n₁]'hlen1 = (terms k)[k + 4 - n₂]'hlen2 := by
      rw [← h1, ← h2, heq]
    have hidx : k + 4 - n₁ = k + 4 - n₂ :=
      (List.Nodup.getElem_inj_iff (inv_terms k).2.1).mp hget
    omega


-- New arguments for the range.
private lemma late (m : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, m < a n := by
  induction m with
  | zero => exact ⟨1, by decide, fun _ hn => forward.1 hn⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases hhit : ∃ j ≥ N, a j = m+1
    · obtain ⟨j,hj,he⟩ := hhit
      refine ⟨j+1, by omega, ?_⟩
      intro n hn
      have hm := h n (by omega)
      by_contra! bad
      have hn' : n = j := forward.2 (show 1 ≤ n by omega) (show 1 ≤ j by omega)
        (show a n = a j by omega)
      omega
    · refine ⟨N,hN,?_⟩
      intro n hn
      have hm := h n hn
      by_contra! bad
      exact hhit ⟨n,hn,by omega⟩

private lemma prefix_mem (m k : ℕ) :
    m ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+4 ∧ a j = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨4,by decide,by decide,rfl⟩
      · exact ⟨3,by decide,by decide,rfl⟩
      · exact ⟨2,by decide,by decide,rfl⟩
      · exact ⟨1,by decide,by decide,rfl⟩
    · rintro ⟨j,hj,h,rfl⟩
      interval_cases j <;> decide
  | succ k ih =>
    have ht : a (k+5) = «next» (terms k) := by
      rw [a, if_neg (by omega), if_neg (by omega), show k+5-4=k+1 by omega, terms]
      rfl
    rw [terms, List.mem_cons, ih, ← ht]
    constructor
    · rintro (rfl|⟨j,hj,h,he⟩)
      · exact ⟨k+5,by omega,by omega,rfl⟩
      · exact ⟨j,hj,by omega,he⟩
    · rintro ⟨j,hj,h,he⟩
      by_cases top : j = k+5
      · exact Or.inl (top ▸ he.symm)
      · exact Or.inr ⟨j,hj,by omega,he⟩

private lemma value (k : ℕ) : «next» (terms k) = a (k+5) := by
  rw [a, if_neg (by omega), if_neg (by omega), show k+5-4=k+1 by omega, terms]
  rfl

private lemma recent (k : ℕ) :
    (a (k+7)).Coprime (a (k+6)) ∧ (a (k+7)).Coprime (a (k+5)) := by
  obtain ⟨_,_,_,_,_,_,hu,hv,_⟩ := inv_terms (k+3)
  rw [← value (k+2), ← value (k+1), ← value k]
  exact ⟨hu,hv⟩

private lemma reach (m j : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (hg : 1 < m.gcd (a j))
    (avail : ∀ B : ℕ, ∃ i ≥ B, m.Coprime (a i) ∧ m.Coprime (a (i+1))) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra! miss
  obtain ⟨N,_,large⟩ := late m
  obtain ⟨i,hi,hu,hv⟩ := avail (N+j+5)
  obtain ⟨k,rfl⟩ : ∃ k, i = k+5 := ⟨i-5, by omega⟩
  apply (not_lt_of_ge _ (large (k+7) (by omega)))
  rw [← value (k+2)]
  unfold «next»
  apply Nat.sInf_le
  refine ⟨hm,?_,?_,?_,a j,?_,hg⟩
  · intro h
    obtain ⟨n,hn,_,he⟩ := (prefix_mem m (k+2)).mp h
    exact miss n hn he
  · rw [← value (k+1)] at hv
    exact hv
  · rw [← value k] at hu
    exact hu
  · exact (prefix_mem _ k).mpr ⟨j,hj,by omega,rfl⟩

private lemma avoid {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ i ≥ B, p.Coprime (a i) ∧ p.Coprime (a (i+1)) := by
  have exclude {x y : ℕ} (hc : x.Coprime y) (hx : p ∣ x) : p.Coprime y :=
    hc.of_dvd_left hx
  by_cases h : p ∣ a (B+7)
  · exact ⟨B+5,by omega,exclude (recent B).2 h,exclude (recent B).1 h⟩
  by_cases h' : p ∣ a (B+8)
  · exact ⟨B+6,by omega,exclude (recent (B+1)).2 h',hp.coprime_iff_not_dvd.mpr h⟩
  exact ⟨B+7,by omega,hp.coprime_iff_not_dvd.mpr h,hp.coprime_iff_not_dvd.mpr h'⟩

private lemma introduced {p : ℕ} (hp : p.Prime) : ∃ j, 1 ≤ j ∧ p ∣ a j := by
  by_contra! miss
  have shared : 1 < Nat.gcd (2*p) (a 2) := by
    change 1 < Nat.gcd (2*p) 2
    rw [Nat.gcd_eq_right (dvd_mul_right 2 p)]
    decide
  obtain ⟨j,hj,he⟩ := reach (2*p) 2 (by have := hp.pos; omega) (by decide) shared
    (fun B => by
      obtain ⟨i,hi,hx,hy⟩ := avoid Nat.prime_two (B+1)
      exact ⟨i, by omega, hx.mul_left (hp.coprime_iff_not_dvd.mpr (miss i (by omega))),
        hy.mul_left (hp.coprime_iff_not_dvd.mpr (miss (i+1) (by omega)))⟩)
  apply miss j hj
  rw [he]
  exact dvd_mul_left p 2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ j : ℕ, 1 ≤ j ∧ a j = p^e

def H2 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧
    ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ a i * a (i+1)

theorem prime_powers : H1 := by
  intro p hp e
  obtain ⟨j,hj,hd⟩ := introduced hp
  cases e with
  | zero => exact ⟨1,by decide,by simp [a]⟩
  | succ k =>
    have hf : p ∣ p^(k+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have hg : 1 < Nat.gcd (p^(k+1)) (a j) := hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)) (Nat.dvd_gcd hf hd))
    apply reach _ j (pow_pos hp.pos _) hj hg
    intro B
    obtain ⟨i,hi,hu,hv⟩ := avoid hp B
    exact ⟨i,hi,hu.pow_left _,hv.pow_left _⟩

theorem main : H1 → H2 → OMA.R_oeis_a373998_R1_H3_R1.H2 := by
  intro powers rough m hm
  change 1 ≤ m at hm
  by_cases h1 : m = 1
  · exact ⟨1,show 1 ≤ 1 by decide,by subst m; rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨j,hj,he⟩ := powers p hp 1
  rw [pow_one] at he
  have hg : 1 < Nat.gcd m (a j) := by
    rw [he,Nat.gcd_eq_right hd]
    exact hp.one_lt
  apply reach m j hm hj hg
  intro B
  obtain ⟨i,hi,h⟩ := rough (B+m)
  have cop : m.Coprime (a i * a (i+1)) := Nat.coprime_of_dvd (by
    intro q hq hqm
    have := Nat.le_of_dvd hm hqm
    exact h q hq (by omega))
  exact ⟨i,by omega,cop.of_dvd_right (dvd_mul_right _ _),
    cop.of_dvd_right (dvd_mul_left _ _)⟩

end OMA.R_oeis_a373998_R1_H3_R1_H2_R1
