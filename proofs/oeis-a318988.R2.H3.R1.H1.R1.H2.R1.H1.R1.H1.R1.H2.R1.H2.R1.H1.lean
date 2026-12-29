import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @AvPrince26
-- Compare the smallest allowed supports, then use quadratic characters.
-- The last case is excluded by six cubic characters, including the one modulo nine.

namespace Iris27

lemma irisTest (K q k v : ℕ) (hq : q.Prime) (hv : ¬ q ∣ v)
    (period : q-1 ∣ 6*k)
    (table : ∀ i : Fin q, i.val ≠ 0 → i.val^(q-1) ≡ 1 [MOD q])
    (loc : ∃ t : ℕ, K*t^6 ≡ v [MOD q]) :
    K^k ≡ v^k [MOD q] := by
  obtain ⟨t, ht⟩ := loc
  have hn : ¬ q ∣ t := by
    intro hd
    have hz := ((Nat.modEq_zero_iff_dvd.mpr hd).pow 6).mul_left K
    rw [zero_pow (by decide : (6 : ℕ) ≠ 0), mul_zero] at hz
    exact hv (Nat.modEq_zero_iff_dvd.mp (ht.symm.trans hz))
  have hr : t ≡ t%q [MOD q] := (Nat.mod_mod _ _).symm
  have hf := (hr.pow (q-1)).trans
    (table ⟨t%q,Nat.mod_lt _ hq.pos⟩ (fun h => hn (Nat.dvd_of_mod_eq_zero h)))
  obtain ⟨a, ha⟩ := period
  have he := (hf.pow a).mul_left (K^k)
  rw [← pow_mul, ← ha, one_pow, mul_one] at he
  have hk := ht.pow k
  rw [mul_pow, ← pow_mul] at hk
  exact he.symm.trans hk

lemma irisExp (d q k z a b c e f g h i j l n o p r : ℕ)
    (u : 5^k ≡ z^i [MOD q]) (v : 7^k ≡ z^j [MOD q])
    (w : 11^k ≡ z^l [MOD q]) (x : 13^k ≡ z^n [MOD q])
    (y : 17^k ≡ z^o [MOD q]) (t : 19^k ≡ z^p [MOD q])
    (s : d^k ≡ z^r [MOD q]) :
    (5^a*7^b*11^c*13^e*17^f*19^g*d^h)^k ≡
      z^(i*a+j*b+l*c+n*e+o*f+p*g+r*h) [MOD q] := by
  have liftPow {m j : ℕ} (H : m^k ≡ z^j [MOD q]) (b : ℕ) :
      (m^b)^k ≡ z^(j*b) [MOD q] := by
    rw [← pow_mul, Nat.mul_comm b k, pow_mul, pow_mul]
    exact H.pow b
  simp only [mul_pow, pow_add]
  have h₂ := (liftPow u a).mul (liftPow v b)
  have h₃ := h₂.mul (liftPow w c)
  have h₄ := h₃.mul (liftPow x e)
  have h₅ := h₄.mul (liftPow y f)
  have h₆ := h₅.mul (liftPow t g)
  exact h₆.mul (liftPow s h)

lemma irisLog (K q k z m y t : ℕ) (hm : 0 < m)
    (hz : z^m ≡ 1 [MOD q])
    (separate : ∀ i j : Fin m, z^i.val ≡ z^j.val [MOD q] → i.val = j.val)
    (hk : K^k ≡ z^y [MOD q]) (ht : K^k ≡ z^t [MOD q]) :
    y % m = t % m := by
  have reduce (n : ℕ) : z^n ≡ z^(n%m) [MOD q] := by
    have h := (hz.pow (n/m)).mul_left (z^(n%m))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h
    exact h
  exact separate ⟨y%m, Nat.mod_lt y hm⟩ ⟨t%m, Nat.mod_lt t hm⟩
    (((reduce y).symm.trans hk.symm).trans (ht.trans (reduce t)))

open Nat Finset in
lemma irisBlock (S D F : Finset ℕ) (n : ℕ) (size : S.card = 15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2 < q ∧ q ≤ 241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S, q))
    (miss : Disjoint D S) (fc : F.card = 15)
    (lo : ∀ i : Fin (n+1), i.val ∈ F → 0 < i.val)
    (high : ∀ i ∈ F, i ≤ n)
    (cover : ∀ i : Fin (n+1), i.val.Prime → 2 < i.val → i.val ∈ D ∨ i.val ∈ F)
    (bad : 400000000000001*(∏ q ∈ F, q) < 2*400000000000000*(∏ q ∈ F, (q-1))) :
    False := by
  have cmp := OMA.R_oeis_a318988_R2_H3_R1.exchange
    (fun p => p) (fun p => p-1) S F (by omega) (fun p _ => Nat.sub_le _ _) (by
      intro q hq hn p hpf _
      obtain ⟨qp, qlo, _⟩ := hp q hq
      have qhi : n < q := by
        by_contra! hle
        rcases cover ⟨q, Nat.lt_succ_of_le hle⟩ qp qlo with hd | hf
        · exact Finset.disjoint_left.mp miss hd hq
        · exact hn hf
      have phi := high p hpf
      have plo : 0 < p := lo ⟨p, Nat.lt_succ_of_le phi⟩ hpf
      have cross : q*(p-1)+q = (q-1)*p+p := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (p-1).succ = p by omega, show (q-1).succ = q by omega]
      omega)
  have pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hp q hq).1.pos
  have loop : (∏ q ∈ S, q)*(400000000000001*(∏ q ∈ F, q)) <
      (∏ q ∈ S, q)*(400000000000001*(∏ q ∈ F, q)) := by
    calc
      _ < (∏ q ∈ S, q)*(2*400000000000000*(∏ q ∈ F, (q-1))) :=
        Nat.mul_lt_mul_of_pos_left bad pos
      _ = 2*400000000000000*((∏ q ∈ S, q)*(∏ q ∈ F, (q-1))) := by ac_rfl
      _ ≤ 2*400000000000000*((∏ q ∈ S, (q-1))*(∏ q ∈ F, q)) :=
        Nat.mul_le_mul_left _ cmp
      _ = (2*400000000000000*(∏ q ∈ S, (q-1)))*(∏ q ∈ F, q) := by ac_rfl
      _ ≤ (400000000000001*(∏ q ∈ S, q))*(∏ q ∈ F, q) :=
        Nat.mul_le_mul_right _ ratio
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ loop

lemma irisSelect (C : Finset ℕ) (size : C.card=7)
    (sub : ({5,7,11,13,17,19} : Finset ℕ) ⊆ C)
    (hp : ∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239)
    (ratio : 2*(∏ p ∈ C, (p-1)) < ∏ p ∈ C,p) :
    ∃ d : ℕ, (d=23 ∨ d=29 ∨ d=31 ∨ d=37) ∧ C={5,7,11,13,17,19,d} := by
  let B : Finset ℕ := {5,7,11,13,17,19}
  have hsub : B ⊆ C := sub
  have hb : B.card = 6 := by unfold B; decide
  have one : (C \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, size, hb]
  obtain ⟨d, he⟩ := Finset.card_eq_one.mp one
  have hd : d ∈ C \ B := by rw [he]; simp
  obtain ⟨dc, db⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨pr, lo, _⟩ := hp d dc
  have form : C = insert d B := by
    ext p
    constructor
    · intro pc
      by_cases pb : p ∈ B
      · exact Finset.mem_insert.mpr (Or.inr pb)
      have pd : p ∈ C \ B := Finset.mem_sdiff.mpr ⟨pc, pb⟩
      rw [he] at pd
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp pd))
    · intro pi
      rcases Finset.mem_insert.mp pi with rfl | pb
      · exact dc
      · exact hsub pb
  have left : (∏ p ∈ B, (p-1)) = 829440 := by unfold B; decide
  have right : (∏ p ∈ B, p) = 1616615 := by unfold B; decide
  rw [form, Finset.prod_insert db, Finset.prod_insert db, left, right] at ratio
  have bound : d < 40 := by omega
  have choices : ∀ i : Fin 40, i.val.Prime → 5 ≤ i.val →
      i.val ∉ ({5,7,11,13,17,19} : Finset ℕ) →
      i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 := by decide
  refine ⟨d, choices ⟨d, bound⟩ pr lo db, ?_⟩
  rw [form]
  ext p
  simp [B, or_left_comm, or_comm]

lemma irisProduct (d : ℕ) (hd : 23 ≤ d) (e : ℕ → ℕ) :
    (∏ p ∈ ({5,7,11,13,17,19,d} : Finset ℕ), p^(e p)) =
      5^e 5 * 7^e 7 * 11^e 11 * 13^e 13 * 17^e 17 * 19^e 19 * d^e d := by
  simp [Finset.prod_insert, show 5 ≠ d by omega, show 7 ≠ d by omega,
    show 11 ≠ d by omega, show 13 ≠ d by omega, show 17 ≠ d by omega,
    show 19 ≠ d by omega, mul_assoc]

def rhs (q u : ℕ) := if u=0 then q-2 else 2

def tests (S : Finset ℕ) (K u : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 239 → q ∈ S →
    ∃ t : ℕ, K*t^6 ≡ rhs q u [MOD q]

lemma irisRow (K u q k z m i j : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1) (loc : tests S K u) (mem : q ∈ S)
    (prime : q.Prime) (low : 5 ≤ q) (high : q ≤ 239)
    (period : q-1 ∣ 6*k)
    (table : ∀ i : Fin q, i.val ≠ 0 → i.val^(q-1) ≡ 1 [MOD q])
    (hm : 0 < m) (hz : z^m ≡ 1 [MOD q])
    (sep : ∀ a b : Fin m, z^a.val ≡ z^b.val [MOD q] → a.val = b.val)
    (hk : K^k ≡ z^i [MOD q])
    (end0 : (q-2)^k ≡ z^j [MOD q] ∨ u=1)
    (end1 : 2^k ≡ z^j [MOD q] ∨ u=0) :
    i % m = j % m := by
  have hn : ¬ q ∣ rhs q u := by
    have h₁ : 0 < rhs q u := by unfold rhs; split <;> omega
    have h₂ : rhs q u < q := by unfold rhs; split <;> omega
    exact Nat.not_dvd_of_pos_of_lt h₁ h₂
  have he := irisTest K q k _ prime hn period table (loc q prime low high mem)
  refine irisLog _ _ _ _ _ _ _ hm hz sep hk (he.trans ?_)
  rcases hu with hu | hu
  · rw [rhs, if_pos hu]
    exact end0.resolve_right (by omega)
  · rw [rhs, if_neg (by omega)]
    exact end1.resolve_right (by omega)

lemma need23 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,23} : Finset ℕ) S) : False := by
  refine irisBlock S {5,7,11,13,17,19,23} {3,29,31,37,41,43,47,53,59,61,67,71,73,79,83} 83 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact h

lemma need29_31 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : 31 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,29,31} {3,23,37,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need29_37 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : 37 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,29,37} {3,23,31,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need29_41 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : 41 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,29,41} {3,23,31,37,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need29_43 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : 43 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,29,43} {3,23,31,37,41,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need29_47 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : 47 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,29,47} {3,23,31,37,41,43,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma char2_29_3 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=11 ∧ u=1)) :
    (1*a+0*b+1*c+0*e+1*f+0*g+1*h) % 2 = (0+1*u) % 2 := by
  refine irisLog _ 3 1 2 2 _ _ (by decide) (by decide) (by decide)
    (irisExp 29 3 1 2 a b c e f g h 1 0 1 0 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*29^h ≡ 25 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*29^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*29^h ≡ 11 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*29^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)

lemma char2_29_31 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u) (mem : 31 ∈ S) :
    (0*a+0*b+1*c+1*e+1*f+0*g+1*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 31 15 30 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 29 31 15 30 a b c e f g h 0 0 1 1 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_29_37 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u) (mem : 37 ∈ S) :
    (1*a+0*b+0*c+1*e+1*f+1*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 37 18 36 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 29 37 18 36 a b c e f g h 1 0 0 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_29_41 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u) (mem : 41 ∈ S) :
    (0*a+1*b+1*c+1*e+1*f+1*g+1*h) % 2 = (0+0*u) % 2 := by
  refine irisRow _ u 41 20 40 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 29 41 20 40 a b c e f g h 0 1 1 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_29_43 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u) (mem : 43 ∈ S) :
    (1*a+1*b+0*c+0*e+0*f+1*g+1*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 43 21 42 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 29 43 21 42 a b c e f g h 1 1 0 0 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_29_47 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u) (mem : 47 ∈ S) :
    (1*a+0*b+1*c+1*e+0*f+1*g+1*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 47 23 46 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 29 47 23 46 a b c e f g h 1 0 1 1 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma clash29_1 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u)
    (m31 : 31 ∈ S) (m37 : 37 ∈ S) (m41 : 41 ∈ S) (m43 : 43 ∈ S) (m47 : 47 ∈ S) : False := by
  have r3 := char2_29_3 a b c e f g h u base
  have r31 := char2_29_31 a b c e f g h u S hu loc m31
  have r37 := char2_29_37 a b c e f g h u S hu loc m37
  have r41 := char2_29_41 a b c e f g h u S hu loc m41
  have r43 := char2_29_43 a b c e f g h u S hu loc m43
  have r47 := char2_29_47 a b c e f g h u S hu loc m47
  omega

lemma close29 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*29^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*29^h) u)
    (size : S.card=15) (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (dis : Disjoint ({5,7,11,13,17,19,29} : Finset ℕ) S) : False := by
  have m31 := need29_31 S size hp ratio dis
  have m37 := need29_37 S size hp ratio dis
  have m41 := need29_41 S size hp ratio dis
  have m43 := need29_43 S size hp ratio dis
  have m47 := need29_47 S size hp ratio dis
  exact clash29_1 a b c e f g h u S hu base loc m31 m37 m41 m43 m47

lemma need31_23 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 23 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,23} {3,29,37,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_29 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 29 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,29} {3,23,37,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_37 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 37 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,37} {3,23,29,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_41 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 41 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,41} {3,23,29,37,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_43 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 43 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,43} {3,23,29,37,41,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_47 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 47 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,47} {3,23,29,37,41,43,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need31_53_59 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : 53 ∈ S ∨ 59 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,31,53,59} {3,23,29,37,41,43,47,61,67,71,73,79,83,89,97} 97 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma char2_31_3 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=11 ∧ u=1)) :
    (1*a+0*b+1*c+0*e+1*f+0*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisLog _ 3 1 2 2 _ _ (by decide) (by decide) (by decide)
    (irisExp 31 3 1 2 a b c e f g h 1 0 1 0 1 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 25 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 11 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)

lemma char2_31_4 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=11 ∧ u=1)) :
    (0*a+1*b+1*c+0*e+0*f+1*g+1*h) % 2 = (0+1*u) % 2 := by
  refine irisLog _ 4 1 3 2 _ _ (by decide) (by decide) (by decide)
    (irisExp 31 4 1 3 a b c e f g h 0 1 1 0 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 25 [MOD 4] :=
      Nat.ModEq.of_dvd (by decide : 4 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 11 [MOD 4] :=
      Nat.ModEq.of_dvd (by decide : 4 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*31^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)

lemma char2_31_23 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 23 ∈ S) :
    (1*a+1*b+1*c+0*e+1*f+1*g+0*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 23 11 22 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 23 11 22 a b c e f g h 1 1 1 0 1 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_29 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 29 ∈ S) :
    (0*a+0*b+1*c+0*e+1*f+1*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 29 14 28 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 29 14 28 a b c e f g h 0 0 1 0 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_37 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 37 ∈ S) :
    (1*a+0*b+0*c+1*e+1*f+1*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 37 18 36 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 37 18 36 a b c e f g h 1 0 0 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_41 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 41 ∈ S) :
    (0*a+1*b+1*c+1*e+1*f+1*g+0*h) % 2 = (0+0*u) % 2 := by
  refine irisRow _ u 41 20 40 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 41 20 40 a b c e f g h 0 1 1 1 1 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_43 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 43 ∈ S) :
    (1*a+1*b+0*c+0*e+0*f+1*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 43 21 42 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 43 21 42 a b c e f g h 1 1 0 0 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_47 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 47 ∈ S) :
    (1*a+0*b+1*c+1*e+0*f+1*g+1*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 47 23 46 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 47 23 46 a b c e f g h 1 0 1 1 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_53 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 53 ∈ S) :
    (1*a+0*b+0*c+0*e+0*f+1*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 53 26 52 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 53 26 52 a b c e f g h 1 0 0 0 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_31_59 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u) (mem : 59 ∈ S) :
    (0*a+0*b+1*c+1*e+0*f+0*g+1*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 59 29 58 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 31 59 29 58 a b c e f g h 0 0 1 1 0 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma clash31_1 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u)
    (m23 : 23 ∈ S) (m29 : 29 ∈ S) (m37 : 37 ∈ S) (m43 : 43 ∈ S) (m47 : 47 ∈ S) (m53 : 53 ∈ S) : False := by
  have r3 := char2_31_3 a b c e f g h u base
  have r23 := char2_31_23 a b c e f g h u S hu loc m23
  have r29 := char2_31_29 a b c e f g h u S hu loc m29
  have r37 := char2_31_37 a b c e f g h u S hu loc m37
  have r43 := char2_31_43 a b c e f g h u S hu loc m43
  have r47 := char2_31_47 a b c e f g h u S hu loc m47
  have r53 := char2_31_53 a b c e f g h u S hu loc m53
  omega

lemma clash31_2 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u)
    (m23 : 23 ∈ S) (m41 : 41 ∈ S) (m43 : 43 ∈ S) (m59 : 59 ∈ S) : False := by
  have r4 := char2_31_4 a b c e f g h u base
  have r23 := char2_31_23 a b c e f g h u S hu loc m23
  have r41 := char2_31_41 a b c e f g h u S hu loc m41
  have r43 := char2_31_43 a b c e f g h u S hu loc m43
  have r59 := char2_31_59 a b c e f g h u S hu loc m59
  omega

lemma close31 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*31^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*31^h) u)
    (size : S.card=15) (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (dis : Disjoint ({5,7,11,13,17,19,31} : Finset ℕ) S) : False := by
  have m23 := need31_23 S size hp ratio dis
  have m29 := need31_29 S size hp ratio dis
  have m37 := need31_37 S size hp ratio dis
  have m41 := need31_41 S size hp ratio dis
  have m43 := need31_43 S size hp ratio dis
  have m47 := need31_47 S size hp ratio dis
  rcases need31_53_59 S size hp ratio dis with m53 | m59
  · exact clash31_1 a b c e f g h u S hu base loc m23 m29 m37 m43 m47 m53
  · exact clash31_2 a b c e f g h u S hu base loc m23 m41 m43 m59

lemma need37_23 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 23 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,23} {3,29,31,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_29 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 29 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,29} {3,23,31,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_31 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 31 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,31} {3,23,29,41,43,47,53,59,61,67,71,73,79,83,89} 89 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_43_47 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 43 ∈ S ∨ 47 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,43,47} {3,23,29,31,41,53,59,61,67,71,73,79,83,89,97} 97 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_43_61 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 43 ∈ S ∨ 61 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,43,61} {3,23,29,31,41,47,53,59,67,71,73,79,83,89,97} 97 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_43_67 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 43 ∈ S ∨ 67 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,43,67} {3,23,29,31,41,47,53,59,61,71,73,79,83,89,97} 97 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_41_67 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 41 ∈ S ∨ 67 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,41,67} {3,23,29,31,43,47,53,59,61,71,73,79,83,89,97} 97 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_47_67_83 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 47 ∈ S ∨ 67 ∈ S ∨ 83 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,47,67,83} {3,23,29,31,41,43,53,59,61,71,73,79,89,97,101} 101 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_53_67_83_61 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 53 ∈ S ∨ 67 ∈ S ∨ 83 ∈ S ∨ 61 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,53,67,83,61} {3,23,29,31,41,43,47,59,71,73,79,89,97,101,103} 103 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_53_67_83_79 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 53 ∈ S ∨ 67 ∈ S ∨ 83 ∈ S ∨ 79 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,53,67,83,79} {3,23,29,31,41,43,47,59,61,71,73,89,97,101,103} 103 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma need37_53_67_83_97 (S : Finset ℕ) (size : S.card=15)
    (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (h : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : 53 ∈ S ∨ 67 ∈ S ∨ 83 ∈ S ∨ 97 ∈ S := by
  by_contra! hmiss
  refine irisBlock S {5,7,11,13,17,19,37,53,67,83,97} {3,23,29,31,41,43,47,59,61,71,73,79,89,101,103} 103 size hp ratio ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hmiss⟩

lemma char2_37_3 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1)) :
    (1*a+0*b+1*c+0*e+1*f+0*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisLog _ 3 1 2 2 _ _ (by decide) (by decide) (by decide)
    (irisExp 37 3 1 2 a b c e f g h 1 0 1 0 1 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 3] :=
      Nat.ModEq.of_dvd (by decide : 3 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)

lemma char2_37_4 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1)) :
    (0*a+1*b+1*c+0*e+0*f+1*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisLog _ 4 1 3 2 _ _ (by decide) (by decide) (by decide)
    (irisExp 37 4 1 3 a b c e f g h 0 1 1 0 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 4] :=
      Nat.ModEq.of_dvd (by decide : 4 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 4] :=
      Nat.ModEq.of_dvd (by decide : 4 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 1).trans (by decide)

lemma char2_37_23 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 23 ∈ S) :
    (1*a+1*b+1*c+0*e+1*f+1*g+1*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 23 11 22 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 23 11 22 a b c e f g h 1 1 1 0 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_29 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 29 ∈ S) :
    (0*a+0*b+1*c+0*e+1*f+1*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 29 14 28 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 29 14 28 a b c e f g h 0 0 1 0 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_31 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 31 ∈ S) :
    (0*a+0*b+1*c+1*e+1*f+0*g+1*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 31 15 30 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 31 15 30 a b c e f g h 0 0 1 1 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_41 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 41 ∈ S) :
    (0*a+1*b+1*c+1*e+1*f+1*g+0*h) % 2 = (0+0*u) % 2 := by
  refine irisRow _ u 41 20 40 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 41 20 40 a b c e f g h 0 1 1 1 1 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_43 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 43 ∈ S) :
    (1*a+1*b+0*c+0*e+0*f+1*g+1*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 43 21 42 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 43 21 42 a b c e f g h 1 1 0 0 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_47 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 47 ∈ S) :
    (1*a+0*b+1*c+1*e+0*f+1*g+0*h) % 2 = (1+1*u) % 2 := by
  refine irisRow _ u 47 23 46 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 47 23 46 a b c e f g h 1 0 1 1 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_53 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 53 ∈ S) :
    (1*a+0*b+0*c+0*e+0*f+1*g+0*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 53 26 52 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 53 26 52 a b c e f g h 1 0 0 0 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_61 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 61 ∈ S) :
    (0*a+1*b+1*c+0*e+1*f+0*g+1*h) % 2 = (1+0*u) % 2 := by
  refine irisRow _ u 61 30 60 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 61 30 60 a b c e f g h 0 1 1 0 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_67 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 67 ∈ S) :
    (1*a+1*b+1*c+1*e+0*f+0*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 67 33 66 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 67 33 66 a b c e f g h 1 1 1 1 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char2_37_83 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 83 ∈ S) :
    (1*a+0*b+0*c+1*e+0*f+1*g+0*h) % 2 = (0+1*u) % 2 := by
  refine irisRow _ u 83 41 82 2 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 83 41 82 a b c e f g h 1 0 0 1 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma clash37_1 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (m29 : 29 ∈ S) (m47 : 47 ∈ S) (m61 : 61 ∈ S) (m67 : 67 ∈ S) : False := by
  have r29 := char2_37_29 a b c e f g h u S hu loc m29
  have r47 := char2_37_47 a b c e f g h u S hu loc m47
  have r61 := char2_37_61 a b c e f g h u S hu loc m61
  have r67 := char2_37_67 a b c e f g h u S hu loc m67
  omega

lemma clash37_2 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (m23 : 23 ∈ S) (m29 : 29 ∈ S) (m31 : 31 ∈ S) (m43 : 43 ∈ S) (m67 : 67 ∈ S) : False := by
  have r3 := char2_37_3 a b c e f g h u base
  have r4 := char2_37_4 a b c e f g h u base
  have r23 := char2_37_23 a b c e f g h u S hu loc m23
  have r29 := char2_37_29 a b c e f g h u S hu loc m29
  have r31 := char2_37_31 a b c e f g h u S hu loc m31
  have r43 := char2_37_43 a b c e f g h u S hu loc m43
  have r67 := char2_37_67 a b c e f g h u S hu loc m67
  omega

lemma clash37_3 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (m29 : 29 ∈ S) (m41 : 41 ∈ S) (m43 : 43 ∈ S) (m83 : 83 ∈ S) : False := by
  have r29 := char2_37_29 a b c e f g h u S hu loc m29
  have r41 := char2_37_41 a b c e f g h u S hu loc m41
  have r43 := char2_37_43 a b c e f g h u S hu loc m43
  have r83 := char2_37_83 a b c e f g h u S hu loc m83
  omega

lemma clash37_4 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (m23 : 23 ∈ S) (m41 : 41 ∈ S) (m43 : 43 ∈ S) (m47 : 47 ∈ S) (m53 : 53 ∈ S) : False := by
  have r4 := char2_37_4 a b c e f g h u base
  have r23 := char2_37_23 a b c e f g h u S hu loc m23
  have r41 := char2_37_41 a b c e f g h u S hu loc m41
  have r43 := char2_37_43 a b c e f g h u S hu loc m43
  have r47 := char2_37_47 a b c e f g h u S hu loc m47
  have r53 := char2_37_53 a b c e f g h u S hu loc m53
  omega

lemma char3_37_9 (a b c e f g h u : ℕ)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1)) :
    (2*a+1*b+1*c+2*e+0*f+0*g+0*h) % 3 = (1+0*u) % 3 := by
  refine irisLog _ 9 2 4 3 _ _ (by decide) (by decide) (by decide)
    (irisExp 37 9 2 4 a b c e f g h 2 1 1 2 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rcases base with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 9] :=
      Nat.ModEq.of_dvd (by decide : 9 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 25 [MOD 36] from hb)
    exact (hh.pow 2).trans (by decide)
  · have hh : 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 9] :=
      Nat.ModEq.of_dvd (by decide : 9 ∣ 36) (show 5^a*7^b*11^c*13^e*17^f*19^g*37^h ≡ 11 [MOD 36] from hb)
    exact (hh.pow 2).trans (by decide)

lemma char3_37_31 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 31 ∈ S) :
    (2*a+1*b+2*c+2*e+1*f+1*g+1*h) % 3 = (0+0*u) % 3 := by
  refine irisRow _ u 31 10 25 3 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 31 10 25 a b c e f g h 2 1 2 2 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char3_37_43 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 43 ∈ S) :
    (1*a+2*b+0*c+2*e+2*f+1*g+1*h) % 3 = (0+0*u) % 3 := by
  refine irisRow _ u 43 14 36 3 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 43 14 36 a b c e f g h 1 2 0 2 2 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char3_37_61 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 61 ∈ S) :
    (1*a+1*b+0*c+1*e+2*f+2*g+0*h) % 3 = (1+0*u) % 3 := by
  refine irisRow _ u 61 20 47 3 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 61 20 47 a b c e f g h 1 1 0 1 2 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char3_37_79 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 79 ∈ S) :
    (2*a+2*b+2*c+1*e+0*f+2*g+1*h) % 3 = (1+0*u) % 3 := by
  refine irisRow _ u 79 26 23 3 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 79 26 23 a b c e f g h 2 2 2 1 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma char3_37_97 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u) (mem : 97 ∈ S) :
    (1*a+1*b+2*c+1*e+2*f+0*g+1*h) % 3 = (1+0*u) % 3 := by
  refine irisRow _ u 97 32 35 3 _ _ S hu loc mem (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (irisExp 37 97 32 35 a b c e f g h 1 1 2 1 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide
  · rcases hu with h0 | h0 <;> rw [h0] <;> decide

lemma clash37_5 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (m31 : 31 ∈ S) (m43 : 43 ∈ S) (m61 : 61 ∈ S) (m79 : 79 ∈ S) (m97 : 97 ∈ S) : False := by
  have r9 := char3_37_9 a b c e f g h u base
  have r31 := char3_37_31 a b c e f g h u S hu loc m31
  have r43 := char3_37_43 a b c e f g h u S hu loc m43
  have r61 := char3_37_61 a b c e f g h u S hu loc m61
  have r79 := char3_37_79 a b c e f g h u S hu loc m79
  have r97 := char3_37_97 a b c e f g h u S hu loc m97
  omega

lemma close37 (a b c e f g h u : ℕ) (S : Finset ℕ)
    (hu : u=0 ∨ u=1)
    (base : (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=25 ∧ u=0) ∨ (5^a*7^b*11^c*13^e*17^f*19^g*37^h%36=11 ∧ u=1))
    (loc : tests S (5^a*7^b*11^c*13^e*17^f*19^g*37^h) u)
    (size : S.card=15) (hp : ∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241)
    (ratio : 2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q))
    (dis : Disjoint ({5,7,11,13,17,19,37} : Finset ℕ) S) : False := by
  have m23 := need37_23 S size hp ratio dis
  have m29 := need37_29 S size hp ratio dis
  have m31 := need37_31 S size hp ratio dis
  have m43 : 43 ∈ S := by
    by_contra hn
    have m47 := (need37_43_47 S size hp ratio dis).resolve_left hn
    have m61 := (need37_43_61 S size hp ratio dis).resolve_left hn
    have m67 := (need37_43_67 S size hp ratio dis).resolve_left hn
    exact clash37_1 a b c e f g h u S hu loc m29 m47 m61 m67
  have n67 : 67 ∉ S := by
    intro m67
    exact clash37_2 a b c e f g h u S hu base loc m23 m29 m31 m43 m67
  have m41 := (need37_41_67 S size hp ratio dis).resolve_right n67
  have n83 : 83 ∉ S := by
    intro m83
    exact clash37_3 a b c e f g h u S hu loc m29 m41 m43 m83
  have m47 := (need37_47_67_83 S size hp ratio dis).resolve_right (not_or.mpr ⟨n67,n83⟩)
  have n53 : 53 ∉ S := by
    intro m53
    exact clash37_4 a b c e f g h u S hu base loc m23 m41 m43 m47 m53
  have force (q : ℕ) (h : 53 ∈ S ∨ 67 ∈ S ∨ 83 ∈ S ∨ q ∈ S) : q ∈ S :=
    ((h.resolve_left n53).resolve_left n67).resolve_left n83
  have m61 := force _ (need37_53_67_83_61 S size hp ratio dis)
  have m79 := force _ (need37_53_67_83_79 S size hp ratio dis)
  have m97 := force _ (need37_53_67_83_97 S size hp ratio dis)
  exact clash37_5 a b c e f g h u S hu base loc m31 m43 m61 m79 m97

theorem finish : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro C hc sub pr rt S hs _ dis hp rs e _ K hK hl
  obtain ⟨u,hu,base⟩ : ∃ u : ℕ, (u=0 ∨ u=1) ∧
      ((K%36=25 ∧ u=0) ∨ (K%36=11 ∧ u=1)) := by
    rcases hK with h | h
    · exact ⟨0,Or.inl rfl,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨1,Or.inr rfl,Or.inr ⟨h,rfl⟩⟩
  have loc : tests S K u := by
    intro q prime low high mem
    obtain ⟨t, _, hv⟩ := hl q prime low high
    refine ⟨t, ?_⟩
    rcases hv with ⟨h,hq,_⟩ | ⟨h,hq,_⟩
    · rw [rhs, if_pos (show u=0 by omega)]
      apply Nat.ModEq.add_right_cancel' 2
      rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]
      exact (hq.mp mem).trans (show 0 ≡ q [MOD q] by simp [Nat.ModEq])
    · rw [rhs, if_neg (show u≠0 by omega)]
      exact hq.mp mem
  obtain ⟨d,hd,eq⟩ := irisSelect C hc sub pr rt
  have low : 23 ≤ d := by omega
  have key : K = 5^e 5 * 7^e 7 * 11^e 11 * 13^e 13 * 17^e 17 * 19^e 19 * d^e d := by
    unfold K
    rw [eq, irisProduct d low]
  rw [key] at base loc
  rw [eq] at dis
  rcases hd with h | h | h | h <;> subst d
  · exact need23 S hs hp rs dis
  · exact close29 _ _ _ _ _ _ _ u S hu base loc hs hp rs dis
  · exact close31 _ _ _ _ _ _ _ u S hu base loc hs hp rs dis
  · exact close37 _ _ _ _ _ _ _ u S hu base loc hs hp rs dis

end Iris27

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := Iris27.finish
