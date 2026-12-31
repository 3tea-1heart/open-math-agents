import OMAReductions.R_oeis_a329413_R1_H1_R1
import Mathlib

-- Step oeis-a329413.R1.H1.R1.H2: Prefix extension by induction: each step adds one or two large terms chosen with Dirichlet primes whose other shifted sums share a fixed factor
-- Credit: @jacobtop-tcg

namespace OMA.XgExt

open OMA.S_oeis_a329413

def e (a b : ℕ) : ℕ := if (a + b).Prime then 1 else 0

lemma e_one {a b P : ℕ} (hP : P.Prime) (h : a + b = P) : e a b = 1 := if_pos (h ▸ hP)

def C4 (a b c d : ℕ) : ℕ := e a b + e a c + e a d + e b c + e b d + e c d

def W5 (a b c d f : ℕ) : ℕ := C4 a b c d + e a f + e b f + e c f + e d f

lemma ps_eq (s : ℕ → ℕ) (i : ℕ) :
    primeSums s i = W5 (s i) (s (i + 1)) (s (i + 2)) (s (i + 3)) (s (i + 4)) := by
  simp only [primeSums, Finset.card_filter, Finset.sum_product, Finset.sum_range_succ]
  simp [W5, C4, e]
  ring

lemma toolA (t : ℕ → ℕ) (n K b : ℕ) (hb : b ≤ K) (h : ∀ i < n, t i ≠ b ∧ t i ≤ K) :
    ∃ P : ℕ, P.Prime ∧ K < P ∧ ∀ i < n, e (t i) (P - b) = 0 := by
  obtain ⟨q, hqK, hq⟩ := Nat.exists_infinite_primes (K + 2)
  have hc : q.Coprime (∏ i ∈ Finset.range n, (q + t i - b)) := Nat.Coprime.prod_right fun i hi => by
    have := h i (Finset.mem_range.1 hi)
    rw [hq.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    rcases c with _ | _ | c <;> simp [mul_add] at hc <;> omega
  obtain ⟨P, hPq, hP, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (q + K)
    (Finset.prod_ne_zero_iff.2 fun i _ => by omega) hc
  refine ⟨P, hP, by omega, fun i hi => if_neg ?_⟩
  have := h i hi
  have hd := dvd_add ((Finset.dvd_prod_of_mem (fun i => q + t i - b) (Finset.mem_range.2 hi)).trans
    ((Nat.modEq_iff_dvd' (by omega)).1 hmod.symm)) (dvd_refl (q + t i - b))
  rw [show P - q + (q + t i - b) = t i + (P - b) by omega] at hd
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)

def PreGood (t : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k + 4, 0 < t i) ∧ Set.InjOn t {i | i ≤ k + 4} ∧ ∀ i ≤ k, primeSums t i = 2

def Good (t : ℕ → ℕ) (k : ℕ) : Prop :=
  PreGood t k ∧ 1 ≤ C4 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4))

lemma ext1 (t : ℕ → ℕ) (k y : ℕ) (h : PreGood t k) (hy : 0 < y) (hne : ∀ i ≤ k + 4, t i ≠ y)
    (hw : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2) :
    PreGood (Function.update t (k + 5) y) (k + 1) := by
  obtain ⟨hpos, hinj, hwin⟩ := h
  have hag : ∀ i ≤ k + 4, Function.update t (k + 5) y i = t i := fun i _ =>
    Function.update_of_ne (by omega) ..
  refine ⟨fun i _ => ?_, ?_, fun i _ => ?_⟩
  · rw [Function.update_apply]
    split_ifs
    exacts [hy, hpos i (by omega)]
  · rw [show {i | i ≤ k + 1 + 4} = insert (k + 5) {i | i ≤ k + 4} by ext; simp; omega,
      Set.injOn_insert (by simp)]
    refine ⟨hinj.congr fun i hi => (hag i hi).symm, fun ⟨i, hi, h⟩ => hne i hi ?_⟩
    simpa [hag i hi] using h
  · obtain h | rfl : i ≤ k ∨ i = k + 1 := by omega
    · exact (OMA.R_oeis_a329413_R1.primeSums_congr_window fun j _ _ => hag j (by omega)).trans
        (hwin i h)
    · simpa [ps_eq, Function.update_apply, add_assoc] using hw

lemma fin1 (t : ℕ → ℕ) (k y : ℕ) (hpre : PreGood t k) (hy : 0 < y) (hne : ∀ i ≤ k + 4, t i ≠ y)
    (hw : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2)
    (hinv : 1 ≤ C4 (t (k + 2)) (t (k + 3)) (t (k + 4)) y) :
    ∃ q : (ℕ → ℕ) × ℕ, Good q.1 q.2 ∧ k < q.2 ∧ ∀ i ≤ k + 4, q.1 i = t i := by
  refine ⟨(Function.update t (k + 5) y, k + 1), ⟨ext1 t k y hpre hy hne hw, ?_⟩, by omega,
    fun i _ => Function.update_of_ne (by omega) ..⟩
  simpa [Function.update_apply, add_assoc] using hinv

lemma step (t : ℕ → ℕ) (k : ℕ) (h : Good t k) :
    ∃ q : (ℕ → ℕ) × ℕ, Good q.1 q.2 ∧ k < q.2 ∧ ∀ i ≤ k + 4, q.1 i = t i := by
  obtain ⟨hpre, hinv⟩ := h
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ≤ k + 4, t i ≤ M :=
    ⟨_, fun i hi => Finset.le_sup (f := t) (Finset.mem_Iic.2 hi)⟩
  have hw := hpre.2.2 k le_rfl
  rw [ps_eq] at hw
  have := hM (k + 4) le_rfl
  obtain ⟨P, hP, hPK, hn⟩ := toolA t (k + 4) (2 * M) (t (k + 4)) (by omega) fun i hi =>
    ⟨hpre.2.1.ne (by simp; omega) (by simp) hi.ne, by have := hM i hi.le; omega⟩
  set z := P - t (k + 4) with hz
  have z1 := hn (k + 1) (by omega)
  have z2 := hn (k + 2) (by omega)
  have z3 := hn (k + 3) (by omega)
  have z4 : e (t (k + 4)) z = 1 := e_one hP (by omega)
  have hz0 : ∀ i ≤ k + 4, t i ≠ z := fun i hi => by have := hM i hi; omega
  by_cases hA : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) z = 2
  · exact fin1 t k z hpre (by omega) hz0 hA (by unfold C4; omega)
  obtain ⟨Q, hQ, hQK, hm⟩ := toolA t (k + 5) (2 * P) z (by omega) fun i hi => by
    have := hM i (by omega); omega
  set y := Q - z with hy
  have y1 := hm (k + 1) (by omega)
  have y2 := hm (k + 2) (by omega)
  have y3 := hm (k + 3) (by omega)
  have y4 := hm (k + 4) (by omega)
  have yz : e y z = 1 := e_one hQ (by omega)
  have hy0 : ∀ i ≤ k + 4, t i ≠ y := fun i hi => by have := hM i hi; omega
  have hW : W5 (t (k + 1)) (t (k + 2)) (t (k + 3)) (t (k + 4)) y = 2 := by
    unfold W5 C4 at *; omega
  by_cases hD : 1 ≤ C4 (t (k + 2)) (t (k + 3)) (t (k + 4)) y
  · exact fin1 t k y hpre (by omega) hy0 hW hD
  obtain ⟨q, h1, h2, h3⟩ := fin1 (Function.update t (k + 5) y) (k + 1) z
    (ext1 t k y hpre (by omega) hy0 hW) (by omega)
    (fun i hi => by
      rw [Function.update_apply]; split_ifs; exacts [by omega, hz0 i (by omega)])
    (by simp [add_assoc, W5, C4] at *; omega)
    (by simp [add_assoc, C4]; omega)
  exact ⟨q, h1, by omega, fun i _ => (h3 i (by omega)).trans (Function.update_of_ne (by omega) ..)⟩

end OMA.XgExt

open OMA.XgExt in
theorem OMA.solution : OMA.R_oeis_a329413_R1_H1_R1.H2 := by
  intro t n hn hpos hinj hwin ⟨i, j, hi, hij, hj, hp⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hG : Good t k := by
    refine ⟨⟨hpos, hinj, fun i _ => hwin i (by omega)⟩, ?_⟩
    have := e_one hp rfl
    rcases (by omega : i = k + 1 ∨ i = k + 2 ∨ i = k + 3) with rfl | rfl | rfl <;>
      rcases (by omega : j = k + 2 ∨ j = k + 3 ∨ j = k + 4) with rfl | rfl | rfl <;>
      unfold C4 <;> omega
  choose! F hF hk hag using fun p : (ℕ → ℕ) × ℕ => step p.1 p.2
  let s m := F^[m] (t, k)
  have hs : ∀ m, s (m + 1) = F (s m) := fun m => Function.iterate_succ_apply' ..
  have hg : ∀ m, Good (s m).1 (s m).2 := Function.Iterate.rec (fun p : (ℕ → ℕ) × ℕ => Good p.1 p.2) hG hF
  have hm : StrictMono fun m => (s m).2 :=
    strictMono_nat_of_lt_succ fun m => hs m ▸ hk _ (hg m)
  have hN : ∀ m, m ≤ (s m).2 := hm.id_le
  have hT : ∀ a b, a ≤ b → ∀ i ≤ (s a).2 + 4, (s b).1 i = (s a).1 i := fun a b hab i hi =>
    Nat.le_induction rfl (fun b hab ih => by
      have : (s a).2 ≤ (s b).2 := hm.monotone hab
      rw [hs, hag _ (hg b) _ (by omega), ih]) b hab
  have hu : ∀ a b, a ≤ b → (s b).1 a = (s a).1 a := fun a b h =>
    hT a b h a (by have := hN a; omega)
  refine ⟨fun a => (s a).1 a, ⟨fun a => ?_, fun a b hab => ?_, fun a => ?_⟩, fun i => hT 0 i i.zero_le i⟩
  · exact (hg a).1.1 a (by have := hN a; omega)
  · have := hN (max a b)
    exact (hg (max a b)).1.2.1 (show a ≤ _ + 4 by omega) (show b ≤ _ + 4 by omega)
      ((hu a _ (le_max_left ..)).trans (hab.trans (hu b _ (le_max_right ..)).symm))
  · have := hN (a + 4)
    exact (OMA.R_oeis_a329413_R1.primeSums_congr_window fun j _ h => (hu j (a + 4) h).symm).trans
      ((hg (a + 4)).1.2.2 a (by omega))
