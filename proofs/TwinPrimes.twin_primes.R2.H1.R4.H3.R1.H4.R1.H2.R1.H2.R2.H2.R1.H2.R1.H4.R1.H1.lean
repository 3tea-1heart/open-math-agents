import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

private theorem collect {α β:Type*} (I:Finset α) (D:Finset β)
    (a b e:α→ℝ) (c:β→α→ℝ)
    (h:∀i∈I,2*a i+(∑q∈D,c q i)≤2*b i+e i) :
    2*(∑i∈I,a i)+(∑q∈D,∑i∈I,c q i)≤2*(∑i∈I,b i)+(∑i∈I,e i) := by
  calc
    _ = ∑i∈I,(2*a i+∑q∈D,c q i) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      exact congrArg (fun z : ℝ => (∑ i ∈ I, 2 * a i) + z) Finset.sum_comm
    _ ≤ ∑i∈I,(2*b i+e i) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]

private def cut (U:Finset ℕ) (k n m:ℕ):ℝ :=
  if n*k∣m then if (m/(n*k)).Coprime (U.prod id) then 1 else 0 else 0

private def extra (U W:Finset ℕ) (n m:ℕ):ℝ := if n∣m then
  if (m/n).Coprime (W.prod id) then ((((U\W).filter fun q=>q∣m/n).card-2:ℕ):ℝ) else 0 else 0

private theorem cell (U W:Finset ℕ) (hu:W⊆U) (hp:∀ p∈U,Nat.Prime p)
    (n m:ℕ) (hm : 0 < m) :
    2*cut U 1 n m+(∑q∈U\W,cut W q n m)≤2*cut W 1 n m+extra U W n m := by
  classical
  by_cases hn:n∣m
  · have hnpos : 0<n := Nat.pos_of_dvd_of_pos hn hm
    obtain ⟨v,rfl⟩ := hn
    let D:=U\W
    let K:=D.filter fun p=>p∣v
    have hcop (p:ℕ)(h:p∈D) : p.Coprime (W.prod id) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      change p.Coprime q
      apply (hp p (Finset.mem_sdiff.mp h).1).coprime_iff_not_dvd.mpr
      intro hd
      have eq: p=q := (Nat.prime_dvd_prime_iff_eq (hp p (Finset.mem_sdiff.mp h).1) (hp q (hu hq))).mp hd
      exact (Finset.mem_sdiff.mp h).2 (eq.symm ▸ hq)
    have hc (q:ℕ)(hq:q∈D) :
        cut W q n (n*v) = if q∣v ∧ v.Coprime (W.prod id) then 1 else 0 := by
      have HD : n*q∣n*v ↔ q∣v :=
        ⟨Nat.dvd_of_mul_dvd_mul_left hnpos,Nat.mul_dvd_mul_left n⟩
      have hv : n*v/(n*q)=v/q := by rw [←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ hnpos]
      by_cases hqv:q∣v
      · have eqc : v.Coprime (W.prod id) ↔ (v/q).Coprime (W.prod id) := by
          constructor
          · intro hv;exact hv.coprime_div_left hqv
          · intro h
            have h' := (Nat.coprime_mul_iff_left.mpr ⟨hcop q hq,h⟩)
            rwa [Nat.mul_div_cancel' hqv] at h'
        simp only [cut, HD, hqv, if_true, true_and, hv, ← eqc]
      · simp only [cut, HD, hqv, false_and, if_false]
    have hsum : (∑ q ∈ D, cut W q n (n*v)) =
        if v.Coprime (W.prod id) then (K.card:ℝ) else 0 := by
      let A := D.filter fun q => q ∣ v ∧ v.Coprime (W.prod id)
      calc
        _ = ∑ q ∈ D, if q ∣ v ∧ v.Coprime (W.prod id) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl hc
        _ = ∑ _ ∈ A, (1 : ℝ) := (Finset.sum_filter ..).symm
        _ = _ := by
          by_cases hw : v.Coprime (W.prod id)
          · have h : A = K := by
              ext q
              simp only [A, K, Finset.mem_filter]
              exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hw⟩⟩
            rw [h, if_pos hw]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          · have h : A = ∅ := by
              ext q
              simp only [A, Finset.mem_filter, hw, and_false, Finset.notMem_empty]
            rw [h, if_neg hw, Finset.sum_empty]
    have hdvd : n ∣ n * v := dvd_mul_right n v
    have hdiv : n * v / n = v := Nat.mul_div_cancel_left _ hnpos
    have hunit (B : Finset ℕ) : cut B 1 n (n*v) =
        if v.Coprime (B.prod id) then 1 else 0 := by
      unfold cut
      rw [mul_one, if_pos hdvd, hdiv]
    have hextra : extra U W n (n*v) =
        if v.Coprime (W.prod id) then ((K.card - 2 : ℕ) : ℝ) else 0 := by
      unfold extra
      rw [if_pos hdvd, hdiv]
    change 2 * cut U 1 n (n*v) + (∑ q ∈ D, cut W q n (n*v)) ≤ _
    rw [hsum, hunit U, hunit W, hextra]
    by_cases hv : v.Coprime (U.prod id)
    · have hw : v.Coprime (W.prod id) := Nat.coprime_prod_right_iff.mpr
          fun q hq => Nat.coprime_prod_right_iff.mp hv q (hu hq)
      have he : K = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hd, hqv⟩ := Finset.mem_filter.mp hq
        have huq := (Finset.mem_sdiff.mp hd).1
        have hqcop : q.Coprime v := (Nat.coprime_prod_right_iff.mp hv q huq).symm
        exact (hp q huq).coprime_iff_not_dvd.mp hqcop hqv
      simp only [if_pos hv, if_pos hw, he]
      norm_num
    · by_cases hw : v.Coprime (W.prod id)
      · simp only [if_neg hv, if_pos hw, mul_zero, mul_one, zero_add]
        exact_mod_cast (show K.card ≤ 2 + (K.card - 2) by omega)
      · simp only [if_neg hv, if_neg hw, mul_zero, add_zero, le_rfl]
  · have hq (q:ℕ) : ¬n*q∣m := fun h=>hn (dvd_trans (dvd_mul_right n q) h)
    simp [cut,extra,hn,hq]

private def nested (B:(ℝ×ℝ)→Finset ℕ) (T:List (ℝ×ℝ)) (f:ℕ→ℝ) : ℕ→ℝ :=
  T.foldr (fun p g n=>∑r∈B p,g (n*r)) f

private theorem fold_pay (B:(ℝ×ℝ)→Finset ℕ) (D:Finset ℕ)
    (a b e:ℕ→ℝ)(c:ℕ→ℕ→ℝ)
    (h:∀n,2*a n+(∑q∈D,c q n)≤2*b n+e n) :
    ∀ (T:List (ℝ×ℝ)) n,
      2*nested B T a n+(∑q∈D,nested B T (c q) n)≤2*nested B T b n+nested B T e n := by
  intro T
  induction T with
  | nil => exact h
  | cons p T ih => intro n;exact collect (B p) D _ _ _ _ (fun r _=>ih (n*r))

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro Q P U W T G hsub hp
  dsimp only
  let a (n:ℕ):=∑p∈P,cut U 1 n (p+2)
  let b (n:ℕ):=∑p∈P,cut W 1 n (p+2)
  let c (q n:ℕ):=∑p∈P,cut W q n (p+2)
  let e (n:ℕ):=∑p∈P,extra U W n (p+2)
  have hb (n:ℕ) : 2*a n+(∑q∈U\W,c q n)≤2*b n+e n :=
    collect P _ _ _ _ _ fun p _=>cell U W hsub hp n (p+2) (by omega)
  have h:=collect Q (U\W) _ _ _ _ (fun q _=>fold_pay G _ a b e c hb T q)
  simpa only [a,b,c,e,cut,extra,nested,Finset.sum_filter] using h
