import OMAReductions.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1
import Mathlib

-- Reduction the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028.R1.H2.R1 of step the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028.R1.H2
-- Credit: @minimumnz
-- Source: https://lefttosolve.com/p/the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398137
-- Source: https://github.com/test27818/finite-averaging-research/blob/bf76ecd117445334faae641ae38e73619ea114a6/README.md
-- Uses the primitive shape and separation lemmas of @bigdegenenergy.

open Finset
open OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
open OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1

namespace OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1_H2_R1

variable {p q f n : ℕ}
/-- If all but one entry agree modulo a divisor of the dimension then so
does the exception. No primitivity assumption is needed. -/
theorem last_residue {r : ℕ} (hr : r ∣ n) {v : Fin n → ℤ}
    (hs : ∑ i, v i = 0) (z t : Fin n)
    (h : ∀ k, k ≠ t → (v k : ZMod r) = v z) : r ∣ G v := by
  have hsum : (∑ i, ((v i : ZMod r) - v z)) = 0 := by
    rw [sum_sub_distrib, ← Int.cast_sum, hs, Int.cast_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hr, zero_mul, sub_zero]
  rw [sum_eq_single_of_mem t (mem_univ _) (fun i _ hi => sub_eq_zero.mpr (h i hi))] at hsum
  have hall (i : Fin n) : (v i : ZMod r) = v z := by
    by_cases e : i = t
    · exact e ▸ sub_eq_zero.mp hsum
    · exact h i e
  exact uniform_gcd fun i j => (hall i).trans (hall j).symm

/-- B contains the dimension primes to be protected. Exclude i, j, a
reference position z and at most one more position per prime. Either of
the two completion choices will then preserve every witness. -/
theorem spare (B : Finset ℕ) {v : Fin n → ℤ} (hs : ∑ i, v i = 0)
    (bh : ∀ r ∈ B, r ∣ n ∧ ¬r ∣ G v) (i j : Fin n)
    (hf : 1 ≤ f) (room : f + 2 + B.card ≤ n) :
    ∃ (z : Fin n) (U : Finset (Fin n)), U.card = f-1 ∧ i ∉ U ∧ j ∉ U ∧
      z ∉ U ∧ z ≠ i ∧ z ≠ j ∧
      ∀ t, t = i ∨ t = j → ∀ w : Fin n → ℤ,
        (∀ k, k ∉ insert t U → w k = v k) → ∀ r ∈ B, ¬r ∣ G w := by
  classical
  have few : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have h := card_insert_le i ({j} : Finset (Fin n))
    rw [card_singleton] at h
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card few
  simp only [mem_insert, mem_singleton, not_or] at hz
  have pick : ∀ r : ℕ, ∃ k : Fin n,
      (∃ a, a ≠ i ∧ a ≠ j ∧ (v a : ZMod r) ≠ v z) →
        k ≠ i ∧ k ≠ j ∧ (v k : ZMod r) ≠ v z := by
    intro r
    by_cases h : ∃ a, a ≠ i ∧ a ≠ j ∧ (v a : ZMod r) ≠ v z
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨z, fun he => (h he).elim⟩
  choose c hc using pick
  let T := insert z (insert i (insert j (B.image c)))
  have tc : T.card ≤ n-(f-1) := by
    have hu : (B.image c).card ≤ B.card := card_image_le
    have h1 := card_insert_le j (B.image c)
    have h2 := card_insert_le i (insert j (B.image c))
    have h3 : T.card ≤ (insert i (insert j (B.image c))).card + 1 := card_insert_le _ _
    omega
  obtain ⟨U,_,hU,hcU⟩ := exists_subsuperset_card_eq
    (empty_subset Tᶜ) (show (∅ : Finset (Fin n)).card ≤ f-1 by simp)
    (by rw [card_compl,Fintype.card_fin]; omega)
  have avoid (x : Fin n) (hx : x ∈ T) : x ∉ U :=
    fun h => mem_compl.mp (hU h) hx
  have zu := avoid z (by simp [T])
  refine ⟨z,U,hcU,avoid i (by simp [T]),avoid j (by simp [T]),zu,hz.1,hz.2,?_⟩
  intro t ht w hw r hr he
  have zt : z ≠ t := by rcases ht with rfl|rfl <;> tauto
  have eq (x : Fin n) (xt : x ≠ t) (xU : x ∉ U) : (v x : ZMod r) = v z := by
    rw [← hw x (by simp [xt,xU]),← hw z (by simp [zt,zu])]
    exact gcd_uniform he x z
  obtain ⟨hn,hnc⟩ := bh r hr
  apply hnc
  apply last_residue hn hs z t
  intro a at'
  by_contra ha
  by_cases h : a ∈ U
  · have ai : a ≠ i := fun e => avoid i (by simp [T]) (e ▸ h)
    have aj : a ≠ j := fun e => avoid j (by simp [T]) (e ▸ h)
    obtain ⟨ci,cj,cd⟩ := hc r ⟨a,ai,aj,ha⟩
    have ct : c r ≠ t := by rcases ht with rfl|rfl <;> assumption
    exact cd (eq _ ct (avoid _ (by simp [T,mem_image_of_mem c hr])))
  · exact ha (eq a at' h)

theorem room_for {B : Finset ℕ} (hf : f.Prime) (f3 : 3 ≤ f) (hd : f ∣ n)
    (hn : f < n) (hb : ∀ r ∈ B, r ∈ n.primeFactors ∧ r ≠ f) :
    f+2+B.card ≤ n := by
  obtain ⟨m,rfl⟩ := hd
  have hm : 2 ≤ m := by
    by_contra! h
    exact hn.not_ge (by simpa using Nat.mul_le_mul_left f (show m ≤ 1 by omega))
  have hsub : B ⊆ m.primeFactors := by
    intro r hr
    obtain ⟨h1,h2⟩ := hb r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp h1
    have hrf : ¬r ∣ f := fun d => h2 ((Nat.prime_dvd_prime_iff_eq rp hf).mp d)
    exact Nat.mem_primeFactors.mpr ⟨rp,(rp.dvd_mul.mp rd).resolve_left hrf,by omega⟩
  have hb' := card_le_card hsub
  have hmc := twice_card_le_dim (n := m) (by omega)
  have cap := Nat.mul_le_mul_right (m-1) f3
  rw [Nat.mul_sub f, Nat.mul_one] at cap
  omega

/-- If the entries agree modulo f, averaging any f of them stays in the
integer lattice and keeps the total. -/
theorem integral_move {v : Fin n → ℤ} {s : Finset (Fin n)}
    (hsize : f=p ∨ f=q) (hf : 0 < f) (hcard : s.card = f)
    (hd : f ∣ G v) (hz : ∑ i, v i = 0) :
    ∃ w : Fin n → ℤ, Step p q (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
      (∑ i, w i = 0) ∧ (∀ i, i ∉ s → w i = v i) ∧
      ∀ i ∈ s, (f:ℤ) * w i = ∑ j ∈ s, v j := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  have dv : (f:ℤ) ∣ ∑ j ∈ s, v j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sum]
    calc
      _ = ∑ _j ∈ s, (v a : ZMod f) := sum_congr rfl fun j _ => gcd_uniform hd j a
      _ = 0 := by simp [sum_const,hcard,nsmul_eq_mul]
  obtain ⟨b,hb⟩ := dv
  let w := fun i => if i ∈ s then b else v i
  have hsf : (s.card:ℚ) ≠ 0 := by exact_mod_cast (by omega : s.card ≠ 0)
  refine ⟨w,⟨s,by rwa [hcard],?_⟩,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp only [w,if_pos hi]
      apply (eq_div_iff hsf).mpr
      rw [← Int.cast_sum,hb,hcard,Int.cast_mul,Int.cast_natCast,mul_comm]
    · simp [hi,w]
  · have he : (∑ i ∈ s, w i) = ∑ i ∈ s, v i := by
      calc
        _ = ∑ _i ∈ s, b := sum_congr rfl fun i hi => if_pos hi
        _ = _ := by rw [sum_const,hcard,nsmul_eq_mul,hb]
    have he' : (∑ i ∈ sᶜ, w i) = ∑ i ∈ sᶜ, v i :=
      sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
    rw [← sum_add_sum_compl s w, he, he', sum_add_sum_compl, hz]
  · intro i hi
    simp [w,hi]
  · intro i hi
    simp [w,hi,hb]

lemma test_pair {v : Fin n → ℤ} {D : ℕ} (hd : D ∣ G v) (i j : Fin n) :
    (D : ℤ) ∣ v i - v j :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
    (hd.trans (gcd_dvd (b := (i,j)) (mem_univ _))))

/-- Two f-sets differing by a single swap suffice. If both of their
averages agreed with the fixed reference modulo f^k, then the entries
we exchanged would agree modulo f^(k+1). -/
theorem drop_power {B : Finset ℕ} {v : Fin n → ℤ} {k : ℕ}
    (hsize : f=p ∨ f=q) (hf : 1 ≤ f)
    (hs : ∑ i, v i = 0) (hd : f ∣ G v) (hpow : ¬ f^(k+1) ∣ G v)
    (bh : ∀ r ∈ B, r ∣ n ∧ ¬r ∣ G v) (room : f+2+B.card ≤ n) :
    ∃ w : Fin n → ℤ, Step p q (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
      (∑ i, w i = 0) ∧ (∀ r ∈ B, ¬r ∣ G w) ∧ ¬ f^k ∣ G w := by
  have sep : ∃ i j, ¬ ((f^(k+1) : ℕ) : ℤ) ∣ v i - v j := by
    by_contra! hn
    apply hpow
    apply dvd_gcd_iff.mpr
    rintro ⟨i,j⟩ _
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hn i j))
  obtain ⟨i,j,hij⟩ := sep
  obtain ⟨z,U,hu,hi,hj,hz,hzi,hzj,preserve⟩ := spare B hs bh i j hf room
  obtain ⟨w,sw,hw,ow,iw⟩ := integral_move (s := insert i U) hsize hf
    (by rw [card_insert_of_notMem hi,hu]; omega) hd hs
  obtain ⟨u,su,hU,ou,iu⟩ := integral_move (s := insert j U) hsize hf
    (by rw [card_insert_of_notMem hj,hu]; omega) hd hs
  by_cases ew : f^k ∣ G w
  · refine ⟨u,su,hU,preserve j (.inr rfl) u ou,?_⟩
    intro eu
    have hwz := test_pair ew i z
    have huz := test_pair eu j z
    rw [ow z (by simp [hzi,hz])] at hwz
    rw [ou z (by simp [hzj,hz])] at huz
    have d : ((f^k : ℕ) : ℤ) ∣ w i - u j := by
      simpa using dvd_sub hwz huz
    apply hij
    rw [pow_succ, mul_comm (f^k), Nat.cast_mul]
    have ei := iw i (mem_insert_self _ _)
    have ej := iu j (mem_insert_self _ _)
    rw [sum_insert hi] at ei
    rw [sum_insert hj] at ej
    have eq : v i - v j = (f:ℤ) * (w i - u j) := by
      rw [mul_sub,ei,ej]
      abel
    rw [eq]
    exact mul_dvd_mul_left _ d
  · exact ⟨w,sw,hw,preserve i (.inl rfl) w ow,ew⟩

theorem lower_until {v : Fin n → ℤ} (hsize : f=p ∨ f=q)
    (hf : 1 ≤ f) {B : Finset ℕ} (room : f+2+B.card ≤ n)
    (hs : ∑ i, v i = 0) (bh : ∀ r ∈ B, r ∣ n ∧ ¬r ∣ G v) {k : ℕ}
    (hk : ¬ f^k ∣ G v) :
    ∃ w : Fin n → ℤ, Relation.ReflTransGen (Step p q)
       (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
       (∑ i, w i = 0) ∧ (∀ r ∈ B, ¬r ∣ G w) ∧ ¬ f ∣ G w := by
  induction k generalizing v with
  | zero => exact (hk (by simp)).elim
  | succ k ih =>
    by_cases hd : f ∣ G v
    · obtain ⟨u,su,us,ub,nu⟩ := drop_power hsize hf hs hd hk bh room
      obtain ⟨w,sw,hw,bw,nw⟩ := ih us (fun r hr => ⟨(bh r hr).1,ub r hr⟩) nu
      exact ⟨w,(Relation.ReflTransGen.single su).trans sw,hw,bw,nw⟩
    · exact ⟨v,.refl,hs,fun r hr => (bh r hr).2,hd⟩

/-- Remove f as a common divisor of all differences. All primes in B
remain separated. No assumption about the other prime factors is needed. -/
theorem remove_prime {v : Fin n → ℤ} (hsize : f=p ∨ f=q)
    (hf : f.Prime) (f3 : 3 ≤ f) (hd : f ∣ n) (hn : f < n)
    {B : Finset ℕ} (bh : ∀ r ∈ B, r ∈ n.primeFactors ∧ r ≠ f ∧ ¬r ∣ G v)
    (hs : ∑ i, v i = 0) (hnc : ¬∀ i j, v i = v j) :
    ∃ w : Fin n → ℤ, Relation.ReflTransGen (Step p q)
       (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
       (∑ i, w i = 0) ∧ (∀ r ∈ B, ¬r ∣ G w) ∧ ¬ f ∣ G w := by
  have room := room_for (B := B) hf f3 hd hn (fun r hr => ⟨(bh r hr).1,(bh r hr).2.1⟩)
  push Not at hnc
  obtain ⟨i,j,hij⟩ := hnc
  let k := (v i - v j).natAbs
  have hk : ¬ f^k ∣ G v := by
    intro he
    have dvd : f^k ∣ k :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (test_pair he i j))
    have hpos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hij)
    exact (lt_of_lt_of_le (Nat.lt_two_pow_self (n := k))
      (Nat.pow_le_pow_left hf.two_le k)).not_ge (Nat.le_of_dvd hpos dvd)
  exact lower_until hsize hf.pos room hs
    (fun r hr => ⟨Nat.dvd_of_mem_primeFactors (bh r hr).1,(bh r hr).2.2⟩) hk

theorem clear_if_needed {v : Fin n → ℤ} (hsize : f=p ∨ f=q)
    (hf : f.Prime) (f3 : 3 ≤ f) (hn : 0 < n) (hne : f ≠ n)
    {B : Finset ℕ} (bh : ∀ r ∈ B, r ∈ n.primeFactors ∧ r ≠ f ∧ ¬r ∣ G v)
    (hs : ∑ i, v i = 0) (hnc : ¬∀ i j, v i = v j) :
    ∃ w : Fin n → ℤ, Relation.ReflTransGen (Step p q)
       (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
       (∑ i, w i = 0) ∧ (∀ r ∈ B, ¬r ∣ G w) ∧
       (f ∣ n → ¬ f ∣ G w) ∧ ¬∀ i j, w i = w j := by
  by_cases hd : f ∣ n
  · have hl := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
    obtain ⟨w,path,hz,hb,hm⟩ := remove_prime hsize hf f3 hd hl bh hs hnc
    refine ⟨w,path,hz,hb,fun _ => hm,?_⟩
    intro h
    exact hm (uniform_gcd fun i j => congrArg (fun a : ℤ => (a : ZMod f)) (h i j))
  · exact ⟨v,.refl,hs,fun r hr => (bh r hr).2.2,fun he => (hd he).elim,hnc⟩

theorem separate_all {v : Fin n → ℤ} (hp : p.Prime) (hq : q.Prime)
    (p3 : 3 ≤ p) (pq : p<q) (pn : p<n) (qn : q ≠ n)
    (adm : ∀ r : ℕ, r.Prime → r ∣ G v → r=p ∨ r=q)
    (hs : ∑ i, v i = 0) (hnc : ¬∀ i j, v i = v j) :
    ∃ w : Fin n → ℤ, Relation.ReflTransGen (Step p q)
       (fun i => (v i:ℚ)) (fun i => (w i:ℚ)) ∧
       (∑ i, w i = 0) ∧ ∀ r ∈ n.primeFactors, ¬r ∣ G w := by
  let B := n.primeFactors.filter fun r => r ≠ p ∧ r ≠ q
  have hB : ∀ r ∈ B, r ∈ n.primeFactors ∧ r ≠ p ∧ ¬r ∣ G v := by
    intro r hr
    obtain ⟨hm,hrp,hrq⟩ := mem_filter.mp hr
    exact ⟨hm,hrp,fun he => (adm r (Nat.prime_of_mem_primeFactors hm) he).elim hrp hrq⟩
  obtain ⟨u,path,huz,hb,hpu,uc⟩ := clear_if_needed (q := q) (.inl rfl)
    hp p3 (by omega) pn.ne hB hs hnc
  have hU : ∀ r ∈ n.primeFactors.erase q, r ∈ n.primeFactors ∧ r ≠ q ∧ ¬r ∣ G u := by
    intro r hr
    obtain ⟨hne,hm⟩ := mem_erase.mp hr
    refine ⟨hm,hne,?_⟩
    by_cases h : r=p
    · subst r
      exact hpu (Nat.dvd_of_mem_primeFactors hm)
    · exact hb r (mem_filter.mpr ⟨hm,h,hne⟩)
  obtain ⟨w,path',hwz,hbw,hqw,-⟩ := clear_if_needed (p := p) (.inr rfl)
    hq (by omega) (by omega) qn hU huz uc
  refine ⟨w,path.trans path',hwz,?_⟩
  intro r hr
  by_cases he : r=q
  · subst r
    exact hqw (Nat.dvd_of_mem_primeFactors hr)
  · exact hbw _ (mem_erase.mpr ⟨he,hr⟩)


theorem step_affine {x y : Fin n → ℚ} (a b : ℚ) (hp : 0 < p) (hq : 0 < q)
    (hs : Step p q x y) :
    Step p q (fun i => a*x i + b) (fun i => a*y i + b) := by
  obtain ⟨s,hcard,h⟩ := hs
  have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : s.card ≠ 0)
  refine ⟨s,hcard,?_⟩
  intro i
  dsimp only
  rw [h i]
  by_cases hi : i ∈ s
  · simp only [if_pos hi, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    field_simp
  · simp [hi]

theorem affine_path {x y : Fin n → ℚ} (a b : ℚ) (hp : 0 < p) (hq : 0 < q)
    (h : Relation.ReflTransGen (Step p q) x y) :
    Relation.ReflTransGen (Step p q) (fun i => a*x i + b) (fun i => a*y i + b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_affine a b hp hq hs)

theorem zero_mean {u : Fin n → ℤ} (hs : ∑ i, u i = 0) :
    mean (fun i => (u i : ℚ)) = 0 := by
  simp [mean,← Int.cast_sum,hs]

theorem affine_solution {x : Fin n → ℚ} {u : Fin n → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < n) (hu : IsPrimitiveShape x u) (h : Mixable p q (fun i => (u i : ℚ))) :
    Mixable p q x := by
  have hz := zero_mean (primitive_sum hn hu)
  obtain ⟨_,c,_,hrep⟩ := hu
  unfold Mixable at h
  rw [hz] at h
  have hpath := affine_path c (mean x) hp hq h
  have he : (fun i => c*(u i : ℚ) + mean x) = x := by
    funext i
    exact (sub_eq_iff_eq_add.mp (hrep i)).symm
  simpa only [Mixable,he,mul_zero,zero_add] using hpath

theorem admit_second_size {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p p) x y) :
    Relation.ReflTransGen (Step p q) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨s,hs,he⟩ := hs
    exact ih.tail ⟨s,.inl (hs.elim id id),he⟩

theorem done_if_constant {x : Fin n → ℚ} (hc : ∀ i j, x i = x j) :
    Mixable p q x := by
  have he : x = (fun _ => mean x) := by
    funext i
    unfold mean
    rw [sum_congr rfl (fun j _ => hc j i)]
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  unfold Mixable
  rw [← he]


/-- Two unchanged entries which differ modulo r exclude r after normalization,
    even when the block size is a multiple of r. -/
theorem cross_witness {w u : Fin n → ℤ} {y : Fin n → ℚ}
    (hu : IsPrimitiveShape y u) (hy : mean y = 0) {r : ℕ} (hr : r.Prime)
    {i j : Fin n} (hi : y i = w i) (hj : y j = w j)
    (hdiff : (w i : ZMod r) ≠ (w j : ZMod r)) : ¬ r ∣ G u := by
  intro h
  let _ : Fact r.Prime := ⟨hr⟩
  have hnz : (u i : ZMod r) ≠ 0 := by
    intro h0
    have hk : r ∣ Finset.univ.gcd (fun z => (u z).natAbs) := by
      apply Finset.dvd_gcd_iff.mpr
      intro k _
      apply Int.natCast_dvd_natCast.mp
      apply Int.dvd_natAbs.mpr
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((gcd_uniform h k i).trans h0)
    rw [hu.1] at hk
    exact hr.not_dvd_one hk
  obtain ⟨_,c,_,he⟩ := hu
  have cross : w i * u j = w j * u i := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul,← hi,← hj]
    simp only [hy,sub_zero] at he
    rw [he i,he j]
    ring
  have hm := congrArg (fun z : ℤ => (z : ZMod r)) cross
  simp only [Int.cast_mul,gcd_uniform h j i] at hm
  exact hdiff (mul_right_cancel₀ hnz hm)

theorem step_mean {x y : Fin n → ℚ} (hp : 0 < p) (hq : 0 < q)
    (hs : Step p q x y) : mean y = mean x := by
  obtain ⟨s,hc,he⟩ := hs
  have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : s.card ≠ 0)
  unfold mean
  rw [← sum_add_sum_compl s y, ← sum_add_sum_compl s x]
  have h1 : ∑ i ∈ s, y i = ∑ i ∈ s, x i := by
    rw [sum_congr rfl (fun i hi => (he i).trans (if_pos hi)),sum_const,nsmul_eq_mul]
    field_simp
  have h2 : ∑ i ∈ sᶜ, y i = ∑ i ∈ sᶜ, x i :=
    sum_congr rfl fun i hi => (he i).trans (if_neg (mem_compl.mp hi))
  rw [h1,h2]


/-- Reduce to an integer zero-sum input with *unit difference gcd*, and
a specified block of k equal positions. The complement need only hold the
small separating set of the parent reduction. -/
theorem core_of_clean {w : Fin n → ℤ} {k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : k = p ∨ k = q) (space : max 2 n.primeFactors.card ≤ n-k)
    (hz : ∑ i, w i = 0) (hw : ∀ r ∈ n.primeFactors, ¬r ∣ G w)
    (core : ∀ u : Fin n → ℤ, (∑ i, u i = 0) → G u = 1 →
      (∃ s : Finset (Fin n), s.card = k ∧ ∃ a : ℤ, ∀ i ∈ s, u i = a) →
      Mixable p q (fun i => (u i : ℚ))) : Mixable p q (fun i => (w i : ℚ)) := by
  classical
  have hn : 0 < n := by omega
  have hsep (r : ℕ) (hr : r ∈ n.primeFactors) :
      ∃ i j, (w i : ZMod r) ≠ (w j : ZMod r) := by
    by_contra! e
    exact hw r hr (uniform_gcd e)
  obtain ⟨t,ht,htsep⟩ := small_separating_set w n.primeFactors hsep
  obtain ⟨b,htb,_,hb⟩ := exists_subsuperset_card_eq
    (subset_univ t) (ht.trans space) (by simp)
  let s := bᶜ
  have hs : s.card = k := by simp [s,card_compl,hb]; omega
  let y (i : Fin n) := if i ∈ s then (∑ j ∈ s, (w j : ℚ)) / s.card else (w i : ℚ)
  have hstep : Step p q (fun i => (w i : ℚ)) y := ⟨s,hs ▸ hk,fun _ => rfl⟩
  have me := step_mean hp hq hstep
  have hy : mean y = 0 := me.trans (zero_mean hz)
  suffices my : Mixable p q y by
    unfold Mixable at my ⊢
    rw [me] at my
    exact (Relation.ReflTransGen.single hstep).trans my
  by_cases c : ∀ i j, y i = y j
  · exact done_if_constant c
  obtain ⟨u,hu⟩ := primitive_exists c
  have gu : G u = 1 := by
    by_contra e
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd e
    have hm : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,prime_div_dimension hn hu hr hd,hn.ne'⟩
    obtain ⟨i,hi,j,hj,hdiff⟩ := htsep r hm
    have hentry (a : Fin n) (ha : a ∈ t) : y a = w a :=
      if_neg (fun h => (mem_compl.mp h) (htb ha))
    exact cross_witness hu hy hr (hentry i hi) (hentry j hj) hdiff hd
  apply affine_solution hp hq hn hu
  apply core u (primitive_sum hn hu) gu
  obtain ⟨_,a,ha,he⟩ := hu
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
  refine ⟨s,hs,u j,?_⟩
  intro i hi
  apply Int.cast_injective (α := ℚ)
  apply mul_left_cancel₀ ha.ne'
  rw [←he i,←he j]
  simp [y,hi,hj]


/-- The cutoff also provides room when all prime factors of the dimension,
including p and q, are counted. Compare capacity_ge in the parent. -/
theorem full_room (hp : 2 ≤ p) (hpq : p < q) (hm : M p q ≤ n) :
    max 2 n.primeFactors.card ≤ n-p := by
  have h₁ : min (q+2) (2*p+1) ≤ n := (le_max_right _ _).trans hm
  have hp₂ : p+2 ≤ n := by omega
  refine max_le (by omega) ?_
  by_cases hn : n ≤ 2*p
  · by_contra! h
    have hmem : n ∈ insert p ((Icc (p+2) (2*p)).filter fun m => m-p < m.primeFactors.card) :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₂,hn⟩,h⟩)
    have hc : C p ≤ n := (le_max_left _ _).trans hm
    have cut := Finset.le_sup (f := id) hmem
    change n ≤ _ at cut
    unfold C at hc
    omega
  · have hsize := twice_card_le_dim (n := n) (by omega)
    omega

/-- Only one prime, one prescribed block, no exceptional gcd factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ n, 2*p+1 ≤ n →
  ∀ u : Fin n → ℤ, (∑ i, u i = 0) → G u = 1 →
  (∃ s : Finset (Fin n), s.card = p ∧ ∃ a : ℤ, ∀ i ∈ s, u i = a) →
  Mixable p p (fun i => (u i : ℚ))

/-- Both sizes are available. Only the local cardinality condition is needed,
and we request the larger block whenever its complement has enough room. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
  ∀ n, q+2 ≤ n → n ≤ 2*p → max 2 n.primeFactors.card ≤ n-p →
  ∀ u : Fin n → ℤ, (∑ i, u i = 0) → G u = 1 →
  (let k := if max 2 n.primeFactors.card ≤ n-q then q else p
   ∃ s : Finset (Fin n), s.card = k ∧ ∃ a : ℤ, ∀ i ∈ s, u i = a) →
  Mixable p q (fun i => (u i : ℚ))


theorem from_clean (singleSize : H1) (shortRange : H2) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pq : p<q) (hm : M p q ≤ n) {w : Fin n → ℤ}
    (hz : ∑ i, w i = 0) (hw : ∀ r ∈ n.primeFactors, ¬r ∣ G w) :
    Mixable p q (fun i => (w i : ℚ)) := by
  have room := full_room hp.two_le pq hm
  by_cases h : n ≤ 2*p
  · have lo : min (q+2) (2*p+1) ≤ n := (le_max_right _ _).trans hm
    let k := if max 2 n.primeFactors.card ≤ n-q then q else p
    have hk : k=p ∨ k=q := by unfold k; split <;> simp
    have hk' : max 2 n.primeFactors.card ≤ n-k := by unfold k; split <;> omega
    exact core_of_clean hp.pos hq.pos hk hk' hz hw
      (shortRange p q hp hq op oq pq n (by omega) h room)
  · apply admit_second_size
    exact core_of_clean hp.pos hp.pos (.inl rfl) room hz hw
      (singleSize p hp op n (by omega))

/-- The argument does not require any input block. -/
theorem upper (singleSize : H1) (shortRange : H2) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pq : p<q) : GoodFrom p q (M p q) := by
  intro n hm x hx
  have lo : min (q+2) (2*p+1) ≤ n := (le_max_right _ _).trans hm
  have p3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := op
    omega
  have hn : 0 < n := by omega
  by_cases qn : q=n
  · apply Relation.ReflTransGen.single
    refine ⟨univ,.inr (by simp [qn]),?_⟩
    intro i
    simp [mean]
  by_cases c : ∀ i j, x i = x j
  · exact done_if_constant c
  obtain ⟨v,hv⟩ := primitive_exists c
  have nv : ¬∀ i j, v i = v j := by
    intro e
    apply c
    obtain ⟨_,a,_,hrep⟩ := hv
    intro i j
    rw [sub_eq_iff_eq_add.mp (hrep i),sub_eq_iff_eq_add.mp (hrep j),e i j]
  have hvz := primitive_sum hn hv
  obtain ⟨w,path,hz,hw⟩ := separate_all hp hq p3 pq (by omega) qn
    (hx.resolve_left c v hv) hvz nv
  apply affine_solution hp.pos hq.pos hn hv
  have doneMix := from_clean singleSize shortRange hp hq op oq pq hm hz hw
  unfold Mixable at doneMix ⊢
  rw [zero_mean hz] at doneMix
  rw [zero_mean hvz]
  exact path.trans doneMix

theorem main : H1 → H2 → OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1.H2 := by
  intro singleSize shortRange p q hp hq op oq pq n hm x hx _
  exact upper singleSize shortRange hp hq op oq pq n hm x hx

end OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1_H2_R1

