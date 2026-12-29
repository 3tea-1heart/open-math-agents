import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (3130, 3132): phi(F 3130) and phi(F 3132) differ.
F 3130 = 5 * 11 * 1877 * 5009 * Cu, so phi(F 3130) <= 4 * 10 * 1876 * 5008 * Cu.
F 3132 = 2^4 * 3^4 * 17 * ... * 187921 * Cv, where Cv has no prime factor up to 199999
(gcd with products of odd numbers, checked in the kernel). Then Cv has at most 112 prime
factors, and a Bernoulli bound gives 199999 * Cv ^ 2 <= 200223 * phi(Cv) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H2

open Finset

def Cu : ℕ := 1170175460734630845489227332847384730474638463468541112808040434411264553623551466975968556217228350932426513113472803965892796153653226400467489587287147758733976175137878018754696225572163890346767411600798634667398088120882199098485131001922182150301309522773334309724968603225400846722886920047995952020329370425670387463047132122165970887825233252177624482790504996440018686371010124130515119350769865592666513835991448813556251864334901910438156826823960585347781425841216600649367533544995242864282656685446046273117825645513886674870964521174324680519033624717471760319470629801101423221362143153330333935009607358412935513013142621652941

def Cv : ℕ := 1241118052179535795060977117524233357864036658134086163324754010021311122709169488845217801473949134548762196793587025331813343757593324911555666251744207532933433052259719330827725791365254673444639171836420701252734865307770108600081408924835609602109043209235326559041653795937905119954147641516788457079859491146250019033506851385117093950386844467771960214327690580958110016162293891818408992134861312900087151867212758578861426159877737141421771887588274775247137123210969383862030171086736068383269314757905702905195271166220392767865945990825429849785873036196737401354487723874106656217

theorem fibu : Nat.fib 3130 = 5 * (11 * (1877 * (5009 * Cu))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibv : Nat.fib 3132 = 2 ^ 4 * (3 ^ 4 * (17 * (19 * (53 * (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))))))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem tp (p q : ℕ) (hp : p.Prime) (hq : p = q + 1) : Nat.totient p = q := by
  rw [Nat.totient_prime hp]; omega

theorem tpp (p e r : ℕ) (hp : p.Prime) (he : 0 < e) (hr : p ^ (e - 1) * (p - 1) = r) :
    Nat.totient (p ^ e) = r := by
  rw [Nat.totient_prime_pow hp he, hr]

noncomputable def oddProd (a L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i acc => acc * (a + 2 * i)) L

theorem oddProd_succ (a L : ℕ) : oddProd a (L + 1) = oddProd a L * (a + 2 * L) := rfl

theorem dvd_oddProd (a : ℕ) : ∀ L i, i < L → (a + 2 * i) ∣ oddProd a L := by
  intro L
  induction L with
  | zero => intro i h; omega
  | succ L ih =>
    intro i h
    rw [oddProd_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact (ih i h').mul_right _
    · subst h'
      exact Dvd.intro_left _ rfl

noncomputable def chunkOK (c : ℕ) : Bool :=
  Nat.beq (Nat.gcd Cv (oddProd (3 + 10000 * c) 5000)) 1

noncomputable def allOK (c0 n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => chunkOK (c0 + i) && acc) n

theorem allOK_sound (c0 : ℕ) : ∀ n, allOK c0 n = true → ∀ i < n, chunkOK (c0 + i) = true := by
  intro n
  induction n with
  | zero => intro _ i h; omega
  | succ n ih =>
    intro h i hi
    have h' : (chunkOK (c0 + n) && allOK c0 n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · exact ih h'.2 i hi'
    · subst hi'
      exact h'.1

theorem shard0 : allOK 0 10 = true := by
  decide +kernel

theorem shard1 : allOK 10 10 = true := by
  decide +kernel

theorem chunk_all (c : ℕ) (hc : c < 20) : chunkOK c = true := by
  by_cases h0 : c < 10
  · have := allOK_sound 0 10 shard0 (c - 0) (by omega)
    rwa [show 0 + (c - 0) = c by omega] at this
  have := allOK_sound 10 10 shard1 (c - 10) (by omega)
  rwa [show 10 + (c - 10) = c by omega] at this

theorem Cv_odd : Cv % 2 = 1 := by decide +kernel

theorem no_small (p : ℕ) (hp : p.Prime) (hd : p ∣ Cv) : 199999 < p := by
  by_contra hle
  push_neg at hle
  have h2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    have := Cv_odd
    omega
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpj : 3 + 10000 * ((p - 3) / 2 / 5000) + 2 * ((p - 3) / 2 % 5000) = p := by omega
  have hc : (p - 3) / 2 / 5000 < 20 := by omega
  have hdvd := dvd_oddProd (3 + 10000 * ((p - 3) / 2 / 5000)) 5000 ((p - 3) / 2 % 5000)
    (Nat.mod_lt _ (by norm_num))
  rw [hpj] at hdvd
  have hg := chunk_all _ hc
  unfold chunkOK at hg
  have hg1 := Nat.eq_of_beq_eq_true hg
  have hpg := Nat.dvd_gcd hd hdvd
  rw [hg1] at hpg
  exact hp.one_lt.ne' (Nat.dvd_one.mp hpg)

theorem Cv_pos : 0 < Cv := by decide +kernel

theorem Cv_lt : Cv < 200000 ^ 113 := by decide +kernel

theorem card_le : Cv.primeFactors.card ≤ 112 := by
  set s := Cv.primeFactors
  have h1 : 200000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 200000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 200000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cv := Nat.prod_primeFactors_dvd Cv
  have h3 := Nat.le_of_dvd Cv_pos h2
  have h4 : 200000 ^ s.card < 200000 ^ 113 := lt_of_le_of_lt (h1.trans h3) Cv_lt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (200000 : ℕ))).mp h4
  omega

def factorRatio (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

theorem factorRatio_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ factorRatio p := by
  unfold factorRatio
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := lt_of_lt_of_le (by norm_num) h
  apply sub_nonneg.mpr
  simpa using (inv_le_inv₀ hp0 (by norm_num : (0 : ℚ) < 1)).mpr h

theorem one_factor_bound {q p d : ℕ} (hd : 0 < d) (hqp : q + d ≤ p) :
    (q : ℚ) ≤ ((q : ℚ) + d) * factorRatio p ^ d := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hc : (0 : ℚ) < (q : ℚ) + d := by positivity
  have hp : (q : ℚ) + d ≤ (p : ℚ) := by exact_mod_cast hqp
  have hp' : (0 : ℚ) < (p : ℚ) := hc.trans_le hp
  have hratio : 0 ≤ factorRatio p := factorRatio_nonneg (by omega)
  have hbern := one_add_mul_sub_le_pow (a := factorRatio p) (by linarith) d
  have hinv := (inv_le_inv₀ hp' hc).mpr hp
  have hscaled := mul_le_mul_of_nonneg_left hinv hdq.le
  have hcompare : 1 - (d : ℚ) * ((q : ℚ) + d)⁻¹ ≤ 1 + (d : ℚ) * (factorRatio p - 1) := by
    unfold factorRatio
    linarith
  calc
    (q : ℚ) = ((q : ℚ) + d) * (1 - (d : ℚ) * ((q : ℚ) + d)⁻¹) := by
      field_simp
      ring
    _ ≤ ((q : ℚ) + d) * factorRatio p ^ d :=
      mul_le_mul_of_nonneg_left (hcompare.trans hbern) hc.le

theorem congruent_gap {d a b : ℕ} (hab : a < b) (hmod : a ≡ b [MOD d]) :
    a + d ≤ b := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hmod.dvd'
  omega

theorem tail_bound (s : Finset ℕ) (q d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, q < p ∧ q ≡ p [MOD d]) :
    (q : ℚ) ≤ ((q : ℚ) + (d : ℚ) * (s.card : ℚ)) * (∏ p ∈ s, factorRatio p) ^ d := by
  induction s using Finset.induction_on_min generalizing q with
  | empty => simp
  | insert a s hmin ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hmin a h)
    obtain ⟨haq, hamod⟩ := hs a (mem_insert_self _ _)
    have hagap := congruent_gap haq hamod
    have hnext : q + d ≡ q [MOD d] := by simp [Nat.ModEq]
    have htail : ∀ p ∈ s, q + d < p ∧ q + d ≡ p [MOD d] := by
      intro p hp
      exact ⟨lt_of_le_of_lt hagap (hmin p hp), hnext.trans (hs p (mem_insert_of_mem hp)).2⟩
    have hrecur := ih (q + d) htail
    have hpow : 0 ≤ factorRatio a ^ d :=
      pow_nonneg (factorRatio_nonneg (by omega)) _
    push_cast at hrecur
    rw [prod_insert ha, card_insert_of_notMem ha]
    push_cast
    calc
      (q : ℚ) ≤ ((q : ℚ) + d) * factorRatio a ^ d := one_factor_bound hd hagap
      _ ≤ (((q : ℚ) + d + (d : ℚ) * (s.card : ℚ)) * (∏ p ∈ s, factorRatio p) ^ d) *
          factorRatio a ^ d := mul_le_mul_of_nonneg_right hrecur hpow
      _ = _ := by rw [mul_pow]; ring


theorem tail_Cv :
    (199999 : ℚ) * (Cv : ℚ) ^ 2 ≤ (200223 : ℚ) * ((Cv.totient : ℕ) : ℚ) ^ 2 := by
  have hs : ∀ p ∈ Cv.primeFactors, 199999 < p ∧ 199999 ≡ p [MOD 2] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := no_small p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpo : p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left (by omega))
    refine ⟨hlt, ?_⟩
    show 199999 % 2 = p % 2
    omega
  have h := tail_bound Cv.primeFactors 199999 2 (by norm_num) hs
  have htot : ((Cv.totient : ℕ) : ℚ) = (Cv : ℚ) * ∏ p ∈ Cv.primeFactors, factorRatio p := by
    rw [Nat.totient_eq_mul_prod_factors]
    rfl
  have hcard : ((Cv.primeFactors.card : ℕ) : ℚ) ≤ 112 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cv.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cv : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (199999 : ℚ) ≤ 200223 * P ^ 2 := by
    have : ((199999 : ℚ) + 2 * (Cv.primeFactors.card : ℚ)) * P ^ 2 ≤ 200223 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (199999 : ℚ) * (Cv : ℚ) ^ 2 ≤ (200223 * P ^ 2) * (Cv : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cv_nat : 199999 * Cv ^ 2 ≤ 200223 * Cv.totient ^ 2 := by
  exact_mod_cast tail_Cv

theorem final_check : 200223 * (375800320 ^ 2 * Cu ^ 2) < 199999 * (354727829115784897375080395436777871294269255865965792460800 ^ 2 * Cv ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 199999 * a ^ 2 ≤ 200223 * x ^ 2)
    (hfin : 200223 * (375800320 ^ 2 * b ^ 2) < 199999 * (354727829115784897375080395436777871294269255865965792460800 ^ 2 * a ^ 2))
    (hK : 354727829115784897375080395436777871294269255865965792460800 * x = 375800320 * y) : False := by
  have hsq : (354727829115784897375080395436777871294269255865965792460800 * x) ^ 2 ≤ (375800320 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 199999 * (354727829115784897375080395436777871294269255865965792460800 ^ 2 * a ^ 2) ≤ 354727829115784897375080395436777871294269255865965792460800 ^ 2 * (200223 * x ^ 2) := by
    calc
      199999 * (354727829115784897375080395436777871294269255865965792460800 ^ 2 * a ^ 2) = 354727829115784897375080395436777871294269255865965792460800 ^ 2 * (199999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 354727829115784897375080395436777871294269255865965792460800 ^ 2 * (200223 * x ^ 2) = 200223 * (354727829115784897375080395436777871294269255865965792460800 * x) ^ 2 := by
    ring
  have e3 : 200223 * (354727829115784897375080395436777871294269255865965792460800 * x) ^ 2 ≤ 200223 * (375800320 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (354727829115784897375080395436777871294269255865965792460800 * x) ^ 2 ≤ (375800320 * b) ^ 2 := hsq
      _ = 375800320 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (5) (11 * (1877 * (5009 * Cu))) := by decide +kernel
theorem cu1 : Nat.Coprime (11) (1877 * (5009 * Cu)) := by decide +kernel
theorem cu2 : Nat.Coprime (1877) (5009 * Cu) := by decide +kernel
theorem cu3 : Nat.Coprime (5009) (Cu) := by decide +kernel
theorem cv0 : Nat.Coprime (2 ^ 4) (3 ^ 4 * (17 * (19 * (53 * (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))))))))))) := by decide +kernel
theorem cv1 : Nat.Coprime (3 ^ 4) (17 * (19 * (53 * (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))))))))))))) := by decide +kernel
theorem cv2 : Nat.Coprime (17) (19 * (53 * (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))))))))) := by decide +kernel
theorem cv3 : Nat.Coprime (19) (53 * (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))))))))))) := by decide +kernel
theorem cv4 : Nat.Coprime (53) (59 * (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))))))) := by decide +kernel
theorem cv5 : Nat.Coprime (59) (107 * (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))))))))) := by decide +kernel
theorem cv6 : Nat.Coprime (107) (109 * (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))))) := by decide +kernel
theorem cv7 : Nat.Coprime (109) (173 * (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))))))) := by decide +kernel
theorem cv8 : Nat.Coprime (173) (347 * (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))))) := by decide +kernel
theorem cv9 : Nat.Coprime (347) (349 * (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))))) := by decide +kernel
theorem cv10 : Nat.Coprime (349) (2089 * (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))))) := by decide +kernel
theorem cv11 : Nat.Coprime (2089) (5779 * (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))))) := by decide +kernel
theorem cv12 : Nat.Coprime (5779) (19489 * (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))))) := by decide +kernel
theorem cv13 : Nat.Coprime (19489) (20357 * (31321 * (36017 * (40193 * (97787 * (187921 * Cv)))))) := by decide +kernel
theorem cv14 : Nat.Coprime (20357) (31321 * (36017 * (40193 * (97787 * (187921 * Cv))))) := by decide +kernel
theorem cv15 : Nat.Coprime (31321) (36017 * (40193 * (97787 * (187921 * Cv)))) := by decide +kernel
theorem cv16 : Nat.Coprime (36017) (40193 * (97787 * (187921 * Cv))) := by decide +kernel
theorem cv17 : Nat.Coprime (40193) (97787 * (187921 * Cv)) := by decide +kernel
theorem cv18 : Nat.Coprime (97787) (187921 * Cv) := by decide +kernel
theorem cv19 : Nat.Coprime (187921) (Cv) := by decide +kernel

theorem main_ne : (Nat.fib 3130).totient ≠ (Nat.fib 3132).totient := by
  intro heq
  rw [fibu, fibv] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6, Nat.totient_mul cv7, Nat.totient_mul cv8, Nat.totient_mul cv9, Nat.totient_mul cv10, Nat.totient_mul cv11, Nat.totient_mul cv12, Nat.totient_mul cv13, Nat.totient_mul cv14, Nat.totient_mul cv15, Nat.totient_mul cv16, Nat.totient_mul cv17, Nat.totient_mul cv18, Nat.totient_mul cv19] at heq
  rw [tp 5 4 (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 1877 1876 (by norm_num) rfl, tp 5009 5008 (by norm_num) rfl] at heq
  rw [tpp 2 4 8 (by norm_num) (by norm_num) rfl, tpp 3 4 54 (by norm_num) (by norm_num) rfl, tp 17 16 (by norm_num) rfl, tp 19 18 (by norm_num) rfl, tp 53 52 (by norm_num) rfl, tp 59 58 (by norm_num) rfl, tp 107 106 (by norm_num) rfl, tp 109 108 (by norm_num) rfl, tp 173 172 (by norm_num) rfl, tp 347 346 (by norm_num) rfl, tp 349 348 (by norm_num) rfl, tp 2089 2088 (by norm_num) rfl, tp 5779 5778 (by norm_num) rfl, tp 19489 19488 (by norm_num) rfl, tp 20357 20356 (by norm_num) rfl, tp 31321 31320 (by norm_num) rfl, tp 36017 36016 (by norm_num) rfl, tp 40193 40192 (by norm_num) rfl, tp 97787 97786 (by norm_num) rfl, tp 187921 187920 (by norm_num) rfl] at heq
  have hy0 : Cu.totient ≤ Cu := Nat.totient_le _
  have ht := tail_Cv_nat
  have hfin := final_check
  generalize hy : Cu.totient = y at heq hy0
  generalize hx : Cv.totient = x at heq ht
  generalize ha : Cv = a at ht hfin
  generalize hb : Cu = b at hy0 hfin
  have hK : 354727829115784897375080395436777871294269255865965792460800 * x = 375800320 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H2.main_ne
