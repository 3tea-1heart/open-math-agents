import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (4150, 4152): phi(F 4150) and phi(F 4152) differ.
F 4152 = (small primes) * Ct, so phi(F 4152) <= phi(small part) * Ct.
F 4150 = (small primes) * Cs, where Cs has no prime factor up to 499999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 148 prime
factors, and a Bernoulli bound gives 499999 * Cs ^ 2 <= 500295 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2

open Finset

def Ct : ℕ := 8319174063753882295065997127786913719379272687844779942189848545634205860548767067652977240000430906911605943862141425422464700634784883513641766614640535138730192520942569822232200824058603285686457668642599424775823211569530680900711417271973135167946629126758462729273395215323494296070040936777444858219867143878243088625029445598910693964965723511478435097307494789769551537304440877466644741397001680492437777535721705906917642837993785217099913399846710032480743793378014122989364761335275792130006810463486388506942265284316164674280182239950535302177345738692748749021687674262884779149915131793794001175821480821698606807017967460185493172138409756015645350124966829156819867476836192678186122130942230608928153250630160881454236029169001330175554372555529317831608323660643641306794231231791154095299777193260236548878534925733287

def Cs : ℕ := 20726557422592633866322162100776551114384475266591892000736934200688680775556851667483866973207336602242851260291152146750572314753591582841490181580705699867901252324683629798599616290204302197407168663660031535278505752771265914268891173241957362055972545876514620113395873479219729710387420338230747166455816214175763884699155601326172981757970775825731096048949909039379794674091469332275726017564835154187387104452251460173229424798887087975172123169207307600935007613270751545603296809083811847757762670242794936961909734987956152837877247866118988018576038669444564450889232990810487374245731598786021139310178791204124736259215776199692582067457016443042226323518801063543522623571187546684064401121289954966521294871345580140083444686396647240532374397405565225639929647364059442976468173621481901848714707320495616186890855229289869923033

theorem fibt : Nat.fib 4152 = 2 ^ 5 * (3 ^ 2 * (7 * (23 * (1039 * (6229 * (58129 * (78889 * (203449 * Ct)))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 4150 = 5 ^ 2 * (11 * (101 * (151 * (3001 * (12451 * (273901 * Cs)))))) := by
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
  Nat.beq (Nat.gcd Cs (oddProd (3 + 10000 * c) 5000)) 1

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

theorem shard2 : allOK 20 10 = true := by
  decide +kernel

theorem shard3 : allOK 30 10 = true := by
  decide +kernel

theorem shard4 : allOK 40 10 = true := by
  decide +kernel

theorem chunk_all (c : ℕ) (hc : c < 50) : chunkOK c = true := by
  by_cases h0 : c < 10
  · have := allOK_sound 0 10 shard0 (c - 0) (by omega)
    rwa [show 0 + (c - 0) = c by omega] at this
  by_cases h1 : c < 20
  · have := allOK_sound 10 10 shard1 (c - 10) (by omega)
    rwa [show 10 + (c - 10) = c by omega] at this
  by_cases h2 : c < 30
  · have := allOK_sound 20 10 shard2 (c - 20) (by omega)
    rwa [show 20 + (c - 20) = c by omega] at this
  by_cases h3 : c < 40
  · have := allOK_sound 30 10 shard3 (c - 30) (by omega)
    rwa [show 30 + (c - 30) = c by omega] at this
  have := allOK_sound 40 10 shard4 (c - 40) (by omega)
  rwa [show 40 + (c - 40) = c by omega] at this

theorem Cs_odd : Cs % 2 = 1 := by decide +kernel

theorem no_small (p : ℕ) (hp : p.Prime) (hd : p ∣ Cs) : 499999 < p := by
  by_contra hle
  push_neg at hle
  have h2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    have := Cs_odd
    omega
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpj : 3 + 10000 * ((p - 3) / 2 / 5000) + 2 * ((p - 3) / 2 % 5000) = p := by omega
  have hc : (p - 3) / 2 / 5000 < 50 := by omega
  have hdvd := dvd_oddProd (3 + 10000 * ((p - 3) / 2 / 5000)) 5000 ((p - 3) / 2 % 5000)
    (Nat.mod_lt _ (by norm_num))
  rw [hpj] at hdvd
  have hg := chunk_all _ hc
  unfold chunkOK at hg
  have hg1 := Nat.eq_of_beq_eq_true hg
  have hpg := Nat.dvd_gcd hd hdvd
  rw [hg1] at hpg
  exact hp.one_lt.ne' (Nat.dvd_one.mp hpg)

theorem Cs_pos : 0 < Cs := by decide +kernel

theorem Cs_lt : Cs < 500000 ^ 149 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 148 := by
  set s := Cs.primeFactors
  have h1 : 500000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 500000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 500000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 500000 ^ s.card < 500000 ^ 149 := lt_of_le_of_lt (h1.trans h3) Cs_lt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (500000 : ℕ))).mp h4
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


theorem tail_Cs :
    (499999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (500295 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
  have hs : ∀ p ∈ Cs.primeFactors, 499999 < p ∧ 499999 ≡ p [MOD 2] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := no_small p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpo : p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left (by omega))
    refine ⟨hlt, ?_⟩
    show 499999 % 2 = p % 2
    omega
  have h := tail_bound Cs.primeFactors 499999 2 (by norm_num) hs
  have htot : ((Cs.totient : ℕ) : ℚ) = (Cs : ℚ) * ∏ p ∈ Cs.primeFactors, factorRatio p := by
    rw [Nat.totient_eq_mul_prod_factors]
    rfl
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 148 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (499999 : ℚ) ≤ 500295 * P ^ 2 := by
    have : ((499999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 500295 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (499999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (500295 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 499999 * Cs ^ 2 ≤ 500295 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 500295 * (76425954747525644524978176 ^ 2 * Ct ^ 2) < 499999 * (30690495000000000000 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 499999 * a ^ 2 ≤ 500295 * x ^ 2)
    (hfin : 500295 * (76425954747525644524978176 ^ 2 * b ^ 2) < 499999 * (30690495000000000000 ^ 2 * a ^ 2))
    (hK : 30690495000000000000 * x = 76425954747525644524978176 * y) : False := by
  have hsq : (30690495000000000000 * x) ^ 2 ≤ (76425954747525644524978176 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 499999 * (30690495000000000000 ^ 2 * a ^ 2) ≤ 30690495000000000000 ^ 2 * (500295 * x ^ 2) := by
    calc
      499999 * (30690495000000000000 ^ 2 * a ^ 2) = 30690495000000000000 ^ 2 * (499999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 30690495000000000000 ^ 2 * (500295 * x ^ 2) = 500295 * (30690495000000000000 * x) ^ 2 := by
    ring
  have e3 : 500295 * (30690495000000000000 * x) ^ 2 ≤ 500295 * (76425954747525644524978176 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (30690495000000000000 * x) ^ 2 ≤ (76425954747525644524978176 * b) ^ 2 := hsq
      _ = 76425954747525644524978176 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (2 ^ 5) (3 ^ 2 * (7 * (23 * (1039 * (6229 * (58129 * (78889 * (203449 * Ct)))))))) := by decide +kernel
theorem cu1 : Nat.Coprime (3 ^ 2) (7 * (23 * (1039 * (6229 * (58129 * (78889 * (203449 * Ct))))))) := by decide +kernel
theorem cu2 : Nat.Coprime (7) (23 * (1039 * (6229 * (58129 * (78889 * (203449 * Ct)))))) := by decide +kernel
theorem cu3 : Nat.Coprime (23) (1039 * (6229 * (58129 * (78889 * (203449 * Ct))))) := by decide +kernel
theorem cu4 : Nat.Coprime (1039) (6229 * (58129 * (78889 * (203449 * Ct)))) := by decide +kernel
theorem cu5 : Nat.Coprime (6229) (58129 * (78889 * (203449 * Ct))) := by decide +kernel
theorem cu6 : Nat.Coprime (58129) (78889 * (203449 * Ct)) := by decide +kernel
theorem cu7 : Nat.Coprime (78889) (203449 * Ct) := by decide +kernel
theorem cu8 : Nat.Coprime (203449) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (5 ^ 2) (11 * (101 * (151 * (3001 * (12451 * (273901 * Cs)))))) := by decide +kernel
theorem cv1 : Nat.Coprime (11) (101 * (151 * (3001 * (12451 * (273901 * Cs))))) := by decide +kernel
theorem cv2 : Nat.Coprime (101) (151 * (3001 * (12451 * (273901 * Cs)))) := by decide +kernel
theorem cv3 : Nat.Coprime (151) (3001 * (12451 * (273901 * Cs))) := by decide +kernel
theorem cv4 : Nat.Coprime (3001) (12451 * (273901 * Cs)) := by decide +kernel
theorem cv5 : Nat.Coprime (12451) (273901 * Cs) := by decide +kernel
theorem cv6 : Nat.Coprime (273901) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 4150).totient ≠ (Nat.fib 4152).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3, Nat.totient_mul cu4, Nat.totient_mul cu5, Nat.totient_mul cu6, Nat.totient_mul cu7, Nat.totient_mul cu8] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6] at heq
  rw [tpp 2 5 16 (by norm_num) (by norm_num) rfl, tpp 3 2 6 (by norm_num) (by norm_num) rfl, tp 7 6 (by norm_num) rfl, tp 23 22 (by norm_num) rfl, tp 1039 1038 (by norm_num) rfl, tp 6229 6228 (by norm_num) rfl, tp 58129 58128 (by norm_num) rfl, tp 78889 78888 (by norm_num) rfl, tp 203449 203448 (by norm_num) rfl] at heq
  rw [tpp 5 2 20 (by norm_num) (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 101 100 (by norm_num) rfl, tp 151 150 (by norm_num) rfl, tp 3001 3000 (by norm_num) rfl, tp 12451 12450 (by norm_num) rfl, tp 273901 273900 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 30690495000000000000 * x = 76425954747525644524978176 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2.main_ne
