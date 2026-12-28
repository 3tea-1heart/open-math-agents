import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (5350, 5352): phi(F 5350) and phi(F 5352) differ.
F 5350 = (small primes) * Ct, so phi(F 5350) <= phi(small part) * Ct.
F 5352 = (small primes) * Cs, where Cs has no prime factor up to 999999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 179 prime
factors, and a Bernoulli bound gives 999999 * Cs ^ 2 <= 1000357 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open Finset

def Ct : ℕ := 1860347081267830568514424052884638265286107503493316778678078631393939213579842123798603190871828772695584037407393609996502686917554693265303826537472481371325541220475008837532924268409244755273956721807859025627994664119408154925069037218500963872129533068036405500908755776145374904432950916322988060978212241553528142996108005617713897764931370108619082267944320471835067462576470468835086142926918684530043808237612104895575230302274676789811285357943525406501171176690946449846205341091562033178390161414480133796288397375407595778995039560227535573960073227568134253349970206495692011671580428776082993233543322378060385203902539352309589989420941647747714194139909787332183699438653135109028606956040992394454241526537788525130216454543654339391120901193743675000503584536689282558978462382048514127961972403037301878989062730612710237500045423822387471244827301414918304254806718775956750171353263546484314992434458363276783754655067512960680223651790475845043464274345587367881824149312886376422605278313280342901317595155184094041319527542436657786333814004779901414635623230227109467

def Cs : ℕ := 1011868222873729100263402613146658861678388555039196979914592779430459896936760883531515780220431151680330870568782706157726901832971890277436258541905504728489249252652031123895795061489905061001787111876235673614192683629999109517472701450979610870489584857019052298541277488793433082679392073731973950971844791144054504576782403639135041838337002117220940071358924425105477010526323199850982485378202521921318477313756186450182167185708070501067132902424453608350888275253802283499564066323897519992411258954787765848896966649620119598941363914493358038676236268389692137128657975342045608465417542506223663419612514495214114979137268444660938503089029085514077655161205578849836197377460911123031597044005653332906758443302019944617111025193192030428856629863033946620291778631738124608901427506483237365774207317066168237927953305831526622539252050340814047011632867465535890648178927505034218719859341919321796375580988222084190798941401014913405871051018780430712028082249984761793969493206216996613795100682683049712179888459144672467503243249476033482847262244916617443

theorem fibt : Nat.fib 5350 = 5 ^ 2 * (11 * (101 * (151 * (2141 * (3001 * (5351 * (202231 * Ct))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 5352 = 2 ^ 5 * (3 ^ 2 * (7 * (23 * (1783 * (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs))))))))))) := by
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

theorem shard5 : allOK 50 10 = true := by
  decide +kernel

theorem shard6 : allOK 60 10 = true := by
  decide +kernel

theorem shard7 : allOK 70 10 = true := by
  decide +kernel

theorem shard8 : allOK 80 10 = true := by
  decide +kernel

theorem shard9 : allOK 90 10 = true := by
  decide +kernel

theorem chunk_all (c : ℕ) (hc : c < 100) : chunkOK c = true := by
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
  by_cases h4 : c < 50
  · have := allOK_sound 40 10 shard4 (c - 40) (by omega)
    rwa [show 40 + (c - 40) = c by omega] at this
  by_cases h5 : c < 60
  · have := allOK_sound 50 10 shard5 (c - 50) (by omega)
    rwa [show 50 + (c - 50) = c by omega] at this
  by_cases h6 : c < 70
  · have := allOK_sound 60 10 shard6 (c - 60) (by omega)
    rwa [show 60 + (c - 60) = c by omega] at this
  by_cases h7 : c < 80
  · have := allOK_sound 70 10 shard7 (c - 70) (by omega)
    rwa [show 70 + (c - 70) = c by omega] at this
  by_cases h8 : c < 90
  · have := allOK_sound 80 10 shard8 (c - 80) (by omega)
    rwa [show 80 + (c - 80) = c by omega] at this
  have := allOK_sound 90 10 shard9 (c - 90) (by omega)
  rwa [show 90 + (c - 90) = c by omega] at this

theorem Cs_odd : Cs % 2 = 1 := by decide +kernel

theorem no_small (p : ℕ) (hp : p.Prime) (hd : p ∣ Cs) : 999999 < p := by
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
  have hc : (p - 3) / 2 / 5000 < 100 := by omega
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

theorem Cs_lt : Cs < 1000000 ^ 180 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 179 := by
  set s := Cs.primeFactors
  have h1 : 1000000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 1000000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 1000000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 1000000 ^ s.card < 1000000 ^ 180 := lt_of_le_of_lt (h1.trans h3) Cs_lt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (1000000 : ℕ))).mp h4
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
    (999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (1000357 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
  have hs : ∀ p ∈ Cs.primeFactors, 999999 < p ∧ 999999 ≡ p [MOD 2] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := no_small p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpo : p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left (by omega))
    refine ⟨hlt, ?_⟩
    show 999999 % 2 = p % 2
    omega
  have h := tail_bound Cs.primeFactors 999999 2 (by norm_num) hs
  have htot : ((Cs.totient : ℕ) : ℚ) = (Cs : ℚ) * ∏ p ∈ Cs.primeFactors, factorRatio p := by
    rw [Nat.totient_eq_mul_prod_factors]
    rfl
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 179 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (999999 : ℚ) ≤ 1000357 * P ^ 2 := by
    have : ((999999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 1000357 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (1000357 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 999999 * Cs ^ 2 ≤ 1000357 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 1000357 * (20837981430000000000000 ^ 2 * Ct ^ 2) < 999999 * (38323214059975372437988978694323725926400 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 999999 * a ^ 2 ≤ 1000357 * x ^ 2)
    (hfin : 1000357 * (20837981430000000000000 ^ 2 * b ^ 2) < 999999 * (38323214059975372437988978694323725926400 ^ 2 * a ^ 2))
    (hK : 38323214059975372437988978694323725926400 * x = 20837981430000000000000 * y) : False := by
  have hsq : (38323214059975372437988978694323725926400 * x) ^ 2 ≤ (20837981430000000000000 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 999999 * (38323214059975372437988978694323725926400 ^ 2 * a ^ 2) ≤ 38323214059975372437988978694323725926400 ^ 2 * (1000357 * x ^ 2) := by
    calc
      999999 * (38323214059975372437988978694323725926400 ^ 2 * a ^ 2) = 38323214059975372437988978694323725926400 ^ 2 * (999999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 38323214059975372437988978694323725926400 ^ 2 * (1000357 * x ^ 2) = 1000357 * (38323214059975372437988978694323725926400 * x) ^ 2 := by
    ring
  have e3 : 1000357 * (38323214059975372437988978694323725926400 * x) ^ 2 ≤ 1000357 * (20837981430000000000000 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (38323214059975372437988978694323725926400 * x) ^ 2 ≤ (20837981430000000000000 * b) ^ 2 := hsq
      _ = 20837981430000000000000 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (5 ^ 2) (11 * (101 * (151 * (2141 * (3001 * (5351 * (202231 * Ct))))))) := by decide +kernel
theorem cu1 : Nat.Coprime (11) (101 * (151 * (2141 * (3001 * (5351 * (202231 * Ct)))))) := by decide +kernel
theorem cu2 : Nat.Coprime (101) (151 * (2141 * (3001 * (5351 * (202231 * Ct))))) := by decide +kernel
theorem cu3 : Nat.Coprime (151) (2141 * (3001 * (5351 * (202231 * Ct)))) := by decide +kernel
theorem cu4 : Nat.Coprime (2141) (3001 * (5351 * (202231 * Ct))) := by decide +kernel
theorem cu5 : Nat.Coprime (3001) (5351 * (202231 * Ct)) := by decide +kernel
theorem cu6 : Nat.Coprime (5351) (202231 * Ct) := by decide +kernel
theorem cu7 : Nat.Coprime (202231) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (2 ^ 5) (3 ^ 2 * (7 * (23 * (1783 * (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs))))))))))) := by decide +kernel
theorem cv1 : Nat.Coprime (3 ^ 2) (7 * (23 * (1783 * (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs)))))))))) := by decide +kernel
theorem cv2 : Nat.Coprime (7) (23 * (1783 * (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs))))))))) := by decide +kernel
theorem cv3 : Nat.Coprime (23) (1783 * (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs)))))))) := by decide +kernel
theorem cv4 : Nat.Coprime (1783) (4013 * (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs))))))) := by decide +kernel
theorem cv5 : Nat.Coprime (4013) (13381 * (37463 * (108377 * (175723 * (209621 * (211403 * Cs)))))) := by decide +kernel
theorem cv6 : Nat.Coprime (13381) (37463 * (108377 * (175723 * (209621 * (211403 * Cs))))) := by decide +kernel
theorem cv7 : Nat.Coprime (37463) (108377 * (175723 * (209621 * (211403 * Cs)))) := by decide +kernel
theorem cv8 : Nat.Coprime (108377) (175723 * (209621 * (211403 * Cs))) := by decide +kernel
theorem cv9 : Nat.Coprime (175723) (209621 * (211403 * Cs)) := by decide +kernel
theorem cv10 : Nat.Coprime (209621) (211403 * Cs) := by decide +kernel
theorem cv11 : Nat.Coprime (211403) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 5350).totient ≠ (Nat.fib 5352).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3, Nat.totient_mul cu4, Nat.totient_mul cu5, Nat.totient_mul cu6, Nat.totient_mul cu7] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6, Nat.totient_mul cv7, Nat.totient_mul cv8, Nat.totient_mul cv9, Nat.totient_mul cv10, Nat.totient_mul cv11] at heq
  rw [tpp 5 2 20 (by norm_num) (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 101 100 (by norm_num) rfl, tp 151 150 (by norm_num) rfl, tp 2141 2140 (by norm_num) rfl, tp 3001 3000 (by norm_num) rfl, tp 5351 5350 (by norm_num) rfl, tp 202231 202230 (by norm_num) rfl] at heq
  rw [tpp 2 5 16 (by norm_num) (by norm_num) rfl, tpp 3 2 6 (by norm_num) (by norm_num) rfl, tp 7 6 (by norm_num) rfl, tp 23 22 (by norm_num) rfl, tp 1783 1782 (by norm_num) rfl, tp 4013 4012 (by norm_num) rfl, tp 13381 13380 (by norm_num) rfl, tp 37463 37462 (by norm_num) rfl, tp 108377 108376 (by norm_num) rfl, tp 175723 175722 (by norm_num) rfl, tp 209621 209620 (by norm_num) rfl, tp 211403 211402 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 38323214059975372437988978694323725926400 * x = 20837981430000000000000 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.main_ne
