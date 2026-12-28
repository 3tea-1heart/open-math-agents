import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (5590, 5592): phi(F 5590) and phi(F 5592) differ.
F 5590 = (small primes) * Ct, so phi(F 5590) <= phi(small part) * Ct.
F 5592 = (small primes) * Cs, where Cs has no prime factor up to 299999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 209 prime
factors, and a Bernoulli bound gives 299999 * Cs ^ 2 <= 300417 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

open Finset

def Ct : ℕ := 2067048187760485516596066243763022466026334830335769483118211334803230737221751486236004970011412167324386061018066061293402635130427831383463377043897303248368658317042423417669648244747040985298524925296450454876856934372900314558791707057747040998120678228945939565099782833338370347252045267578405021902725160821744735882809552450529585224315686008525305196139608207935549081576735657514028143556731283117674157903586704534269677367522561612737356375664559487959814578285712273493372412499228421491337919534699628773455645844241796115978791672736126612872688063672171430450157731032499193329006196790741094719431371411272586297368374445541263379205091595669930597369020699935198001231328223367809604010812997681368672094422388298922426972977457959458733132393494069330950462240903823431212766497243110514726250778566085742548212349273274578909284252197069445720435974796689716477828188749681115523139425774607160323534132377311831183465682475140741681036742746708226247012473688391850448083364587243071442897498987293046825386993900372152924850876138524701002853760742329774738963398860250639301557780842713719613848207

def Cs : ℕ := 20543244987707106928626715453687809863451262385618637671047105757098763200264516333935916538124740406430701013888868458414594710933875010164512312937846742556856729113949696730238729831315993124199115667919889034962168266071989295585846467191878620480561466047406760595655425782102287055743587085921807248551193095253728582411765160949403363106246752823658130206609003430466375831778594326454129934833770509102983224638582282398405735590563148220271168420104849372887243115741476051236143028884711823097365671301843701447755785095150862467119138594942155669068953921778325325787615032914018127408172479754429799503540362473500042866249785282506791652377953268539818914242526722408488205863954049397638948519358678374266455433647527928044772199049116185664090723786348955449486255443185813563031175989467423450596113302669826827655074888664169058394310605283063671664940122477876277645702721934213658808059754898469280879676261995209710093079695452855919458100853208241468331653105258442127313028834423537586660560937410822536973077981846677709851155288386012988676387288206987486624195834364900619309182908580860470412223488736613961228303672679269

theorem fibt : Nat.fib 5590 = 5 * (11 * (131 * (233 * (431 * (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))))))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 5592 = 2 ^ 5 * (3 ^ 2 * (7 * (23 * (1399 * (8387 * (13049 * (139801 * Cs))))))) := by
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

theorem chunk_all (c : ℕ) (hc : c < 30) : chunkOK c = true := by
  by_cases h0 : c < 10
  · have := allOK_sound 0 10 shard0 (c - 0) (by omega)
    rwa [show 0 + (c - 0) = c by omega] at this
  by_cases h1 : c < 20
  · have := allOK_sound 10 10 shard1 (c - 10) (by omega)
    rwa [show 10 + (c - 10) = c by omega] at this
  have := allOK_sound 20 10 shard2 (c - 20) (by omega)
  rwa [show 20 + (c - 20) = c by omega] at this

theorem Cs_odd : Cs % 2 = 1 := by decide +kernel

theorem no_small (p : ℕ) (hp : p.Prime) (hd : p ∣ Cs) : 299999 < p := by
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
  have hc : (p - 3) / 2 / 5000 < 30 := by omega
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

theorem Cs_lt : Cs < 300000 ^ 210 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 209 := by
  set s := Cs.primeFactors
  have h1 : 300000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 300000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 300000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 300000 ^ s.card < 300000 ^ 210 := lt_of_le_of_lt (h1.trans h3) Cs_lt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (300000 : ℕ))).mp h4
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
    (299999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (300417 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
  have hs : ∀ p ∈ Cs.primeFactors, 299999 < p ∧ 299999 ≡ p [MOD 2] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := no_small p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpo : p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left (by omega))
    refine ⟨hlt, ?_⟩
    show 299999 % 2 = p % 2
    omega
  have h := tail_bound Cs.primeFactors 299999 2 (by norm_num) hs
  have htot : ((Cs.totient : ℕ) : ℚ) = (Cs : ℚ) * ∏ p ∈ Cs.primeFactors, factorRatio p := by
    rw [Nat.totient_eq_mul_prod_factors]
    rfl
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 209 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (299999 : ℚ) ≤ 300417 * P ^ 2 := by
    have : ((299999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 300417 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (299999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (300417 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 299999 * Cs ^ 2 ≤ 300417 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 300417 * (2687521547688142849351678392155504640000000000 ^ 2 * Ct ^ 2) < 299999 * (270993149989451366400 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 299999 * a ^ 2 ≤ 300417 * x ^ 2)
    (hfin : 300417 * (2687521547688142849351678392155504640000000000 ^ 2 * b ^ 2) < 299999 * (270993149989451366400 ^ 2 * a ^ 2))
    (hK : 270993149989451366400 * x = 2687521547688142849351678392155504640000000000 * y) : False := by
  have hsq : (270993149989451366400 * x) ^ 2 ≤ (2687521547688142849351678392155504640000000000 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 299999 * (270993149989451366400 ^ 2 * a ^ 2) ≤ 270993149989451366400 ^ 2 * (300417 * x ^ 2) := by
    calc
      299999 * (270993149989451366400 ^ 2 * a ^ 2) = 270993149989451366400 ^ 2 * (299999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 270993149989451366400 ^ 2 * (300417 * x ^ 2) = 300417 * (270993149989451366400 * x) ^ 2 := by
    ring
  have e3 : 300417 * (270993149989451366400 * x) ^ 2 ≤ 300417 * (2687521547688142849351678392155504640000000000 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (270993149989451366400 * x) ^ 2 ≤ (2687521547688142849351678392155504640000000000 * b) ^ 2 := hsq
      _ = 2687521547688142849351678392155504640000000000 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (5) (11 * (131 * (233 * (431 * (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))))))))))) := by decide +kernel
theorem cu1 : Nat.Coprime (11) (131 * (233 * (431 * (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct))))))))))))) := by decide +kernel
theorem cu2 : Nat.Coprime (131) (233 * (431 * (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))))))))) := by decide +kernel
theorem cu3 : Nat.Coprime (233) (431 * (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct))))))))))) := by decide +kernel
theorem cu4 : Nat.Coprime (431) (521 * (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))))))) := by decide +kernel
theorem cu5 : Nat.Coprime (521) (1117 * (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct))))))))) := by decide +kernel
theorem cu6 : Nat.Coprime (1117) (1291 * (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))))) := by decide +kernel
theorem cu7 : Nat.Coprime (1291) (1721 * (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct))))))) := by decide +kernel
theorem cu8 : Nat.Coprime (1721) (2081 * (5591 * (6709 * (14533 * (24571 * (144481 * Ct)))))) := by decide +kernel
theorem cu9 : Nat.Coprime (2081) (5591 * (6709 * (14533 * (24571 * (144481 * Ct))))) := by decide +kernel
theorem cu10 : Nat.Coprime (5591) (6709 * (14533 * (24571 * (144481 * Ct)))) := by decide +kernel
theorem cu11 : Nat.Coprime (6709) (14533 * (24571 * (144481 * Ct))) := by decide +kernel
theorem cu12 : Nat.Coprime (14533) (24571 * (144481 * Ct)) := by decide +kernel
theorem cu13 : Nat.Coprime (24571) (144481 * Ct) := by decide +kernel
theorem cu14 : Nat.Coprime (144481) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (2 ^ 5) (3 ^ 2 * (7 * (23 * (1399 * (8387 * (13049 * (139801 * Cs))))))) := by decide +kernel
theorem cv1 : Nat.Coprime (3 ^ 2) (7 * (23 * (1399 * (8387 * (13049 * (139801 * Cs)))))) := by decide +kernel
theorem cv2 : Nat.Coprime (7) (23 * (1399 * (8387 * (13049 * (139801 * Cs))))) := by decide +kernel
theorem cv3 : Nat.Coprime (23) (1399 * (8387 * (13049 * (139801 * Cs)))) := by decide +kernel
theorem cv4 : Nat.Coprime (1399) (8387 * (13049 * (139801 * Cs))) := by decide +kernel
theorem cv5 : Nat.Coprime (8387) (13049 * (139801 * Cs)) := by decide +kernel
theorem cv6 : Nat.Coprime (13049) (139801 * Cs) := by decide +kernel
theorem cv7 : Nat.Coprime (139801) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 5590).totient ≠ (Nat.fib 5592).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3, Nat.totient_mul cu4, Nat.totient_mul cu5, Nat.totient_mul cu6, Nat.totient_mul cu7, Nat.totient_mul cu8, Nat.totient_mul cu9, Nat.totient_mul cu10, Nat.totient_mul cu11, Nat.totient_mul cu12, Nat.totient_mul cu13, Nat.totient_mul cu14] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6, Nat.totient_mul cv7] at heq
  rw [tp 5 4 (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 131 130 (by norm_num) rfl, tp 233 232 (by norm_num) rfl, tp 431 430 (by norm_num) rfl, tp 521 520 (by norm_num) rfl, tp 1117 1116 (by norm_num) rfl, tp 1291 1290 (by norm_num) rfl, tp 1721 1720 (by norm_num) rfl, tp 2081 2080 (by norm_num) rfl, tp 5591 5590 (by norm_num) rfl, tp 6709 6708 (by norm_num) rfl, tp 14533 14532 (by norm_num) rfl, tp 24571 24570 (by norm_num) rfl, tp 144481 144480 (by norm_num) rfl] at heq
  rw [tpp 2 5 16 (by norm_num) (by norm_num) rfl, tpp 3 2 6 (by norm_num) (by norm_num) rfl, tp 7 6 (by norm_num) rfl, tp 23 22 (by norm_num) rfl, tp 1399 1398 (by norm_num) rfl, tp 8387 8386 (by norm_num) rfl, tp 13049 13048 (by norm_num) rfl, tp 139801 139800 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 270993149989451366400 * x = 2687521547688142849351678392155504640000000000 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3.main_ne
