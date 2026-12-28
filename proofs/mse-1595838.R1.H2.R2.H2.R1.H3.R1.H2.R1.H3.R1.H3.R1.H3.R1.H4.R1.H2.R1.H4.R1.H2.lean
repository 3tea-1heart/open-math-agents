import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (8950, 8952): phi(F 8950) and phi(F 8952) differ.
F 8950 = (small primes) * Ct, so phi(F 8950) <= phi(small part) * Ct.
F 8952 = (small primes) * Cs, where Cs has no prime factor up to 299999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 337 prime
factors, and a Bernoulli bound gives 299999 * Cs ^ 2 <= 300673 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2

open Finset

def Ct : ℕ := 707466609409063934825615774387910501607530902179321749966750238004166162564567466473123538861887060587585192000266177874564315441488405732701878489474406632046366233744788000998847588899738991546397861564414516179120203122436158849692231562316225377816282065943143775390887015792775952753226819640090638463100910681251456570665840795276446217729296583234602395163908765133627528861895432154677658876046914028213618391635382879261757347231120110275335510185884772725495885205989947037107695979075377882796098318810357241094283008359656171258518506351438384177130839780152049978401395816773977005951046954444187534978182857749381241940749179331506409917648002036033659305770479703185158231281174808573105230324434175180192915721199555147771378811422505734666942400631868498485044379442896716674214934222376673532561382380581875667291579728365997211027105396897724488207213571784068737390545654806339714430417250716195358901317888460447654506180061067220935147960474329450997758939616643612182781553130008551085596714590568892078628281428099964977604814854207508737610306609720547732021987080201981765185540133319625314839054067323939273090093074268509005657129691587095069620106783719166755266915779881349109832379449199445535211495568500254951797920536801263333523644925098518821328989525967967725150962626219713704577547668604874042807661660420761419689692631559969523749545135179351813950562937058672302145373973510064351914129358024381575068217069169256043643609902288855780721098300074341560407949690491084257111832781171539713891937165337849143754303806021179189676242883527946390429377719830772063764630225246096953286276643568849915852537877896080669337480386547125520122715426563564935392842742949184565343109357532699419310195419117741925161128619461999377151559598104588262642749145680486198711011680895642285078627873849245939

def Cs : ℕ := 399302919425371663740867906011187611325621906302201556632771551799966577216831767798390394357284728030337646453803634196275528938888436309151163498154266887660270917801591525062737324111677419348282200880271625524382468404415004169302985822772447532126126499412609252478392379508603684848808581918286728359019871884224485231928926411813428000164223949978919532427181797414181483546511015176905734564074014804687165011677377235387286273180689845059232836925318247832532443001620670689803146795715802399005411162233160468519211940770047407646550210326651475167638753033976052083350657289248860497210664658233946671253174752247565084334701138304538131474670316618584449461970710299232287014367050706008758804771810423331871452024243034883464896989151994357708309063780499132035673345458375616120209544985606892705177262577342552891116366002303055380768667185213635301792514377417461459589627940638161746278446823962027945700670068711884661262657201853187968882774672481296795928608626764740480505686522101263646841884823375614564612077334636681297263077219650067289218655509202553695241317417138860420746449866924263689136412260128918323503249713585490393352876975084304289762951499554520400561132577907545398621358686073037987358011559510061418953964673648025348481308323393401118091196917602244520531435532087455234452845702384715398383262948307600556565623042923709601433655254967538607899036477194983209078742751747169480857055124832153610607328864085285862379291448011960155384121089515929602652111285696034858183046780014326589754067763130778546680019226384197536140124706591059792434669835581542800366938008546604923065275120644763397085966571204906068179887189938700326227916001000636178535062839593572723633632777466347666399765711256689316246064450661909742711749854956173072205560614098346034488776230472742357146138934601993446514667003878887

theorem fibt : Nat.fib 8950 = 5 ^ 2 * (11 * (101 * (151 * (359 * (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct)))))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 8952 = 2 ^ 5 * (3 ^ 2 * (7 * (23 * (2237 * (2239 * (9697 * (35809 * Cs))))))) := by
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

theorem Cs_lt : Cs < 300000 ^ 338 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 337 := by
  set s := Cs.primeFactors
  have h1 : 300000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 300000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 300000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 300000 ^ s.card < 300000 ^ 338 := lt_of_le_of_lt (h1.trans h3) Cs_lt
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
    (299999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (300673 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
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
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 337 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (299999 : ℚ) ≤ 300673 * P ^ 2 := by
    have : ((299999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 300673 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (299999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (300673 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 299999 * Cs ^ 2 ≤ 300673 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 300673 * (12391344111155520384000000000000000 ^ 2 * Ct ^ 2) < 299999 * (22016572885306441728 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 299999 * a ^ 2 ≤ 300673 * x ^ 2)
    (hfin : 300673 * (12391344111155520384000000000000000 ^ 2 * b ^ 2) < 299999 * (22016572885306441728 ^ 2 * a ^ 2))
    (hK : 22016572885306441728 * x = 12391344111155520384000000000000000 * y) : False := by
  have hsq : (22016572885306441728 * x) ^ 2 ≤ (12391344111155520384000000000000000 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 299999 * (22016572885306441728 ^ 2 * a ^ 2) ≤ 22016572885306441728 ^ 2 * (300673 * x ^ 2) := by
    calc
      299999 * (22016572885306441728 ^ 2 * a ^ 2) = 22016572885306441728 ^ 2 * (299999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 22016572885306441728 ^ 2 * (300673 * x ^ 2) = 300673 * (22016572885306441728 * x) ^ 2 := by
    ring
  have e3 : 300673 * (22016572885306441728 * x) ^ 2 ≤ 300673 * (12391344111155520384000000000000000 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (22016572885306441728 * x) ^ 2 ≤ (12391344111155520384000000000000000 * b) ^ 2 := hsq
      _ = 12391344111155520384000000000000000 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (5 ^ 2) (11 * (101 * (151 * (359 * (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct)))))))))) := by decide +kernel
theorem cu1 : Nat.Coprime (11) (101 * (151 * (359 * (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct))))))))) := by decide +kernel
theorem cu2 : Nat.Coprime (101) (151 * (359 * (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct)))))))) := by decide +kernel
theorem cu3 : Nat.Coprime (151) (359 * (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct))))))) := by decide +kernel
theorem cu4 : Nat.Coprime (359) (3001 * (3581 * (8951 * (21481 * (35801 * (156089 * Ct)))))) := by decide +kernel
theorem cu5 : Nat.Coprime (3001) (3581 * (8951 * (21481 * (35801 * (156089 * Ct))))) := by decide +kernel
theorem cu6 : Nat.Coprime (3581) (8951 * (21481 * (35801 * (156089 * Ct)))) := by decide +kernel
theorem cu7 : Nat.Coprime (8951) (21481 * (35801 * (156089 * Ct))) := by decide +kernel
theorem cu8 : Nat.Coprime (21481) (35801 * (156089 * Ct)) := by decide +kernel
theorem cu9 : Nat.Coprime (35801) (156089 * Ct) := by decide +kernel
theorem cu10 : Nat.Coprime (156089) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (2 ^ 5) (3 ^ 2 * (7 * (23 * (2237 * (2239 * (9697 * (35809 * Cs))))))) := by decide +kernel
theorem cv1 : Nat.Coprime (3 ^ 2) (7 * (23 * (2237 * (2239 * (9697 * (35809 * Cs)))))) := by decide +kernel
theorem cv2 : Nat.Coprime (7) (23 * (2237 * (2239 * (9697 * (35809 * Cs))))) := by decide +kernel
theorem cv3 : Nat.Coprime (23) (2237 * (2239 * (9697 * (35809 * Cs)))) := by decide +kernel
theorem cv4 : Nat.Coprime (2237) (2239 * (9697 * (35809 * Cs))) := by decide +kernel
theorem cv5 : Nat.Coprime (2239) (9697 * (35809 * Cs)) := by decide +kernel
theorem cv6 : Nat.Coprime (9697) (35809 * Cs) := by decide +kernel
theorem cv7 : Nat.Coprime (35809) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 8950).totient ≠ (Nat.fib 8952).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3, Nat.totient_mul cu4, Nat.totient_mul cu5, Nat.totient_mul cu6, Nat.totient_mul cu7, Nat.totient_mul cu8, Nat.totient_mul cu9, Nat.totient_mul cu10] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6, Nat.totient_mul cv7] at heq
  rw [tpp 5 2 20 (by norm_num) (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 101 100 (by norm_num) rfl, tp 151 150 (by norm_num) rfl, tp 359 358 (by norm_num) rfl, tp 3001 3000 (by norm_num) rfl, tp 3581 3580 (by norm_num) rfl, tp 8951 8950 (by norm_num) rfl, tp 21481 21480 (by norm_num) rfl, tp 35801 35800 (by norm_num) rfl, tp 156089 156088 (by norm_num) rfl] at heq
  rw [tpp 2 5 16 (by norm_num) (by norm_num) rfl, tpp 3 2 6 (by norm_num) (by norm_num) rfl, tp 7 6 (by norm_num) rfl, tp 23 22 (by norm_num) rfl, tp 2237 2236 (by norm_num) rfl, tp 2239 2238 (by norm_num) rfl, tp 9697 9696 (by norm_num) rfl, tp 35809 35808 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 22016572885306441728 * x = 12391344111155520384000000000000000 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2.main_ne
