import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (8318, 8320): phi(F 8318) and phi(F 8320) differ.
F 8318 = (small primes) * Ct, so phi(F 8318) <= phi(small part) * Ct.
F 8320 = (small primes) * Cs, where Cs has no prime factor up to 1999999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 261 prime
factors, and a Bernoulli bound gives 1999999 * Cs ^ 2 <= 2000521 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2

open Finset

def Ct : ℕ := 4927174966258958200504741232526561128624578084787446475908612654625632909541135288082879815948601904843963920520584656296629006005813630700837875297100456494882668154002683715801295694206009166482778446965729536563181420949889657890029974958665002927519449603742717923209352751272176650550523505754605491471165799015192466953549943457340620324696613638058116323571737099062559167069963482684458526616490973695051676404517373250402726581841441202376705918836503617042673808950125240908022781305734594835487921260880811455645995425616071018261648527596231478742629747542449561010098553275419413394366869808445685203607305332479907464640546672375205677294224066263692826072675305305080204881969151986990562044197971111872805683198356551825851974391307389692229831065924242506334223332700084921543007533226931333980718735171976871753685014057571888097764310793966899386652241491729618784331754828987782298106930265688560188608005983773904105132705448783225146956711565647145072393277855700197045403365122982474535562783971016343729057537033346506701605904303753189293735298057768012209250461648736900450432296393437291920912955228681833146674162030617675209594354348539288996218473773177576300779318070728262562654446164383636816752600110018539564064367324094233076484782794687477253542727127873928516485552271536580296026962973104657706948566476070583012976698268649645345304313524696985551973946121661268529761842611473871650658978279275218308228465684144228902322949930770693095262738794526988870214250904583350107205473077442322062205830420525662845488815564538601306098604301010471059250694650493319714057573377410382275813101199534136459793640470709650055942635042422789169848839646799480005715659652624739394820475869342320297

def Cs : ℕ := 83492283223680714214942644860635210787375205554613356720887692861622253737882622163935629447434468296841095461735400817826035620057932573696394639554420747352008910631617897853833628120701491447031235729977412316061205268496319665065923980281938887119395675154617828652421644405168562892844265811882246605874217782025089178016315273965034410326644888422651103841518553737164667126994942020223044984114790249103417773796518972625575300961003334782598934418804907398481640185442721584138739553718094546788983757298032302480549542395056645964481570255900533665296864938690146324707799431512693914239484367579754184299886780878417553160513808986767905790451415738316464451352971846442899599365986459696824250373297135370823976370507106154101556953669734957273317374722420227948816985181782010553782736440736060113288924049809675631630989084816963838008889417438915702138595811604588272667513435440019951240478935071643245025761434112608249355943290995393938665139953210416863809720984128392233246012946219799249048780795751797873026690783904702835830419501830601961042121679039327653501734520541767153964728390456510463548332705446670507013773481029033451592797511505947194616866242572028165733757757630086270360668278991466091367055700018274155792677088049381703533756129133969030090929079090589142222000521902123735775446976632906683924526884571720230714354574909579804012721951980095410632549249527113063828309865764648120307252220595144078115231192726723927006914896436262057431383043892511253387724740134329642086577874222363958859532547010927301652108129814050758211144999141373410934253950697062135447455791175555560959272454718312561866705051209

theorem fibt : Nat.fib 8318 = 8317 * (249541 * Ct) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 8320 = 3 * (5 * (7 * (11 * (41 * (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))))))))))) := by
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

theorem shard10 : allOK 100 10 = true := by
  decide +kernel

theorem shard11 : allOK 110 10 = true := by
  decide +kernel

theorem shard12 : allOK 120 10 = true := by
  decide +kernel

theorem shard13 : allOK 130 10 = true := by
  decide +kernel

theorem shard14 : allOK 140 10 = true := by
  decide +kernel

theorem shard15 : allOK 150 10 = true := by
  decide +kernel

theorem shard16 : allOK 160 10 = true := by
  decide +kernel

theorem shard17 : allOK 170 10 = true := by
  decide +kernel

theorem shard18 : allOK 180 10 = true := by
  decide +kernel

theorem shard19 : allOK 190 10 = true := by
  decide +kernel

theorem chunk_all (c : ℕ) (hc : c < 200) : chunkOK c = true := by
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
  by_cases h9 : c < 100
  · have := allOK_sound 90 10 shard9 (c - 90) (by omega)
    rwa [show 90 + (c - 90) = c by omega] at this
  by_cases h10 : c < 110
  · have := allOK_sound 100 10 shard10 (c - 100) (by omega)
    rwa [show 100 + (c - 100) = c by omega] at this
  by_cases h11 : c < 120
  · have := allOK_sound 110 10 shard11 (c - 110) (by omega)
    rwa [show 110 + (c - 110) = c by omega] at this
  by_cases h12 : c < 130
  · have := allOK_sound 120 10 shard12 (c - 120) (by omega)
    rwa [show 120 + (c - 120) = c by omega] at this
  by_cases h13 : c < 140
  · have := allOK_sound 130 10 shard13 (c - 130) (by omega)
    rwa [show 130 + (c - 130) = c by omega] at this
  by_cases h14 : c < 150
  · have := allOK_sound 140 10 shard14 (c - 140) (by omega)
    rwa [show 140 + (c - 140) = c by omega] at this
  by_cases h15 : c < 160
  · have := allOK_sound 150 10 shard15 (c - 150) (by omega)
    rwa [show 150 + (c - 150) = c by omega] at this
  by_cases h16 : c < 170
  · have := allOK_sound 160 10 shard16 (c - 160) (by omega)
    rwa [show 160 + (c - 160) = c by omega] at this
  by_cases h17 : c < 180
  · have := allOK_sound 170 10 shard17 (c - 170) (by omega)
    rwa [show 170 + (c - 170) = c by omega] at this
  by_cases h18 : c < 190
  · have := allOK_sound 180 10 shard18 (c - 180) (by omega)
    rwa [show 180 + (c - 180) = c by omega] at this
  have := allOK_sound 190 10 shard19 (c - 190) (by omega)
  rwa [show 190 + (c - 190) = c by omega] at this

theorem Cs_odd : Cs % 2 = 1 := by decide +kernel

theorem no_small (p : ℕ) (hp : p.Prime) (hd : p ∣ Cs) : 1999999 < p := by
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
  have hc : (p - 3) / 2 / 5000 < 200 := by omega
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

theorem Cs_lt : Cs < 2000000 ^ 262 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 261 := by
  set s := Cs.primeFactors
  have h1 : 2000000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 2000000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 2000000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 2000000 ^ s.card < 2000000 ^ 262 := lt_of_le_of_lt (h1.trans h3) Cs_lt
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (2000000 : ℕ))).mp h4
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
    (1999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (2000521 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
  have hs : ∀ p ∈ Cs.primeFactors, 1999999 < p ∧ 1999999 ≡ p [MOD 2] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlt := no_small p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpo : p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left (by omega))
    refine ⟨hlt, ?_⟩
    show 1999999 % 2 = p % 2
    omega
  have h := tail_bound Cs.primeFactors 1999999 2 (by norm_num) hs
  have htot : ((Cs.totient : ℕ) : ℚ) = (Cs : ℚ) * ∏ p ∈ Cs.primeFactors, factorRatio p := by
    rw [Nat.totient_eq_mul_prod_factors]
    rfl
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 261 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (1999999 : ℚ) ≤ 2000521 * P ^ 2 := by
    have : ((1999999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 2000521 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (1999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (2000521 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 1999999 * Cs ^ 2 ≤ 2000521 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 2000521 * (2075174640 ^ 2 * Ct ^ 2) < 1999999 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 1999999 * a ^ 2 ≤ 2000521 * x ^ 2)
    (hfin : 2000521 * (2075174640 ^ 2 * b ^ 2) < 1999999 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * a ^ 2))
    (hK : 122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x = 2075174640 * y) : False := by
  have hsq : (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x) ^ 2 ≤ (2075174640 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 1999999 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * a ^ 2) ≤ 122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * (2000521 * x ^ 2) := by
    calc
      1999999 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * a ^ 2) = 122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * (1999999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 ^ 2 * (2000521 * x ^ 2) = 2000521 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x) ^ 2 := by
    ring
  have e3 : 2000521 * (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x) ^ 2 ≤ 2000521 * (2075174640 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x) ^ 2 ≤ (2075174640 * b) ^ 2 := hsq
      _ = 2075174640 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (8317) (249541 * Ct) := by decide +kernel
theorem cu1 : Nat.Coprime (249541) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (3) (5 * (7 * (11 * (41 * (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))))))))))) := by decide +kernel
theorem cv1 : Nat.Coprime (5) (7 * (11 * (41 * (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))))))))))))) := by decide +kernel
theorem cv2 : Nat.Coprime (7) (11 * (41 * (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))))))))) := by decide +kernel
theorem cv3 : Nat.Coprime (11) (41 * (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))))))))))) := by decide +kernel
theorem cv4 : Nat.Coprime (41) (47 * (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))))))) := by decide +kernel
theorem cv5 : Nat.Coprime (47) (103 * (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))))))))) := by decide +kernel
theorem cv6 : Nat.Coprime (103) (127 * (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))))) := by decide +kernel
theorem cv7 : Nat.Coprime (127) (131 * (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))))))) := by decide +kernel
theorem cv8 : Nat.Coprime (131) (233 * (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))))) := by decide +kernel
theorem cv9 : Nat.Coprime (233) (521 * (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))))) := by decide +kernel
theorem cv10 : Nat.Coprime (521) (641 * (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))))) := by decide +kernel
theorem cv11 : Nat.Coprime (641) (1087 * (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))))) := by decide +kernel
theorem cv12 : Nat.Coprime (1087) (1601 * (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))))) := by decide +kernel
theorem cv13 : Nat.Coprime (1601) (1663 * (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))))) := by decide +kernel
theorem cv14 : Nat.Coprime (1663) (2081 * (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))))) := by decide +kernel
theorem cv15 : Nat.Coprime (2081) (2161 * (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))))) := by decide +kernel
theorem cv16 : Nat.Coprime (2161) (2207 * (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))))) := by decide +kernel
theorem cv17 : Nat.Coprime (2207) (3041 * (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))))) := by decide +kernel
theorem cv18 : Nat.Coprime (3041) (3121 * (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))))) := by decide +kernel
theorem cv19 : Nat.Coprime (3121) (3329 * (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))))) := by decide +kernel
theorem cv20 : Nat.Coprime (3329) (4481 * (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))))) := by decide +kernel
theorem cv21 : Nat.Coprime (4481) (7489 * (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))))) := by decide +kernel
theorem cv22 : Nat.Coprime (7489) (24571 * (90481 * (174721 * (299521 * (419329 * (727169 * Cs)))))) := by decide +kernel
theorem cv23 : Nat.Coprime (24571) (90481 * (174721 * (299521 * (419329 * (727169 * Cs))))) := by decide +kernel
theorem cv24 : Nat.Coprime (90481) (174721 * (299521 * (419329 * (727169 * Cs)))) := by decide +kernel
theorem cv25 : Nat.Coprime (174721) (299521 * (419329 * (727169 * Cs))) := by decide +kernel
theorem cv26 : Nat.Coprime (299521) (419329 * (727169 * Cs)) := by decide +kernel
theorem cv27 : Nat.Coprime (419329) (727169 * Cs) := by decide +kernel
theorem cv28 : Nat.Coprime (727169) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 8318).totient ≠ (Nat.fib 8320).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1] at heq
  rw [Nat.totient_mul cv0, Nat.totient_mul cv1, Nat.totient_mul cv2, Nat.totient_mul cv3, Nat.totient_mul cv4, Nat.totient_mul cv5, Nat.totient_mul cv6, Nat.totient_mul cv7, Nat.totient_mul cv8, Nat.totient_mul cv9, Nat.totient_mul cv10, Nat.totient_mul cv11, Nat.totient_mul cv12, Nat.totient_mul cv13, Nat.totient_mul cv14, Nat.totient_mul cv15, Nat.totient_mul cv16, Nat.totient_mul cv17, Nat.totient_mul cv18, Nat.totient_mul cv19, Nat.totient_mul cv20, Nat.totient_mul cv21, Nat.totient_mul cv22, Nat.totient_mul cv23, Nat.totient_mul cv24, Nat.totient_mul cv25, Nat.totient_mul cv26, Nat.totient_mul cv27, Nat.totient_mul cv28] at heq
  rw [tp 8317 8316 (by norm_num) rfl, tp 249541 249540 (by norm_num) rfl] at heq
  rw [tp 3 2 (by norm_num) rfl, tp 5 4 (by norm_num) rfl, tp 7 6 (by norm_num) rfl, tp 11 10 (by norm_num) rfl, tp 41 40 (by norm_num) rfl, tp 47 46 (by norm_num) rfl, tp 103 102 (by norm_num) rfl, tp 127 126 (by norm_num) rfl, tp 131 130 (by norm_num) rfl, tp 233 232 (by norm_num) rfl, tp 521 520 (by norm_num) rfl, tp 641 640 (by norm_num) rfl, tp 1087 1086 (by norm_num) rfl, tp 1601 1600 (by norm_num) rfl, tp 1663 1662 (by norm_num) rfl, tp 2081 2080 (by norm_num) rfl, tp 2161 2160 (by norm_num) rfl, tp 2207 2206 (by norm_num) rfl, tp 3041 3040 (by norm_num) rfl, tp 3121 3120 (by norm_num) rfl, tp 3329 3328 (by norm_num) rfl, tp 4481 4480 (by norm_num) rfl, tp 7489 7488 (by norm_num) rfl, tp 24571 24570 (by norm_num) rfl, tp 90481 90480 (by norm_num) rfl, tp 174721 174720 (by norm_num) rfl, tp 299521 299520 (by norm_num) rfl, tp 419329 419328 (by norm_num) rfl, tp 727169 727168 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 122494902617088873791375347617887007017464915089798151967418577278279352320000000000000000 * x = 2075174640 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2.main_ne
