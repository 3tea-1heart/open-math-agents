import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair (8833, 8835): phi(F 8833) and phi(F 8835) differ.
F 8835 = (small primes) * Ct, so phi(F 8835) <= phi(small part) * Ct.
F 8833 = (small primes) * Cs, where Cs has no prime factor up to 999999
(gcd with products of odd numbers, checked in the kernel). Then Cs has at most 307 prime
factors, and a Bernoulli bound gives 999999 * Cs ^ 2 <= 1000613 * phi(Cs) ^ 2.
This contradicts an equality of the two totients.
-/

namespace OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3

open Finset

def Ct : ℕ := 20294153159395971862187383189636650034379780251568689956727769785970944813069251333870238155224856750004056973337304734216384119608767569873581600177680667282000478302853416773007104352635490067690632988880084314999200906448157578655344774001818642373570016768200913038618196943858247343288766612709675542966971958235650509734933141609041423768963994502556374156071078290509456211717564670425685663722049503804082120090654264069303060980833114092745639396745278124021150931049411419881694518929591135059506876319530024187776392035816530193830366509799964866989847885943552452705465529106536861629270858318177979625135606802381113078641971704313193463635413713931624930939866341560410933168755218973354698969616299290939268906180187659006516518855052691067689804718146333814873233250555207975642348846204902856878946832047512736827008054226688381148542140068474276033898083641671712243656846859377009929613116466011675223258519932669250634897460178803486652591598178144418770721768464114392763139929528977530573396215687445500375539454885118471997325177329147808124371082987993056617567885390543680926925664256924384937051897781286024958056275553911855059277027086154964136272916432863858651642033654311411111963690681702275537442741022571940652951935453622520517536270481172153733964577521811448653674031432905244705974908923908031978518542068861051475905977727787237256154351585522952778558435295805214674070553699603010220009277435759766146785356999811855061873064757987948778266816169255603107835923633510583765251026830544629639287900633391679040942170645602502454543014677095641229002118709856324348850124897633532156627146168031439020484021584077204385488616295192978729304295461595485245384163420849360821390910067711843153636480315988112701296522699419775531979117382484796578062048889

def Cs : ℕ := 48859758860191318982030264567446337739275688300689616023995630963223694307249547671220243372323024198028545047049401507807892463991088507232041867704555608571962195390469206190076548912855123462735987194431060272483113014626659414134757015157679812621895508636050673196530312375133157226270107269041015553174194449621117995250680099742466472334160670996860349969872672424791398105708731801939064555094421126160359655044677679765376140574361550460212345903080557361788761279994488080327839921313195238352469742708011880915564077482099746379792310309622988011125234050312528211858047802648490734573785049887350851366116561971728774015450245241011932720142504129989590949387431448655925725359453976284290229413430419278082253001794802752250617534559038823213435166666458247103536184826665792626455236719672306127493343924745058455659657644165834885655360377838886184519478576470329506333659196423822581345537950547525637389292503670317086154363948291380347250385000010419058225029730077579340201241265070320965478481348746026318769332965733241811811620726959066270894854473553776505738581489264558185392530112494303115365773792301811378217944312062869781131016431594682346652495829519210559827781644972335290826037340533533845951752908241359074391860866860392572844487344429714156145815612076797324084176873880126513495442838404968453429227407820240487085244145931490935374618118016231537689333949614104111988369099669091191364824498208859190271820904573617327333106332280722381877012034606455810890423770417775085988371051939685344871159447433173709120037248385173112632395443261347388528892876138952497540842717267628283329860147778392951732843220725549315303505074249241405795890119515180658085086468219349370352049512952942829788181246227310338470279845155612467089000206679470234507120113652786184471741530070379241772618946600211272278675177

theorem fibt : Nat.fib 8835 = 2 * (5 * (37 * (61 * (113 * (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))))))))))) := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem fibs : Nat.fib 8833 = 89 * Cs := by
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

theorem Cs_lt : Cs < 1000000 ^ 308 := by decide +kernel

theorem card_le : Cs.primeFactors.card ≤ 307 := by
  set s := Cs.primeFactors
  have h1 : 1000000 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 1000000 (fun x hx => by
      have := no_small x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)
      show 1000000 ≤ x
      omega)
  have h2 : ∏ p ∈ s, p ∣ Cs := Nat.prod_primeFactors_dvd Cs
  have h3 := Nat.le_of_dvd Cs_pos h2
  have h4 : 1000000 ^ s.card < 1000000 ^ 308 := lt_of_le_of_lt (h1.trans h3) Cs_lt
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
    (999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (1000613 : ℚ) * ((Cs.totient : ℕ) : ℚ) ^ 2 := by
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
  have hcard : ((Cs.primeFactors.card : ℕ) : ℚ) ≤ 307 := by exact_mod_cast card_le
  set P := ∏ p ∈ Cs.primeFactors, factorRatio p
  have hP : 0 ≤ P ^ 2 := sq_nonneg _
  have hC : 0 ≤ (Cs : ℚ) ^ 2 := sq_nonneg _
  rw [htot, mul_pow]
  push_cast at h
  have h2 : (999999 : ℚ) ≤ 1000613 * P ^ 2 := by
    have : ((999999 : ℚ) + 2 * (Cs.primeFactors.card : ℚ)) * P ^ 2 ≤ 1000613 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  calc
    (999999 : ℚ) * (Cs : ℚ) ^ 2 ≤ (1000613 * P ^ 2) * (Cs : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hC
    _ = _ := by ring

theorem tail_Cs_nat : 999999 * Cs ^ 2 ≤ 1000613 * Cs.totient ^ 2 := by
  exact_mod_cast tail_Cs

theorem final_check : 1000613 * (211700312356932393839822468182412509276903833600000000 ^ 2 * Ct ^ 2) < 999999 * (88 ^ 2 * Cs ^ 2) := by
  decide +kernel

theorem abstract_ne (x y a b : ℕ) (hy : y ≤ b) (ht : 999999 * a ^ 2 ≤ 1000613 * x ^ 2)
    (hfin : 1000613 * (211700312356932393839822468182412509276903833600000000 ^ 2 * b ^ 2) < 999999 * (88 ^ 2 * a ^ 2))
    (hK : 88 * x = 211700312356932393839822468182412509276903833600000000 * y) : False := by
  have hsq : (88 * x) ^ 2 ≤ (211700312356932393839822468182412509276903833600000000 * b) ^ 2 := by
    rw [hK]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 2
  have e1 : 999999 * (88 ^ 2 * a ^ 2) ≤ 88 ^ 2 * (1000613 * x ^ 2) := by
    calc
      999999 * (88 ^ 2 * a ^ 2) = 88 ^ 2 * (999999 * a ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have e2 : 88 ^ 2 * (1000613 * x ^ 2) = 1000613 * (88 * x) ^ 2 := by
    ring
  have e3 : 1000613 * (88 * x) ^ 2 ≤ 1000613 * (211700312356932393839822468182412509276903833600000000 ^ 2 * b ^ 2) := by
    apply Nat.mul_le_mul_left
    calc
      (88 * x) ^ 2 ≤ (211700312356932393839822468182412509276903833600000000 * b) ^ 2 := hsq
      _ = 211700312356932393839822468182412509276903833600000000 ^ 2 * b ^ 2 := by ring
  have hall := e1.trans (le_of_eq e2 |>.trans e3)
  exact absurd hfin (not_lt.mpr hall)

theorem cu0 : Nat.Coprime (2) (5 * (37 * (61 * (113 * (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))))))))))) := by decide +kernel
theorem cu1 : Nat.Coprime (5) (37 * (61 * (113 * (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))))))))))))) := by decide +kernel
theorem cu2 : Nat.Coprime (37) (61 * (113 * (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))))))))) := by decide +kernel
theorem cu3 : Nat.Coprime (61) (113 * (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))))))))))) := by decide +kernel
theorem cu4 : Nat.Coprime (113) (557 * (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))))))) := by decide +kernel
theorem cu5 : Nat.Coprime (557) (761 * (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))))))))) := by decide +kernel
theorem cu6 : Nat.Coprime (761) (797 * (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))))) := by decide +kernel
theorem cu7 : Nat.Coprime (797) (2417 * (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))))))) := by decide +kernel
theorem cu8 : Nat.Coprime (2417) (3533 * (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))))) := by decide +kernel
theorem cu9 : Nat.Coprime (3533) (5581 * (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))))) := by decide +kernel
theorem cu10 : Nat.Coprime (5581) (21701 * (23561 * (29641 * (54833 * (76261 * (215573 * Ct)))))) := by decide +kernel
theorem cu11 : Nat.Coprime (21701) (23561 * (29641 * (54833 * (76261 * (215573 * Ct))))) := by decide +kernel
theorem cu12 : Nat.Coprime (23561) (29641 * (54833 * (76261 * (215573 * Ct)))) := by decide +kernel
theorem cu13 : Nat.Coprime (29641) (54833 * (76261 * (215573 * Ct))) := by decide +kernel
theorem cu14 : Nat.Coprime (54833) (76261 * (215573 * Ct)) := by decide +kernel
theorem cu15 : Nat.Coprime (76261) (215573 * Ct) := by decide +kernel
theorem cu16 : Nat.Coprime (215573) (Ct) := by decide +kernel
theorem cv0 : Nat.Coprime (89) (Cs) := by decide +kernel

theorem main_ne : (Nat.fib 8833).totient ≠ (Nat.fib 8835).totient := by
  intro heq
  rw [fibt, fibs] at heq
  rw [Nat.totient_mul cu0, Nat.totient_mul cu1, Nat.totient_mul cu2, Nat.totient_mul cu3, Nat.totient_mul cu4, Nat.totient_mul cu5, Nat.totient_mul cu6, Nat.totient_mul cu7, Nat.totient_mul cu8, Nat.totient_mul cu9, Nat.totient_mul cu10, Nat.totient_mul cu11, Nat.totient_mul cu12, Nat.totient_mul cu13, Nat.totient_mul cu14, Nat.totient_mul cu15, Nat.totient_mul cu16] at heq
  rw [Nat.totient_mul cv0] at heq
  rw [tp 2 1 (by norm_num) rfl, tp 5 4 (by norm_num) rfl, tp 37 36 (by norm_num) rfl, tp 61 60 (by norm_num) rfl, tp 113 112 (by norm_num) rfl, tp 557 556 (by norm_num) rfl, tp 761 760 (by norm_num) rfl, tp 797 796 (by norm_num) rfl, tp 2417 2416 (by norm_num) rfl, tp 3533 3532 (by norm_num) rfl, tp 5581 5580 (by norm_num) rfl, tp 21701 21700 (by norm_num) rfl, tp 23561 23560 (by norm_num) rfl, tp 29641 29640 (by norm_num) rfl, tp 54833 54832 (by norm_num) rfl, tp 76261 76260 (by norm_num) rfl, tp 215573 215572 (by norm_num) rfl] at heq
  rw [tp 89 88 (by norm_num) rfl] at heq
  have hy0 : Ct.totient ≤ Ct := Nat.totient_le _
  have ht := tail_Cs_nat
  have hfin := final_check
  generalize hy : Ct.totient = y at heq hy0
  generalize hx : Cs.totient = x at heq ht
  generalize ha : Cs = a at ht hfin
  generalize hb : Ct = b at hy0 hfin
  have hK : 88 * x = 211700312356932393839822468182412509276903833600000000 * y := by
    clear hfin ht hy0 hy hx ha hb
    linarith
  exact abstract_ne x y a b hy0 ht hfin hK

end OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 :=
  OMA.P_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3.main_ne
