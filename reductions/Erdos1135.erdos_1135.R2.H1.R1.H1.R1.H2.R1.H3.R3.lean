import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H3.R3 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H3
-- Credit: @everysinglething
--
-- Refine the 25 depth-ten resistant 7 (mod 8) classes modulo 1024 to modulo 2^18 = 262144.
-- Survivors of the depth-18 search are grouped into four hypotheses as 64-bit word lists;
-- all other subclasses satisfy T^[j] b < b and 3^t * 2^(18-j) <= 2^18 for some j <= 18,
-- giving T^[j] (2^18 * x + b) < 2^18 * x + b by residue_affine (kernel-checked).

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R3

open Function

/-- Depth-18 resistant subclasses, group 1. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [12253011711210810163, 12293678140364679987, 12293695839368637235, 3070323803602790931]
  let b := [9530743285946320133, 9530883745331086597, 9242653922160804101, 9530884298312582148]
  let c := [17126255520880685036, 17126538114662821868, 9884749913884470724, 17053178698891161516]
  let d := [9078973037297848829, 18257309077912681948, 18302344455711096317, 18302345065579675133]
  let e := [9232573336688042112, 11565402209539111048, 11574445142921754760, 2351073105798019208]
  let f := [6994407093005533441, 6994371839913967937, 6994406954760159553, 2310663480540201025]
  let g := [10446887593835153554, 14621645283570667210, 15779149415203131098, 15779149552035843802]
  (∀ n : ℕ, 2048 < n → n % 1024 = 31 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 63 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 127 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 159 →
    (d.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 191 →
    (e.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 223 →
    (f.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 255 →
    (g.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 2. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [6870695674989108059, 2259009675952984667, 6724047231522560338, 6870691296342301529]
  let b := [16294586963382648866, 16294729347957407842, 16294729899894259810, 9367630723044999234]
  let c := [13168159424863736758, 11835093935313564196, 12878783357747442610, 13168159390655558582]
  let d := [18441928143925084139, 18442222791566491643, 18442222813041033211, 16613761364328902643]
  let e := [15552730879367739094, 15552731974029440726, 9788124455843021974, 6292697826308027988]
  let f := [16134145527076876244, 18435429136448090077, 18444492126925352925, 18444492135917285341]
  (∀ n : ℕ, 2048 < n → n % 1024 = 319 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 383 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 415 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 447 →
    (d.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 479 →
    (e.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 511 →
    (f.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 3. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [11565279717616025616, 13297018777700438024, 13297054373844127768, 13297054511828340760]
  let b := [18442240180141154235, 18442240198125019067, 13821546980444200873, 18424114199186628539]
  let c := [4227120503781080755, 3650659751545715361, 4224577745771216563, 4227119397593333427]
  let d := [17694965874355197189, 18274926836026299725, 18274962518068286797, 13302988667436504397]
  let e := [17988498396364389372, 18445540091263434746, 18445613753173786622, 18445613758542422014]
  let f := [602431561896838216, 310818813100180544, 890661868255331400, 890661937779049544]
  (∀ n : ℕ, 2048 < n → n % 1024 = 543 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 639 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 671 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 703 →
    (d.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 767 →
    (e.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 799 →
    (f.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 4. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [4936021075097355652, 4936162638343243140, 4936162638360216704, 4900063472597140868]
  let b := [6140612207019808359, 6140647605027722855, 6140647607205581863, 6059279348712068710]
  let c := [615023416952621579, 38563770612056587, 615024522915612681, 614742498183088651]
  let d := [10796546493431782805, 13111554756696710581, 13111555030362135989, 2447031113960755493]
  let e := [1225015868149285217, 1234005268774338913, 1234040659585810785, 1234040659590054176]
  let f := [18373560579748003838, 18446742836742193151, 18446744073692774399, 18446744073692770303]
  (∀ n : ℕ, 2048 < n → n % 1024 = 831 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 895 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 927 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 959 →
    (d.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 991 →
    (e.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 1023 →
    (f.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn _h8 hres
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  change ∃ k : ℕ, T^[k] n < n

  have lift (b x : ℕ) (j : Fin 19) (hdrop : T^[j.val] b < b)
      (hslope : T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      T^[j.val] (262144 * x + b) < 262144 * x + b := by
    let d : ℕ := 2 ^ (18 - j.val)
    have hj : j.val ≤ 18 := Nat.le_of_lt_succ j.isLt
    have hd : 2 ^ j.val * d = 262144 := by
      dsimp [d]
      rw [← pow_add, show j.val + (18 - j.val) = 18 by omega] <;> decide
    obtain ⟨a, ha⟩ :=
      OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine
        T (fun _ => rfl) j.val b
    have hs := ha d
    rw [hd] at hs
    have had : a * d ≤ 262144 := by omega
    have hcalc : T^[j.val] (262144 * x + b) = a * d * x + T^[j.val] b := by
      calc
        T^[j.val] (262144 * x + b) =
            T^[j.val] (2 ^ j.val * (d * x) + b) := by rw [← Nat.mul_assoc, hd]
        _ = _ := by rw [ha, Nat.mul_assoc]
    rw [hcalc]
    have hmul := Nat.mul_le_mul_right x had
    omega

  have finish (r : ℕ) (hr : n % 1024 = r) (words : List ℕ)
      (hcore : (words.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true → ∃ k : ℕ, T^[k] n < n)
      (hcert : ∀ q : Fin 256, (words.getD (q.val / 64) 0).testBit (q.val % 64) ≠ true →
        let b := 1024 * q.val + r
        ∃ j : Fin 19, T^[j.val] b < b ∧
          T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      ∃ k : ℕ, T^[k] n < n := by
    let q : Fin 256 := ⟨(n / 1024) % 256, Nat.mod_lt _ (by decide)⟩
    let x : ℕ := (n / 1024) / 256
    let b := 1024 * q.val + r
    by_cases hm : (words.getD (q.val / 64) 0).testBit (q.val % 64) = true
    · exact hcore hm
    · obtain ⟨j, hdrop, hslope⟩ := hcert q hm
      have hnq : n = 262144 * x + b := by
        have hq := Nat.mod_add_div (n / 1024) 256
        have hn' := Nat.mod_add_div n 1024
        dsimp [x, b, q]
        omega
      refine ⟨j.val, ?_⟩
      rw [hnq]
      exact lift b x j hdrop hslope

  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  rcases hres with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · refine finish 31 hr [12253011711210810163, 12293678140364679987, 12293695839368637235, 3070323803602790931] (h1.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 63 hr [9530743285946320133, 9530883745331086597, 9242653922160804101, 9530884298312582148] (h1.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 127 hr [17126255520880685036, 17126538114662821868, 9884749913884470724, 17053178698891161516] (h1.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 159 hr [9078973037297848829, 18257309077912681948, 18302344455711096317, 18302345065579675133] (h1.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 191 hr [9232573336688042112, 11565402209539111048, 11574445142921754760, 2351073105798019208] (h1.2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 223 hr [6994407093005533441, 6994371839913967937, 6994406954760159553, 2310663480540201025] (h1.2.2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 255 hr [10446887593835153554, 14621645283570667210, 15779149415203131098, 15779149552035843802] (h1.2.2.2.2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 319 hr [6870695674989108059, 2259009675952984667, 6724047231522560338, 6870691296342301529] (h2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 383 hr [16294586963382648866, 16294729347957407842, 16294729899894259810, 9367630723044999234] (h2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 415 hr [13168159424863736758, 11835093935313564196, 12878783357747442610, 13168159390655558582] (h2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 447 hr [18441928143925084139, 18442222791566491643, 18442222813041033211, 16613761364328902643] (h2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 479 hr [15552730879367739094, 15552731974029440726, 9788124455843021974, 6292697826308027988] (h2.2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 511 hr [16134145527076876244, 18435429136448090077, 18444492126925352925, 18444492135917285341] (h2.2.2.2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 543 hr [11565279717616025616, 13297018777700438024, 13297054373844127768, 13297054511828340760] (h3.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 639 hr [18442240180141154235, 18442240198125019067, 13821546980444200873, 18424114199186628539] (h3.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 671 hr [4227120503781080755, 3650659751545715361, 4224577745771216563, 4227119397593333427] (h3.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 703 hr [17694965874355197189, 18274926836026299725, 18274962518068286797, 13302988667436504397] (h3.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 767 hr [17988498396364389372, 18445540091263434746, 18445613753173786622, 18445613758542422014] (h3.2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 799 hr [602431561896838216, 310818813100180544, 890661868255331400, 890661937779049544] (h3.2.2.2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 831 hr [4936021075097355652, 4936162638343243140, 4936162638360216704, 4900063472597140868] (h4.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 895 hr [6140612207019808359, 6140647605027722855, 6140647607205581863, 6059279348712068710] (h4.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 927 hr [615023416952621579, 38563770612056587, 615024522915612681, 614742498183088651] (h4.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 959 hr [10796546493431782805, 13111554756696710581, 13111555030362135989, 2447031113960755493] (h4.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 991 hr [1225015868149285217, 1234005268774338913, 1234040659585810785, 1234040659590054176] (h4.2.2.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 1023 hr [18373560579748003838, 18446742836742193151, 18446744073692774399, 18446744073692770303] (h4.2.2.2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R3
