import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open Bool (and_eq_true)
open Nat (beq beq_eq blt minFac)

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H2

def F : Nat := 3830195860836169235117497985604491875279556752309096960191300817480651475135399533485285838275429773913773383359294010103333339344249624060099745511339849626153802980398232848965472622820196848860832049579523313702327662760125732592551956622024712475139889122106940319324041688318583612166708334763727216738353107304842707002261430265483385206376839110078156900663427220806900528365808580136352143713956803295894115605151395493267411709188354023557693440000000000000000000000000000000000000000000000000000000000000000

def isPr (x : Nat) : Bool := blt 260 x && blt x 68121 && beq (Nat.gcd x F) 1

def plist : List Nat := [263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def rlist : List Nat := [3, 5, 7, 11, 13, 17, 19]

def okR (k p r : Nat) : Bool :=
  beq ((2 * k + p) % r) 0 && isPr ((2 * k + p) / r) && isPr p

def okK (k : Nat) : Bool := plist.any (fun p => rlist.any (okR k p))

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 260 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime ∧ 260 < x := by
  simp only [isPr, and_eq_true, Nat.blt_eq, beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h1⟩
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < minFac x := hm.pos
  have hmle : minFac x ≤ 260 := by
    by_contra hc
    have hc' : 261 ≤ minFac x := by omega
    have : 261 ^ 2 ≤ minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
    omega
  have hdF : minFac x ∣ F := by
    rw [F_eq]
    exact Nat.dvd_factorial hmpos hmle
  have hdx : minFac x ∣ x := Nat.minFac_dvd x
  have hg : minFac x ∣ Nat.gcd x F := Nat.dvd_gcd hdx hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.1 hg)

theorem odd_of_big (x : Nat) (h : isPr x = true) : x.Prime ∧ Odd x := by
  obtain ⟨hp, hb⟩ := isPr_sound x h
  exact ⟨hp, hp.odd_of_ne_two (by omega)⟩

theorem rlist_sound (r : Nat) (h : r ∈ rlist) : r.Prime ∧ Odd r := by
  simp only [rlist, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

theorem okK_sound (k : Nat) (h : okK k = true) :
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p := by
  unfold okK at h
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  obtain ⟨r, hr, hk⟩ := List.any_eq_true.mp hp
  simp only [okR, and_eq_true, beq_eq] at hk
  obtain ⟨⟨hm, hs⟩, hpp⟩ := hk
  obtain ⟨hrp, hro⟩ := rlist_sound r hr
  obtain ⟨hsp, hso⟩ := odd_of_big _ hs
  obtain ⟨hppr, hpo⟩ := odd_of_big _ hpp
  exact ⟨r, (2 * k + p) / r, p, hrp, hsp, hppr, hro, hso, hpo,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)⟩

theorem allOk_sound (lo : Nat) : ∀ c : Nat, allOk lo c = true → ∀ i, i < c → okK (lo + i) = true := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro h i hi
    have h' : (allOk lo c && okK (lo + c)) = true := h
    rw [and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.1 i hi
    · rw [hi]; exact h'.2

theorem ckd1 (ν0 : _) (h : allOk ν0 1000 = true := by decide +kernel) :
    allOk ν0 1000 = true := h

def shard0 := ckd1 10001

def shard1 := ckd1 11001

def shard2 := ckd1 12001

def shard3 := ckd1 13001

def shard4 := ckd1 14001

def shard5 := ckd1 15001

def shard6 := ckd1 16001

def shard7 := ckd1 17001

def shard8 := ckd1 18001

def shard9 := ckd1 19001

def shard10 := ckd1 20001

def shard11 := ckd1 21001

def shard12 := ckd1 22001

def shard13 := ckd1 23001

def shard14 := ckd1 24001

def shard15 := ckd1 25001

def shard16 := ckd1 26001

def shard17 := ckd1 27001

def shard18 := ckd1 28001

def shard19 := ckd1 29001

def shard20 := ckd1 30001

def shard21 := ckd1 31001

def shard22 := ckd1 32001

def shard23 := ckd1 33001

def shard24 := ckd1 34001

def shard25 := ckd1 35001

def shard26 := ckd1 36001

def shard27 := ckd1 37001

def shard28 := ckd1 38001

def shard29 := ckd1 39001

def shard30 := ckd1 40001

def shard31 := ckd1 41001

def shard32 := ckd1 42001

def shard33 := ckd1 43001

def shard34 := ckd1 44001

def shard35 := ckd1 45001

def shard36 := ckd1 46001

def shard37 := ckd1 47001

def shard38 := ckd1 48001

def shard39 := ckd1 49001

def shard40 := ckd1 50001

def shard41 := ckd1 51001

def shard42 := ckd1 52001

def shard43 := ckd1 53001

def shard44 := ckd1 54001

def shard45 := ckd1 55001

def shard46 := ckd1 56001

def shard47 := ckd1 57001

def shard48 := ckd1 58001

def shard49 := ckd1 59001

def shard50 := ckd1 60001

def shard51 := ckd1 61001

def shard52 := ckd1 62001

def shard53 := ckd1 63001

def shard54 := ckd1 64001

def shard55 := ckd1 65001

def shard56 := ckd1 66001

def shard57 := ckd1 67001

def shard58 := ckd1 68001

def shard59 := ckd1 69001

def shard60 := ckd1 70001

def shard61 := ckd1 71001

def shard62 := ckd1 72001

def shard63 := ckd1 73001

def shard64 := ckd1 74001

def shard65 := ckd1 75001

def shard66 := ckd1 76001

def shard67 := ckd1 77001

def shard68 := ckd1 78001

def shard69 := ckd1 79001

def shard70 := ckd1 80001

def shard71 := ckd1 81001

def shard72 := ckd1 82001

def shard73 := ckd1 83001

def shard74 := ckd1 84001

def shard75 := ckd1 85001

def shard76 := ckd1 86001

def shard77 := ckd1 87001

def shard78 := ckd1 88001

def shard79 := ckd1 89001

def shard80 := ckd1 90001

def shard81 := ckd1 91001

def shard82 := ckd1 92001

def shard83 := ckd1 93001

def shard84 := ckd1 94001

def shard85 := ckd1 95001

def shard86 := ckd1 96001

def shard87 := ckd1 97001

def shard88 := ckd1 98001

def shard89 := ckd1 99001

theorem range_ok (k : Nat) (h1 : 10001 ≤ k) (h2 : k ≤ 100000) : okK k = true := by
  by_cases hc0 : k < 11001
  · have := allOk_sound 10001 1000 shard0 (k - 10001) (by omega)
    rwa [show 10001 + (k - 10001) = k by omega] at this
  by_cases hc1 : k < 12001
  · have := allOk_sound 11001 1000 shard1 (k - 11001) (by omega)
    rwa [show 11001 + (k - 11001) = k by omega] at this
  by_cases hc2 : k < 13001
  · have := allOk_sound 12001 1000 shard2 (k - 12001) (by omega)
    rwa [show 12001 + (k - 12001) = k by omega] at this
  by_cases hc3 : k < 14001
  · have := allOk_sound 13001 1000 shard3 (k - 13001) (by omega)
    rwa [show 13001 + (k - 13001) = k by omega] at this
  by_cases hc4 : k < 15001
  · have := allOk_sound 14001 1000 shard4 (k - 14001) (by omega)
    rwa [show 14001 + (k - 14001) = k by omega] at this
  by_cases hc5 : k < 16001
  · have := allOk_sound 15001 1000 shard5 (k - 15001) (by omega)
    rwa [show 15001 + (k - 15001) = k by omega] at this
  by_cases hc6 : k < 17001
  · have := allOk_sound 16001 1000 shard6 (k - 16001) (by omega)
    rwa [show 16001 + (k - 16001) = k by omega] at this
  by_cases hc7 : k < 18001
  · have := allOk_sound 17001 1000 shard7 (k - 17001) (by omega)
    rwa [show 17001 + (k - 17001) = k by omega] at this
  by_cases hc8 : k < 19001
  · have := allOk_sound 18001 1000 shard8 (k - 18001) (by omega)
    rwa [show 18001 + (k - 18001) = k by omega] at this
  by_cases hc9 : k < 20001
  · have := allOk_sound 19001 1000 shard9 (k - 19001) (by omega)
    rwa [show 19001 + (k - 19001) = k by omega] at this
  by_cases hc10 : k < 21001
  · have := allOk_sound 20001 1000 shard10 (k - 20001) (by omega)
    rwa [show 20001 + (k - 20001) = k by omega] at this
  by_cases hc11 : k < 22001
  · have := allOk_sound 21001 1000 shard11 (k - 21001) (by omega)
    rwa [show 21001 + (k - 21001) = k by omega] at this
  by_cases hc12 : k < 23001
  · have := allOk_sound 22001 1000 shard12 (k - 22001) (by omega)
    rwa [show 22001 + (k - 22001) = k by omega] at this
  by_cases hc13 : k < 24001
  · have := allOk_sound 23001 1000 shard13 (k - 23001) (by omega)
    rwa [show 23001 + (k - 23001) = k by omega] at this
  by_cases hc14 : k < 25001
  · have := allOk_sound 24001 1000 shard14 (k - 24001) (by omega)
    rwa [show 24001 + (k - 24001) = k by omega] at this
  by_cases hc15 : k < 26001
  · have := allOk_sound 25001 1000 shard15 (k - 25001) (by omega)
    rwa [show 25001 + (k - 25001) = k by omega] at this
  by_cases hc16 : k < 27001
  · have := allOk_sound 26001 1000 shard16 (k - 26001) (by omega)
    rwa [show 26001 + (k - 26001) = k by omega] at this
  by_cases hc17 : k < 28001
  · have := allOk_sound 27001 1000 shard17 (k - 27001) (by omega)
    rwa [show 27001 + (k - 27001) = k by omega] at this
  by_cases hc18 : k < 29001
  · have := allOk_sound 28001 1000 shard18 (k - 28001) (by omega)
    rwa [show 28001 + (k - 28001) = k by omega] at this
  by_cases hc19 : k < 30001
  · have := allOk_sound 29001 1000 shard19 (k - 29001) (by omega)
    rwa [show 29001 + (k - 29001) = k by omega] at this
  by_cases hc20 : k < 31001
  · have := allOk_sound 30001 1000 shard20 (k - 30001) (by omega)
    rwa [show 30001 + (k - 30001) = k by omega] at this
  by_cases hc21 : k < 32001
  · have := allOk_sound 31001 1000 shard21 (k - 31001) (by omega)
    rwa [show 31001 + (k - 31001) = k by omega] at this
  by_cases hc22 : k < 33001
  · have := allOk_sound 32001 1000 shard22 (k - 32001) (by omega)
    rwa [show 32001 + (k - 32001) = k by omega] at this
  by_cases hc23 : k < 34001
  · have := allOk_sound 33001 1000 shard23 (k - 33001) (by omega)
    rwa [show 33001 + (k - 33001) = k by omega] at this
  by_cases hc24 : k < 35001
  · have := allOk_sound 34001 1000 shard24 (k - 34001) (by omega)
    rwa [show 34001 + (k - 34001) = k by omega] at this
  by_cases hc25 : k < 36001
  · have := allOk_sound 35001 1000 shard25 (k - 35001) (by omega)
    rwa [show 35001 + (k - 35001) = k by omega] at this
  by_cases hc26 : k < 37001
  · have := allOk_sound 36001 1000 shard26 (k - 36001) (by omega)
    rwa [show 36001 + (k - 36001) = k by omega] at this
  by_cases hc27 : k < 38001
  · have := allOk_sound 37001 1000 shard27 (k - 37001) (by omega)
    rwa [show 37001 + (k - 37001) = k by omega] at this
  by_cases hc28 : k < 39001
  · have := allOk_sound 38001 1000 shard28 (k - 38001) (by omega)
    rwa [show 38001 + (k - 38001) = k by omega] at this
  by_cases hc29 : k < 40001
  · have := allOk_sound 39001 1000 shard29 (k - 39001) (by omega)
    rwa [show 39001 + (k - 39001) = k by omega] at this
  by_cases hc30 : k < 41001
  · have := allOk_sound 40001 1000 shard30 (k - 40001) (by omega)
    rwa [show 40001 + (k - 40001) = k by omega] at this
  by_cases hc31 : k < 42001
  · have := allOk_sound 41001 1000 shard31 (k - 41001) (by omega)
    rwa [show 41001 + (k - 41001) = k by omega] at this
  by_cases hc32 : k < 43001
  · have := allOk_sound 42001 1000 shard32 (k - 42001) (by omega)
    rwa [show 42001 + (k - 42001) = k by omega] at this
  by_cases hc33 : k < 44001
  · have := allOk_sound 43001 1000 shard33 (k - 43001) (by omega)
    rwa [show 43001 + (k - 43001) = k by omega] at this
  by_cases hc34 : k < 45001
  · have := allOk_sound 44001 1000 shard34 (k - 44001) (by omega)
    rwa [show 44001 + (k - 44001) = k by omega] at this
  by_cases hc35 : k < 46001
  · have := allOk_sound 45001 1000 shard35 (k - 45001) (by omega)
    rwa [show 45001 + (k - 45001) = k by omega] at this
  by_cases hc36 : k < 47001
  · have := allOk_sound 46001 1000 shard36 (k - 46001) (by omega)
    rwa [show 46001 + (k - 46001) = k by omega] at this
  by_cases hc37 : k < 48001
  · have := allOk_sound 47001 1000 shard37 (k - 47001) (by omega)
    rwa [show 47001 + (k - 47001) = k by omega] at this
  by_cases hc38 : k < 49001
  · have := allOk_sound 48001 1000 shard38 (k - 48001) (by omega)
    rwa [show 48001 + (k - 48001) = k by omega] at this
  by_cases hc39 : k < 50001
  · have := allOk_sound 49001 1000 shard39 (k - 49001) (by omega)
    rwa [show 49001 + (k - 49001) = k by omega] at this
  by_cases hc40 : k < 51001
  · have := allOk_sound 50001 1000 shard40 (k - 50001) (by omega)
    rwa [show 50001 + (k - 50001) = k by omega] at this
  by_cases hc41 : k < 52001
  · have := allOk_sound 51001 1000 shard41 (k - 51001) (by omega)
    rwa [show 51001 + (k - 51001) = k by omega] at this
  by_cases hc42 : k < 53001
  · have := allOk_sound 52001 1000 shard42 (k - 52001) (by omega)
    rwa [show 52001 + (k - 52001) = k by omega] at this
  by_cases hc43 : k < 54001
  · have := allOk_sound 53001 1000 shard43 (k - 53001) (by omega)
    rwa [show 53001 + (k - 53001) = k by omega] at this
  by_cases hc44 : k < 55001
  · have := allOk_sound 54001 1000 shard44 (k - 54001) (by omega)
    rwa [show 54001 + (k - 54001) = k by omega] at this
  by_cases hc45 : k < 56001
  · have := allOk_sound 55001 1000 shard45 (k - 55001) (by omega)
    rwa [show 55001 + (k - 55001) = k by omega] at this
  by_cases hc46 : k < 57001
  · have := allOk_sound 56001 1000 shard46 (k - 56001) (by omega)
    rwa [show 56001 + (k - 56001) = k by omega] at this
  by_cases hc47 : k < 58001
  · have := allOk_sound 57001 1000 shard47 (k - 57001) (by omega)
    rwa [show 57001 + (k - 57001) = k by omega] at this
  by_cases hc48 : k < 59001
  · have := allOk_sound 58001 1000 shard48 (k - 58001) (by omega)
    rwa [show 58001 + (k - 58001) = k by omega] at this
  by_cases hc49 : k < 60001
  · have := allOk_sound 59001 1000 shard49 (k - 59001) (by omega)
    rwa [show 59001 + (k - 59001) = k by omega] at this
  by_cases hc50 : k < 61001
  · have := allOk_sound 60001 1000 shard50 (k - 60001) (by omega)
    rwa [show 60001 + (k - 60001) = k by omega] at this
  by_cases hc51 : k < 62001
  · have := allOk_sound 61001 1000 shard51 (k - 61001) (by omega)
    rwa [show 61001 + (k - 61001) = k by omega] at this
  by_cases hc52 : k < 63001
  · have := allOk_sound 62001 1000 shard52 (k - 62001) (by omega)
    rwa [show 62001 + (k - 62001) = k by omega] at this
  by_cases hc53 : k < 64001
  · have := allOk_sound 63001 1000 shard53 (k - 63001) (by omega)
    rwa [show 63001 + (k - 63001) = k by omega] at this
  by_cases hc54 : k < 65001
  · have := allOk_sound 64001 1000 shard54 (k - 64001) (by omega)
    rwa [show 64001 + (k - 64001) = k by omega] at this
  by_cases hc55 : k < 66001
  · have := allOk_sound 65001 1000 shard55 (k - 65001) (by omega)
    rwa [show 65001 + (k - 65001) = k by omega] at this
  by_cases hc56 : k < 67001
  · have := allOk_sound 66001 1000 shard56 (k - 66001) (by omega)
    rwa [show 66001 + (k - 66001) = k by omega] at this
  by_cases hc57 : k < 68001
  · have := allOk_sound 67001 1000 shard57 (k - 67001) (by omega)
    rwa [show 67001 + (k - 67001) = k by omega] at this
  by_cases hc58 : k < 69001
  · have := allOk_sound 68001 1000 shard58 (k - 68001) (by omega)
    rwa [show 68001 + (k - 68001) = k by omega] at this
  by_cases hc59 : k < 70001
  · have := allOk_sound 69001 1000 shard59 (k - 69001) (by omega)
    rwa [show 69001 + (k - 69001) = k by omega] at this
  by_cases hc60 : k < 71001
  · have := allOk_sound 70001 1000 shard60 (k - 70001) (by omega)
    rwa [show 70001 + (k - 70001) = k by omega] at this
  by_cases hc61 : k < 72001
  · have := allOk_sound 71001 1000 shard61 (k - 71001) (by omega)
    rwa [show 71001 + (k - 71001) = k by omega] at this
  by_cases hc62 : k < 73001
  · have := allOk_sound 72001 1000 shard62 (k - 72001) (by omega)
    rwa [show 72001 + (k - 72001) = k by omega] at this
  by_cases hc63 : k < 74001
  · have := allOk_sound 73001 1000 shard63 (k - 73001) (by omega)
    rwa [show 73001 + (k - 73001) = k by omega] at this
  by_cases hc64 : k < 75001
  · have := allOk_sound 74001 1000 shard64 (k - 74001) (by omega)
    rwa [show 74001 + (k - 74001) = k by omega] at this
  by_cases hc65 : k < 76001
  · have := allOk_sound 75001 1000 shard65 (k - 75001) (by omega)
    rwa [show 75001 + (k - 75001) = k by omega] at this
  by_cases hc66 : k < 77001
  · have := allOk_sound 76001 1000 shard66 (k - 76001) (by omega)
    rwa [show 76001 + (k - 76001) = k by omega] at this
  by_cases hc67 : k < 78001
  · have := allOk_sound 77001 1000 shard67 (k - 77001) (by omega)
    rwa [show 77001 + (k - 77001) = k by omega] at this
  by_cases hc68 : k < 79001
  · have := allOk_sound 78001 1000 shard68 (k - 78001) (by omega)
    rwa [show 78001 + (k - 78001) = k by omega] at this
  by_cases hc69 : k < 80001
  · have := allOk_sound 79001 1000 shard69 (k - 79001) (by omega)
    rwa [show 79001 + (k - 79001) = k by omega] at this
  by_cases hc70 : k < 81001
  · have := allOk_sound 80001 1000 shard70 (k - 80001) (by omega)
    rwa [show 80001 + (k - 80001) = k by omega] at this
  by_cases hc71 : k < 82001
  · have := allOk_sound 81001 1000 shard71 (k - 81001) (by omega)
    rwa [show 81001 + (k - 81001) = k by omega] at this
  by_cases hc72 : k < 83001
  · have := allOk_sound 82001 1000 shard72 (k - 82001) (by omega)
    rwa [show 82001 + (k - 82001) = k by omega] at this
  by_cases hc73 : k < 84001
  · have := allOk_sound 83001 1000 shard73 (k - 83001) (by omega)
    rwa [show 83001 + (k - 83001) = k by omega] at this
  by_cases hc74 : k < 85001
  · have := allOk_sound 84001 1000 shard74 (k - 84001) (by omega)
    rwa [show 84001 + (k - 84001) = k by omega] at this
  by_cases hc75 : k < 86001
  · have := allOk_sound 85001 1000 shard75 (k - 85001) (by omega)
    rwa [show 85001 + (k - 85001) = k by omega] at this
  by_cases hc76 : k < 87001
  · have := allOk_sound 86001 1000 shard76 (k - 86001) (by omega)
    rwa [show 86001 + (k - 86001) = k by omega] at this
  by_cases hc77 : k < 88001
  · have := allOk_sound 87001 1000 shard77 (k - 87001) (by omega)
    rwa [show 87001 + (k - 87001) = k by omega] at this
  by_cases hc78 : k < 89001
  · have := allOk_sound 88001 1000 shard78 (k - 88001) (by omega)
    rwa [show 88001 + (k - 88001) = k by omega] at this
  by_cases hc79 : k < 90001
  · have := allOk_sound 89001 1000 shard79 (k - 89001) (by omega)
    rwa [show 89001 + (k - 89001) = k by omega] at this
  by_cases hc80 : k < 91001
  · have := allOk_sound 90001 1000 shard80 (k - 90001) (by omega)
    rwa [show 90001 + (k - 90001) = k by omega] at this
  by_cases hc81 : k < 92001
  · have := allOk_sound 91001 1000 shard81 (k - 91001) (by omega)
    rwa [show 91001 + (k - 91001) = k by omega] at this
  by_cases hc82 : k < 93001
  · have := allOk_sound 92001 1000 shard82 (k - 92001) (by omega)
    rwa [show 92001 + (k - 92001) = k by omega] at this
  by_cases hc83 : k < 94001
  · have := allOk_sound 93001 1000 shard83 (k - 93001) (by omega)
    rwa [show 93001 + (k - 93001) = k by omega] at this
  by_cases hc84 : k < 95001
  · have := allOk_sound 94001 1000 shard84 (k - 94001) (by omega)
    rwa [show 94001 + (k - 94001) = k by omega] at this
  by_cases hc85 : k < 96001
  · have := allOk_sound 95001 1000 shard85 (k - 95001) (by omega)
    rwa [show 95001 + (k - 95001) = k by omega] at this
  by_cases hc86 : k < 97001
  · have := allOk_sound 96001 1000 shard86 (k - 96001) (by omega)
    rwa [show 96001 + (k - 96001) = k by omega] at this
  by_cases hc87 : k < 98001
  · have := allOk_sound 97001 1000 shard87 (k - 97001) (by omega)
    rwa [show 97001 + (k - 97001) = k by omega] at this
  by_cases hc88 : k < 99001
  · have := allOk_sound 98001 1000 shard88 (k - 98001) (by omega)
    rwa [show 98001 + (k - 98001) = k by omega] at this
  have := allOk_sound 99001 1000 shard89 (k - 99001) (by omega)
  rwa [show 99001 + (k - 99001) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H2.okK_sound k (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H2.range_ok k (by omega) hk2)
