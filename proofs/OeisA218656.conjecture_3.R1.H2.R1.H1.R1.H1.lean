import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A218656
-- Credit: @PythonProgrammer77
-- Thomas Ordowski's variant. Mauro Fiorentini reported numerical verification
-- through 2n+1 = 10^6. Below each row has its own kernel-checked primality proof.

-- Repeated squaring with an explicit budget of bits.
private def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e => ((mpow p a n (e/2))^2 * a^(e%2)) % p

private lemma mpow_eq (p a n e : ℕ) (h : e < 2^n) :
    (a : ZMod p)^e = ↑(mpow p a n e) := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero] at h
    simp [mpow, show e = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at h
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← ih (e/2) (by omega), ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

-- A Lucas node supplies p, a base, and the full prime-power decomposition of p-1.
private inductive Cert where
  | small (p : ℕ)
  | node (p a : ℕ) (factors : List (Cert × ℕ))

private def value : Cert → ℕ
  | .small p => p
  | .node p _ _ => p

private def product : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c,e) :: cs => value c ^ e * product cs

private lemma factor_hit {q : ℕ} (hq : q.Prime) (cs : List (Cert × ℕ))
    (hd : q ∣ product cs) : ∃ ce ∈ cs, q ∣ value ce.1 := by
  induction cs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons ce cs ih =>
    obtain ⟨c,e⟩ := ce
    rw [product] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨(c,e), List.mem_cons_self, hq.dvd_of_dvd_pow h⟩
    · obtain ⟨x,hx,hq⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hq⟩

private def ok : ℕ → Cert → Bool
  | 0, _ => false
  | _+1, .small p => decide (2 ≤ p ∧ p.minFac = p)
  | d+1, .node p a cs =>
    decide (1 < p ∧ p < 2^80 ∧ product cs = p-1 ∧ mpow p a 80 (p-1) = 1) &&
    cs.all (fun ce => ok d ce.1 &&
      decide (mpow p a 80 ((p-1)/value ce.1) % p ≠ 1))

private theorem ok_prime (d : ℕ) (c : Cert) (hc : ok d c = true) :
    (value c).Prime := by
  induction d generalizing c with
  | zero => simp [ok] at hc
  | succ d ih =>
    cases c with
    | small p => exact Nat.prime_def_minFac.mpr (of_decide_eq_true hc)
    | node p a cs =>
      simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hp,hu,he,hpow⟩,hcs⟩ := hc
      refine lucas_primality p a ?_ ?_
      · rw [mpow_eq p a 80 _ (by omega), hpow, Nat.cast_one]
      intro q hq hd heq
      obtain ⟨ce,hce,hdv⟩ := factor_hit hq cs (he.symm ▸ hd)
      have hw := hcs ce hce
      have eq : q = value ce.1 := (Nat.prime_dvd_prime_iff_eq hq (ih ce.1 hw.1)).mp hdv
      subst q
      rw [mpow_eq p a 80 _ ((Nat.div_le_self _ _).trans_lt (by omega))] at heq
      apply hw.2
      exact (ZMod.val_natCast _ _).symm.trans
        ((congrArg ZMod.val heq).trans (by simpa using ZMod.val_natCast_of_lt hp))

private def good (n : ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧ (x^8+(2*n+1-x)^8).Prime

private def checkRows (n : ℕ) : List (ℕ × Cert) → Bool
  | [] => true
  | (x,c) :: xs =>
    decide (1 ≤ x ∧ x ≤ n ∧ Nat.gcd x (2*n+1) = 1 ∧ value c = x^8+(2*n+1-x)^8) &&
      ok 6 c && checkRows (n+1) xs

private lemma rows_sound {n : ℕ} {xs : List (ℕ × Cert)}
    (h : checkRows n xs = true) (m : ℕ) (lo : n ≤ m) (hi : m < n+xs.length) : good m := by
  induction xs generalizing n with
  | nil => simp at hi; omega
  | cons row xs ih =>
    obtain ⟨x,c⟩ := row
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lo.eq_or_lt with he | hlt
    · subst m
      obtain ⟨⟨⟨hx,hy,hg,eq⟩,hc⟩,_⟩ := h
      exact ⟨x,hx,hy,hg,eq ▸ ok_prime 6 c hc⟩
    · simp only [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

private def rows0 : List (ℕ × Cert) :=
  [(56,(.node 1097846461964641 19 [(.small 2,5),(.small 3,1),(.small 5,1),((.node 1151687 5 [(.small 2,1),(.small 179,1),((.node 3217 5 [(.small 2,4),(.small 3,1),(.small 67,1)]),1)]),1),((.node 1985939 2 [(.small 2,1),(.small 37,1),(.small 47,1),(.small 571,1)]),1)])),
   (1,(.node 92170395205042177 15 [(.small 2,16),(.small 3,8),(.small 11,8)])),
   (52,(.node 2305751960670497 3 [(.small 2,5),(.small 13,1),((.node 5542672982381 2 [(.small 2,2),(.small 5,1),((.node 277133649119 13 [(.small 2,1),((.node 4519 3 [(.small 2,1),(.small 3,2),(.small 251,1)]),1),((.node 30663161 3 [(.small 2,3),(.small 5,1),(.small 11,1),(.small 227,1),(.small 307,1)]),1)]),1)]),1)])),
   (68,(.node 970961614082017 10 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 23,1),(.small 71,1),((.node 364330661 2 [(.small 2,2),(.small 5,1),((.node 2153 3 [(.small 2,3),(.small 269,1)]),1),((.node 8461 6 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 47,1)]),1)]),1)])),
   (35,(.node 13687942379443361 3 [(.small 2,5),(.small 5,1),(.small 7,1),((.node 20353 5 [(.small 2,7),(.small 3,1),(.small 53,1)]),1),((.node 600470551 7 [(.small 2,1),(.small 3,3),(.small 5,2),((.node 444793 5 [(.small 2,3),(.small 3,1),(.small 43,1),(.small 431,1)]),1)]),1)])),
   (1,(.node 147578905600000001 11 [(.small 2,16),(.small 5,8),(.small 7,8)])),
   (27,(.node 32784431349348577 5 [(.small 2,5),(.small 3,2),(.small 61,1),(.small 379,1),((.node 4923864833 3 [(.small 2,8),(.small 139,1),((.node 138373 2 [(.small 2,2),(.small 3,1),(.small 13,1),(.small 887,1)]),1)]),1)])),
   (31,(.node 28526717111709697 14 [(.small 2,12),(.small 3,1),(.small 11,1),((.node 211046380147 2 [(.small 2,1),(.small 3,5),(.small 7,1),(.small 103,1),(.small 269,1),((.node 2239 3 [(.small 2,1),(.small 3,1),(.small 373,1)]),1)]),1)])),
   (65,(.node 2362785671545601 3 [(.small 2,8),(.small 5,2),(.small 7,1),(.small 47,1),((.node 1122143651 2 [(.small 2,1),(.small 5,2),(.small 17,2),(.small 79,1),(.small 983,1)]),1)])),
   (71,(.node 2015867901928897 5 [(.small 2,6),(.small 3,2),(.small 31,1),(.small 809,1),((.node 139549849 14 [(.small 2,3),(.small 3,1),(.small 31,1),(.small 53,1),((.node 3539 2 [(.small 2,1),(.small 29,1),(.small 61,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked0 : checkRows 65 rows0 = true := by decide +kernel

private def rows1 : List (ℕ × Cert) :=
  [(51,(.node 10045767944570401 33 [(.small 2,5),(.small 3,2),(.small 5,2),(.small 7,1),(.small 17,1),(.small 19,1),(.small 331,1),(.small 491,1),((.node 3797 2 [(.small 2,2),(.small 13,1),(.small 73,1)]),1)])),
   (1,(.node 284936905588473857 3 [(.small 2,24),(.small 19,8)])),
   (7,(.node 230193853497931457 3 [(.small 2,6),(.small 7,2),(.small 53,1),((.node 1384974571007 5 [(.small 2,1),(.small 13,1),(.small 19,1),(.small 137,1),((.node 20464177 5 [(.small 2,4),(.small 3,1),(.small 47,2),(.small 193,1)]),1)]),1)])),
   (34,(.node 52390880222167777 5 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 229,1),(.small 491,1),(.small 701,1),((.node 407287 5 [(.small 2,1),(.small 3,2),(.small 11,3),(.small 17,1)]),1)])),
   (68,(.node 5159688515804897 3 [(.small 2,5),((.node 14447 5 [(.small 2,1),(.small 31,1),(.small 233,1)]),1),((.node 11160813049 19 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 11,1),(.small 107,1),((.node 56443 5 [(.small 2,1),(.small 3,1),(.small 23,1),(.small 409,1)]),1)]),1)])),
   (62,(.node 9445787049864097 10 [(.small 2,5),(.small 3,2),(.small 23,1),(.small 79,1),(.small 109,1),((.node 165601489 23 [(.small 2,4),(.small 3,1),(.small 13,1),(.small 17,1),(.small 67,1),(.small 233,1)]),1)])),
   (26,(.node 124098138794744897 3 [(.small 2,6),(.small 31,1),((.node 486091 2 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 11,1),(.small 491,1)]),1),((.node 128678509 2 [(.small 2,2),(.small 3,2),(.small 7,3),(.small 17,1),(.small 613,1)]),1)])),
   (34,(.node 86731989262911137 3 [(.small 2,5),(.small 181,1),((.node 1997173 6 [(.small 2,2),(.small 3,2),(.small 29,1),((.node 1913 3 [(.small 2,3),(.small 239,1)]),1)]),1),((.node 7497821 3 [(.small 2,2),(.small 5,1),(.small 11,1),(.small 173,1),(.small 197,1)]),1)])),
   (50,(.node 35153595258015841 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 401,1),(.small 677,1),((.node 269771129 3 [(.small 2,3),(.small 11,1),(.small 59,1),(.small 223,1),(.small 233,1)]),1)])),
   (69,(.node 10513798374428641 13 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 367,1),((.node 19894411093 2 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 19,2),((.node 270143 5 [(.small 2,1),(.small 19,1),((.node 7109 2 [(.small 2,2),((.node 1777 5 [(.small 2,4),(.small 3,1),(.small 37,1)]),1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1 : checkRows 75 rows1 = true := by decide +kernel

private def rows2 : List (ℕ × Cert) :=
  [(74,(.node 8736628334580737 3 [(.small 2,10),((.node 8531863607989 2 [(.small 2,2),(.small 3,3),(.small 7,1),(.small 19,1),(.small 37,1),(.small 239,1),((.node 67169 3 [(.small 2,5),((.node 2099 2 [(.small 2,1),((.node 1049 3 [(.small 2,3),(.small 131,1)]),1)]),1)]),1)]),1)])),
   (52,(.node 46003189592103617 3 [(.small 2,6),(.small 191,1),(.small 769,1),((.node 4893823061 19 [(.small 2,2),(.small 5,1),(.small 7,2),(.small 31,1),((.node 161087 5 [(.small 2,1),(.small 239,1),(.small 337,1)]),1)]),1)])),
   (86,(.node 6928768076767937 3 [(.small 2,6),(.small 7,1),(.small 23,1),((.node 54833 3 [(.small 2,4),(.small 23,1),(.small 149,1)]),1),((.node 12263323 2 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 97,1),((.node 1109 2 [(.small 2,2),(.small 277,1)]),1)]),1)])),
   (32,(.node 195409854574518401 3 [(.small 2,7),(.small 5,2),(.small 433,1),((.node 38557 2 [(.small 2,2),(.small 3,4),(.small 7,1),(.small 17,1)]),1),((.node 3657677 2 [(.small 2,2),(.small 11,1),(.small 97,1),(.small 857,1)]),1)])),
   (85,(.node 8820594635801441 3 [(.small 2,5),(.small 5,1),(.small 17,1),(.small 853,1),((.node 5449 7 [(.small 2,3),(.small 3,1),(.small 227,1)]),1),((.node 697691 10 [(.small 2,1),(.small 5,1),(.small 7,1),((.node 9967 3 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 151,1)]),1)]),1)])),
   (90,(.node 9007197376151521 22 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 7,1),(.small 13,1),((.node 68736243713 3 [(.small 2,11),(.small 151,1),((.node 222269 2 [(.small 2,2),(.small 181,1),(.small 307,1)]),1)]),1)])),
   (32,(.node 270282137638758977 3 [(.small 2,6),(.small 29,1),(.small 139,1),((.node 1047670156439 7 [(.small 2,1),(.small 31,1),(.small 829,1),((.node 1613 3 [(.small 2,2),(.small 13,1),(.small 31,1)]),1),((.node 12637 2 [(.small 2,2),(.small 3,5),(.small 13,1)]),1)]),1)])),
   (53,(.node 92232654895453537 5 [(.small 2,5),(.small 3,3),((.node 2161 23 [(.small 2,4),(.small 3,3),(.small 5,1)]),1),((.node 49398777409 17 [(.small 2,6),(.small 3,1),(.small 569,1),((.node 452171 6 [(.small 2,1),(.small 5,1),(.small 103,1),(.small 439,1)]),1)]),1)])),
   (82,(.node 16818695296545601 11 [(.small 2,6),(.small 3,4),(.small 5,2),((.node 90203 2 [(.small 2,1),(.small 7,1),(.small 17,1),(.small 379,1)]),1),((.node 1438687 3 [(.small 2,1),(.small 3,2),(.small 257,1),(.small 311,1)]),1)])),
   (89,(.node 13936588805702081 3 [(.small 2,6),(.small 5,1),(.small 7,1),(.small 19,1),(.small 211,1),((.node 1551931013 2 [(.small 2,2),(.small 61,1),(.small 83,1),((.node 76631 7 [(.small 2,1),(.small 5,1),(.small 79,1),(.small 97,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked2 : checkRows 85 rows2 = true := by decide +kernel

private def rows3 : List (ℕ × Cert) :=
  [(79,(.node 26276740572854657 3 [(.small 2,7),(.small 683,1),((.node 11777 3 [(.small 2,9),(.small 23,1)]),1),((.node 25521497 3 [(.small 2,3),(.small 7,1),(.small 11,1),(.small 13,1),((.node 3187 2 [(.small 2,1),(.small 3,3),(.small 59,1)]),1)]),1)])),
   (20,(.node 802359204076091681 3 [(.small 2,5),(.small 5,1),(.small 617,1),(.small 877,1),((.node 9267532097 3 [(.small 2,6),(.small 97,1),(.small 353,1),((.node 4229 2 [(.small 2,2),(.small 7,1),(.small 151,1)]),1)]),1)])),
   (79,(.node 34301257729718657 3 [(.small 2,7),(.small 43,1),((.node 6232059907289 3 [(.small 2,3),(.small 47,1),(.small 911,1),((.node 18193883 5 [(.small 2,1),(.small 7,1),(.small 673,1),((.node 1931 2 [(.small 2,1),(.small 5,1),(.small 193,1)]),1)]),1)]),1)])),
   (37,(.node 429500242079453921 3 [(.small 2,5),(.small 5,1),(.small 127,1),(.small 797,1),((.node 26520480473 3 [(.small 2,3),(.small 53,1),((.node 62548303 6 [(.small 2,1),(.small 3,1),(.small 29,1),(.small 61,1),(.small 71,1),(.small 83,1)]),1)]),1)])),
   (41,(.node 388387840261308737 3 [(.small 2,6),((.node 1627 3 [(.small 2,1),(.small 3,1),(.small 271,1)]),1),((.node 30403 5 [(.small 2,1),(.small 3,3),(.small 563,1)]),1),((.node 122682229 2 [(.small 2,2),(.small 3,1),(.small 89,1),(.small 313,1),(.small 367,1)]),1)])),
   (65,(.node 117352434164154881 3 [(.small 2,9),(.small 5,1),(.small 197,1),((.node 1429 6 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 17,1)]),1),((.node 162837221 2 [(.small 2,2),(.small 5,1),(.small 7,1),(.small 13,1),(.small 17,1),(.small 19,1),(.small 277,1)]),1)])),
   (10,(.node 1925122953018976001 3 [(.small 2,8),(.small 5,3),(.small 109,1),((.node 20347 3 [(.small 2,1),(.small 3,1),((.node 3391 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 113,1)]),1)]),1),((.node 27125741 2 [(.small 2,2),(.small 5,1),(.small 23,1),(.small 109,1),(.small 541,1)]),1)])),
   (101,(.node 24514257560333537 3 [(.small 2,5),(.small 67,1),(.small 463,1),(.small 839,1),((.node 29434117 2 [(.small 2,2),(.small 3,1),(.small 19,1),((.node 129097 5 [(.small 2,3),(.small 3,2),(.small 11,1),(.small 163,1)]),1)]),1)])),
   (68,(.node 139810830451337057 3 [(.small 2,5),(.small 11,2),((.node 36108169021523 2 [(.small 2,1),(.small 13,1),(.small 257,1),(.small 463,1),((.node 11671267 5 [(.small 2,1),(.small 3,1),(.small 67,1),((.node 29033 3 [(.small 2,3),(.small 19,1),(.small 191,1)]),1)]),1)]),1)])),
   (1,(.node 3503536769037500417 3 [(.small 2,32),(.small 13,8)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked3 : checkRows 95 rows3 = true := by decide +kernel

private def rows4 : List (ℕ × Cert) :=
  [(75,(.node 118034918501654881 21 [(.small 2,5),(.small 3,3),(.small 5,1),(.small 11,1),(.small 197,1),(.small 257,1),((.node 49060811 2 [(.small 2,1),(.small 5,1),(.small 17,1),(.small 131,1),((.node 2203 5 [(.small 2,1),(.small 3,1),(.small 367,1)]),1)]),1)])),
   (23,(.node 1698356382410985281 6 [(.small 2,6),(.small 5,1),((.node 21817 7 [(.small 2,3),(.small 3,3),(.small 101,1)]),1),((.node 243267346337 5 [(.small 2,5),(.small 7,1),(.small 19,1),(.small 29,1),(.small 173,1),((.node 11393 3 [(.small 2,7),(.small 89,1)]),1)]),1)])),
   (53,(.node 474435428036482657 5 [(.small 2,5),(.small 3,3),(.small 97,1),(.small 127,1),((.node 14207 5 [(.small 2,1),((.node 7103 5 [(.small 2,1),(.small 53,1),(.small 67,1)]),1)]),1),((.node 3137513 3 [(.small 2,3),(.small 7,1),(.small 179,1),(.small 313,1)]),1)])),
   (106,(.node 38983858442484097 10 [(.small 2,7),(.small 3,1),(.small 83,1),(.small 137,1),((.node 8928015539 2 [(.small 2,1),(.small 13,1),(.small 977,1),((.node 351469 6 [(.small 2,2),(.small 3,2),(.small 13,1),(.small 751,1)]),1)]),1)])),
   (50,(.node 665455671683179841 3 [(.small 2,6),(.small 5,1),(.small 19,1),(.small 79,1),(.small 139,1),((.node 10733 2 [(.small 2,2),((.node 2683 2 [(.small 2,1),(.small 3,2),(.small 149,1)]),1)]),1),((.node 928651 10 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 41,1),(.small 151,1)]),1)])),
   (70,(.node 270857518227131201 3 [(.small 2,6),(.small 5,2),(.small 131,1),(.small 223,1),((.node 5794884089 3 [(.small 2,3),(.small 7,1),(.small 137,1),((.node 755329 19 [(.small 2,7),(.small 3,1),(.small 7,1),(.small 281,1)]),1)]),1)])),
   (32,(.node 1771198385163844097 3 [(.small 2,9),(.small 97,1),(.small 271,1),((.node 3061 6 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 17,1)]),1),((.node 42992519 11 [(.small 2,1),(.small 41,1),(.small 43,1),(.small 89,1),(.small 137,1)]),1)])),
   (76,(.node 244048067536583777 3 [(.small 2,5),(.small 107,1),(.small 853,1),((.node 3643 2 [(.small 2,1),(.small 3,1),(.small 607,1)]),1),((.node 22936831 12 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 7,1),(.small 239,1),(.small 457,1)]),1)])),
   (96,(.node 93944099258844577 5 [(.small 2,5),(.small 3,1),(.small 7,2),(.small 47,1),(.small 107,1),(.small 211,1),((.node 18820801 7 [(.small 2,6),(.small 3,2),(.small 5,2),((.node 1307 2 [(.small 2,1),(.small 653,1)]),1)]),1)])),
   (94,(.node 116419727073301441 28 [(.small 2,6),(.small 3,1),(.small 5,1),((.node 121270549034689 11 [(.small 2,6),(.small 3,1),(.small 89,2),(.small 479,1),((.node 166471 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 31,1),(.small 179,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked4 : checkRows 105 rows4 = true := by decide +kernel

private def rows5 : List (ℕ × Cert) :=
  [(10,(.node 5690339646968044961 6 [(.small 2,5),(.small 5,1),((.node 79732931 2 [(.small 2,1),(.small 5,1),(.small 19,1),(.small 31,1),((.node 13537 7 [(.small 2,5),(.small 3,2),(.small 47,1)]),1)]),1),((.node 446046851 2 [(.small 2,1),(.small 5,2),(.small 17,1),(.small 19,1),(.small 71,1),(.small 389,1)]),1)])),
   (64,(.node 665698084159890497 3 [(.small 2,6),(.small 11,1),(.small 13,1),(.small 19,1),(.small 67,1),(.small 409,1),(.small 587,1),((.node 237997 2 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 601,1)]),1)])),
   (84,(.node 272759797038213697 15 [(.small 2,6),(.small 3,1),(.small 29,1),(.small 37,1),(.small 449,1),(.small 809,1),((.node 1553 3 [(.small 2,4),(.small 97,1)]),1),((.node 2347 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 23,1)]),1)])),
   (76,(.node 452560281046349057 3 [(.small 2,8),(.small 7,1),(.small 71,1),(.small 353,1),(.small 709,1),((.node 14212129 19 [(.small 2,5),(.small 3,1),(.small 7,1),((.node 21149 3 [(.small 2,2),(.small 17,1),(.small 311,1)]),1)]),1)])),
   (17,(.node 5899616697452731777 7 [(.small 2,7),(.small 3,2),(.small 17,1),(.small 103,1),(.small 167,1),((.node 16267 3 [(.small 2,1),(.small 3,1),((.node 2711 7 [(.small 2,1),(.small 5,1),(.small 271,1)]),1)]),1),((.node 1076617 7 [(.small 2,3),(.small 3,2),(.small 19,1),(.small 787,1)]),1)])),
   (1,(.node 11007531417600000001 14 [(.small 2,32),(.small 3,8),(.small 5,8)])),
   (1,(.node 11763130845074473217 3 [(.small 2,8),(.small 11,16)])),
   (51,(.node 2006428768105072417 5 [(.small 2,5),(.small 3,1),(.small 7,1),((.node 2985757095394453 2 [(.small 2,2),(.small 3,1),(.small 79,1),(.small 163,1),((.node 19322287123 2 [(.small 2,1),(.small 3,1),(.small 307,1),(.small 571,1),((.node 18371 11 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 167,1)]),1)]),1)]),1)])),
   (48,(.node 2459402370833547457 10 [(.small 2,6),(.small 3,2),(.small 487,1),((.node 7901 2 [(.small 2,2),(.small 5,2),(.small 79,1)]),1),((.node 1109675713 5 [(.small 2,6),(.small 3,1),(.small 79,1),(.small 149,1),(.small 491,1)]),1)])),
   (23,(.node 6805617212151451457 3 [(.small 2,6),(.small 7,1),(.small 223,1),(.small 773,1),((.node 2213 2 [(.small 2,2),(.small 7,1),(.small 79,1)]),1),((.node 39822061 6 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 109,1),((.node 6089 3 [(.small 2,3),(.small 761,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked5 : checkRows 115 rows5 = true := by decide +kernel

private def rows6 : List (ℕ × Cert) :=
  [(122,(.node 125763354148644097 5 [(.small 2,8),(.small 3,1),(.small 107,1),((.node 1530414648421 6 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 7,1),((.node 3643844401 22 [(.small 2,4),(.small 3,3),(.small 5,2),(.small 7,1),(.small 157,1),(.small 307,1)]),1)]),1)])),
   (117,(.node 152148322109280097 5 [(.small 2,5),(.small 3,3),(.small 17,1),((.node 1082579 2 [(.small 2,1),(.small 7,1),(.small 53,1),((.node 1459 3 [(.small 2,1),(.small 3,6)]),1)]),1),((.node 9568523 2 [(.small 2,1),(.small 31,1),(.small 157,1),(.small 983,1)]),1)])),
   (89,(.node 580523400233296577 3 [(.small 2,6),(.small 7,1),(.small 19,1),(.small 89,1),((.node 17189 2 [(.small 2,2),((.node 4297 5 [(.small 2,3),(.small 3,1),(.small 179,1)]),1)]),1),((.node 44580763 3 [(.small 2,1),(.small 3,2),(.small 23,1),(.small 257,1),(.small 419,1)]),1)])),
   (106,(.node 286219518872439617 3 [(.small 2,6),(.small 137,1),(.small 211,1),((.node 2909 2 [(.small 2,2),(.small 727,1)]),1),((.node 7019 2 [(.small 2,1),(.small 11,2),(.small 29,1)]),1),((.node 7577 3 [(.small 2,3),(.small 947,1)]),1)])),
   (123,(.node 169422883779527137 23 [(.small 2,5),(.small 3,3),(.small 11,1),(.small 17,1),(.small 547,1),((.node 2711 7 [(.small 2,1),(.small 5,1),(.small 271,1)]),1),((.node 707131 15 [(.small 2,1),(.small 3,6),(.small 5,1),(.small 97,1)]),1)])),
   (59,(.node 2772259996845489377 3 [(.small 2,5),(.small 19,1),((.node 4559638152706397 2 [(.small 2,2),(.small 59,1),(.small 151,1),(.small 811,1),((.node 157768601 3 [(.small 2,3),(.small 5,2),(.small 11,1),((.node 71713 5 [(.small 2,5),(.small 3,3),(.small 83,1)]),1)]),1)]),1)])),
   (124,(.node 195248734241417057 3 [(.small 2,5),((.node 221603 2 [(.small 2,1),(.small 179,1),(.small 619,1)]),1),((.node 27533575561 23 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 29,1),(.small 151,2),(.small 347,1)]),1)])),
   (17,(.node 14309137166587501697 3 [(.small 2,7),(.small 181,1),((.node 129853 5 [(.small 2,2),(.small 3,2),((.node 3607 5 [(.small 2,1),(.small 3,1),(.small 601,1)]),1)]),1),((.node 4756340249 3 [(.small 2,3),(.small 11,1),(.small 283,1),(.small 331,1),(.small 577,1)]),1)])),
   (25,(.node 11763130997662363841 3 [(.small 2,6),(.small 5,1),(.small 19,1),(.small 79,1),(.small 281,1),((.node 4759 3 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 61,1)]),1),((.node 18313453 5 [(.small 2,2),(.small 3,5),(.small 83,1),(.small 227,1)]),1)])),
   (100,(.node 675416609183179841 6 [(.small 2,6),(.small 5,1),(.small 97,1),((.node 43613 2 [(.small 2,2),((.node 10903 3 [(.small 2,1),(.small 3,1),(.small 23,1),(.small 79,1)]),1)]),1),((.node 498923617 7 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 311,1),(.small 983,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked6 : checkRows 125 rows6 = true := by decide +kernel

private def rows7 : List (ℕ × Cert) :=
  [(129,(.node 241999186020254977 5 [(.small 2,8),(.small 3,1),(.small 31,1),(.small 197,1),((.node 65269 2 [(.small 2,2),(.small 3,2),(.small 7,2),(.small 37,1)]),1),((.node 790529 6 [(.small 2,12),(.small 193,1)]),1)])),
   (23,(.node 15258789140810985281 6 [(.small 2,6),(.small 5,1),(.small 7,2),(.small 43,1),((.node 11383 5 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 271,1)]),1),((.node 1988148509 2 [(.small 2,2),(.small 53,1),((.node 9378059 2 [(.small 2,1),(.small 19,2),(.small 31,1),(.small 419,1)]),1)]),1)])),
   (84,(.node 1773676044563298817 10 [(.small 2,9),(.small 3,1),(.small 67,1),(.small 653,1),((.node 26393385481 29 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 7,2),(.small 11,1),(.small 389,1),((.node 1049 3 [(.small 2,3),(.small 131,1)]),1)]),1)])),
   (52,(.node 6568461815441422081 7 [(.small 2,8),(.small 3,1),(.small 5,1),(.small 29,1),(.small 139,1),(.small 839,1),((.node 505775393 3 [(.small 2,5),((.node 15805481 3 [(.small 2,3),(.small 5,1),((.node 395137 5 [(.small 2,7),(.small 3,2),(.small 7,3)]),1)]),1)]),1)])),
   (25,(.node 17324860118288724161 3 [(.small 2,6),(.small 5,1),(.small 43,1),(.small 101,1),(.small 283,1),((.node 28643 2 [(.small 2,1),((.node 14321 3 [(.small 2,4),(.small 5,1),(.small 179,1)]),1)]),1),((.node 1537889 3 [(.small 2,5),(.small 11,1),(.small 17,1),(.small 257,1)]),1)])),
   (110,(.node 752522587911838561 14 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 29,1),(.small 599,1),(.small 769,1),((.node 2137 10 [(.small 2,3),(.small 3,1),(.small 89,1)]),1),((.node 54919 3 [(.small 2,1),(.small 3,5),(.small 113,1)]),1)])),
   (116,(.node 637751265880947137 3 [(.small 2,6),((.node 9964863529389799 3 [(.small 2,1),(.small 3,1),(.small 23,2),(.small 29,1),(.small 37,1),(.small 163,1),(.small 859,1),((.node 20897 3 [(.small 2,5),(.small 653,1)]),1)]),1)])),
   (106,(.node 1069898769634022177 3 [(.small 2,5),(.small 523,1),((.node 16607 5 [(.small 2,1),(.small 19,2),(.small 23,1)]),1),((.node 26981 3 [(.small 2,2),(.small 5,1),(.small 19,1),(.small 71,1)]),1),((.node 142673 3 [(.small 2,4),(.small 37,1),(.small 241,1)]),1)])),
   (13,(.node 31769070072541892897 5 [(.small 2,5),(.small 13,1),(.small 31,1),(.small 181,1),(.small 191,1),((.node 71258641081 7 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 11,1),(.small 29,1),((.node 1861511 7 [(.small 2,1),(.small 5,1),(.small 7,2),(.small 29,1),(.small 131,1)]),1)]),1)])),
   (1,(.node 47330370277129322497 31 [(.small 2,40),(.small 3,16)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked7 : checkRows 135 rows7 = true := by decide +kernel

private def rows8 : List (ℕ × Cert) :=
  [(1,(.node 50024641296100000001 3 [(.small 2,8),(.small 5,8),(.small 29,8)])),
   (38,(.node 17878107695605029121 11 [(.small 2,8),(.small 3,1),(.small 5,1),(.small 17,2),((.node 19661 2 [(.small 2,2),(.small 5,1),(.small 983,1)]),1),((.node 819382867 2 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 23,1),(.small 47,1),(.small 61,1),(.small 109,1)]),1)])),
   (8,(.node 46031504945778747137 3 [(.small 2,8),(.small 7,1),(.small 31,1),((.node 828620120711743 5 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 31,1),(.small 293,1),((.node 800241941 2 [(.small 2,2),(.small 5,1),((.node 40012097 3 [(.small 2,6),(.small 37,1),(.small 61,1),(.small 277,1)]),1)]),1)]),1)])),
   (119,(.node 1047980587731366977 3 [(.small 2,6),(.small 17,1),((.node 2477 2 [(.small 2,2),(.small 619,1)]),1),((.node 388864534501 2 [(.small 2,2),(.small 3,2),(.small 5,3),(.small 13,1),(.small 47,1),(.small 233,1),(.small 607,1)]),1)])),
   (58,(.node 11379972901643076737 3 [(.small 2,7),(.small 311,1),((.node 172351 3 [(.small 2,1),(.small 3,2),(.small 5,2),(.small 383,1)]),1),((.node 1658658817 5 [(.small 2,13),(.small 3,3),((.node 7499 2 [(.small 2,1),(.small 23,1),(.small 163,1)]),1)]),1)])),
   (107,(.node 2023564861958821217 3 [(.small 2,5),(.small 7,1),(.small 191,1),((.node 47297234058499 3 [(.small 2,1),(.small 3,6),(.small 19,1),((.node 21407 5 [(.small 2,1),(.small 7,1),(.small 11,1),(.small 139,1)]),1),((.node 79757 2 [(.small 2,2),(.small 127,1),(.small 157,1)]),1)]),1)])),
   (47,(.node 18446767884996213377 3 [(.small 2,7),(.small 37,1),((.node 34147 3 [(.small 2,1),(.small 3,2),(.small 7,1),(.small 271,1)]),1),((.node 215503 5 [(.small 2,1),(.small 3,1),(.small 7,2),(.small 733,1)]),1),((.node 529301 2 [(.small 2,2),(.small 5,2),(.small 67,1),(.small 79,1)]),1)])),
   (142,(.node 663624318317035937 3 [(.small 2,5),(.small 7,1),((.node 3443207 5 [(.small 2,1),(.small 13,2),(.small 61,1),(.small 167,1)]),1),((.node 860421277 14 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 13,1),(.small 397,1),(.small 421,1)]),1)])),
   (1,(.node 76872571987558646017 5 [(.small 2,8),(.small 3,16),(.small 17,8)])),
   (67,(.node 11763536912752029857 5 [(.small 2,5),(.small 11,1),(.small 359,1),((.node 93089523556217 3 [(.small 2,3),(.small 11,1),(.small 29,1),(.small 457,1),(.small 733,1),((.node 108893 3 [(.small 2,2),(.small 7,1),((.node 3889 11 [(.small 2,4),(.small 3,5)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked8 : checkRows 145 rows8 = true := by decide +kernel

private def rows9 : List (ℕ × Cert) :=
  [(147,(.node 741341317282826017 10 [(.small 2,5),(.small 3,1),(.small 89,1),(.small 659,1),((.node 16927 6 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 13,1),(.small 31,1)]),1),((.node 7778423 5 [(.small 2,1),(.small 89,2),(.small 491,1)]),1)])),
   (97,(.node 4746218771915993857 10 [(.small 2,8),(.small 3,1),(.small 11,1),(.small 19,1),(.small 97,1),((.node 251297 3 [(.small 2,5),((.node 7853 2 [(.small 2,2),(.small 13,1),(.small 151,1)]),1)]),1),((.node 1213057 5 [(.small 2,7),(.small 3,6),(.small 13,1)]),1)])),
   (76,(.node 10647033262571721857 3 [(.small 2,7),(.small 523,1),((.node 159043876412699 2 [(.small 2,1),(.small 379,1),(.small 601,1),((.node 349118831 17 [(.small 2,1),(.small 5,1),((.node 34911883 3 [(.small 2,1),(.small 3,2),(.small 29,1),(.small 47,1),((.node 1423 3 [(.small 2,1),(.small 3,2),(.small 79,1)]),1)]),1)]),1)]),1)])),
   (65,(.node 16263455860425146881 11 [(.small 2,9),(.small 3,1),(.small 5,1),(.small 13,1),(.small 71,1),(.small 241,1),(.small 367,1),((.node 4999 3 [(.small 2,1),(.small 3,1),(.small 7,2),(.small 17,1)]),1),((.node 5189 2 [(.small 2,2),((.node 1297 10 [(.small 2,4),(.small 3,4)]),1)]),1)])),
   (102,(.node 4928463699340936897 10 [(.small 2,6),(.small 3,3),(.small 17,1),(.small 73,1),(.small 491,1),((.node 1439 7 [(.small 2,1),(.small 719,1)]),1),((.node 3252773 2 [(.small 2,2),(.small 89,1),((.node 9137 3 [(.small 2,4),(.small 571,1)]),1)]),1)])),
   (34,(.node 46031506731555874817 6 [(.small 2,11),(.small 7,1),(.small 17,1),((.node 46807 3 [(.small 2,1),(.small 3,1),(.small 29,1),(.small 269,1)]),1),((.node 4035222349 6 [(.small 2,2),(.small 3,1),(.small 103,1),((.node 3264743 5 [(.small 2,1),(.small 13,3),(.small 743,1)]),1)]),1)])),
   (111,(.node 4103296448496130177 5 [(.small 2,7),(.small 3,1),(.small 31,1),((.node 344698962407269 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 29,1),(.small 139,1),(.small 443,1),((.node 2297969 3 [(.small 2,4),(.small 31,1),(.small 41,1),(.small 113,1)]),1)]),1)])),
   (124,(.node 2720105099478854977 10 [(.small 2,6),(.small 3,1),(.small 7,2),(.small 43,1),((.node 6723879477829 6 [(.small 2,2),(.small 3,1),((.node 560323289819 2 [(.small 2,1),(.small 23,1),(.small 443,1),((.node 2273 3 [(.small 2,5),(.small 71,1)]),1),((.node 12097 5 [(.small 2,6),(.small 3,3),(.small 7,1)]),1)]),1)]),1)])),
   (13,(.node 94501169811602649377 3 [(.small 2,5),(.small 263,1),((.node 23692519 3 [(.small 2,1),(.small 3,2),((.node 1316251 2 [(.small 2,1),(.small 3,4),(.small 5,4),(.small 13,1)]),1)]),1),((.node 473936569 11 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 97,1),(.small 127,1),(.small 229,1)]),1)])),
   (104,(.node 6582094046216943361 33 [(.small 2,8),(.small 3,1),(.small 5,1),(.small 23,1),(.small 409,1),((.node 182213988647 5 [(.small 2,1),(.small 251,1),((.node 362976073 5 [(.small 2,3),(.small 3,1),(.small 43,1),(.small 547,1),(.small 643,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked9 : checkRows 155 rows9 = true := by decide +kernel

private def rows10 : List (ℕ × Cert) :=
  [(11,(.node 109951162777814358881 12 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 53,1),(.small 199,1),(.small 997,1),((.node 57901 2 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 193,1)]),1),((.node 102607 5 [(.small 2,1),(.small 3,1),(.small 7,2),(.small 349,1)]),1)])),
   (119,(.node 4438770473841349697 3 [(.small 2,6),(.small 79,1),((.node 1066561 13 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 11,1),(.small 101,1)]),1),((.node 823132831 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 13,1),(.small 101,1),((.node 20897 3 [(.small 2,5),(.small 653,1)]),1)]),1)])),
   (64,(.node 29090991880000902017 3 [(.small 2,7),(.small 11,1),((.node 20661215823864277 11 [(.small 2,2),(.small 3,1),(.small 59,1),(.small 877,1),((.node 62549 2 [(.small 2,2),(.small 19,1),(.small 823,1)]),1),((.node 531989 2 [(.small 2,2),(.small 179,1),(.small 743,1)]),1)]),1)])),
   (152,(.node 1656999192276364481 3 [(.small 2,6),(.small 5,1),(.small 67,1),(.small 149,1),((.node 2111 7 [(.small 2,1),(.small 5,1),(.small 211,1)]),1),((.node 245710103 5 [(.small 2,1),(.small 11,2),(.small 59,1),((.node 17209 14 [(.small 2,3),(.small 3,2),(.small 239,1)]),1)]),1)])),
   (8,(.node 144086718355769801057 3 [(.small 2,5),((.node 830774089 7 [(.small 2,3),(.small 3,2),(.small 17,1),(.small 19,1),(.small 139,1),(.small 257,1)]),1),((.node 5419896947 2 [(.small 2,1),(.small 19,1),(.small 101,1),(.small 227,1),((.node 6221 3 [(.small 2,2),(.small 5,1),(.small 311,1)]),1)]),1)])),
   (97,(.node 12571567898184184577 3 [(.small 2,8),(.small 79,1),(.small 97,1),((.node 6408415385917 2 [(.small 2,2),(.small 3,1),((.node 534034615493 2 [(.small 2,2),(.small 7,1),((.node 26449 7 [(.small 2,4),(.small 3,1),(.small 19,1),(.small 29,1)]),1),((.node 721111 6 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 13,1),(.small 43,2)]),1)]),1)]),1)])),
   (156,(.node 1846064838075066337 10 [(.small 2,5),(.small 3,1),(.small 7,3),(.small 13,1),(.small 83,1),((.node 51958924453 2 [(.small 2,2),(.small 3,2),((.node 1443303457 11 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 31,1),(.small 79,1),(.small 877,1)]),1)]),1)])),
   (163,(.node 1702157885012910497 3 [(.small 2,5),(.small 293,1),((.node 181544143026121 13 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 7,1),(.small 83,1),(.small 389,1),((.node 6693839 11 [(.small 2,1),(.small 29,1),(.small 131,1),(.small 881,1)]),1)]),1)])),
   (170,(.node 1660930245221950081 26 [(.small 2,7),(.small 3,2),(.small 5,1),(.small 7,1),(.small 31,1),((.node 25703 5 [(.small 2,1),(.small 71,1),(.small 181,1)]),1),((.node 51699383 5 [(.small 2,1),(.small 7,1),(.small 31,1),(.small 139,1),(.small 857,1)]),1)])),
   (108,(.node 11398354140664177537 5 [(.small 2,7),(.small 3,1),(.small 59,1),(.small 199,1),(.small 461,1),((.node 5484094229 2 [(.small 2,2),(.small 53,1),(.small 193,1),((.node 134033 3 [(.small 2,4),((.node 8377 5 [(.small 2,3),(.small 3,1),(.small 349,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked10 : checkRows 165 rows10 = true := by decide +kernel

private def rows11 : List (ℕ × Cert) :=
  [(133,(.node 5198867223929211617 3 [(.small 2,5),(.small 7,1),(.small 23,1),((.node 1009096899054583 10 [(.small 2,1),(.small 3,1),(.small 13,1),((.node 1721 3 [(.small 2,3),(.small 5,1),(.small 43,1)]),1),((.node 7517222389 2 [(.small 2,2),(.small 3,3),(.small 13,1),(.small 23,1),(.small 271,1),(.small 859,1)]),1)]),1)])),
   (153,(.node 2860283484326400961 7 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 17,1),(.small 127,1),(.small 149,1),((.node 12757 2 [(.small 2,2),(.small 3,1),((.node 1063 3 [(.small 2,1),(.small 3,2),(.small 59,1)]),1)]),1),((.node 726023 5 [(.small 2,1),(.small 11,1),(.small 61,1),(.small 541,1)]),1)])),
   (98,(.node 19039655629826918657 3 [(.small 2,8),(.small 67,1),(.small 71,1),((.node 15634571117093 2 [(.small 2,2),((.node 3908642779273 13 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 11,1),(.small 283,1),((.node 7473733 5 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 193,1),(.small 461,1)]),1)]),1)]),1)])),
   (38,(.node 107232265654375995137 3 [(.small 2,8),(.small 59,1),(.small 691,1),((.node 1447 3 [(.small 2,1),(.small 3,1),(.small 241,1)]),1),((.node 12097 5 [(.small 2,6),(.small 3,3),(.small 7,1)]),1),((.node 586961 6 [(.small 2,4),(.small 5,1),(.small 11,1),(.small 23,1),(.small 29,1)]),1)])),
   (133,(.node 6903523995042786017 3 [(.small 2,5),(.small 367,1),((.node 17209 14 [(.small 2,3),(.small 3,2),(.small 239,1)]),1),((.node 29473 5 [(.small 2,5),(.small 3,1),(.small 307,1)]),1),((.node 1158977 3 [(.small 2,6),(.small 7,1),(.small 13,1),(.small 199,1)]),1)])),
   (44,(.node 101970408137470077857 3 [(.small 2,5),(.small 7,2),(.small 359,2),((.node 14321 3 [(.small 2,4),(.small 5,1),(.small 179,1)]),1),((.node 35234317 2 [(.small 2,2),(.small 3,2),(.small 13,1),(.small 79,1),(.small 953,1)]),1)])),
   (19,(.node 196095460725555501857 3 [(.small 2,5),((.node 6127983147673609433 3 [(.small 2,3),(.small 7,1),(.small 23,1),(.small 41,1),(.small 941,1),((.node 2753 3 [(.small 2,6),(.small 43,1)]),1),((.node 44794223 10 [(.small 2,1),(.small 11,1),(.small 41,1),(.small 53,1),(.small 937,1)]),1)]),1)])),
   (136,(.node 7679855438271291617 3 [(.small 2,5),(.small 11,1),(.small 17,1),((.node 1283398301850149 2 [(.small 2,2),(.small 11,1),(.small 397,1),((.node 42829 2 [(.small 2,2),(.small 3,1),(.small 43,1),(.small 83,1)]),1),((.node 1715459 2 [(.small 2,1),(.small 887,1),(.small 967,1)]),1)]),1)])),
   (24,(.node 191581231490641728577 11 [(.small 2,6),(.small 3,2),(.small 349,1),(.small 541,1),((.node 1761601961089 7 [(.small 2,7),(.small 3,2),((.node 21101 2 [(.small 2,2),(.small 5,2),(.small 211,1)]),1),((.node 72469 6 [(.small 2,2),(.small 3,3),(.small 11,1),(.small 61,1)]),1)]),1)])),
   (106,(.node 22905948771286323137 3 [(.small 2,6),(.small 229,1),(.small 257,1),((.node 6081345888083 2 [(.small 2,1),(.small 97,1),((.node 31347143753 3 [(.small 2,3),(.small 79,1),(.small 157,1),(.small 431,1),(.small 733,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked11 : checkRows 175 rows11 = true := by decide +kernel

private def rows12 : List (ℕ × Cert) :=
  [(17,(.node 246618752294194978177 11 [(.small 2,7),(.small 3,2),(.small 19,1),((.node 515857 5 [(.small 2,4),(.small 3,1),(.small 11,1),(.small 977,1)]),1),((.node 21841913761 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 29,2),(.small 61,1),(.small 887,1)]),1)])),
   (171,(.node 3503199866219723617 7 [(.small 2,5),(.small 3,1),(.small 181,1),(.small 941,1),((.node 1427 2 [(.small 2,1),(.small 23,1),(.small 31,1)]),1),((.node 150141763 3 [(.small 2,1),(.small 3,4),(.small 19,1),((.node 48779 2 [(.small 2,1),(.small 29,3)]),1)]),1)])),
   (17,(.node 269813833962486480257 5 [(.small 2,7),(.small 17,1),(.small 709,1),((.node 174887627796559 3 [(.small 2,1),(.small 3,2),((.node 98689 7 [(.small 2,7),(.small 3,1),(.small 257,1)]),1),((.node 98450479 3 [(.small 2,1),(.small 3,5),(.small 7,1),(.small 43,1),(.small 673,1)]),1)]),1)])),
   (140,(.node 10101329807396946721 13 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 7,1),(.small 173,1),(.small 409,1),((.node 42488349661 6 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 71,1),(.small 107,1),((.node 10357 2 [(.small 2,2),(.small 3,1),(.small 863,1)]),1)]),1)])),
   (1,(.node 416806419029812551937 5 [(.small 2,8),(.small 3,24),(.small 7,8)])),
   (169,(.node 4745667679982134337 3 [(.small 2,6),((.node 22283 2 [(.small 2,1),(.small 13,1),(.small 857,1)]),1),((.node 3327696338003 2 [(.small 2,1),((.node 91573 5 [(.small 2,2),(.small 3,1),(.small 13,1),(.small 587,1)]),1),((.node 18169637 2 [(.small 2,2),(.small 47,1),(.small 127,1),(.small 761,1)]),1)]),1)])),
   (165,(.node 5650338729227282401 7 [(.small 2,5),(.small 3,1),(.small 5,2),(.small 811,1),((.node 2902968931991 13 [(.small 2,1),(.small 5,1),(.small 499,1),((.node 2351 13 [(.small 2,1),(.small 5,2),(.small 47,1)]),1),((.node 247451 2 [(.small 2,1),(.small 5,2),(.small 7,2),(.small 101,1)]),1)]),1)])),
   (116,(.node 27449677331501103137 3 [(.small 2,5),((.node 3027839 11 [(.small 2,1),(.small 11,1),(.small 229,1),(.small 601,1)]),1),((.node 283305161407 3 [(.small 2,1),(.small 3,1),(.small 73,1),(.small 653,1),((.node 990529 17 [(.small 2,6),(.small 3,1),(.small 7,1),(.small 11,1),(.small 67,1)]),1)]),1)])),
   (187,(.node 4055315559180183521 3 [(.small 2,5),(.small 5,1),(.small 17,1),(.small 467,1),((.node 3192558539473 5 [(.small 2,4),(.small 3,2),(.small 71,1),(.small 107,1),((.node 2918329 11 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 29,1),(.small 599,1)]),1)]),1)])),
   (129,(.node 20959392739621340161 19 [(.small 2,10),(.small 3,2),(.small 5,1),(.small 13,1),(.small 97,2),((.node 3718599481 31 [(.small 2,3),(.small 3,2),(.small 5,1),(.small 113,1),((.node 91411 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 11,1),(.small 277,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked12 : checkRows 185 rows12 = true := by decide +kernel

private def rows13 : List (ℕ × Cert) :=
  [(53,(.node 170346714210584450657 3 [(.small 2,5),(.small 13,1),(.small 23,1),(.small 173,1),(.small 227,1),((.node 1373 2 [(.small 2,2),(.small 7,3)]),1),((.node 2381 3 [(.small 2,2),(.small 5,1),(.small 7,1),(.small 17,1)]),1),((.node 138679 3 [(.small 2,1),(.small 3,1),(.small 29,1),(.small 797,1)]),1)])),
   (1,(.node 557556054479199010817 3 [(.small 2,24),(.small 7,16)])),
   (42,(.node 241100249911539096577 5 [(.small 2,10),(.small 3,1),(.small 61,1),(.small 79,2),(.small 353,1),(.small 823,1),((.node 709607 5 [(.small 2,1),(.small 47,1),((.node 7549 2 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 37,1)]),1)]),1)])),
   (198,(.node 4821600609288593857 5 [(.small 2,6),(.small 3,2),(.small 11,1),(.small 131,1),(.small 199,1),((.node 7691 2 [(.small 2,1),(.small 5,1),(.small 769,1)]),1),((.node 3795499 2 [(.small 2,1),(.small 3,4),(.small 7,1),((.node 3347 2 [(.small 2,1),(.small 7,1),(.small 239,1)]),1)]),1)])),
   (170,(.node 8260397393020027361 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 17,1),(.small 173,1),(.small 587,1),((.node 22651 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 151,1)]),1),((.node 188609 6 [(.small 2,6),(.small 7,1),(.small 421,1)]),1)])),
   (141,(.node 21038932309387813921 31 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 11,1),(.small 67,1),(.small 929,1),((.node 21339193541 3 [(.small 2,2),(.small 5,1),(.small 7,1),(.small 29,1),((.node 5255959 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 227,2)]),1)]),1)])),
   (153,(.node 15559072546826400961 11 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 101,2),(.small 131,1),(.small 509,1),((.node 2909 2 [(.small 2,2),(.small 727,1)]),1),((.node 8191 17 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 7,1),(.small 13,1)]),1)])),
   (194,(.node 5935180478550654497 3 [(.small 2,5),(.small 11,3),((.node 1433 3 [(.small 2,3),(.small 179,1)]),1),((.node 97243303811 2 [(.small 2,1),(.small 5,1),(.small 59,1),(.small 83,1),(.small 653,1),((.node 3041 3 [(.small 2,5),(.small 5,1),(.small 19,1)]),1)]),1)])),
   (129,(.node 35751225088212362497 5 [(.small 2,8),(.small 3,2),(.small 887,1),((.node 17493827258027 2 [(.small 2,1),(.small 7,1),(.small 113,1),(.small 997,1),((.node 11091319 6 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 181,1),((.node 1459 3 [(.small 2,1),(.small 3,6)]),1)]),1)]),1)])),
   (103,(.node 76885239688372522177 10 [(.small 2,6),(.small 3,1),(.small 7,1),(.small 11,1),(.small 17,1),(.small 149,1),(.small 179,1),(.small 571,1),((.node 20087537 3 [(.small 2,4),(.small 7,1),(.small 43,2),(.small 97,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked13 : checkRows 195 rows13 = true := by decide +kernel

private def rows14 : List (ℕ × Cert) :=
  [(203,(.node 6387357790721486177 3 [(.small 2,5),(.small 13,1),(.small 37,1),(.small 479,1),(.small 677,1),((.node 1279681841 3 [(.small 2,4),(.small 5,1),(.small 29,1),((.node 551587 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 23,1),(.small 571,1)]),1)]),1)])),
   (183,(.node 9088890208675160641 22 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 19,1),(.small 23,1),((.node 21664974753707 2 [(.small 2,1),(.small 263,1),(.small 659,1),((.node 62501009 3 [(.small 2,4),(.small 79,1),(.small 197,1),(.small 251,1)]),1)]),1)])),
   (196,(.node 7469138000726436577 5 [(.small 2,5),(.small 3,1),(.small 97,1),(.small 823,1),((.node 974602859051 6 [(.small 2,1),(.small 5,2),(.small 23,3),(.small 61,1),((.node 26263 3 [(.small 2,1),(.small 3,2),((.node 1459 3 [(.small 2,1),(.small 3,6)]),1)]),1)]),1)])),
   (94,(.node 118479311947333748897 3 [(.small 2,5),(.small 17,1),(.small 19,1),(.small 97,1),((.node 250043 2 [(.small 2,1),(.small 13,1),(.small 59,1),(.small 163,1)]),1),((.node 472610741 2 [(.small 2,2),(.small 5,1),(.small 7,1),(.small 613,1),((.node 5507 2 [(.small 2,1),((.node 2753 3 [(.small 2,6),(.small 43,1)]),1)]),1)]),1)])),
   (130,(.node 48742764947766868481 6 [(.small 2,9),(.small 5,1),(.small 499,1),((.node 1279337 3 [(.small 2,3),(.small 43,1),((.node 3719 7 [(.small 2,1),(.small 11,1),(.small 13,2)]),1)]),1),((.node 29825291 6 [(.small 2,1),(.small 5,1),(.small 11,2),(.small 157,2)]),1)])),
   (177,(.node 13527084965711757697 5 [(.small 2,7),(.small 3,5),(.small 43,1),((.node 10113920116243 2 [(.small 2,1),(.small 3,1),(.small 17,2),(.small 71,1),((.node 82150853 2 [(.small 2,2),(.small 7,2),(.small 29,1),(.small 97,1),(.small 149,1)]),1)]),1)])),
   (203,(.node 8371408375283985761 3 [(.small 2,5),(.small 5,1),(.small 29,1),(.small 433,1),(.small 919,1),((.node 31817 3 [(.small 2,3),(.small 41,1),(.small 97,1)]),1),((.node 142501 11 [(.small 2,2),(.small 3,1),(.small 5,4),(.small 19,1)]),1)])),
   (19,(.node 738258181568083917857 3 [(.small 2,5),(.small 61,1),(.small 109,1),(.small 233,1),((.node 8087 5 [(.small 2,1),(.small 13,1),(.small 311,1)]),1),((.node 1841444327 5 [(.small 2,1),(.small 439,1),((.node 2097317 2 [(.small 2,2),(.small 13,1),(.small 53,1),(.small 761,1)]),1)]),1)])),
   (1,(.node 1084617963136880107777 5 [(.small 2,8),(.small 3,8),(.small 71,8)])),
   (133,(.node 59027533355196983777 3 [(.small 2,5),((.node 63577 5 [(.small 2,3),(.small 3,2),(.small 883,1)]),1),((.node 29013800861159 7 [(.small 2,1),(.small 107,1),((.node 27617 3 [(.small 2,5),(.small 863,1)]),1),((.node 4909241 6 [(.small 2,3),(.small 5,1),(.small 7,1),(.small 89,1),(.small 197,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked14 : checkRows 205 rows14 = true := by decide +kernel

private def rows15 : List (ℕ × Cert) :=
  [(148,(.node 41372770245544988897 3 [(.small 2,5),(.small 79,1),(.small 137,1),(.small 157,1),(.small 409,1),((.node 1860347197 5 [(.small 2,2),(.small 3,3),(.small 17,1),(.small 173,1),((.node 5857 7 [(.small 2,5),(.small 3,1),(.small 61,1)]),1)]),1)])),
   (141,(.node 53008394434158306337 5 [(.small 2,5),(.small 3,1),(.small 61,1),(.small 173,1),((.node 52323583374947 2 [(.small 2,1),(.small 13,1),((.node 2012445514421 2 [(.small 2,2),(.small 5,1),(.small 11,1),(.small 71,1),(.small 113,1),((.node 1140157 2 [(.small 2,2),(.small 3,6),(.small 17,1),(.small 23,1)]),1)]),1)]),1)])),
   (1,(.node 1258687259015914045697 5 [(.small 2,8),(.small 7,8),(.small 31,8)])),
   (176,(.node 22454632153485106657 5 [(.small 2,5),(.small 3,1),(.small 463,1),((.node 505188808348747 2 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 131,1),((.node 6857 3 [(.small 2,3),(.small 857,1)]),1),((.node 4933367 5 [(.small 2,1),(.small 17,1),(.small 41,1),((.node 3539 2 [(.small 2,1),(.small 29,1),(.small 61,1)]),1)]),1)]),1)])),
   (181,(.node 20783624855286581857 5 [(.small 2,5),(.small 3,2),(.small 173,1),(.small 281,1),(.small 743,1),((.node 35863 3 [(.small 2,1),(.small 3,1),(.small 43,1),(.small 139,1)]),1),((.node 55711 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 619,1)]),1)])),
   (59,(.node 453426651957404982497 3 [(.small 2,5),(.small 83,1),(.small 193,1),((.node 403607 5 [(.small 2,1),(.small 7,1),(.small 127,1),(.small 227,1)]),1),((.node 2191608491 2 [(.small 2,1),(.small 5,1),(.small 191,1),(.small 239,1),((.node 4801 7 [(.small 2,6),(.small 3,1),(.small 5,2)]),1)]),1)])),
   (1,(.node 1456726949598219510017 3 [(.small 2,8),(.small 13,8),(.small 17,8)])),
   (17,(.node 1126030494821622914177 3 [(.small 2,7),(.small 103,1),(.small 811,1),(.small 977,1),((.node 107792250637 5 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 61,1),(.small 709,1),((.node 29671 6 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 23,1),(.small 43,1)]),1)]),1)])),
   (182,(.node 25524038037632680001 3 [(.small 2,6),(.small 5,4),(.small 7,1),(.small 13,1),(.small 53,1),(.small 373,1),((.node 354701723 2 [(.small 2,1),(.small 23,1),((.node 7710907 2 [(.small 2,1),(.small 3,1),(.small 7,1),((.node 183593 3 [(.small 2,3),(.small 53,1),(.small 433,1)]),1)]),1)]),1)])),
   (218,(.node 13208626171571226817 5 [(.small 2,6),(.small 3,1),(.small 7,1),(.small 61,1),((.node 161112243505699 2 [(.small 2,1),(.small 3,2),(.small 59,1),(.small 431,1),(.small 919,1),((.node 383011 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 17,1),(.small 751,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked15 : checkRows 215 rows15 = true := by decide +kernel

private def rows16 : List (ℕ × Cert) :=
  [(46,(.node 723836031317862622561 29 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 59,1),(.small 79,1),((.node 3104501 2 [(.small 2,2),(.small 5,3),(.small 7,1),(.small 887,1)]),1),((.node 34738159 3 [(.small 2,1),(.small 3,1),(.small 7,2),(.small 13,1),(.small 61,1),(.small 149,1)]),1)])),
   (175,(.node 36554177630653912961 3 [(.small 2,7),(.small 5,1),(.small 37,1),(.small 739,1),((.node 89261 2 [(.small 2,2),(.small 5,1),((.node 4463 5 [(.small 2,1),(.small 23,1),(.small 97,1)]),1)]),1),((.node 23401793 3 [(.small 2,6),(.small 17,1),(.small 137,1),(.small 157,1)]),1)])),
   (142,(.node 92285476460985766337 3 [(.small 2,6),(.small 7,1),(.small 29,1),(.small 379,1),(.small 593,1),((.node 31605556639 6 [(.small 2,1),(.small 3,1),(.small 107,1),((.node 49229839 7 [(.small 2,1),(.small 3,2),(.small 7,1),(.small 71,1),((.node 5503 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 131,1)]),1)]),1)]),1)])),
   (169,(.node 47995786886312502337 10 [(.small 2,6),(.small 3,1),(.small 11,1),(.small 97,1),((.node 11801 3 [(.small 2,3),(.small 5,2),(.small 59,1)]),1),((.node 54751 6 [(.small 2,1),(.small 3,1),(.small 5,3),(.small 73,1)]),1),((.node 362599 6 [(.small 2,1),(.small 3,1),(.small 223,1),(.small 271,1)]),1)])),
   (229,(.node 15393920177020027361 3 [(.small 2,5),(.small 5,1),(.small 23,1),(.small 229,1),((.node 18266945340113 3 [(.small 2,4),(.small 7,1),(.small 523,1),(.small 823,1),((.node 378919 3 [(.small 2,1),(.small 3,4),((.node 2339 2 [(.small 2,1),(.small 7,1),(.small 167,1)]),1)]),1)]),1)])),
   (188,(.node 32413764819495298177 5 [(.small 2,7),(.small 3,3),(.small 7,1),(.small 19,2),(.small 37,1),((.node 50599 3 [(.small 2,1),(.small 3,3),(.small 937,1)]),1),((.node 1982471 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 127,1),(.small 223,1)]),1)])),
   (136,(.node 130849068710644767937 7 [(.small 2,6),(.small 3,3),(.small 17,2),(.small 199,1),(.small 229,1),((.node 5749637923 5 [(.small 2,1),(.small 3,2),(.small 7,1),((.node 45632047 5 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 23,1),(.small 53,1),(.small 367,1)]),1)]),1)])),
   (229,(.node 17185501207756808417 3 [(.small 2,5),(.small 7,1),(.small 107,1),((.node 2068753 5 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 47,1),(.small 131,1)]),1),((.node 346594579 2 [(.small 2,1),(.small 3,1),(.small 11,2),(.small 599,1),(.small 797,1)]),1)])),
   (169,(.node 62856784992960152897 3 [(.small 2,6),(.small 13,1),(.small 47,1),((.node 165233 3 [(.small 2,4),(.small 23,1),(.small 449,1)]),1),((.node 9728238103 3 [(.small 2,1),(.small 3,1),(.small 11,2),(.small 23,1),(.small 683,1),(.small 853,1)]),1)])),
   (136,(.node 151317756860520907297 5 [(.small 2,5),(.small 3,3),(.small 139,1),(.small 157,1),((.node 8025307824893 2 [(.small 2,2),(.small 17,2),(.small 127,1),(.small 239,1),(.small 439,1),(.small 521,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked16 : checkRows 225 rows16 = true := by decide +kernel

private def rows17 : List (ℕ × Cert) :=
  [(22,(.node 1651850457812716039937 3 [(.small 2,8),(.small 29,1),(.small 31,1),((.node 1879 6 [(.small 2,1),(.small 3,1),(.small 313,1)]),1),((.node 3819832248611 6 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 41,1),((.node 1330952003 2 [(.small 2,1),(.small 263,1),(.small 271,1),((.node 9337 5 [(.small 2,3),(.small 3,1),(.small 389,1)]),1)]),1)]),1)])),
   (150,(.node 118729505320448338081 7 [(.small 2,5),(.small 3,4),(.small 5,1),(.small 31,1),(.small 97,1),(.small 313,1),((.node 9733653703 3 [(.small 2,1),(.small 3,2),(.small 229,1),(.small 859,1),((.node 2749 6 [(.small 2,2),(.small 3,1),(.small 229,1)]),1)]),1)])),
   (103,(.node 366740202482894556097 7 [(.small 2,6),(.small 3,1),(.small 11,1),(.small 89,1),((.node 1178843 2 [(.small 2,1),(.small 7,2),(.small 23,1),(.small 523,1)]),1),((.node 1655078629 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 131,1),((.node 150407 5 [(.small 2,1),(.small 157,1),(.small 479,1)]),1)]),1)])),
   (221,(.node 24137083720577596577 3 [(.small 2,5),(.small 17,1),((.node 44369639192238229 6 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 31,1),(.small 41,1),(.small 59,1),(.small 97,1),(.small 773,1),((.node 19927 6 [(.small 2,1),(.small 3,5),(.small 41,1)]),1)]),1)])),
   (237,(.node 21716881746871419937 10 [(.small 2,5),(.small 3,5),(.small 257,1),(.small 409,1),(.small 863,1),((.node 2129 3 [(.small 2,4),(.small 7,1),(.small 19,1)]),1),((.node 14461 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 241,1)]),1)])),
   (90,(.node 546282742958077225921 11 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 29,1),(.small 227,1),(.small 701,1),((.node 96259 2 [(.small 2,1),(.small 3,1),(.small 61,1),(.small 263,1)]),1),((.node 1281041 3 [(.small 2,4),(.small 5,1),(.small 67,1),(.small 239,1)]),1)])),
   (85,(.node 629602517942848701281 3 [(.small 2,5),(.small 5,1),(.small 23,1),(.small 79,1),(.small 173,1),(.small 211,1),(.small 433,1),(.small 509,1),((.node 269189 2 [(.small 2,2),(.small 173,1),(.small 389,1)]),1)])),
   (224,(.node 27872433501297663457 23 [(.small 2,5),(.small 3,2),((.node 85313 3 [(.small 2,6),(.small 31,1),(.small 43,1)]),1),((.node 626533 2 [(.small 2,2),(.small 3,1),(.small 109,1),(.small 479,1)]),1),((.node 1810603 2 [(.small 2,1),(.small 3,2),(.small 17,1),(.small 61,1),(.small 97,1)]),1)])),
   (223,(.node 29711218812382177537 5 [(.small 2,8),(.small 3,1),(.small 47,1),(.small 347,1),(.small 839,1),((.node 2827287377 3 [(.small 2,4),(.small 103,1),(.small 743,1),((.node 2309 2 [(.small 2,2),(.small 577,1)]),1)]),1)])),
   (224,(.node 30658657298252603201 3 [(.small 2,6),(.small 5,2),(.small 7,1),(.small 239,1),((.node 11453473288349 12 [(.small 2,2),(.small 7,1),(.small 13,2),(.small 17,1),(.small 71,1),(.small 409,1),((.node 4903 3 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 43,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked17 : checkRows 235 rows17 = true := by decide +kernel

private def rows18 : List (ℕ × Cert) :=
  [(223,(.node 32727648956243405057 3 [(.small 2,8),((.node 127842378735325801 11 [(.small 2,3),(.small 3,1),(.small 5,2),(.small 7,1),(.small 13,1),(.small 17,1),(.small 499,1),(.small 587,1),((.node 470213 2 [(.small 2,2),(.small 19,1),(.small 23,1),(.small 269,1)]),1)]),1)])),
   (205,(.node 50449481694754713121 13 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 11,2),(.small 41,1),(.small 97,1),((.node 218411001407 7 [(.small 2,1),(.small 13,1),(.small 37,1),((.node 227038463 5 [(.small 2,1),(.small 7,2),(.small 61,1),(.small 163,1),(.small 233,1)]),1)]),1)])),
   (221,(.node 37459409718594207137 3 [(.small 2,5),(.small 13,1),(.small 17,1),(.small 359,1),((.node 41801 3 [(.small 2,3),(.small 5,2),(.small 11,1),(.small 19,1)]),1),((.node 352969807 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 131,1),((.node 64153 5 [(.small 2,3),(.small 3,6),(.small 11,1)]),1)]),1)])),
   (143,(.node 246793611411770103937 5 [(.small 2,7),(.small 3,2),(.small 521,1),((.node 411191104532833 5 [(.small 2,5),(.small 3,2),(.small 13,1),(.small 587,1),((.node 187098269 3 [(.small 2,2),(.small 7,3),(.small 31,1),(.small 53,1),(.small 83,1)]),1)]),1)])),
   (204,(.node 60355087704553690561 22 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 71,1),(.small 149,1),(.small 293,1),(.small 883,1),((.node 3347 2 [(.small 2,1),(.small 7,1),(.small 239,1)]),1),((.node 6863 5 [(.small 2,1),(.small 47,1),(.small 73,1)]),1)])),
   (178,(.node 119480982992208070817 3 [(.small 2,5),(.small 11,1),(.small 17,1),(.small 223,1),(.small 719,1),((.node 265483 2 [(.small 2,1),(.small 3,2),(.small 7,3),(.small 43,1)]),1),((.node 469069 6 [(.small 2,2),(.small 3,1),((.node 39089 3 [(.small 2,4),(.small 7,1),(.small 349,1)]),1)]),1)])),
   (204,(.node 66880124500856317537 7 [(.small 2,5),(.small 3,1),(.small 191,1),(.small 337,1),((.node 4001 3 [(.small 2,5),(.small 5,3)]),1),((.node 2705166623 5 [(.small 2,1),((.node 1352583311 14 [(.small 2,1),(.small 5,1),(.small 13,1),(.small 23,1),(.small 547,1),(.small 827,1)]),1)]),1)])),
   (233,(.node 38647200962030310977 3 [(.small 2,6),(.small 19,1),(.small 47,1),((.node 676217821984013 2 [(.small 2,2),(.small 7,1),(.small 11,1),(.small 17,2),(.small 149,1),((.node 6211 2 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 23,1)]),1),((.node 8209 7 [(.small 2,4),(.small 3,3),(.small 19,1)]),1)]),1)])),
   (41,(.node 2223757035340230558017 3 [(.small 2,6),(.small 307,1),((.node 113179816538081767 6 [(.small 2,1),(.small 3,2),(.small 11,4),(.small 67,1),((.node 6409895321 3 [(.small 2,3),(.small 5,1),(.small 389,1),((.node 411947 2 [(.small 2,1),(.small 281,1),(.small 733,1)]),1)]),1)]),1)])),
   (1,(.node 4435164151219413385217 3 [(.small 2,16),(.small 127,8)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked18 : checkRows 245 rows18 = true := by decide +kernel

private def rows19 : List (ℕ × Cert) :=
  [(1,(.node 4576794457040100000001 23 [(.small 2,8),(.small 3,8),(.small 5,8),(.small 17,8)])),
   (121,(.node 557602004209062582977 3 [(.small 2,6),((.node 13669 6 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 67,1)]),1),((.node 17519 13 [(.small 2,1),(.small 19,1),(.small 461,1)]),1),((.node 36382982369 3 [(.small 2,5),(.small 263,1),((.node 4323073 5 [(.small 2,8),(.small 3,1),(.small 13,1),(.small 433,1)]),1)]),1)])),
   (164,(.node 230909749485157606657 7 [(.small 2,8),(.small 3,1),(.small 13,1),(.small 23,2),((.node 11197 2 [(.small 2,2),(.small 3,2),(.small 311,1)]),1),((.node 3904634143 3 [(.small 2,1),(.small 3,2),((.node 216924119 11 [(.small 2,1),(.small 29,1),(.small 37,1),(.small 271,1),(.small 373,1)]),1)]),1)])),
   (214,(.node 75444785076628050817 7 [(.small 2,7),(.small 3,1),((.node 11646497 3 [(.small 2,5),(.small 17,1),(.small 79,1),(.small 271,1)]),1),((.node 16869518317 5 [(.small 2,2),(.small 3,2),(.small 7,2),(.small 73,1),(.small 269,1),(.small 487,1)]),1)])),
   (196,(.node 120651169595757709217 5 [(.small 2,5),(.small 7,1),(.small 11,1),(.small 17,1),(.small 97,1),((.node 56311 6 [(.small 2,1),(.small 3,1),(.small 5,1),((.node 1877 2 [(.small 2,2),(.small 7,1),(.small 67,1)]),1)]),1),((.node 527323271 13 [(.small 2,1),(.small 5,1),(.small 227,1),(.small 233,1),(.small 997,1)]),1)])),
   (200,(.node 115290195258772277761 7 [(.small 2,9),(.small 3,1),(.small 5,1),(.small 73,1),((.node 334363 5 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 19,1),(.small 419,1)]),1),((.node 615021193 5 [(.small 2,3),(.small 3,2),(.small 59,1),((.node 144779 2 [(.small 2,1),(.small 191,1),(.small 379,1)]),1)]),1)])),
   (255,(.node 44490154664164915201 7 [(.small 2,11),(.small 3,1),(.small 5,2),(.small 11,1),(.small 17,1),(.small 29,1),(.small 691,1),((.node 77295649 11 [(.small 2,5),(.small 3,1),(.small 19,1),(.small 31,1),((.node 1367 5 [(.small 2,1),(.small 683,1)]),1)]),1)])),
   (122,(.node 695778497978312228897 3 [(.small 2,5),(.small 13,1),(.small 29,1),((.node 57673947113586889 11 [(.small 2,3),(.small 3,1),(.small 7,2),(.small 263,1),((.node 45061 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 751,1)]),1),((.node 4138241 3 [(.small 2,8),(.small 5,1),(.small 53,1),(.small 61,1)]),1)]),1)])),
   (175,(.node 236569721001014769281 15 [(.small 2,7),(.small 5,1),(.small 11,1),(.small 37,1),((.node 37223 5 [(.small 2,1),(.small 37,1),(.small 503,1)]),1),((.node 24399077257 5 [(.small 2,3),(.small 3,4),((.node 37652897 3 [(.small 2,5),(.small 53,1),(.small 149,2)]),1)]),1)])),
   (72,(.node 1902522341433235158337 5 [(.small 2,6),(.small 3,1),(.small 7,1),(.small 29,1),(.small 311,1),((.node 26153 3 [(.small 2,3),(.small 7,1),(.small 467,1)]),1),((.node 6001372667 2 [(.small 2,1),(.small 617,1),((.node 4863349 2 [(.small 2,2),(.small 3,3),(.small 7,2),(.small 919,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked19 : checkRows 255 rows19 = true := by decide +kernel

private def rows20 : List (ℕ × Cert) :=
  [(251,(.node 53534161045414252001 6 [(.small 2,5),(.small 5,3),(.small 7,1),((.node 7809859 2 [(.small 2,1),(.small 3,4),(.small 7,1),(.small 71,1),(.small 97,1)]),1),((.node 244810351 7 [(.small 2,1),(.small 3,5),(.small 5,2),((.node 20149 2 [(.small 2,2),(.small 3,1),(.small 23,1),(.small 73,1)]),1)]),1)])),
   (45,(.node 3216315015750116140321 7 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 593,1),((.node 10949 2 [(.small 2,2),(.small 7,1),(.small 17,1),(.small 23,1)]),1),((.node 1032020185387 7 [(.small 2,1),(.small 3,1),(.small 211,1),(.small 271,1),(.small 433,1),((.node 6947 2 [(.small 2,1),(.small 23,1),(.small 151,1)]),1)]),1)])),
   (258,(.node 54292453891017273697 7 [(.small 2,5),(.small 3,1),(.small 53,1),(.small 71,1),(.small 509,1),((.node 158777 3 [(.small 2,3),(.small 89,1),(.small 223,1)]),1),((.node 1859639 11 [(.small 2,1),(.small 11,1),(.small 137,1),(.small 617,1)]),1)])),
   (230,(.node 86736549045741748001 3 [(.small 2,5),(.small 5,3),(.small 367,1),((.node 1733 2 [(.small 2,2),(.small 433,1)]),1),((.node 101221 6 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 7,1),(.small 241,1)]),1),((.node 336827 2 [(.small 2,1),(.small 7,3),(.small 491,1)]),1)])),
   (226,(.node 98925780690827317697 3 [(.small 2,6),(.small 7,1),(.small 197,1),(.small 199,1),((.node 159199 12 [(.small 2,1),(.small 3,1),(.small 13,2),(.small 157,1)]),1),((.node 35381141 3 [(.small 2,2),(.small 5,1),(.small 179,1),((.node 9883 2 [(.small 2,1),(.small 3,4),(.small 61,1)]),1)]),1)])),
   (1,(.node 7230196133913600000001 11 [(.small 2,16),(.small 3,24),(.small 5,8)])),
   (1,(.node 7447221863686192988417 5 [(.small 2,8),(.small 271,8)])),
   (18,(.node 5949561000802285309057 5 [(.small 2,7),(.small 3,1),(.small 17,1),(.small 151,1),(.small 311,1),((.node 43049 3 [(.small 2,3),((.node 5381 3 [(.small 2,2),(.small 5,1),(.small 269,1)]),1)]),1),((.node 450821243 2 [(.small 2,1),(.small 59,1),(.small 79,1),(.small 137,1),(.small 353,1)]),1)])),
   (241,(.node 88252416826120004737 5 [(.small 2,7),(.small 3,1),(.small 37,1),((.node 3299 2 [(.small 2,1),(.small 17,1),(.small 97,1)]),1),((.node 26561 3 [(.small 2,6),(.small 5,1),(.small 83,1)]),1),((.node 70887053 2 [(.small 2,2),(.small 101,1),((.node 175463 5 [(.small 2,1),(.small 7,1),(.small 83,1),(.small 151,1)]),1)]),1)])),
   (200,(.node 222651573675539927201 3 [(.small 2,5),(.small 5,2),((.node 7349 2 [(.small 2,2),(.small 11,1),(.small 167,1)]),1),((.node 43969 11 [(.small 2,6),(.small 3,1),(.small 229,1)]),1),((.node 861312889 7 [(.small 2,3),(.small 3,2),(.small 17,1),(.small 751,1),(.small 937,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked20 : checkRows 265 rows20 = true := by decide +kernel

private def rows21 : List (ℕ × Cert) :=
  [(197,(.node 248887205411168208097 5 [(.small 2,5),(.small 3,2),(.small 479,1),(.small 607,1),(.small 617,1),((.node 7213 5 [(.small 2,2),(.small 3,1),(.small 601,1)]),1),((.node 667859 2 [(.small 2,1),((.node 333929 3 [(.small 2,3),(.small 7,1),(.small 67,1),(.small 89,1)]),1)]),1)])),
   (193,(.node 284036113698518976001 41 [(.small 2,9),(.small 3,1),(.small 5,3),((.node 11777 3 [(.small 2,9),(.small 23,1)]),1),((.node 39239 7 [(.small 2,1),(.small 23,1),(.small 853,1)]),1),((.node 3201251 2 [(.small 2,1),(.small 5,4),(.small 13,1),(.small 197,1)]),1)])),
   (166,(.node 524897053511092286177 3 [(.small 2,5),(.small 983,1),((.node 16686706940205121 31 [(.small 2,6),(.small 3,3),(.small 5,1),(.small 7,1),(.small 13,1),(.small 29,1),(.small 193,1),(.small 607,1),((.node 6247 5 [(.small 2,1),(.small 3,2),(.small 347,1)]),1)]),1)])),
   (108,(.node 1651868967059942985217 5 [(.small 2,9),(.small 3,2),(.small 421,1),((.node 291689 3 [(.small 2,3),(.small 19,2),(.small 101,1)]),1),((.node 2919180683 2 [(.small 2,1),(.small 11,1),(.small 131,1),(.small 293,1),((.node 3457 7 [(.small 2,7),(.small 3,3)]),1)]),1)])),
   (217,(.node 192074942257361585857 26 [(.small 2,6),(.small 3,3),(.small 7,3),(.small 31,1),((.node 10453727120569 7 [(.small 2,3),(.small 3,1),(.small 541,1),((.node 805123777 5 [(.small 2,6),(.small 3,1),((.node 4193353 5 [(.small 2,3),(.small 3,2),(.small 139,1),(.small 419,1)]),1)]),1)]),1)])),
   (185,(.node 400859161848971128001 3 [(.small 2,6),(.small 5,3),(.small 37,1),((.node 1354253925165443 2 [(.small 2,1),(.small 7,3),((.node 1301 2 [(.small 2,2),(.small 5,2),(.small 13,1)]),1),((.node 1517395147 5 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 23,1),(.small 683,1),(.small 947,1)]),1)]),1)])),
   (1,(.node 9951545306271618416897 3 [(.small 2,8),(.small 281,8)])),
   (248,(.node 116279531248858196897 3 [(.small 2,5),((.node 8917151 11 [(.small 2,1),(.small 5,2),(.small 11,1),(.small 31,1),(.small 523,1)]),1),((.node 407499587203 2 [(.small 2,1),(.small 3,1),(.small 41,1),(.small 643,1),((.node 2576209 7 [(.small 2,4),(.small 3,1),(.small 191,1),(.small 281,1)]),1)]),1)])),
   (191,(.node 401258296847935453697 3 [(.small 2,9),(.small 7,1),(.small 11,1),((.node 15233 3 [(.small 2,7),(.small 7,1),(.small 17,1)]),1),((.node 43067 2 [(.small 2,1),(.small 61,1),(.small 353,1)]),1),((.node 15514339 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 521,1),(.small 709,1)]),1)])),
   (263,(.node 99762582278099660737 7 [(.small 2,6),(.small 3,1),(.small 17,1),(.small 53,1),((.node 140977 5 [(.small 2,4),(.small 3,2),(.small 11,1),(.small 89,1)]),1),((.node 4090660129 7 [(.small 2,5),(.small 3,2),(.small 109,1),(.small 311,1),(.small 419,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked21 : checkRows 275 rows21 = true := by decide +kernel

private def rows22 : List (ℕ × Cert) :=
  [(207,(.node 311555727632492393857 5 [(.small 2,7),(.small 3,1),(.small 13,1),(.small 43,1),(.small 197,1),(.small 761,1),((.node 70481 3 [(.small 2,4),(.small 5,1),(.small 881,1)]),1),((.node 137363 2 [(.small 2,1),(.small 173,1),(.small 397,1)]),1)])),
   (175,(.node 630479431862061201281 3 [(.small 2,7),(.small 5,1),(.small 7,1),((.node 2356411 7 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 7,3),(.small 229,1)]),1),((.node 59723034751 6 [(.small 2,1),(.small 3,3),(.small 5,3),(.small 109,1),((.node 81173 2 [(.small 2,2),(.small 7,1),(.small 13,1),(.small 223,1)]),1)]),1)])),
   (113,(.node 2075589031506078834817 15 [(.small 2,7),(.small 3,1),(.small 7,1),(.small 59,1),(.small 421,1),((.node 31086941443163 2 [(.small 2,1),(.small 11,1),(.small 19,1),(.small 733,1),((.node 101460673 5 [(.small 2,6),(.small 3,2),(.small 353,1),(.small 499,1)]),1)]),1)])),
   (270,(.node 107148404165741748001 7 [(.small 2,5),(.small 3,2),(.small 5,3),((.node 2976344560159493 2 [(.small 2,2),(.small 107,1),(.small 149,1),((.node 5261 2 [(.small 2,2),(.small 5,1),(.small 263,1)]),1),((.node 8871251 2 [(.small 2,1),(.small 5,4),(.small 47,1),(.small 151,1)]),1)]),1)])),
   (245,(.node 167853195445800961121 6 [(.small 2,5),(.small 5,1),(.small 101,1),(.small 307,1),((.node 33833730175001 3 [(.small 2,3),(.small 5,5),(.small 7,1),((.node 193335601 11 [(.small 2,4),(.small 3,1),(.small 5,2),(.small 367,1),(.small 439,1)]),1)]),1)])),
   (225,(.node 264556692326204471041 19 [(.small 2,8),(.small 3,1),(.small 5,1),(.small 23,1),(.small 37,1),(.small 97,1),(.small 103,1),(.small 257,1),((.node 31529413 2 [(.small 2,2),(.small 3,4),(.small 23,1),((.node 4231 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 47,1)]),1)]),1)])),
   (256,(.node 149178778995003055297 5 [(.small 2,6),(.small 3,1),((.node 776972807265640913 3 [(.small 2,4),(.small 19,1),(.small 97,1),((.node 26348779410799 19 [(.small 2,1),(.small 3,1),(.small 13,2),(.small 503,1),((.node 51660019 2 [(.small 2,1),(.small 3,4),((.node 318889 11 [(.small 2,3),(.small 3,2),(.small 43,1),(.small 103,1)]),1)]),1)]),1)]),1)])),
   (76,(.node 4505493484492049377697 3 [(.small 2,5),(.small 593,1),((.node 110017 5 [(.small 2,6),(.small 3,2),(.small 191,1)]),1),((.node 2158131462013 6 [(.small 2,2),(.small 3,2),(.small 41,1),(.small 107,1),(.small 241,1),((.node 56701 2 [(.small 2,2),(.small 3,4),(.small 5,2),(.small 7,1)]),1)]),1)])),
   (281,(.node 115745795840182155457 7 [(.small 2,6),(.small 3,1),(.small 17,1),(.small 677,1),((.node 52380110058877 2 [(.small 2,2),(.small 3,2),(.small 107,1),((.node 13598159413 2 [(.small 2,2),(.small 3,1),(.small 71,1),(.small 89,1),(.small 389,1),(.small 461,1)]),1)]),1)])),
   (176,(.node 847368917915329460897 3 [(.small 2,5),(.small 7,1),(.small 59,1),(.small 643,1),((.node 114769 11 [(.small 2,4),(.small 3,2),(.small 797,1)]),1),((.node 868834243 2 [(.small 2,1),(.small 3,3),(.small 19,1),(.small 71,1),((.node 11927 5 [(.small 2,1),(.small 67,1),(.small 89,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked22 : checkRows 285 rows22 = true := by decide +kernel

private def rows23 : List (ℕ × Cert) :=
  [(191,(.node 657131197285652216321 3 [(.small 2,9),(.small 5,1),(.small 509,1),(.small 983,1),((.node 513027706651 2 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 53,1),(.small 67,1),(.small 227,1),((.node 4243 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 101,1)]),1)]),1)])),
   (272,(.node 142690845332695927297 5 [(.small 2,9),(.small 3,1),(.small 17,1),(.small 73,1),(.small 151,1),(.small 281,1),(.small 659,1),((.node 2677099 2 [(.small 2,1),(.small 3,1),(.small 31,1),(.small 37,1),(.small 389,1)]),1)])),
   (128,(.node 2262293135426457638177 3 [(.small 2,5),(.small 7,1),(.small 59,1),(.small 563,1),((.node 17020847 5 [(.small 2,1),(.small 19,1),(.small 401,1),((.node 1117 2 [(.small 2,2),(.small 3,2),(.small 31,1)]),1)]),1),((.node 17863201 13 [(.small 2,5),(.small 3,3),(.small 5,2),(.small 827,1)]),1)])),
   (1,(.node 15920990306246905102337 3 [(.small 2,16),(.small 149,8)])),
   (245,(.node 259600365790969611361 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 19,1),((.node 28464952389360703 3 [(.small 2,1),(.small 3,1),(.small 41,1),(.small 71,1),(.small 227,1),((.node 46993 5 [(.small 2,4),(.small 3,1),(.small 11,1),(.small 89,1)]),1),((.node 152777 3 [(.small 2,3),(.small 13,2),(.small 113,1)]),1)]),1)])),
   (287,(.node 140532674756548888577 3 [(.small 2,11),(.small 7,1),(.small 41,1),(.small 307,1),((.node 778802053093 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 17,1),(.small 61,1),((.node 8940649 23 [(.small 2,3),(.small 3,1),(.small 31,1),(.small 61,1),(.small 197,1)]),1)]),1)])),
   (133,(.node 2381226573037302319841 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 127,1),(.small 137,1),(.small 739,1),((.node 165353720537 3 [(.small 2,3),(.small 643,1),(.small 769,1),((.node 41801 3 [(.small 2,3),(.small 5,2),(.small 11,1),(.small 19,1)]),1)]),1)])),
   (102,(.node 4097746822674921777217 7 [(.small 2,6),(.small 3,2),((.node 7114143789366183641 13 [(.small 2,3),(.small 5,1),(.small 7,1),(.small 17,2),(.small 173,1),(.small 191,1),(.small 349,1),((.node 1237 2 [(.small 2,2),(.small 3,1),(.small 103,1)]),1),((.node 6163 3 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 79,1)]),1)]),1)])),
   (161,(.node 1566044443058452297217 3 [(.small 2,9),(.small 359,1),((.node 8520001539968077 5 [(.small 2,2),(.small 3,1),(.small 43,1),(.small 139,1),((.node 3209 3 [(.small 2,3),(.small 401,1)]),1),((.node 4721 6 [(.small 2,4),(.small 5,1),(.small 59,1)]),1),((.node 7841 12 [(.small 2,5),(.small 5,1),(.small 7,2)]),1)]),1)])),
   (296,(.node 151049790050981515457 3 [(.small 2,6),(.small 7,1),(.small 103,1),(.small 131,1),((.node 143519 17 [(.small 2,1),(.small 73,1),(.small 983,1)]),1),((.node 174110191 15 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 41,1),(.small 353,1),(.small 401,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked23 : checkRows 295 rows23 = true := by decide +kernel

private def rows24 : List (ℕ × Cert) :=
  [(1,(.node 19170731299728100000001 6 [(.small 2,8),(.small 5,8),(.small 61,8)])),
   (264,(.node 243687194848030724257 5 [(.small 2,5),(.small 3,1),(.small 19,1),(.small 317,2),(.small 359,1),(.small 641,1),((.node 5777459 2 [(.small 2,1),(.small 503,1),((.node 5743 10 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 29,1)]),1)]),1)])),
   (53,(.node 9951545368531308828257 3 [(.small 2,5),(.small 281,1),(.small 461,1),((.node 206821 2 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 383,1)]),1),((.node 11607499403 2 [(.small 2,1),(.small 59,1),(.small 233,1),((.node 422183 5 [(.small 2,1),(.small 29,2),(.small 251,1)]),1)]),1)])),
   (243,(.node 394958448609183910177 5 [(.small 2,5),(.small 3,1),(.small 11,2),(.small 887,1),((.node 8273 3 [(.small 2,4),(.small 11,1),(.small 47,1)]),1),((.node 44621 2 [(.small 2,2),(.small 5,1),(.small 23,1),(.small 97,1)]),1),((.node 103841 3 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 59,1)]),1)])),
   (238,(.node 454311958344063243937 5 [(.small 2,5),(.small 3,1),(.small 137,1),(.small 863,1),((.node 50417 3 [(.small 2,4),(.small 23,1),(.small 137,1)]),1),((.node 793916033 3 [(.small 2,7),(.small 7,3),(.small 13,2),(.small 107,1)]),1)])),
   (250,(.node 374173514605604304161 3 [(.small 2,5),(.small 5,1),(.small 131,1),((.node 32027 2 [(.small 2,1),(.small 67,1),(.small 239,1)]),1),((.node 557398127173 2 [(.small 2,2),(.small 3,1),(.small 149,1),(.small 463,1),((.node 673313 3 [(.small 2,5),(.small 53,1),(.small 397,1)]),1)]),1)])),
   (298,(.node 186661998419177363681 3 [(.small 2,5),(.small 5,1),(.small 13,1),(.small 89,2),(.small 761,1),((.node 14887710191 7 [(.small 2,1),(.small 5,1),(.small 307,1),((.node 4849417 5 [(.small 2,3),(.small 3,3),(.small 11,1),(.small 13,1),(.small 157,1)]),1)]),1)])),
   (272,(.node 271060890302810749697 3 [(.small 2,8),(.small 17,1),(.small 379,1),((.node 1029593 3 [(.small 2,3),(.small 41,1),(.small 43,1),(.small 73,1)]),1),((.node 159614809 11 [(.small 2,3),(.small 3,1),((.node 2153 3 [(.small 2,3),(.small 269,1)]),1),((.node 3089 3 [(.small 2,4),(.small 193,1)]),1)]),1)])),
   (202,(.node 1067188226600245775681 6 [(.small 2,6),(.small 5,1),(.small 17,1),(.small 23,1),(.small 31,1),(.small 103,1),((.node 7151 7 [(.small 2,1),(.small 5,2),(.small 11,1),(.small 13,1)]),1),((.node 373549873 5 [(.small 2,4),(.small 3,1),((.node 7782289 13 [(.small 2,4),(.small 3,1),(.small 197,1),(.small 823,1)]),1)]),1)])),
   (226,(.node 702535038040025391137 3 [(.small 2,5),(.small 13,1),(.small 29,1),((.node 2417 3 [(.small 2,4),(.small 151,1)]),1),((.node 24093506471897 3 [(.small 2,3),(.small 71,1),(.small 89,1),(.small 499,1),((.node 955127 5 [(.small 2,1),(.small 479,1),(.small 997,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked24 : checkRows 305 rows24 = true := by decide +kernel

private def rows25 : List (ℕ × Cert) :=
  [(34,(.node 16135954072565803733857 5 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 257,1),((.node 38471699455838969 3 [(.small 2,3),(.small 11,1),(.small 47,1),(.small 107,1),(.small 409,1),((.node 212546401 13 [(.small 2,5),(.small 3,1),(.small 5,2),(.small 11,1),(.small 83,1),(.small 97,1)]),1)]),1)])),
   (208,(.node 1067919650202875391041 22 [(.small 2,6),(.small 5,1),(.small 7,1),(.small 17,1),(.small 37,1),(.small 251,1),((.node 3019716642749 2 [(.small 2,2),(.small 13,1),(.small 43,1),((.node 1350499393 7 [(.small 2,6),(.small 3,4),(.small 11,2),((.node 2153 3 [(.small 2,3),(.small 269,1)]),1)]),1)]),1)])),
   (289,(.node 254065141565546338817 3 [(.small 2,9),(.small 257,1),((.node 1930820932374349 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 19,1),((.node 1209787551613 2 [(.small 2,2),(.small 3,3),(.small 107,1),(.small 167,1),(.small 211,1),((.node 2971 10 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 11,1)]),1)]),1)]),1)])),
   (311,(.node 215082846012868296257 3 [(.small 2,6),(.small 347,1),((.node 12011 2 [(.small 2,1),(.small 5,1),((.node 1201 11 [(.small 2,4),(.small 3,1),(.small 5,2)]),1)]),1),((.node 806338058737 5 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 73,1),(.small 101,1),((.node 325487 7 [(.small 2,1),(.small 7,1),(.small 67,1),(.small 347,1)]),1)]),1)])),
   (128,(.node 4649154001805127970817 3 [(.small 2,12),(.small 607,1),((.node 1869929759014753 5 [(.small 2,5),(.small 3,1),(.small 199,1),((.node 13903 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 331,1)]),1),((.node 7040321 13 [(.small 2,6),(.small 5,1),(.small 7,2),(.small 449,1)]),1)]),1)])),
   (186,(.node 1838356465429430393281 29 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 769,1),(.small 859,1),(.small 991,1),((.node 7907 2 [(.small 2,1),(.small 59,1),(.small 67,1)]),1),((.node 369959 7 [(.small 2,1),(.small 97,1),((.node 1907 2 [(.small 2,1),(.small 953,1)]),1)]),1)])),
   (309,(.node 237984366981892062817 5 [(.small 2,5),(.small 3,2),(.small 79,1),(.small 613,1),((.node 7537 7 [(.small 2,4),(.small 3,1),(.small 157,1)]),1),((.node 2263965793 5 [(.small 2,5),(.small 3,1),(.small 11,1),(.small 349,1),((.node 6143 5 [(.small 2,1),(.small 37,1),(.small 83,1)]),1)]),1)])),
   (161,(.node 3011812943585324037377 3 [(.small 2,8),(.small 7,1),(.small 23,1),(.small 67,1),((.node 1090654891154183 5 [(.small 2,1),((.node 7019 2 [(.small 2,1),(.small 11,2),(.small 29,1)]),1),((.node 102001 31 [(.small 2,4),(.small 3,1),(.small 5,3),(.small 17,1)]),1),((.node 761689 7 [(.small 2,3),(.small 3,2),(.small 71,1),(.small 149,1)]),1)]),1)])),
   (232,(.node 888194395302784787201 7 [(.small 2,8),(.small 5,2),(.small 137,1),((.node 3267419 6 [(.small 2,1),(.small 7,3),(.small 11,1),(.small 433,1)]),1),((.node 310029241 13 [(.small 2,3),(.small 3,1),(.small 5,1),((.node 2583577 5 [(.small 2,3),(.small 3,6),(.small 443,1)]),1)]),1)])),
   (291,(.node 321235235768217963937 5 [(.small 2,5),(.small 3,1),((.node 3346200372585603791 11 [(.small 2,1),(.small 5,1),(.small 337,1),((.node 19373 2 [(.small 2,2),(.small 29,1),(.small 167,1)]),1),((.node 51253693079 7 [(.small 2,1),(.small 7,1),(.small 31,1),(.small 211,1),(.small 631,1),(.small 887,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked25 : checkRows 315 rows25 = true := by decide +kernel

private def rows26 : List (ℕ × Cert) :=
  [(34,(.node 21002999029451362812737 3 [(.small 2,6),(.small 127,1),((.node 2584030392402972787 2 [(.small 2,1),(.small 3,2),(.small 7,2),(.small 13,1),(.small 61,1),(.small 271,1),(.small 797,1),((.node 17105203 2 [(.small 2,1),(.small 3,3),(.small 173,1),((.node 1831 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 61,1)]),1)]),1)]),1)])),
   (29,(.node 22986704742155286642337 5 [(.small 2,5),(.small 3,1),(.small 23,1),((.node 10410645263657285617 5 [(.small 2,4),(.small 3,1),(.small 37,1),(.small 73,1),(.small 367,1),(.small 461,1),((.node 474618691 2 [(.small 2,1),(.small 3,4),(.small 5,1),(.small 7,1),(.small 13,1),(.small 47,1),(.small 137,1)]),1)]),1)])),
   (233,(.node 1014458705355985696577 3 [(.small 2,6),(.small 7,3),(.small 11,1),((.node 8431 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 281,1)]),1),((.node 346529 3 [(.small 2,5),(.small 7,2),(.small 13,1),(.small 17,1)]),1),((.node 1437967 5 [(.small 2,1),(.small 3,3),(.small 31,1),(.small 859,1)]),1)])),
   (34,(.node 22693651085485956155777 3 [(.small 2,7),(.small 7,1),(.small 43,1),(.small 89,1),((.node 769319 11 [(.small 2,1),(.small 11,3),(.small 17,2)]),1),((.node 8602633937 3 [(.small 2,4),(.small 13,1),(.small 83,1),(.small 107,1),((.node 4657 15 [(.small 2,4),(.small 3,1),(.small 97,1)]),1)]),1)])),
   (214,(.node 1542128558847745106081 3 [(.small 2,5),(.small 5,1),(.small 193,1),(.small 229,1),(.small 233,1),((.node 185189 2 [(.small 2,2),(.small 67,1),(.small 691,1)]),1),((.node 5054017 5 [(.small 2,6),(.small 3,1),(.small 11,1),((.node 2393 3 [(.small 2,3),(.small 13,1),(.small 23,1)]),1)]),1)])),
   (214,(.node 1598295306487403778817 10 [(.small 2,8),(.small 3,1),(.small 227,1),(.small 233,1),((.node 39347217491107 3 [(.small 2,1),(.small 3,1),(.small 7,2),(.small 103,1),(.small 359,1),(.small 521,1),((.node 6947 2 [(.small 2,1),(.small 23,1),(.small 151,1)]),1)]),1)])),
   (31,(.node 25452862200158204751617 3 [(.small 2,8),(.small 101,1),((.node 984408346231366211 10 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 29,1),(.small 89,1),((.node 495332195933 2 [(.small 2,2),(.small 7,1),(.small 17,1),(.small 59,1),(.small 173,1),(.small 269,1),(.small 379,1)]),1)]),1)])),
   (1,(.node 37787193273718832889857 3 [(.small 2,24),(.small 83,8)])),
   (280,(.node 540918896175612796321 11 [(.small 2,5),(.small 3,2),(.small 5,1),((.node 375638122344175553 3 [(.small 2,6),(.small 41,1),(.small 101,1),(.small 227,1),((.node 6243938249 3 [(.small 2,3),(.small 23,1),(.small 251,1),((.node 135197 2 [(.small 2,2),(.small 73,1),(.small 463,1)]),1)]),1)]),1)])),
   (121,(.node 8132927888091761089217 3 [(.small 2,6),(.small 7,1),(.small 167,1),((.node 1193 3 [(.small 2,3),(.small 149,1)]),1),((.node 23297 3 [(.small 2,8),(.small 7,1),(.small 13,1)]),1),((.node 3911217731 2 [(.small 2,1),(.small 5,1),(.small 7,2),(.small 127,1),((.node 62851 2 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 419,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked26 : checkRows 325 rows26 = true := by decide +kernel

private def rows27 : List (ℕ × Cert) :=
  [(170,(.node 3969886830126107004001 11 [(.small 2,5),(.small 3,2),(.small 5,3),(.small 17,1),(.small 173,1),((.node 37495625355379 2 [(.small 2,1),(.small 3,3),(.small 67,1),((.node 14153 3 [(.small 2,3),(.small 29,1),(.small 61,1)]),1),((.node 732257 3 [(.small 2,5),(.small 7,2),(.small 467,1)]),1)]),1)])),
   (282,(.node 586272256343657589697 7 [(.small 2,6),(.small 3,1),(.small 83,1),(.small 173,1),(.small 443,1),(.small 457,1),(.small 883,1),((.node 1189579 2 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 101,1),(.small 151,1)]),1)])),
   (302,(.node 443880696482947594337 3 [(.small 2,5),(.small 19,1),(.small 227,1),(.small 277,1),(.small 727,1),((.node 15970651849 7 [(.small 2,3),(.small 3,3),(.small 751,1),((.node 98453 2 [(.small 2,2),(.small 151,1),(.small 163,1)]),1)]),1)])),
   (273,(.node 740514238937248703617 5 [(.small 2,7),(.small 3,4),(.small 13,1),(.small 37,1),(.small 307,1),((.node 483676484611 11 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 11,1),((.node 1465686317 2 [(.small 2,2),(.small 23,1),(.small 769,1),((.node 20717 2 [(.small 2,2),((.node 5179 2 [(.small 2,1),(.small 3,1),(.small 863,1)]),1)]),1)]),1)]),1)])),
   (299,(.node 498659890335090517601 3 [(.small 2,5),(.small 5,2),(.small 7,1),(.small 37,1),(.small 131,1),((.node 14249 3 [(.small 2,3),(.small 13,1),(.small 137,1)]),1),((.node 1289314907 2 [(.small 2,1),(.small 11,1),(.small 457,1),((.node 128239 3 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 29,1),(.small 67,1)]),1)]),1)])),
   (1,(.node 45716323965337600000001 3 [(.small 2,24),(.small 5,8),(.small 17,8)])),
   (1,(.node 46803140710600157061377 3 [(.small 2,8),(.small 11,8),(.small 31,8)])),
   (273,(.node 861043708875018216577 10 [(.small 2,7),(.small 3,1),(.small 7,1),(.small 101,1),(.small 127,1),((.node 24973006996351 3 [(.small 2,1),(.small 3,4),(.small 5,2),(.small 7,1),(.small 17,1),(.small 31,1),(.small 167,1),((.node 10009 11 [(.small 2,3),(.small 3,2),(.small 139,1)]),1)]),1)])),
   (100,(.node 14096299486265729569121 3 [(.small 2,5),(.small 5,1),(.small 59,1),(.small 167,1),(.small 281,1),((.node 31820744224499 2 [(.small 2,1),(.small 17,1),(.small 499,1),((.node 6007 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 11,1),(.small 13,1)]),1),((.node 312229 2 [(.small 2,2),(.small 3,3),(.small 7,2),(.small 59,1)]),1)]),1)])),
   (183,(.node 4298641516440288584257 5 [(.small 2,6),(.small 3,1),(.small 23,1),(.small 431,1),((.node 2258524956938011 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 101,1),(.small 857,1),((.node 5477 2 [(.small 2,2),(.small 37,2)]),1),((.node 158803 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 19,1),(.small 199,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked27 : checkRows 335 rows27 = true := by decide +kernel

private def rows28 : List (ℕ × Cert) :=
  [(213,(.node 2729592367231275759457 5 [(.small 2,5),(.small 3,2),((.node 9477751275108596387 2 [(.small 2,1),((.node 15227 2 [(.small 2,1),(.small 23,1),(.small 331,1)]),1),((.node 308713 7 [(.small 2,3),(.small 3,1),(.small 19,1),(.small 677,1)]),1),((.node 1008105643 2 [(.small 2,1),(.small 3,3),(.small 61,1),(.small 463,1),(.small 661,1)]),1)]),1)])),
   (295,(.node 686955432726786201281 11 [(.small 2,6),(.small 5,1),(.small 557,1),((.node 1009 11 [(.small 2,4),(.small 3,2),(.small 7,1)]),1),((.node 1823 5 [(.small 2,1),(.small 911,1)]),1),((.node 2095296821 3 [(.small 2,2),(.small 5,1),(.small 19,1),(.small 31,1),(.small 83,1),((.node 2143 3 [(.small 2,1),(.small 3,2),(.small 7,1),(.small 17,1)]),1)]),1)])),
   (304,(.node 619222286116626533057 3 [(.small 2,6),(.small 17,1),(.small 67,1),(.small 157,2),((.node 120401 3 [(.small 2,4),(.small 5,2),(.small 7,1),(.small 43,1)]),1),((.node 2862289 7 [(.small 2,4),(.small 3,2),(.small 11,1),(.small 13,1),(.small 139,1)]),1)])),
   (71,(.node 23582762516342165235137 3 [(.small 2,6),(.small 907,1),((.node 406263135962344357 2 [(.small 2,2),(.small 3,2),(.small 769,1),((.node 264961 39 [(.small 2,8),(.small 3,2),(.small 5,1),(.small 23,1)]),1),((.node 55385569 17 [(.small 2,5),(.small 3,2),(.small 7,1),(.small 83,1),(.small 331,1)]),1)]),1)])),
   (290,(.node 833069178395920227521 3 [(.small 2,6),(.small 5,1),(.small 11,1),(.small 73,1),(.small 281,1),(.small 769,1),((.node 25999 7 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 619,1)]),1),((.node 577067 2 [(.small 2,1),(.small 7,1),(.small 47,1),(.small 877,1)]),1)])),
   (291,(.node 849913924724807241121 29 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 97,1),(.small 653,1),((.node 2707 2 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 41,1)]),1),((.node 5021 3 [(.small 2,2),(.small 5,1),(.small 251,1)]),1),((.node 2056697 3 [(.small 2,3),(.small 317,1),(.small 811,1)]),1)])),
   (312,(.node 636070253683067226817 7 [(.small 2,6),(.small 3,1),(.small 13,1),(.small 29,1),(.small 449,1),(.small 787,1),((.node 97151 13 [(.small 2,1),(.small 5,2),(.small 29,1),(.small 67,1)]),1),((.node 255973 5 [(.small 2,2),(.small 3,1),(.small 83,1),(.small 257,1)]),1)])),
   (344,(.node 484536874276193106497 3 [(.small 2,6),(.small 617,1),((.node 26135539 2 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 13,1),(.small 83,1),(.small 367,1)]),1),((.node 469494203 2 [(.small 2,1),(.small 17,1),(.small 829,1),((.node 16657 5 [(.small 2,4),(.small 3,1),(.small 347,1)]),1)]),1)])),
   (92,(.node 20464495143228919266241 22 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 37,1),((.node 576140065969282637 2 [(.small 2,2),(.small 31,1),((.node 4646290854590989 2 [(.small 2,2),(.small 3,1),((.node 13878923 2 [(.small 2,1),(.small 37,3),(.small 137,1)]),1),((.node 27897763 3 [(.small 2,1),(.small 3,1),(.small 89,2),(.small 587,1)]),1)]),1)]),1)])),
   (284,(.node 1106736216857560083521 3 [(.small 2,6),(.small 5,1),(.small 11,1),(.small 71,1),(.small 167,1),(.small 179,1),(.small 199,1),((.node 2621 2 [(.small 2,2),(.small 5,1),(.small 131,1)]),1),((.node 284023 5 [(.small 2,1),(.small 3,2),(.small 31,1),(.small 509,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked28 : checkRows 345 rows28 = true := by decide +kernel

private def rows29 : List (ℕ × Cert) :=
  [(160,(.node 8496395987286862974401 3 [(.small 2,6),(.small 5,2),(.small 107,2),(.small 307,1),(.small 773,1),((.node 1954471481 3 [(.small 2,3),(.small 5,1),(.small 13,2),(.small 19,1),((.node 15217 10 [(.small 2,4),(.small 3,1),(.small 317,1)]),1)]),1)])),
   (321,(.node 670286249737971288577 5 [(.small 2,9),(.small 3,1),(.small 7,1),(.small 11,1),(.small 19,1),((.node 3362603 2 [(.small 2,1),(.small 97,1),((.node 17333 2 [(.small 2,2),(.small 7,1),(.small 619,1)]),1)]),1),((.node 88705219 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 17,1),(.small 283,1),(.small 439,1)]),1)])),
   (189,(.node 5861470784452834973857 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 83,1),(.small 139,1),((.node 756039417749729 6 [(.small 2,5),(.small 7,1),(.small 73,1),((.node 1439 7 [(.small 2,1),(.small 719,1)]),1),((.node 1583 5 [(.small 2,1),(.small 7,1),(.small 113,1)]),1),((.node 20297 3 [(.small 2,3),(.small 43,1),(.small 59,1)]),1)]),1)])),
   (274,(.node 1515071847017653502177 3 [(.small 2,5),(.small 163,1),((.node 32027 2 [(.small 2,1),(.small 67,1),(.small 239,1)]),1),((.node 9069417314743 5 [(.small 2,1),(.small 3,1),(.small 59,1),(.small 109,1),(.small 181,1),(.small 397,1),((.node 3271 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 109,1)]),1)]),1)])),
   (30,(.node 50787142149152395121281 7 [(.small 2,7),(.small 3,1),(.small 5,1),(.small 53,1),(.small 313,1),(.small 839,1),((.node 1900510960529 3 [(.small 2,4),(.small 17,1),(.small 83,1),((.node 84182803 2 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 151,1),((.node 8447 5 [(.small 2,1),(.small 41,1),(.small 103,1)]),1)]),1)]),1)])),
   (165,(.node 9133231312751402108641 31 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 19,2),((.node 1117 2 [(.small 2,2),(.small 3,2),(.small 31,1)]),1),((.node 47187051869989 6 [(.small 2,2),(.small 3,2),(.small 31,1),(.small 53,1),(.small 887,1),((.node 899413 5 [(.small 2,2),(.small 3,1),(.small 241,1),(.small 311,1)]),1)]),1)])),
   (133,(.node 14683141667293302319841 3 [(.small 2,5),(.small 5,1),(.small 19,1),(.small 137,1),((.node 35255334391311233 3 [(.small 2,7),(.small 11,2),(.small 17,1),(.small 23,1),(.small 409,1),((.node 14234081 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 71,1),(.small 179,1)]),1)]),1)])),
   (82,(.node 29220511490616454166177 3 [(.small 2,5),(.small 67,1),((.node 13628969911668122279 7 [(.small 2,1),(.small 37,1),(.small 71,3),(.small 593,1),((.node 867763889 3 [(.small 2,4),((.node 54235243 3 [(.small 2,1),(.small 3,2),(.small 23,1),(.small 269,1),(.small 487,1)]),1)]),1)]),1)])),
   (122,(.node 17949162305030002694561 3 [(.small 2,5),(.small 5,1),(.small 11,2),(.small 23,2),(.small 149,1),(.small 547,1),(.small 743,1),((.node 1487 5 [(.small 2,1),(.small 743,1)]),1),((.node 19463 5 [(.small 2,1),(.small 37,1),(.small 263,1)]),1)])),
   (169,(.node 9672396574010783179841 3 [(.small 2,6),(.small 5,1),(.small 7,1),(.small 13,1),((.node 152717 2 [(.small 2,2),(.small 73,1),(.small 523,1)]),1),((.node 715339 7 [(.small 2,1),(.small 3,3),(.small 13,1),((.node 1019 2 [(.small 2,1),(.small 509,1)]),1)]),1),((.node 3040489 17 [(.small 2,3),(.small 3,2),(.small 11,2),(.small 349,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked29 : checkRows 355 rows29 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem interval_result (n : ℕ) (lo : 64 < n) (hi : n ≤ 364) : good n := by
  by_cases h0 : n < 75
  · exact rows_sound checked0 n (by omega) (by change n < 65 + 10; omega)
  by_cases h1 : n < 85
  · exact rows_sound checked1 n (by omega) (by change n < 75 + 10; omega)
  by_cases h2 : n < 95
  · exact rows_sound checked2 n (by omega) (by change n < 85 + 10; omega)
  by_cases h3 : n < 105
  · exact rows_sound checked3 n (by omega) (by change n < 95 + 10; omega)
  by_cases h4 : n < 115
  · exact rows_sound checked4 n (by omega) (by change n < 105 + 10; omega)
  by_cases h5 : n < 125
  · exact rows_sound checked5 n (by omega) (by change n < 115 + 10; omega)
  by_cases h6 : n < 135
  · exact rows_sound checked6 n (by omega) (by change n < 125 + 10; omega)
  by_cases h7 : n < 145
  · exact rows_sound checked7 n (by omega) (by change n < 135 + 10; omega)
  by_cases h8 : n < 155
  · exact rows_sound checked8 n (by omega) (by change n < 145 + 10; omega)
  by_cases h9 : n < 165
  · exact rows_sound checked9 n (by omega) (by change n < 155 + 10; omega)
  by_cases h10 : n < 175
  · exact rows_sound checked10 n (by omega) (by change n < 165 + 10; omega)
  by_cases h11 : n < 185
  · exact rows_sound checked11 n (by omega) (by change n < 175 + 10; omega)
  by_cases h12 : n < 195
  · exact rows_sound checked12 n (by omega) (by change n < 185 + 10; omega)
  by_cases h13 : n < 205
  · exact rows_sound checked13 n (by omega) (by change n < 195 + 10; omega)
  by_cases h14 : n < 215
  · exact rows_sound checked14 n (by omega) (by change n < 205 + 10; omega)
  by_cases h15 : n < 225
  · exact rows_sound checked15 n (by omega) (by change n < 215 + 10; omega)
  by_cases h16 : n < 235
  · exact rows_sound checked16 n (by omega) (by change n < 225 + 10; omega)
  by_cases h17 : n < 245
  · exact rows_sound checked17 n (by omega) (by change n < 235 + 10; omega)
  by_cases h18 : n < 255
  · exact rows_sound checked18 n (by omega) (by change n < 245 + 10; omega)
  by_cases h19 : n < 265
  · exact rows_sound checked19 n (by omega) (by change n < 255 + 10; omega)
  by_cases h20 : n < 275
  · exact rows_sound checked20 n (by omega) (by change n < 265 + 10; omega)
  by_cases h21 : n < 285
  · exact rows_sound checked21 n (by omega) (by change n < 275 + 10; omega)
  by_cases h22 : n < 295
  · exact rows_sound checked22 n (by omega) (by change n < 285 + 10; omega)
  by_cases h23 : n < 305
  · exact rows_sound checked23 n (by omega) (by change n < 295 + 10; omega)
  by_cases h24 : n < 315
  · exact rows_sound checked24 n (by omega) (by change n < 305 + 10; omega)
  by_cases h25 : n < 325
  · exact rows_sound checked25 n (by omega) (by change n < 315 + 10; omega)
  by_cases h26 : n < 335
  · exact rows_sound checked26 n (by omega) (by change n < 325 + 10; omega)
  by_cases h27 : n < 345
  · exact rows_sound checked27 n (by omega) (by change n < 335 + 10; omega)
  by_cases h28 : n < 355
  · exact rows_sound checked28 n (by omega) (by change n < 345 + 10; omega)
  exact rows_sound checked29 n (by omega) (by change n < 355 + 10; omega)

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  exact interval_result
