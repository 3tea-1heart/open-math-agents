import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1

-- Credit: @oneski
/-!
# OEIS A218656, conjecture 3, for 365 ≤ n ≤ 728

Thomas Ordowski proposed the eighth-power variant. Mauro Fiorentini
reported a numerical check through 2n+1 = 10^6 at https://oeis.org/A218656.

We reuse the Lucas certificate checker from the preceding interval 65–364.
Each new row gives x and a certificate for the primality of x^8+(2*n+1-x)^8.
The kernel checks the bounds, coprimality and primality in blocks of seven.
Splitting the interval at block boundaries selects the proof for each n.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L9-L11 (via LTS Wiki)
private def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e => ((mpow p a n (e/2))^2 * a^(e%2)) % p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L13-L23 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L26-L28 (via LTS Wiki)
private inductive Cert where
  | small (p : ℕ)
  | node (p a : ℕ) (factors : List (Cert × ℕ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L30-L32 (via LTS Wiki)
private def value : Cert → ℕ
  | .small p => p
  | .node p _ _ => p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L34-L36 (via LTS Wiki)
private def product : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c,e) :: cs => value c ^ e * product cs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L38-L48 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L50-L56 (via LTS Wiki)
private def ok : ℕ → Cert → Bool
  | 0, _ => false
  | _+1, .small p => decide (2 ≤ p ∧ p.minFac = p)
  | d+1, .node p a cs =>
    decide (1 < p ∧ p < 2^80 ∧ product cs = p-1 ∧ mpow p a 80 (p-1) = 1) &&
    cs.all (fun ce => ok d ce.1 &&
      decide (mpow p a 80 ((p-1)/value ce.1) % p ≠ 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L58-L78 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L80-L81 (via LTS Wiki)
private def good (n : ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧ (x^8+(2*n+1-x)^8).Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L83-L87 (via LTS Wiki)
private def checkRows (n : ℕ) : List (ℕ × Cert) → Bool
  | [] => true
  | (x,c) :: xs =>
    decide (1 ≤ x ∧ x ≤ n ∧ Nat.gcd x (2*n+1) = 1 ∧ value c = x^8+(2*n+1-x)^8) &&
      ok 6 c && checkRows (n+1) xs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L89-L101 (via LTS Wiki)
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

private def rows365 : List (ℕ × Cert) :=
  [(74,(.node 34715463472593606562177 5 [(.small 2,7),(.small 3,1),(.small 73,1),(.small 79,1),(.small 103,1),((.node 455999 11 [(.small 2,1),(.small 23,2),(.small 431,1)]),1),((.node 333764911 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 17,1),(.small 31,2),(.small 227,1)]),1)])),
   (1,(.node 82430635578173727768577 5 [(.small 2,16),(.small 3,8),(.small 61,8)])),
   (127,(.node 18673692719880463645697 3 [(.small 2,10),((.node 18236028046758265279 3 [(.small 2,1),(.small 3,2),((.node 55001 3 [(.small 2,3),(.small 5,4),(.small 11,1)]),1),((.node 832681 13 [(.small 2,3),(.small 3,4),(.small 5,1),(.small 257,1)]),1),((.node 22121191 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 7,1),(.small 13,1),(.small 37,1),(.small 73,1)]),1)]),1)])),
   (289,(.node 1671308419092233287937 3 [(.small 2,8),(.small 31,1),(.small 947,1),((.node 222384729777533 2 [(.small 2,2),(.small 7,1),(.small 17,1),(.small 41,1),((.node 11394995377 5 [(.small 2,4),(.small 3,1),(.small 31,1),(.small 37,1),(.small 139,1),((.node 1489 14 [(.small 2,4),(.small 3,1),(.small 31,1)]),1)]),1)]),1)])),
   (145,(.node 15498762935517517357441 7 [(.small 2,7),(.small 3,2),(.small 5,1),(.small 761,1),((.node 91591 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 43,1),(.small 71,1)]),1),((.node 38604425569 7 [(.small 2,5),(.small 3,1),(.small 19,1),(.small 107,1),(.small 223,1),(.small 887,1)]),1)])),
   (313,(.node 1218150658371634008257 3 [(.small 2,6),(.small 29,1),((.node 1033 5 [(.small 2,3),(.small 3,1),(.small 43,1)]),1),((.node 635364156526247 5 [(.small 2,1),(.small 7,1),(.small 709,1),((.node 422573 2 [(.small 2,2),(.small 89,1),((.node 1187 2 [(.small 2,1),(.small 593,1)]),1)]),1),((.node 151477 6 [(.small 2,2),(.small 3,1),(.small 13,1),(.small 971,1)]),1)]),1)])),
   (322,(.node 1102433268285789155297 5 [(.small 2,5),(.small 7,1),(.small 29,1),(.small 43,1),(.small 977,1),((.node 4039645684391 7 [(.small 2,1),(.small 5,1),(.small 67,1),(.small 71,1),((.node 1787 2 [(.small 2,1),(.small 19,1),(.small 47,1)]),1),((.node 47521 17 [(.small 2,5),(.small 3,3),(.small 5,1),(.small 11,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked365 : checkRows 365 rows365 = true := by decide +kernel

private def rows372 : List (ℕ × Cert) :=
  [(357,(.node 777477140668480771297 5 [(.small 2,5),(.small 3,2),(.small 701,1),((.node 3851031961624667 2 [(.small 2,1),(.small 7,1),(.small 13,1),(.small 71,1),(.small 431,1),((.node 22129 19 [(.small 2,4),(.small 3,1),(.small 461,1)]),1),((.node 31247 5 [(.small 2,1),(.small 17,1),(.small 919,1)]),1)]),1)])),
   (232,(.node 4956713372543847287201 6 [(.small 2,5),(.small 5,2),(.small 37,1),((.node 167456532856211057 3 [(.small 2,4),(.small 467,1),((.node 22411206217373 2 [(.small 2,2),(.small 7,1),(.small 107,1),(.small 701,1),((.node 10671007 3 [(.small 2,1),(.small 3,1),(.small 31,1),(.small 103,1),(.small 557,1)]),1)]),1)]),1)])),
   (215,(.node 6616523246711544371521 37 [(.small 2,6),(.small 3,3),(.small 5,1),(.small 7,1),(.small 89,1),((.node 1229215572556541 2 [(.small 2,2),(.small 5,1),(.small 29,1),(.small 83,1),((.node 25534183061 2 [(.small 2,2),(.small 5,1),(.small 761,1),((.node 1677673 5 [(.small 2,3),(.small 3,5),(.small 863,1)]),1)]),1)]),1)])),
   (78,(.node 42084340708949275362817 5 [(.small 2,9),(.small 3,1),(.small 31,1),((.node 372551987 2 [(.small 2,1),(.small 31,1),(.small 47,1),((.node 127849 11 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 761,1)]),1)]),1),((.node 2372360773 2 [(.small 2,2),(.small 3,1),(.small 53,1),(.small 71,1),(.small 107,1),(.small 491,1)]),1)])),
   (86,(.node 39174792474441189692897 3 [(.small 2,5),(.small 7,2),(.small 11,1),(.small 29,1),(.small 331,1),((.node 10465687 3 [(.small 2,1),(.small 3,4),(.small 7,1),(.small 11,1),(.small 839,1)]),1),((.node 22608629 2 [(.small 2,2),(.small 7,1),(.small 37,1),(.small 139,1),(.small 157,1)]),1)])),
   (314,(.node 1525069860052772246977 5 [(.small 2,6),(.small 3,2),(.small 7,1),((.node 1483 2 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 19,1)]),1),((.node 255051606710171 6 [(.small 2,1),(.small 5,1),(.small 41,1),(.small 43,1),(.small 179,1),((.node 80820721 19 [(.small 2,4),(.small 3,3),(.small 5,1),(.small 17,1),(.small 31,1),(.small 71,1)]),1)]),1)])),
   (341,(.node 1079730181274381970017 3 [(.small 2,5),(.small 347,1),((.node 97237948601799529 11 [(.small 2,3),(.small 3,1),(.small 31,1),(.small 73,1),(.small 149,1),(.small 859,1),((.node 13988159 11 [(.small 2,1),(.small 43,1),(.small 311,1),(.small 523,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked372 : checkRows 372 rows372 = true := by decide +kernel

private def rows379 : List (ℕ × Cert) :=
  [(124,(.node 26435694270465030124001 3 [(.small 2,5),(.small 5,3),(.small 7,1),((.node 42703 5 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 647,1)]),1),((.node 22109264881411 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 7,1),(.small 109,1),(.small 397,1),((.node 2432977 5 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 13,1),(.small 557,1)]),1)]),1)])),
   (366,(.node 914615299096991514721 7 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 541,1),(.small 599,1),((.node 1759 6 [(.small 2,1),(.small 3,1),(.small 293,1)]),1),((.node 1114258723 2 [(.small 2,1),(.small 3,1),(.small 41,1),(.small 859,1),((.node 5273 3 [(.small 2,3),(.small 659,1)]),1)]),1)])),
   (124,(.node 27797627989368085933057 10 [(.small 2,10),(.small 3,1),(.small 7,1),(.small 131,1),((.node 546047 5 [(.small 2,1),(.small 37,1),(.small 47,1),(.small 157,1)]),1),((.node 18071207227 2 [(.small 2,1),(.small 3,2),(.small 23,1),(.small 163,1),(.small 281,1),(.small 953,1)]),1)])),
   (268,(.node 3749252653995446283137 3 [(.small 2,7),(.small 11,1),(.small 239,1),(.small 547,1),((.node 12671 14 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 181,1)]),1),((.node 1607481319 6 [(.small 2,1),(.small 3,1),(.small 283,1),(.small 443,1),((.node 2137 10 [(.small 2,3),(.small 3,1),(.small 89,1)]),1)]),1)])),
   (330,(.node 1470640417146786599521 7 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 151,1),(.small 827,1),((.node 5171041 11 [(.small 2,5),(.small 3,5),(.small 5,1),(.small 7,1),(.small 19,1)]),1),((.node 4744657 5 [(.small 2,4),(.small 3,4),(.small 7,1),(.small 523,1)]),1)])),
   (289,(.node 2866589234781266868481 21 [(.small 2,8),(.small 3,2),(.small 5,1),(.small 17,1),(.small 233,1),((.node 268069 6 [(.small 2,2),(.small 3,1),(.small 89,1),(.small 251,1)]),1),((.node 234348161 3 [(.small 2,7),(.small 5,1),((.node 366169 17 [(.small 2,3),(.small 3,1),(.small 11,1),(.small 19,1),(.small 73,1)]),1)]),1)])),
   (326,(.node 1665297724292814397601 3 [(.small 2,5),(.small 5,2),((.node 2081622155366017997 2 [(.small 2,2),(.small 53,1),(.small 401,1),((.node 534491 2 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 43,1),(.small 113,1)]),1),((.node 45812213 2 [(.small 2,2),(.small 17,1),(.small 397,1),((.node 1697 3 [(.small 2,5),(.small 53,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked379 : checkRows 379 rows379 = true := by decide +kernel

private def rows386 : List (ℕ × Cert) :=
  [(365,(.node 1082882165329770174241 39 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 17,1),(.small 23,1),(.small 47,1),(.small 691,1),((.node 177659035909 10 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 29,1),(.small 109,1),(.small 137,1),((.node 2011 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 67,1)]),1)]),1)])),
   (154,(.node 22117651622773879742497 5 [(.small 2,5),(.small 3,2),(.small 101,1),((.node 1171 2 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 13,1)]),1),((.node 5669 3 [(.small 2,2),(.small 13,1),(.small 109,1)]),1),((.node 114541218683 2 [(.small 2,1),(.small 11,2),(.small 17,1),(.small 31,1),(.small 47,1),(.small 97,1),(.small 197,1)]),1)])),
   (353,(.node 1285644514353419451137 3 [(.small 2,8),(.small 257,1),((.node 19541046241996283 2 [(.small 2,1),(.small 349,1),((.node 1249 7 [(.small 2,5),(.small 3,1),(.small 13,1)]),1),((.node 2273 3 [(.small 2,5),(.small 71,1)]),1),((.node 9861217 10 [(.small 2,5),(.small 3,1),(.small 139,1),(.small 739,1)]),1)]),1)])),
   (292,(.node 3216817307443855155137 3 [(.small 2,6),(.small 173,1),((.node 3440413 2 [(.small 2,2),(.small 3,2),(.small 227,1),(.small 421,1)]),1),((.node 84448072151 7 [(.small 2,1),(.small 5,2),(.small 13,1),(.small 127,1),(.small 383,1),((.node 2671 7 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 89,1)]),1)]),1)])),
   (158,(.node 22694039463555498330497 3 [(.small 2,7),(.small 149,1),(.small 163,1),((.node 2036081 3 [(.small 2,4),(.small 5,1),(.small 31,1),(.small 821,1)]),1),((.node 3585361181 2 [(.small 2,2),(.small 5,1),(.small 19,1),(.small 113,1),((.node 83497 10 [(.small 2,3),(.small 3,1),(.small 7,2),(.small 71,1)]),1)]),1)])),
   (1,(.node 139847280201210169835777 5 [(.small 2,8),(.small 17,8),(.small 23,8)])),
   (206,(.node 12633974625509753839777 7 [(.small 2,5),(.small 3,2),(.small 683,1),((.node 64228356441708119 11 [(.small 2,1),(.small 11,1),(.small 307,1),(.small 691,1),((.node 10687 5 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 137,1)]),1),((.node 1287751 3 [(.small 2,1),(.small 3,1),(.small 5,3),(.small 17,1),(.small 101,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked386 : checkRows 386 rows386 = true := by decide +kernel

private def rows393 : List (ℕ × Cert) :=
  [(114,(.node 42084367864699125351937 23 [(.small 2,9),(.small 3,1),(.small 11,1),(.small 83,1),((.node 1330961 3 [(.small 2,4),(.small 5,1),(.small 127,1),(.small 131,1)]),1),((.node 22547245057 5 [(.small 2,11),(.small 3,1),(.small 7,1),((.node 524257 7 [(.small 2,5),(.small 3,1),(.small 43,1),(.small 127,1)]),1)]),1)])),
   (356,(.node 1493660184492930845057 3 [(.small 2,7),(.small 89,1),(.small 139,1),((.node 132887 5 [(.small 2,1),(.small 13,1),(.small 19,1),(.small 269,1)]),1),((.node 86311 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 7,1),(.small 137,1)]),1),((.node 82241 3 [(.small 2,6),(.small 5,1),(.small 257,1)]),1)])),
   (320,(.node 2531912784373588176961 29 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 7,1),((.node 376772735769879193 5 [(.small 2,3),(.small 3,1),(.small 43,1),(.small 557,1),((.node 526777 14 [(.small 2,3),(.small 3,1),(.small 47,1),(.small 467,1)]),1),((.node 1244279 7 [(.small 2,1),(.small 7,1),(.small 31,1),(.small 47,1),(.small 61,1)]),1)]),1)])),
   (294,(.node 3900004316279597949217 10 [(.small 2,5),(.small 3,1),(.small 47,1),((.node 11159 7 [(.small 2,1),(.small 7,1),(.small 797,1)]),1),((.node 39367 3 [(.small 2,1),(.small 3,9)]),1),((.node 1967607181 2 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 7,1),(.small 11,1),(.small 79,1),(.small 599,1)]),1)])),
   (191,(.node 17714909311985322605057 3 [(.small 2,9),(.small 7,1),(.small 61,1),((.node 30211 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 19,1),(.small 53,1)]),1),((.node 145433 3 [(.small 2,3),(.small 7,3),(.small 53,1)]),1),((.node 18442213 2 [(.small 2,2),(.small 3,1),(.small 17,1),((.node 90403 3 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 19,1),(.small 61,1)]),1)]),1)])),
   (370,(.node 1456402455066138506081 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 11,1),(.small 491,1),((.node 240762698552209 13 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 19,1),(.small 157,1),((.node 240213091 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 13,1),(.small 29,1),(.small 67,1),(.small 317,1)]),1)]),1)])),
   (380,(.node 1384754230023336007841 6 [(.small 2,5),(.small 5,1),(.small 19,1),(.small 23,1),((.node 37997 2 [(.small 2,2),(.small 7,1),(.small 23,1),(.small 59,1)]),1),((.node 72617 3 [(.small 2,3),(.small 29,1),(.small 313,1)]),1),((.node 7177673 3 [(.small 2,3),(.small 17,1),(.small 89,1),(.small 593,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked393 : checkRows 393 rows393 = true := by decide +kernel

private def rows400 : List (ℕ × Cert) :=
  [(1,(.node 167772160000000000000001 3 [(.small 2,40),(.small 5,16)])),
   (167,(.node 26771132242628901583297 5 [(.small 2,6),(.small 3,1),(.small 499,1),((.node 13913 3 [(.small 2,3),(.small 37,1),(.small 47,1)]),1),((.node 20083721014999 3 [(.small 2,1),(.small 3,3),(.small 449,1),((.node 16673 3 [(.small 2,5),(.small 521,1)]),1),((.node 49681 17 [(.small 2,4),(.small 3,3),(.small 5,1),(.small 23,1)]),1)]),1)])),
   (96,(.node 63851327447834180031457 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 709,1),(.small 733,1),((.node 182831258062259 2 [(.small 2,1),(.small 13,2),(.small 37,1),(.small 103,1),(.small 257,1),((.node 552283 2 [(.small 2,1),(.small 3,1),(.small 83,1),((.node 1109 2 [(.small 2,2),(.small 277,1)]),1)]),1)]),1)])),
   (286,(.node 5473538236572050122817 3 [(.small 2,6),(.small 13,1),(.small 37,1),(.small 521,1),((.node 341275712971769 3 [(.small 2,3),((.node 42659464121471 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 41,1),((.node 13183 3 [(.small 2,1),(.small 3,1),(.small 13,3)]),1),((.node 1127507 2 [(.small 2,1),(.small 23,1),(.small 127,1),(.small 193,1)]),1)]),1)]),1)])),
   (1,(.node 181673208473707155030017 5 [(.small 2,24),(.small 101,8)])),
   (114,(.node 55700930108733666311617 7 [(.small 2,6),(.small 3,1),(.small 41,1),(.small 523,1),((.node 13529310776616511 14 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 197,1),(.small 241,1),((.node 1055428069 2 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 41,1),(.small 257,1),(.small 491,1)]),1)]),1)])),
   (287,(.node 5905874139324261738497 3 [(.small 2,11),(.small 7,1),((.node 411961086727417811 2 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 331,1),((.node 1736153 3 [(.small 2,3),(.small 11,1),(.small 109,1),(.small 181,1)]),1),((.node 6516997 6 [(.small 2,2),(.small 3,1),(.small 29,1),(.small 61,1),(.small 307,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked400 : checkRows 400 rows400 = true := by decide +kernel

private def rows407 : List (ℕ × Cert) :=
  [(227,(.node 14296602137359562364577 5 [(.small 2,5),(.small 3,1),(.small 137,1),(.small 337,1),((.node 235871 11 [(.small 2,1),(.small 5,1),(.small 103,1),(.small 229,1)]),1),((.node 13675291169 3 [(.small 2,5),(.small 7,1),(.small 11,1),(.small 37,1),((.node 150001 7 [(.small 2,4),(.small 3,1),(.small 5,5)]),1)]),1)])),
   (165,(.node 32657886227118886176481 21 [(.small 2,5),(.small 3,1),(.small 5,1),((.node 608471 17 [(.small 2,1),(.small 5,1),(.small 71,1),(.small 857,1)]),1),((.node 111816771831631 3 [(.small 2,1),(.small 3,5),(.small 5,1),(.small 31,1),(.small 59,1),(.small 179,1),((.node 140551 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 937,1)]),1)]),1)])),
   (307,(.node 4801271933387286961697 3 [(.small 2,5),(.small 67,1),(.small 647,1),((.node 3461204362692397 6 [(.small 2,2),(.small 3,1),(.small 107,1),(.small 701,1),(.small 769,1),((.node 5000551 15 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 17,1),(.small 37,1),(.small 53,1)]),1)]),1)])),
   (300,(.node 5494384300687024023361 14 [(.small 2,6),(.small 3,2),(.small 5,1),(.small 59,1),(.small 107,1),((.node 4716827 5 [(.small 2,1),(.small 19,2),(.small 47,1),(.small 139,1)]),1),((.node 64067947 2 [(.small 2,1),(.small 3,1),(.small 67,1),(.small 197,1),(.small 809,1)]),1)])),
   (24,(.node 166101760110673421227777 10 [(.small 2,8),(.small 3,1),(.small 11,1),(.small 599,1),((.node 10357 2 [(.small 2,2),(.small 3,1),(.small 863,1)]),1),((.node 10781 10 [(.small 2,2),(.small 5,1),(.small 7,2),(.small 11,1)]),1),((.node 293968289 3 [(.small 2,5),(.small 31,1),(.small 401,1),(.small 739,1)]),1)])),
   (196,(.node 24504382640386841747297 3 [(.small 2,5),(.small 7,1),(.small 17,1),(.small 61,1),(.small 613,1),((.node 172090349340109 2 [(.small 2,2),(.small 3,1),(.small 307,1),(.small 439,1),(.small 911,1),((.node 116803 2 [(.small 2,1),(.small 3,4),(.small 7,1),(.small 103,1)]),1)]),1)])),
   (107,(.node 72220430812735398319201 7 [(.small 2,5),(.small 3,3),(.small 5,2),(.small 19,2),(.small 271,1),(.small 991,1),((.node 24169 11 [(.small 2,3),(.small 3,1),(.small 19,1),(.small 53,1)]),1),((.node 1426913 3 [(.small 2,5),(.small 17,1),(.small 43,1),(.small 61,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked407 : checkRows 407 rows407 = true := by decide +kernel

private def rows414 : List (ℕ × Cert) :=
  [(77,(.node 102268698723680800315937 3 [(.small 2,5),(.small 43,1),(.small 823,1),(.small 967,1),((.node 144883 2 [(.small 2,1),(.small 3,3),((.node 2683 2 [(.small 2,1),(.small 3,2),(.small 149,1)]),1)]),1),((.node 644585537 3 [(.small 2,6),(.small 7,1),(.small 61,1),(.small 103,1),(.small 229,1)]),1)])),
   (328,(.node 4231699921393924261697 3 [(.small 2,6),(.small 23,1),((.node 2874796142251307243 2 [(.small 2,1),(.small 23,1),(.small 43,1),((.node 34219897 5 [(.small 2,3),(.small 3,1),(.small 103,1),(.small 109,1),(.small 127,1)]),1),((.node 42471937 5 [(.small 2,9),(.small 3,2),(.small 13,1),(.small 709,1)]),1)]),1)])),
   (215,(.node 21281438673432859924801 19 [(.small 2,6),(.small 3,3),(.small 5,2),(.small 7,1),(.small 829,1),((.node 607667 2 [(.small 2,1),(.small 29,1),((.node 10477 2 [(.small 2,2),(.small 3,3),(.small 97,1)]),1)]),1),((.node 139700839 11 [(.small 2,1),(.small 3,1),(.small 139,1),(.small 191,1),(.small 877,1)]),1)])),
   (267,(.node 10859774435627092734817 5 [(.small 2,5),(.small 3,4),(.small 89,1),(.small 211,1),((.node 223107076602737 3 [(.small 2,4),(.small 31,1),(.small 89,1),((.node 5054074769 3 [(.small 2,4),(.small 829,1),((.node 381037 2 [(.small 2,2),(.small 3,1),(.small 113,1),(.small 281,1)]),1)]),1)]),1)])),
   (302,(.node 6780856710728983478081 6 [(.small 2,6),(.small 5,1),(.small 23,1),(.small 31,1),(.small 109,1),(.small 227,1),((.node 1201137438791 11 [(.small 2,1),(.small 5,1),(.small 191,1),(.small 601,1),((.node 1046369 3 [(.small 2,5),(.small 19,1),((.node 1721 3 [(.small 2,3),(.small 5,1),(.small 43,1)]),1)]),1)]),1)])),
   (408,(.node 1958602032392575856257 7 [(.small 2,7),(.small 3,3),(.small 607,1),((.node 2543 5 [(.small 2,1),(.small 31,1),(.small 41,1)]),1),((.node 367144828951 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 19,1),(.small 23,1),((.node 5600989 10 [(.small 2,2),(.small 3,4),(.small 59,1),(.small 293,1)]),1)]),1)])),
   (385,(.node 2352180526451789859841 39 [(.small 2,10),(.small 3,1),(.small 5,1),(.small 7,1),(.small 443,1),(.small 577,1),((.node 1663 3 [(.small 2,1),(.small 3,1),(.small 277,1)]),1),((.node 51464719 3 [(.small 2,1),(.small 3,2),(.small 47,1),(.small 127,1),(.small 479,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked414 : checkRows 414 rows414 = true := by decide +kernel

private def rows421 : List (ℕ × Cert) :=
  [(367,(.node 2964555579824401830017 3 [(.small 2,7),((.node 199697 3 [(.small 2,4),(.small 7,1),((.node 1783 10 [(.small 2,1),(.small 3,4),(.small 11,1)]),1)]),1),((.node 2313401 3 [(.small 2,3),(.small 5,2),(.small 43,1),(.small 269,1)]),1),((.node 50133401 3 [(.small 2,3),(.small 5,2),(.small 19,1),(.small 79,1),(.small 167,1)]),1)])),
   (238,(.node 18439623978928071056897 3 [(.small 2,9),(.small 11,1),(.small 97,1),((.node 1519597 14 [(.small 2,2),(.small 3,2),(.small 13,1),(.small 17,1),(.small 191,1)]),1),((.node 22212081217 15 [(.small 2,6),(.small 3,2),(.small 13,1),(.small 53,1),(.small 97,1),(.small 577,1)]),1)])),
   (283,(.node 10279559999158225948897 5 [(.small 2,5),(.small 3,1),(.small 47,1),(.small 937,1),((.node 45569 3 [(.small 2,9),(.small 89,1)]),1),((.node 53357607211 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 29,1),(.small 167,1),(.small 181,1),((.node 2029 2 [(.small 2,2),(.small 3,1),(.small 13,2)]),1)]),1)])),
   (329,(.node 5483240182304606474561 3 [(.small 2,6),(.small 5,1),(.small 241,1),((.node 71100106098348113 3 [(.small 2,4),(.small 23,1),((.node 38501 2 [(.small 2,2),(.small 5,3),(.small 7,1),(.small 11,1)]),1),((.node 5018228359 3 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 13,1),(.small 19,1),(.small 541,1),(.small 569,1)]),1)]),1)])),
   (339,(.node 4896787006366236223777 5 [(.small 2,5),(.small 3,3),(.small 269,1),(.small 751,1),((.node 12409 7 [(.small 2,3),(.small 3,1),(.small 11,1),(.small 47,1)]),1),((.node 2260832929 14 [(.small 2,5),(.small 3,1),(.small 211,1),(.small 239,1),(.small 467,1)]),1)])),
   (290,(.node 10144114320065899935521 3 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 29,1),((.node 22114139 2 [(.small 2,1),(.small 19,2),(.small 109,1),(.small 281,1)]),1),((.node 8987386817 3 [(.small 2,6),((.node 140427919 15 [(.small 2,1),(.small 3,4),(.small 29,1),(.small 71,1),(.small 421,1)]),1)]),1)])),
   (217,(.node 27456375641590998214337 3 [(.small 2,6),(.small 7,2),(.small 73,1),(.small 593,1),((.node 4889 3 [(.small 2,3),(.small 13,1),(.small 47,1)]),1),((.node 384469 6 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 23,1),(.small 199,1)]),1),((.node 107599 3 [(.small 2,1),(.small 3,1),(.small 79,1),(.small 227,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked421 : checkRows 421 rows421 = true := by decide +kernel

private def rows428 : List (ℕ × Cert) :=
  [(129,(.node 78895358989735737885697 5 [(.small 2,10),(.small 3,6),(.small 13,1),((.node 8129814183118477 2 [(.small 2,2),(.small 3,9),(.small 281,1),((.node 367470953 3 [(.small 2,3),(.small 149,2),((.node 2069 2 [(.small 2,2),(.small 11,1),(.small 47,1)]),1)]),1)]),1)])),
   (182,(.node 44128706474305036351457 3 [(.small 2,5),(.small 13,2),(.small 71,1),((.node 232171 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 71,1),(.small 109,1)]),1),((.node 495014811427 2 [(.small 2,1),(.small 3,2),(.small 41,1),(.small 281,1),((.node 2387017 5 [(.small 2,3),(.small 3,3),(.small 43,1),(.small 257,1)]),1)]),1)])),
   (113,(.node 97997027070874436296577 3 [(.small 2,7),(.small 29,1),(.small 149,1),((.node 177181618604768927 5 [(.small 2,1),((.node 88590809302384463 5 [(.small 2,1),(.small 31,1),(.small 47,1),(.small 199,1),(.small 761,1),(.small 853,1),((.node 235349 2 [(.small 2,2),(.small 17,1),((.node 3461 2 [(.small 2,2),(.small 5,1),(.small 173,1)]),1)]),1)]),1)]),1)])),
   (387,(.node 3138593797459034414497 5 [(.small 2,5),(.small 3,2),(.small 17,1),(.small 89,1),(.small 199,1),(.small 283,1),((.node 127898126977 5 [(.small 2,7),(.small 3,1),(.small 59,1),(.small 739,1),((.node 7639 7 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 67,1)]),1)]),1)])),
   (342,(.node 5784908353876666444897 7 [(.small 2,5),(.small 3,2),(.small 23,1),(.small 139,1),(.small 239,1),((.node 37861 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 631,1)]),1),((.node 694338709 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 47,1),(.small 397,1),(.small 443,1)]),1)])),
   (1,(.node 316332006533744451748097 3 [(.small 2,8),(.small 433,8)])),
   (87,(.node 139847283483326885272897 5 [(.small 2,6),(.small 3,3),(.small 17,1),(.small 29,1),(.small 367,1),(.small 607,1),((.node 736900110971 2 [(.small 2,1),(.small 5,1),(.small 83,1),(.small 193,1),((.node 4600163 2 [(.small 2,1),(.small 7,1),(.small 457,1),(.small 719,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked428 : checkRows 428 rows428 = true := by decide +kernel

private def rows435 : List (ℕ × Cert) :=
  [(374,(.node 4105441385829221239937 3 [(.small 2,7),(.small 17,1),(.small 101,1),(.small 191,1),(.small 593,1),((.node 1279 3 [(.small 2,1),(.small 3,2),(.small 71,1)]),1),((.node 128949893 2 [(.small 2,2),(.small 29,1),((.node 1111637 2 [(.small 2,2),(.small 23,1),(.small 43,1),(.small 281,1)]),1)]),1)])),
   (215,(.node 35145001967939095378241 6 [(.small 2,6),(.small 5,1),(.small 137,1),((.node 801665190874523161 22 [(.small 2,3),(.small 3,3),(.small 5,1),(.small 17,1),(.small 19,1),(.small 373,1),(.small 463,1),((.node 13306901 2 [(.small 2,2),(.small 5,2),((.node 133069 2 [(.small 2,2),(.small 3,1),(.small 13,1),(.small 853,1)]),1)]),1)]),1)])),
   (394,(.node 3445961397175604371457 3 [(.small 2,13),(.small 7,1),(.small 19,2),(.small 31,1),(.small 157,1),(.small 479,1),((.node 5527 5 [(.small 2,1),(.small 3,2),(.small 307,1)]),1),((.node 12919 6 [(.small 2,1),(.small 3,1),((.node 2153 3 [(.small 2,3),(.small 269,1)]),1)]),1)])),
   (1,(.node 346763078068932800741377 5 [(.small 2,16),(.small 3,8),(.small 73,8)])),
   (437,(.node 2786726504920906109537 3 [(.small 2,5),(.small 13,2),(.small 137,1),((.node 69291307 2 [(.small 2,1),(.small 3,2),(.small 7,1),(.small 37,1),(.small 89,1),(.small 167,1)]),1),((.node 54282313 5 [(.small 2,3),(.small 3,5),(.small 7,1),((.node 3989 2 [(.small 2,2),(.small 997,1)]),1)]),1)])),
   (48,(.node 231824862735309824580097 5 [(.small 2,9),(.small 3,1),(.small 7,2),(.small 443,1),((.node 27108071 7 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 281,1),(.small 877,1)]),1),((.node 256489963 3 [(.small 2,1),(.small 3,1),(.small 127,1),(.small 463,1),(.small 727,1)]),1)])),
   (288,(.node 15755866882634254713121 23 [(.small 2,5),(.small 3,3),(.small 5,1),(.small 7,1),(.small 17,2),(.small 43,1),((.node 279203 2 [(.small 2,1),(.small 7,3),(.small 11,1),(.small 37,1)]),1),((.node 150166873 5 [(.small 2,3),(.small 3,4),(.small 29,1),(.small 61,1),(.small 131,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked435 : checkRows 435 rows435 = true := by decide +kernel

private def rows442 : List (ℕ × Cert) :=
  [(1,(.node 372922099097144194564097 3 [(.small 2,16),(.small 13,8),(.small 17,8)])),
   (358,(.node 6402424249636509371777 3 [(.small 2,7),(.small 47,1),(.small 167,1),(.small 269,1),((.node 4209011 2 [(.small 2,1),(.small 5,1),(.small 13,1),((.node 32377 5 [(.small 2,3),(.small 3,1),(.small 19,1),(.small 71,1)]),1)]),1),((.node 5628437 2 [(.small 2,2),(.small 11,2),(.small 29,1),(.small 401,1)]),1)])),
   (369,(.node 5689697701689432762241 23 [(.small 2,7),(.small 3,1),(.small 5,1),(.small 7,1),(.small 13,1),(.small 43,2),(.small 601,1),(.small 691,1),((.node 42408913 10 [(.small 2,4),(.small 3,1),(.small 7,2),(.small 13,1),(.small 19,1),(.small 73,1)]),1)])),
   (340,(.node 8674545881046862974401 3 [(.small 2,6),(.small 5,2),(.small 97,1),(.small 463,1),((.node 120718558385569 17 [(.small 2,5),(.small 3,3),(.small 11,1),(.small 13,1),(.small 277,1),((.node 1567 3 [(.small 2,1),(.small 3,3),(.small 29,1)]),1),((.node 2251 7 [(.small 2,1),(.small 3,2),(.small 5,3)]),1)]),1)])),
   (1,(.node 400791806927921511202817 3 [(.small 2,16),(.small 223,8)])),
   (134,(.node 112480608084885490134977 3 [(.small 2,6),(.small 31,1),(.small 47,1),(.small 359,1),((.node 16362487 3 [(.small 2,1),(.small 3,4),(.small 7,1),(.small 47,1),(.small 307,1)]),1),((.node 205349839 3 [(.small 2,1),(.small 3,1),(.small 397,1),((.node 86209 11 [(.small 2,6),(.small 3,1),(.small 449,1)]),1)]),1)])),
   (187,(.node 64576848440135280183521 3 [(.small 2,5),(.small 5,1),(.small 17,1),(.small 683,1),((.node 34760597945986177 7 [(.small 2,7),(.small 3,1),(.small 11,1),(.small 19,1),(.small 229,1),(.small 239,1),(.small 499,1),((.node 15859 2 [(.small 2,1),(.small 3,2),(.small 881,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked442 : checkRows 442 rows442 = true := by decide +kernel

private def rows449 : List (ℕ × Cert) :=
  [(49,(.node 272490525072295430569601 3 [(.small 2,7),(.small 5,2),(.small 17,1),(.small 163,1),(.small 223,1),((.node 1296481 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 37,1),(.small 73,1)]),1),((.node 106290361 13 [(.small 2,3),(.small 3,3),(.small 5,1),(.small 11,1),(.small 23,1),(.small 389,1)]),1)])),
   (320,(.node 13093967674904975695841 3 [(.small 2,5),(.small 5,1),(.small 863,1),((.node 108751 3 [(.small 2,1),(.small 3,1),(.small 5,4),(.small 29,1)]),1),((.node 871981411523 2 [(.small 2,1),(.small 13,1),(.small 59,1),(.small 101,1),(.small 547,1),((.node 10289 3 [(.small 2,4),(.small 643,1)]),1)]),1)])),
   (341,(.node 10134370074672400280417 12 [(.small 2,5),(.small 7,1),(.small 11,1),(.small 281,1),(.small 739,1),((.node 4909 6 [(.small 2,2),(.small 3,1),(.small 409,1)]),1),((.node 4034709449 3 [(.small 2,3),(.small 7,1),(.small 11,1),(.small 29,1),(.small 67,1),((.node 3371 2 [(.small 2,1),(.small 5,1),(.small 337,1)]),1)]),1)])),
   (2,(.node 442081155282903781473217 5 [(.small 2,6),(.small 3,1),(.small 47,2),(.small 229,1),(.small 293,1),(.small 367,1),((.node 1249 7 [(.small 2,5),(.small 3,1),(.small 13,1)]),1),((.node 33890147 2 [(.small 2,1),(.small 17,1),(.small 71,1),(.small 101,1),(.small 139,1)]),1)])),
   (453,(.node 3578187617175363177697 5 [(.small 2,5),(.small 3,1),(.small 97,1),(.small 151,1),(.small 227,1),((.node 11210302625129 3 [(.small 2,3),(.small 17,1),(.small 683,1),((.node 120686231 28 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 17,1),(.small 37,1),((.node 2741 2 [(.small 2,2),(.small 5,1),(.small 137,1)]),1)]),1)]),1)])),
   (79,(.node 225229224731012909906561 3 [(.small 2,7),(.small 5,1),(.small 43,1),(.small 941,1),((.node 8697344824709183 5 [(.small 2,1),(.small 103,1),(.small 157,1),((.node 268917965021 2 [(.small 2,2),(.small 5,1),(.small 73,1),((.node 6701 2 [(.small 2,2),(.small 5,2),(.small 67,1)]),1),((.node 27487 3 [(.small 2,1),(.small 3,3),(.small 509,1)]),1)]),1)]),1)])),
   (212,(.node 56996540627938604668897 5 [(.small 2,5),(.small 3,1),((.node 5031934429 2 [(.small 2,2),(.small 3,1),(.small 41,1),(.small 83,1),(.small 149,1),(.small 827,1)]),1),((.node 117989209369 7 [(.small 2,3),(.small 3,2),(.small 31,1),((.node 52862549 2 [(.small 2,2),(.small 821,1),((.node 16097 3 [(.small 2,5),(.small 503,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked449 : checkRows 449 rows449 = true := by decide +kernel

private def rows456 : List (ℕ × Cert) :=
  [(68,(.node 259928363419342865044001 3 [(.small 2,5),(.small 5,3),(.small 7,2),(.small 181,1),(.small 347,1),((.node 21517 5 [(.small 2,2),(.small 3,1),(.small 11,1),(.small 163,1)]),1),((.node 981313631 7 [(.small 2,1),(.small 5,1),(.small 11,2),(.small 23,1),(.small 37,1),(.small 953,1)]),1)])),
   (211,(.node 60340589834675671088417 3 [(.small 2,5),(.small 769,1),((.node 5087 5 [(.small 2,1),((.node 2543 5 [(.small 2,1),(.small 31,1),(.small 41,1)]),1)]),1),((.node 482027144418871 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 229,1),(.small 263,1),((.node 1637 2 [(.small 2,2),(.small 409,1)]),1),((.node 162971 2 [(.small 2,1),(.small 5,1),(.small 43,1),(.small 379,1)]),1)]),1)])),
   (1,(.node 495637079583622913130497 3 [(.small 2,16),(.small 229,8)])),
   (1,(.node 504360944810372276510977 5 [(.small 2,8),(.small 3,24),(.small 17,8)])),
   (376,(.node 8182934918664596128001 3 [(.small 2,8),(.small 5,3),(.small 157,1),((.node 1307 2 [(.small 2,1),(.small 653,1)]),1),((.node 1549 2 [(.small 2,2),(.small 3,2),(.small 43,1)]),1),((.node 804511879 13 [(.small 2,1),(.small 3,1),(.small 47,1),((.node 2852879 7 [(.small 2,1),(.small 7,2),(.small 43,1),(.small 677,1)]),1)]),1)])),
   (197,(.node 77180169927657567757537 7 [(.small 2,5),(.small 3,2),(.small 11,1),(.small 127,1),(.small 163,1),(.small 193,1),(.small 211,1),((.node 89977 5 [(.small 2,3),(.small 3,1),(.small 23,1),(.small 163,1)]),1),((.node 321187 3 [(.small 2,1),(.small 3,1),(.small 199,1),(.small 269,1)]),1)])),
   (246,(.node 45194656630471534447297 5 [(.small 2,6),(.small 3,1),(.small 7,2),(.small 71,1),(.small 919,1),((.node 19523489 3 [(.small 2,5),(.small 19,1),(.small 163,1),(.small 197,1)]),1),((.node 3771017 3 [(.small 2,3),(.small 41,1),((.node 11497 7 [(.small 2,3),(.small 3,1),(.small 479,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked456 : checkRows 456 rows456 = true := by decide +kernel

private def rows463 : List (ℕ × Cert) :=
  [(416,(.node 5545987357084690149377 3 [(.small 2,12),(.small 43,1),(.small 73,1),(.small 691,1),((.node 1553 3 [(.small 2,4),(.small 97,1)]),1),((.node 1777 5 [(.small 2,4),(.small 3,1),(.small 37,1)]),1),((.node 226199 7 [(.small 2,1),(.small 7,1),(.small 107,1),(.small 151,1)]),1)])),
   (353,(.node 12357675031173993659137 5 [(.small 2,8),(.small 3,1),(.small 277,1),(.small 409,1),(.small 419,1),(.small 523,2),((.node 1239239 11 [(.small 2,1),(.small 7,1),(.small 11,1),(.small 13,1),(.small 619,1)]),1)])),
   (355,(.node 12368822264087981949601 13 [(.small 2,5),(.small 3,1),(.small 5,2),(.small 7,1),(.small 79,1),((.node 67019291 11 [(.small 2,1),(.small 5,1),(.small 13,1),(.small 29,2),(.small 613,1)]),1),((.node 139056773 2 [(.small 2,2),(.small 107,1),(.small 569,1),(.small 571,1)]),1)])),
   (170,(.node 114867968669526711082721 3 [(.small 2,5),(.small 5,1),(.small 17,1),((.node 515639 11 [(.small 2,1),(.small 311,1),(.small 829,1)]),1),((.node 81900071240509 2 [(.small 2,2),(.small 3,2),(.small 71,1),(.small 233,1),(.small 487,1),((.node 282383 5 [(.small 2,1),(.small 271,1),(.small 521,1)]),1)]),1)])),
   (1,(.node 579128595925099445821697 3 [(.small 2,8),(.small 467,8)])),
   (114,(.node 210474138495875041398337 7 [(.small 2,6),(.small 3,1),(.small 11,1),(.small 31,1),(.small 199,1),((.node 16154371142113537 13 [(.small 2,8),(.small 3,2),(.small 37,1),(.small 47,1),(.small 109,1),(.small 113,1),((.node 327343 5 [(.small 2,1),(.small 3,1),(.small 89,1),(.small 613,1)]),1)]),1)])),
   (170,(.node 122296265562396752247041 3 [(.small 2,8),(.small 5,1),(.small 17,1),(.small 593,1),(.small 643,1),((.node 12541 14 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 11,1),(.small 19,1)]),1),((.node 1175320931 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 23,1),(.small 487,1),((.node 1499 2 [(.small 2,1),(.small 7,1),(.small 107,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked463 : checkRows 463 rows463 = true := by decide +kernel

private def rows470 : List (ℕ × Cert) :=
  [(297,(.node 29646588010224298330177 5 [(.small 2,6),(.small 3,1),(.small 19,1),(.small 29,1),((.node 280234687029494653 2 [(.small 2,2),(.small 3,4),(.small 7,1),(.small 13,2),(.small 17,1),(.small 47,1),(.small 59,1),((.node 15509341 10 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 7,1),(.small 11,1),(.small 373,1)]),1)]),1)])),
   (235,(.node 63143701869380370899041 7 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 31,1),(.small 59,1),(.small 269,1),(.small 317,1),((.node 281152726523 2 [(.small 2,1),((.node 140576363261 2 [(.small 2,2),(.small 5,1),(.small 631,1),((.node 11139173 2 [(.small 2,2),(.small 11,1),(.small 383,1),(.small 661,1)]),1)]),1)]),1)])),
   (158,(.node 147163126203470082581537 3 [(.small 2,5),(.small 173,1),((.node 26582934646580578501 2 [(.small 2,2),(.small 3,1),(.small 5,3),(.small 13,1),(.small 47,1),(.small 83,1),(.small 199,1),(.small 379,1),((.node 4633403 2 [(.small 2,1),((.node 1109 2 [(.small 2,2),(.small 277,1)]),1),((.node 2089 7 [(.small 2,3),(.small 3,2),(.small 29,1)]),1)]),1)]),1)])),
   (210,(.node 87047995257246478878721 23 [(.small 2,11),(.small 3,2),(.small 5,1),(.small 11,1),(.small 61,1),(.small 101,1),(.small 107,1),(.small 197,1),((.node 661184113 10 [(.small 2,4),(.small 3,1),((.node 13774669 2 [(.small 2,2),(.small 3,1),((.node 1147889 3 [(.small 2,4),(.small 7,1),(.small 37,1),(.small 277,1)]),1)]),1)]),1)])),
   (200,(.node 99052574076812328244001 3 [(.small 2,5),(.small 5,3),(.small 53,1),(.small 73,1),(.small 149,1),((.node 69959 7 [(.small 2,1),(.small 7,1),(.small 19,1),(.small 263,1)]),1),((.node 614012459 2 [(.small 2,1),(.small 61,1),(.small 103,1),(.small 131,1),(.small 373,1)]),1)])),
   (16,(.node 584107640304763482857921 3 [(.small 2,6),(.small 5,1),(.small 17,1),(.small 331,2),(.small 349,1),((.node 2808100021087 5 [(.small 2,1),(.small 3,2),(.small 971,1),((.node 160664837 2 [(.small 2,2),(.small 19,1),(.small 53,1),((.node 39887 7 [(.small 2,1),(.small 7,2),(.small 11,1),(.small 37,1)]),1)]),1)]),1)])),
   (111,(.node 252636892995716838439297 5 [(.small 2,7),(.small 3,1),(.small 31,1),((.node 21222857274505782799 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 43,1),(.small 167,1),(.small 367,1),((.node 191735959897 14 [(.small 2,3),(.small 3,5),(.small 13,1),(.small 29,1),(.small 431,1),(.small 607,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked470 : checkRows 470 rows470 = true := by decide +kernel

private def rows477 : List (ℕ × Cert) :=
  [(189,(.node 118532139247600894908577 5 [(.small 2,5),(.small 3,2),(.small 11,1),(.small 61,1),(.small 257,1),(.small 271,1),((.node 11213 2 [(.small 2,2),((.node 2803 2 [(.small 2,1),(.small 3,1),(.small 467,1)]),1)]),1),((.node 785410817 3 [(.small 2,8),(.small 53,1),(.small 107,1),(.small 541,1)]),1)])),
   (1,(.node 697691028048069714313217 3 [(.small 2,16),(.small 239,8)])),
   (374,(.node 14099415141750064872001 19 [(.small 2,6),(.small 3,1),(.small 5,3),(.small 101,1),(.small 307,1),((.node 5449 7 [(.small 2,3),(.small 3,1),(.small 227,1)]),1),((.node 3477068921 3 [(.small 2,3),(.small 5,1),(.small 13,1),(.small 397,1),((.node 16843 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 401,1)]),1)]),1)])),
   (335,(.node 23741382057134196880001 3 [(.small 2,7),(.small 5,4),((.node 296767275714177461 2 [(.small 2,2),(.small 5,1),(.small 307,1),((.node 7859119 3 [(.small 2,1),(.small 3,1),(.small 61,1),(.small 109,1),(.small 197,1)]),1),((.node 6149981 2 [(.small 2,2),(.small 5,1),(.small 331,1),(.small 929,1)]),1)]),1)])),
   (226,(.node 87051018588444219344897 3 [(.small 2,11),(.small 7,1),(.small 991,1),((.node 74561 3 [(.small 2,6),(.small 5,1),(.small 233,1)]),1),((.node 82178930761 13 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 157,1),(.small 661,1),((.node 6599 13 [(.small 2,1),((.node 3299 2 [(.small 2,1),(.small 17,1),(.small 97,1)]),1)]),1)]),1)])),
   (391,(.node 12330343704401041525697 3 [(.small 2,6),(.small 7,2),(.small 17,1),(.small 23,1),((.node 10055933001788521 17 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 7,2),(.small 11,1),(.small 19,1),(.small 71,1),(.small 79,1),(.small 149,1),((.node 9791 11 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 89,1)]),1)]),1)])),
   (442,(.node 7228037276899244900641 29 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 7,2),(.small 13,1),(.small 17,1),((.node 463521131330689 7 [(.small 2,7),(.small 3,7),(.small 457,1),(.small 733,1),((.node 4943 7 [(.small 2,1),(.small 7,1),(.small 353,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked477 : checkRows 477 rows477 = true := by decide +kernel

private def rows484 : List (ℕ × Cert) :=
  [(455,(.node 6708897823894569695681 3 [(.small 2,6),(.small 5,1),(.small 71,1),(.small 331,1),((.node 3237719 7 [(.small 2,1),(.small 11,2),(.small 17,1),(.small 787,1)]),1),((.node 275534321 3 [(.small 2,4),(.small 5,1),(.small 97,1),((.node 35507 2 [(.small 2,1),(.small 41,1),(.small 433,1)]),1)]),1)])),
   (56,(.node 491324875321389436964641 67 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 37,1),((.node 27664688925753909739 2 [(.small 2,1),(.small 3,1),(.small 251,1),(.small 373,1),(.small 757,1),((.node 65057310893 14 [(.small 2,2),(.small 7,1),(.small 29,1),(.small 31,1),((.node 2584511 13 [(.small 2,1),(.small 5,1),(.small 17,1),(.small 23,1),(.small 661,1)]),1)]),1)]),1)])),
   (405,(.node 11557782487743131772001 29 [(.small 2,5),(.small 3,4),(.small 5,3),(.small 11,1),(.small 67,1),(.small 199,1),((.node 243225409081 31 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 19,1),((.node 106677811 2 [(.small 2,1),(.small 3,4),(.small 5,1),((.node 131701 6 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 439,1)]),1)]),1)]),1)])),
   (4,(.node 790230593563210224006497 3 [(.small 2,5),(.small 43,1),(.small 823,1),(.small 839,1),((.node 14094901 2 [(.small 2,2),(.small 3,2),(.small 5,2),((.node 15661 2 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 29,1)]),1)]),1),((.node 59008093 5 [(.small 2,2),(.small 3,1),(.small 11,1),(.small 13,1),(.small 137,1),(.small 251,1)]),1)])),
   (447,(.node 7819865791003134063361 7 [(.small 2,8),(.small 3,2),(.small 5,1),(.small 11,3),(.small 53,1),(.small 743,1),((.node 12951023207 10 [(.small 2,1),(.small 11,1),(.small 383,1),((.node 1537031 11 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 89,1),(.small 157,1)]),1)]),1)])),
   (325,(.node 33591871569886537332961 11 [(.small 2,5),(.small 3,4),(.small 5,1),(.small 89,1),(.small 107,2),((.node 39239 7 [(.small 2,1),(.small 23,1),(.small 853,1)]),1),((.node 64826669 2 [(.small 2,2),(.small 337,1),((.node 48091 7 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 7,1),(.small 229,1)]),1)]),1)])),
   (200,(.node 138425564359639863953441 3 [(.small 2,5),(.small 5,1),(.small 47,1),(.small 397,1),((.node 46366888753295951 7 [(.small 2,1),(.small 5,2),(.small 7,2),(.small 157,1),((.node 20113 10 [(.small 2,4),(.small 3,1),(.small 419,1)]),1),((.node 5993291 2 [(.small 2,1),(.small 5,1),(.small 739,1),(.small 811,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked484 : checkRows 484 rows484 = true := by decide +kernel

private def rows491 : List (ℕ × Cert) :=
  [(459,(.node 7654110555210309715297 5 [(.small 2,5),(.small 3,1),(.small 89,1),((.node 895846272847648609 13 [(.small 2,5),(.small 3,1),(.small 29,1),(.small 41,1),(.small 337,1),(.small 457,1),(.small 521,1),((.node 97813 2 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 13,1),(.small 19,1)]),1)]),1)])),
   (226,(.node 110144050219276339576897 5 [(.small 2,6),(.small 3,2),(.small 31,1),(.small 47,1),((.node 131243863698329353 5 [(.small 2,3),(.small 3,1),(.small 23,1),(.small 673,1),((.node 479387 2 [(.small 2,1),(.small 281,1),(.small 853,1)]),1),((.node 736951 19 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 17,3)]),1)]),1)])),
   (62,(.node 535961830955797380975521 3 [(.small 2,5),(.small 5,1),(.small 19,1),((.node 1373321 6 [(.small 2,3),(.small 5,1),(.small 13,1),(.small 19,1),(.small 139,1)]),1),((.node 128377294068203 2 [(.small 2,1),(.small 79,1),(.small 389,1),(.small 769,1),((.node 2716159 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 31,1),(.small 859,1)]),1)]),1)])),
   (159,(.node 225229631699732888939521 11 [(.small 2,10),(.small 3,1),(.small 5,1),((.node 4474697 3 [(.small 2,3),(.small 23,1),(.small 83,1),(.small 293,1)]),1),((.node 3276956513581 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 787,1),((.node 69397639 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 29,2),(.small 809,1)]),1)]),1)])),
   (1,(.node 922744694427920100000001 7 [(.small 2,8),(.small 3,16),(.small 5,8),(.small 11,8)])),
   (475,(.node 7775164797244368479201 3 [(.small 2,5),(.small 5,2),(.small 7,1),(.small 37,1),(.small 53,1),(.small 653,1),((.node 1084253420429 2 [(.small 2,2),(.small 31,1),(.small 151,1),(.small 647,1),((.node 89501 2 [(.small 2,2),(.small 5,3),(.small 179,1)]),1)]),1)])),
   (213,(.node 139851516990128673273697 7 [(.small 2,5),(.small 3,3),(.small 17,1),(.small 71,1),(.small 307,1),((.node 20939 2 [(.small 2,1),(.small 19,2),(.small 29,1)]),1),((.node 20861803799 7 [(.small 2,1),(.small 11,1),(.small 239,1),(.small 839,1),((.node 4729 17 [(.small 2,3),(.small 3,1),(.small 197,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked491 : checkRows 491 rows491 = true := by decide +kernel

private def rows498 : List (ℕ × Cert) :=
  [(210,(.node 147166520109550846501921 38 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 61,1),((.node 659077 6 [(.small 2,2),(.small 3,1),(.small 11,1),((.node 4993 5 [(.small 2,7),(.small 3,1),(.small 13,1)]),1)]),1),((.node 7626087643007 5 [(.small 2,1),(.small 7,2),(.small 29,1),(.small 37,1),(.small 263,1),(.small 313,1),(.small 881,1)]),1)])),
   (17,(.node 864752651451654507462017 3 [(.small 2,7),(.small 17,1),(.small 31,1),(.small 107,1),((.node 8400079 3 [(.small 2,1),(.small 3,3),((.node 155557 2 [(.small 2,2),(.small 3,2),(.small 29,1),(.small 149,1)]),1)]),1),((.node 14262779537 3 [(.small 2,4),(.small 29,1),(.small 37,1),((.node 830777 3 [(.small 2,3),(.small 113,1),(.small 919,1)]),1)]),1)])),
   (257,(.node 93901280052212255164417 5 [(.small 2,11),(.small 3,1),(.small 7,1),((.node 2183344495261631677 2 [(.small 2,2),(.small 3,4),(.small 13,1),(.small 83,1),(.small 131,1),(.small 571,1),((.node 83492681 6 [(.small 2,3),(.small 5,1),(.small 47,1),(.small 89,1),(.small 499,1)]),1)]),1)])),
   (291,(.node 66096422098258551827617 5 [(.small 2,5),(.small 3,2),(.small 47,1),(.small 97,1),((.node 2029 2 [(.small 2,2),(.small 3,1),(.small 13,2)]),1),((.node 1218463 7 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 67,1),(.small 433,1)]),1),((.node 20362049 3 [(.small 2,6),(.small 7,2),(.small 43,1),(.small 151,1)]),1)])),
   (379,(.node 24008471701789211597537 3 [(.small 2,5),(.small 23,1),((.node 32620206116561428801 11 [(.small 2,6),(.small 3,2),(.small 5,2),(.small 191,1),(.small 977,1),((.node 12139373611 3 [(.small 2,1),(.small 3,6),(.small 5,1),(.small 7,1),(.small 13,1),(.small 29,1),(.small 631,1)]),1)]),1)])),
   (308,(.node 57073445590470674536417 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 181,1),((.node 469230511629099863 5 [(.small 2,1),(.small 557,1),((.node 24623 5 [(.small 2,1),(.small 13,1),(.small 947,1)]),1),((.node 17106457721 3 [(.small 2,3),(.small 5,1),(.small 11,1),(.small 19,1),(.small 409,1),((.node 5003 2 [(.small 2,1),(.small 41,1),(.small 61,1)]),1)]),1)]),1)])),
   (497,(.node 8445007085548739472257 3 [(.small 2,7),(.small 7,1),(.small 59,1),(.small 67,1),(.small 797,1),((.node 55823 5 [(.small 2,1),(.small 13,1),(.small 19,1),(.small 113,1)]),1),((.node 53591227 3 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 71,1),((.node 9677 2 [(.small 2,2),(.small 41,1),(.small 59,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked498 : checkRows 498 rows498 = true := by decide +kernel

private def rows505 : List (ℕ × Cert) :=
  [(439,(.node 12839049980191177374017 3 [(.small 2,6),(.small 7,2),(.small 11,1),(.small 269,1),((.node 1383604195712059 10 [(.small 2,1),(.small 3,2),(.small 71,1),(.small 307,1),((.node 1999 3 [(.small 2,1),(.small 3,3),(.small 37,1)]),1),((.node 1764127 3 [(.small 2,1),(.small 3,3),(.small 7,1),(.small 13,1),(.small 359,1)]),1)]),1)])),
   (447,(.node 12126396306232556557057 5 [(.small 2,8),(.small 3,4),((.node 2836633 10 [(.small 2,3),(.small 3,1),(.small 181,1),(.small 653,1)]),1),((.node 206159628187 2 [(.small 2,1),(.small 3,2),(.small 83,1),(.small 193,1),(.small 401,1),((.node 1783 10 [(.small 2,1),(.small 3,4),(.small 11,1)]),1)]),1)])),
   (118,(.node 419121156009895312686337 5 [(.small 2,8),(.small 3,2),(.small 13,1),((.node 5689 11 [(.small 2,3),(.small 3,2),(.small 79,1)]),1),((.node 21199681 7 [(.small 2,6),(.small 3,2),(.small 5,1),(.small 17,1),(.small 433,1)]),1),((.node 116024177 3 [(.small 2,4),(.small 881,1),((.node 8231 11 [(.small 2,1),(.small 5,1),(.small 823,1)]),1)]),1)])),
   (169,(.node 267403999592489465029697 3 [(.small 2,6),(.small 19,2),((.node 464143 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 43,1),(.small 257,1)]),1),((.node 24936122219143 5 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 37,1),(.small 71,1),(.small 79,1),((.node 1053991 7 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 7,2),(.small 239,1)]),1)]),1)])),
   (282,(.node 87084206789368059242497 13 [(.small 2,11),(.small 3,2),(.small 7,1),(.small 37,1),(.small 101,1),(.small 173,1),((.node 1043998074479 19 [(.small 2,1),(.small 73,1),((.node 58207 5 [(.small 2,1),(.small 3,1),(.small 89,1),(.small 109,1)]),1),((.node 122849 3 [(.small 2,5),(.small 11,1),(.small 349,1)]),1)]),1)])),
   (181,(.node 247877043044907423500641 19 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 7,1),((.node 3671 13 [(.small 2,1),(.small 5,1),(.small 367,1)]),1),((.node 9109 10 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 23,1)]),1),((.node 735395025947 2 [(.small 2,1),(.small 7,3),(.small 17,1),(.small 193,1),(.small 397,1),(.small 823,1)]),1)])),
   (1,(.node 1190164977718039050977537 3 [(.small 2,8),(.small 7,8),(.small 73,8)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked505 : checkRows 505 rows505 = true := by decide +kernel

private def rows512 : List (ℕ × Cert) :=
  [(358,(.node 39444603316217429349857 3 [(.small 2,5),(.small 541,1),((.node 17681 3 [(.small 2,4),(.small 5,1),(.small 13,1),(.small 17,1)]),1),((.node 128864568912523 2 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 251,1),((.node 4503549623 5 [(.small 2,1),(.small 11,1),(.small 13,1),(.small 83,1),(.small 193,1),(.small 983,1)]),1)]),1)])),
   (184,(.node 255048535537378077600097 5 [(.small 2,5),(.small 3,1),(.small 317,1),((.node 8380932424335504653 2 [(.small 2,2),(.small 23,2),(.small 601,1),((.node 1097 3 [(.small 2,3),(.small 137,1)]),1),((.node 6007524851 2 [(.small 2,1),(.small 5,2),(.small 67,1),(.small 197,1),((.node 9103 6 [(.small 2,1),(.small 3,1),(.small 37,1),(.small 41,1)]),1)]),1)]),1)])),
   (388,(.node 29014905610056573654017 3 [(.small 2,10),((.node 44207 5 [(.small 2,1),(.small 23,1),(.small 31,2)]),1),((.node 640958869858187 5 [(.small 2,1),(.small 11,1),((.node 29134494084463 5 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 19,1),(.small 131,1),(.small 509,1),((.node 294829 2 [(.small 2,2),(.small 3,1),(.small 79,1),(.small 311,1)]),1)]),1)]),1)])),
   (303,(.node 78966328531909974880897 5 [(.small 2,7),(.small 3,6),(.small 701,1),(.small 953,1),((.node 1266757632761 3 [(.small 2,3),(.small 5,1),((.node 4261 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 71,1)]),1),((.node 7432279 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 311,1),(.small 569,1)]),1)]),1)])),
   (140,(.node 404400635686245987575201 3 [(.small 2,5),(.small 5,2),(.small 47,1),(.small 307,1),(.small 367,1),((.node 5987 2 [(.small 2,1),(.small 41,1),(.small 73,1)]),1),((.node 15944477309 2 [(.small 2,2),(.small 463,1),(.small 853,1),((.node 10093 2 [(.small 2,2),(.small 3,1),(.small 29,2)]),1)]),1)])),
   (362,(.node 42379235123237720843777 3 [(.small 2,9),(.small 353,1),((.node 234481426629103891 2 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 167,1),((.node 15600893321963 2 [(.small 2,1),(.small 13,1),(.small 167,1),(.small 257,1),((.node 13980623 5 [(.small 2,1),(.small 67,1),(.small 101,1),((.node 1033 5 [(.small 2,3),(.small 3,1),(.small 43,1)]),1)]),1)]),1)]),1)])),
   (310,(.node 78117747030066272553281 3 [(.small 2,6),(.small 5,1),(.small 19,1),(.small 179,1),((.node 75465757 2 [(.small 2,2),(.small 3,4),((.node 232919 7 [(.small 2,1),(.small 7,1),(.small 127,1),(.small 131,1)]),1)]),1),((.node 951137197 2 [(.small 2,2),(.small 3,1),(.small 193,1),(.small 463,1),(.small 887,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked512 : checkRows 512 rows512 = true := by decide +kernel

private def rows519 : List (ℕ × Cert) :=
  [(174,(.node 313422394314102464793601 21 [(.small 2,10),(.small 3,3),(.small 5,2),(.small 11,2),(.small 173,1),(.small 827,1),((.node 8093 2 [(.small 2,2),(.small 7,1),(.small 17,2)]),1),((.node 3236531 2 [(.small 2,1),(.small 5,1),(.small 11,1),((.node 29423 5 [(.small 2,1),(.small 47,1),(.small 313,1)]),1)]),1)])),
   (449,(.node 16737834840220474134017 3 [(.small 2,9),(.small 163,1),(.small 317,1),((.node 10718881 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 137,1),(.small 163,1)]),1),((.node 59024593 10 [(.small 2,4),(.small 3,3),(.small 11,1),((.node 12421 7 [(.small 2,2),(.small 3,3),(.small 5,1),(.small 23,1)]),1)]),1)])),
   (40,(.node 1024253517690182029502561 6 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 11,1),(.small 83,1),(.small 157,1),((.node 270799 3 [(.small 2,1),(.small 3,1),(.small 11,2),(.small 373,1)]),1),((.node 23559819307 2 [(.small 2,1),(.small 3,1),(.small 61,1),(.small 263,1),(.small 311,1),(.small 787,1)]),1)])),
   (413,(.node 26299310452837141019297 3 [(.small 2,5),(.small 29,1),((.node 28339774194867608857 5 [(.small 2,3),(.small 3,1),(.small 23,2),(.small 227,1),((.node 100649 3 [(.small 2,3),(.small 23,1),(.small 547,1)]),1),((.node 97699907 2 [(.small 2,1),(.small 23,1),(.small 37,1),(.small 137,1),(.small 419,1)]),1)]),1)])),
   (511,(.node 11461767081197208334337 3 [(.small 2,12),(.small 31,1),(.small 307,1),(.small 337,2),((.node 34361 3 [(.small 2,3),(.small 5,1),(.small 859,1)]),1),((.node 75347 2 [(.small 2,1),(.small 101,1),(.small 373,1)]),1)])),
   (194,(.node 285582748496999598392641 23 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 59,2),((.node 85458784741273939 3 [(.small 2,1),(.small 3,1),(.small 31,1),(.small 109,1),((.node 4215191118737 3 [(.small 2,4),(.small 13,1),(.small 19,1),(.small 31,1),(.small 113,1),((.node 304481 3 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 173,1)]),1)]),1)]),1)])),
   (511,(.node 11879278078124690042881 13 [(.small 2,12),(.small 3,1),(.small 5,1),(.small 7,2),(.small 23,1),(.small 661,1),((.node 259545477691 3 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 107,1),(.small 271,1),((.node 33151 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 13,1),(.small 17,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked519 : checkRows 519 rows519 = true := by decide +kernel

private def rows526 : List (ℕ × Cert) :=
  [(443,(.node 20654034076674027340001 3 [(.small 2,5),(.small 5,4),(.small 71,1),(.small 239,1),((.node 60858135649343 5 [(.small 2,1),(.small 19,1),(.small 47,1),(.small 67,1),((.node 508583641 7 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 19,1),((.node 223063 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 47,1),(.small 113,1)]),1)]),1)]),1)])),
   (84,(.node 790230596041969135023457 5 [(.small 2,5),(.small 3,5),(.small 29,1),(.small 109,1),(.small 331,1),(.small 877,1),((.node 1181 7 [(.small 2,2),(.small 5,1),(.small 59,1)]),1),((.node 93776843 2 [(.small 2,1),(.small 23,1),(.small 59,1),(.small 109,1),(.small 317,1)]),1)])),
   (137,(.node 513218997235491567680321 3 [(.small 2,6),(.small 5,1),(.small 23,1),(.small 593,1),((.node 292711 6 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 11,1),(.small 887,1)]),1),((.node 401727139769 3 [(.small 2,3),(.small 19,1),(.small 29,1),(.small 37,1),(.small 337,1),((.node 7309 6 [(.small 2,2),(.small 3,2),(.small 7,1),(.small 29,1)]),1)]),1)])),
   (511,(.node 12781963882572987559937 3 [(.small 2,12),(.small 137,1),(.small 491,1),((.node 85061 2 [(.small 2,2),(.small 5,1),((.node 4253 2 [(.small 2,2),((.node 1063 3 [(.small 2,1),(.small 3,2),(.small 59,1)]),1)]),1)]),1),((.node 545387393 3 [(.small 2,7),(.small 11,1),(.small 509,1),(.small 761,1)]),1)])),
   (388,(.node 42597973386875993195777 3 [(.small 2,8),(.small 23,1),(.small 31,1),((.node 8297 3 [(.small 2,3),(.small 17,1),(.small 61,1)]),1),((.node 28127967567061 11 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 641,1),((.node 2539 2 [(.small 2,1),(.small 3,3),(.small 47,1)]),1),((.node 288049 7 [(.small 2,4),(.small 3,1),(.small 17,1),(.small 353,1)]),1)]),1)])),
   (120,(.node 625307405085749783568001 7 [(.small 2,7),(.small 3,1),(.small 5,3),(.small 41,1),(.small 103,1),(.small 257,1),((.node 2621 2 [(.small 2,2),(.small 5,1),(.small 131,1)]),1),((.node 4579637561 3 [(.small 2,3),(.small 5,1),(.small 191,1),((.node 599429 2 [(.small 2,2),(.small 277,1),(.small 541,1)]),1)]),1)])),
   (383,(.node 47266150519574870185217 3 [(.small 2,8),(.small 53,1),(.small 103,1),(.small 587,1),((.node 9733 2 [(.small 2,2),(.small 3,1),(.small 811,1)]),1),((.node 5919872449 19 [(.small 2,6),(.small 3,1),(.small 7,1),(.small 683,1),((.node 6449 3 [(.small 2,4),(.small 13,1),(.small 31,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked526 : checkRows 526 rows526 = true := by decide +kernel

private def rows533 : List (ℕ × Cert) :=
  [(417,(.node 32778780699638356631041 14 [(.small 2,9),(.small 3,1),(.small 5,1),(.small 13,1),(.small 23,1),(.small 71,1),(.small 157,1),(.small 647,1),((.node 1979238383 5 [(.small 2,1),(.small 11,2),(.small 587,1),((.node 13933 2 [(.small 2,2),(.small 3,4),(.small 43,1)]),1)]),1)])),
   (323,(.node 96038793401192862099617 3 [(.small 2,5),(.small 11,2),(.small 17,1),(.small 47,1),(.small 311,1),((.node 2801 3 [(.small 2,4),(.small 5,2),(.small 7,1)]),1),((.node 35636173877 2 [(.small 2,2),(.small 31,1),(.small 379,1),(.small 613,1),((.node 1237 2 [(.small 2,2),(.small 3,1),(.small 103,1)]),1)]),1)])),
   (464,(.node 20577871216048138214657 3 [(.small 2,8),(.small 7,1),((.node 29389 2 [(.small 2,2),(.small 3,1),(.small 31,1),(.small 79,1)]),1),((.node 390730785754087 3 [(.small 2,1),(.small 3,2),(.small 251,1),(.small 311,1),((.node 278080807 3 [(.small 2,1),(.small 3,1),(.small 59,1),(.small 809,1),(.small 971,1)]),1)]),1)])),
   (477,(.node 18601065828931137299617 10 [(.small 2,5),(.small 3,1),(.small 11,2),(.small 19,1),(.small 67,1),(.small 211,1),((.node 166739 2 [(.small 2,1),(.small 11,2),(.small 13,1),(.small 53,1)]),1),((.node 35754703 3 [(.small 2,1),(.small 3,1),(.small 163,1),((.node 36559 6 [(.small 2,1),(.small 3,3),(.small 677,1)]),1)]),1)])),
   (517,(.node 14502986372208873375457 7 [(.small 2,5),(.small 3,1),(.small 541,1),((.node 94933 2 [(.small 2,2),(.small 3,4),(.small 293,1)]),1),((.node 2941519524637 6 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 11,3),((.node 26309609 6 [(.small 2,3),(.small 13,1),(.small 17,1),(.small 23,1),(.small 647,1)]),1)]),1)])),
   (275,(.node 171189819157799177090081 6 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 317,1),((.node 306835781398406899 2 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 17,2),(.small 29,1),(.small 167,1),((.node 3321618539 2 [(.small 2,1),(.small 7,1),(.small 37,1),(.small 401,1),((.node 15991 12 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 13,1),(.small 41,1)]),1)]),1)]),1)])),
   (530,(.node 14478340257389728965601 13 [(.small 2,5),(.small 3,2),(.small 5,2),(.small 631,1),((.node 606041 3 [(.small 2,3),(.small 5,1),(.small 109,1),(.small 139,1)]),1),((.node 5258415713 5 [(.small 2,5),(.small 11,1),(.small 653,1),((.node 22877 2 [(.small 2,2),(.small 7,1),(.small 19,1),(.small 43,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked533 : checkRows 533 rows533 = true := by decide +kernel

private def rows540 : List (ℕ × Cert) :=
  [(411,(.node 41420974274182050586081 19 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 7,1),(.small 199,1),(.small 547,1),((.node 113250630804251 2 [(.small 2,1),(.small 5,3),(.small 23,2),((.node 1873 10 [(.small 2,4),(.small 3,2),(.small 13,1)]),1),((.node 457201 11 [(.small 2,4),(.small 3,2),(.small 5,2),(.small 127,1)]),1)]),1)])),
   (344,(.node 89148052435500011521697 3 [(.small 2,5),(.small 353,1),((.node 339558397 2 [(.small 2,2),(.small 3,1),(.small 241,1),((.node 117413 2 [(.small 2,2),(.small 149,1),(.small 197,1)]),1)]),1),((.node 23241957433 5 [(.small 2,3),(.small 3,1),(.small 29,1),((.node 33393617 3 [(.small 2,4),(.small 29,1),(.small 79,1),(.small 911,1)]),1)]),1)])),
   (271,(.node 192779469021572159526017 5 [(.small 2,7),(.small 7,1),(.small 31,1),(.small 47,1),(.small 271,1),((.node 544908932802193 5 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 389,1),((.node 4169030273 3 [(.small 2,7),(.small 11,1),(.small 151,1),((.node 19609 13 [(.small 2,3),(.small 3,1),(.small 19,1),(.small 43,1)]),1)]),1)]),1)])),
   (164,(.node 526761516931460464397537 3 [(.small 2,5),(.small 13,1),(.small 43,1),((.node 7753 10 [(.small 2,3),(.small 3,1),(.small 17,1),(.small 19,1)]),1),((.node 3798240580450049 3 [(.small 2,8),(.small 23,1),(.small 43,1),(.small 691,1),((.node 21710417 3 [(.small 2,4),(.small 7,1),(.small 13,2),(.small 31,1),(.small 37,1)]),1)]),1)])),
   (485,(.node 20774635612503170779361 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 97,1),((.node 17389 2 [(.small 2,2),(.small 3,3),(.small 7,1),(.small 23,1)]),1),((.node 10996868975041 14 [(.small 2,6),(.small 3,3),(.small 5,1),(.small 13,1),((.node 97906597 2 [(.small 2,2),(.small 3,1),(.small 79,1),(.small 139,1),(.small 743,1)]),1)]),1)])),
   (444,(.node 32217079600971558634177 13 [(.small 2,6),(.small 3,4),(.small 11,1),((.node 564974039018160049 7 [(.small 2,4),(.small 3,1),(.small 29,1),(.small 31,1),(.small 487,1),((.node 305917 5 [(.small 2,2),(.small 3,1),(.small 13,1),(.small 37,1),(.small 53,1)]),1),((.node 87881 3 [(.small 2,3),(.small 5,1),(.small 13,3)]),1)]),1)])),
   (300,(.node 156447154652244701169601 7 [(.small 2,6),(.small 3,2),(.small 5,2),(.small 13,1),(.small 109,1),(.small 383,1),((.node 7561 13 [(.small 2,3),(.small 3,3),(.small 5,1),(.small 7,1)]),1),((.node 2647630129 23 [(.small 2,4),(.small 3,1),(.small 11,1),(.small 13,1),(.small 499,1),(.small 773,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked540 : checkRows 540 rows540 = true := by decide +kernel

private def rows547 : List (ℕ × Cert) :=
  [(518,(.node 17469565417485450048257 3 [(.small 2,8),((.node 68240489912052539251 2 [(.small 2,1),(.small 3,1),(.small 5,3),(.small 13,1),(.small 17,1),(.small 103,1),(.small 131,1),(.small 263,1),(.small 349,1),(.small 401,1),(.small 829,1)]),1)])),
   (431,(.node 39898128446678359691137 5 [(.small 2,7),(.small 3,3),(.small 83,1),(.small 751,1),((.node 1201 11 [(.small 2,4),(.small 3,1),(.small 5,2)]),1),((.node 154211852257 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 11,1),((.node 20861993 3 [(.small 2,3),(.small 17,1),(.small 211,1),(.small 727,1)]),1)]),1)])),
   (338,(.node 112650850783510929674177 3 [(.small 2,6),(.small 7,2),(.small 353,1),((.node 1026761 6 [(.small 2,3),(.small 5,1),(.small 7,1),(.small 19,1),(.small 193,1)]),1),((.node 99109287127 3 [(.small 2,1),(.small 3,4),(.small 41,1),((.node 14921603 2 [(.small 2,1),(.small 29,1),(.small 31,1),(.small 43,1),(.small 193,1)]),1)]),1)])),
   (442,(.node 37026682031287589525537 5 [(.small 2,5),(.small 17,1),(.small 19,1),(.small 31,1),(.small 137,1),((.node 5743 10 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 29,1)]),1),((.node 146872747331 6 [(.small 2,1),(.small 5,1),(.small 41,1),(.small 139,1),((.node 2577167 5 [(.small 2,1),(.small 17,1),(.small 229,1),(.small 331,1)]),1)]),1)])),
   (359,(.node 94158151374298518553537 10 [(.small 2,6),(.small 3,2),(.small 7,1),(.small 53,1),((.node 35338033 5 [(.small 2,4),(.small 3,5),(.small 61,1),(.small 149,1)]),1),((.node 12468642077 2 [(.small 2,2),(.small 11,1),((.node 283378229 3 [(.small 2,2),(.small 7,1),(.small 47,1),(.small 349,1),(.small 617,1)]),1)]),1)])),
   (474,(.node 27680612935493057610817 5 [(.small 2,6),(.small 3,2),(.small 79,1),(.small 83,1),((.node 2309 2 [(.small 2,2),(.small 577,1)]),1),((.node 3174125561657 3 [(.small 2,3),(.small 7,1),((.node 56680813601 3 [(.small 2,5),(.small 5,2),(.small 23,1),((.node 3080479 3 [(.small 2,1),(.small 3,1),(.small 691,1),(.small 743,1)]),1)]),1)]),1)])),
   (206,(.node 434311741592816198984417 3 [(.small 2,5),(.small 17,1),((.node 798367172045618012839 11 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 11,1),(.small 13,1),(.small 19,2),(.small 131,1),(.small 293,1),((.node 9593370671 11 [(.small 2,1),(.small 5,1),(.small 13,1),(.small 31,1),((.node 2380489 13 [(.small 2,3),(.small 3,1),(.small 11,1),(.small 71,1),(.small 127,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked547 : checkRows 547 rows547 = true := by decide +kernel

private def rows554 : List (ℕ × Cert) :=
  [(415,(.node 54691384103608459248641 6 [(.small 2,10),(.small 5,1),(.small 79,1),(.small 137,1),(.small 761,1),((.node 1499 2 [(.small 2,1),(.small 7,1),(.small 107,1)]),1),((.node 865197001 13 [(.small 2,3),(.small 3,2),(.small 5,3),(.small 251,1),(.small 383,1)]),1)])),
   (516,(.node 20734248690907674181921 19 [(.small 2,5),(.small 3,3),(.small 5,1),(.small 79,1),((.node 220553 3 [(.small 2,3),(.small 19,1),((.node 1451 2 [(.small 2,1),(.small 5,2),(.small 29,1)]),1)]),1),((.node 275463775513 7 [(.small 2,3),(.small 3,5),(.small 19,1),((.node 7457867 2 [(.small 2,1),(.small 13,1),(.small 17,1),(.small 47,1),(.small 359,1)]),1)]),1)])),
   (344,(.node 122491663447361224185857 3 [(.small 2,11),(.small 109,1),(.small 479,1),((.node 1145551369302577 5 [(.small 2,4),(.small 3,3),(.small 443,1),((.node 43577 3 [(.small 2,3),(.small 13,1),(.small 419,1)]),1),((.node 137363 2 [(.small 2,1),(.small 173,1),(.small 397,1)]),1)]),1)])),
   (189,(.node 540616381569807819217057 5 [(.small 2,5),(.small 3,2),((.node 335213 2 [(.small 2,2),(.small 181,1),(.small 463,1)]),1),((.node 5599843125964849 7 [(.small 2,4),(.small 3,2),(.small 47,1),(.small 83,1),(.small 113,1),(.small 271,1),(.small 367,1),(.small 887,1)]),1)])),
   (125,(.node 937763672496960046951841 6 [(.small 2,5),(.small 5,1),(.small 11,1),(.small 31,1),((.node 17187750595618769189 2 [(.small 2,2),(.small 11,1),(.small 19,1),(.small 463,1),(.small 619,1),((.node 71736655589 2 [(.small 2,2),(.small 13,2),(.small 19,1),(.small 43,1),(.small 193,1),(.small 673,1)]),1)]),1)])),
   (290,(.node 223117496081045595110561 6 [(.small 2,5),(.small 5,1),(.small 29,1),((.node 3235771223 5 [(.small 2,1),(.small 29,1),(.small 193,1),((.node 289063 3 [(.small 2,1),(.small 3,3),(.small 53,1),(.small 101,1)]),1)]),1),((.node 14860651123 2 [(.small 2,1),(.small 3,3),(.small 137,1),((.node 2008739 2 [(.small 2,1),(.small 31,1),(.small 179,1),(.small 181,1)]),1)]),1)])),
   (244,(.node 349955109513342488094497 3 [(.small 2,5),(.small 181,1),(.small 757,1),((.node 79815622676689409 3 [(.small 2,9),(.small 467,1),((.node 4093 2 [(.small 2,2),(.small 3,1),(.small 11,1),(.small 31,1)]),1),((.node 81556639 13 [(.small 2,1),(.small 3,1),(.small 43,1),(.small 283,1),((.node 1117 2 [(.small 2,2),(.small 3,2),(.small 31,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked554 : checkRows 554 rows554 = true := by decide +kernel

private def rows561 : List (ℕ × Cert) :=
  [(381,(.node 92326186950890026743457 5 [(.small 2,5),(.small 3,1),(.small 433,1),(.small 607,1),((.node 80701 2 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 269,1)]),1),((.node 45341737981 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 61,1),(.small 349,1),(.small 461,1)]),1)])),
   (439,(.node 50424277627049497999937 3 [(.small 2,6),(.small 47,1),(.small 487,1),((.node 70130393 3 [(.small 2,3),(.small 37,1),(.small 47,1),(.small 71,2)]),1),((.node 490824937 10 [(.small 2,3),(.small 3,2),(.small 7,1),(.small 911,1),((.node 1069 6 [(.small 2,2),(.small 3,1),(.small 89,1)]),1)]),1)])),
   (107,(.node 1171659398184127398319201 11 [(.small 2,5),(.small 3,3),(.small 5,2),(.small 7,2),(.small 67,1),((.node 3413 2 [(.small 2,2),(.small 853,1)]),1),((.node 4841059921903 3 [(.small 2,1),(.small 3,3),(.small 71,1),(.small 389,1),((.node 3245927 5 [(.small 2,1),(.small 929,1),((.node 1747 2 [(.small 2,1),(.small 3,2),(.small 97,1)]),1)]),1)]),1)])),
   (424,(.node 62070267628739345241601 7 [(.small 2,9),(.small 3,2),(.small 5,2),(.small 47,1),((.node 3611761 7 [(.small 2,4),(.small 3,1),(.small 5,1),(.small 101,1),(.small 149,1)]),1),((.node 3174053749 2 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 61,1),(.small 379,1),(.small 673,1)]),1)])),
   (170,(.node 727423819322929363828481 6 [(.small 2,8),(.small 5,1),(.small 7,1),(.small 17,1),(.small 53,1),((.node 90106208791190513 3 [(.small 2,4),(.small 41,1),(.small 811,1),((.node 169367479157 2 [(.small 2,2),(.small 109,1),((.node 11197 2 [(.small 2,2),(.small 3,2),(.small 311,1)]),1),((.node 34693 6 [(.small 2,2),(.small 3,1),(.small 7,2),(.small 59,1)]),1)]),1)]),1)])),
   (524,(.node 24604700337813423588097 5 [(.small 2,8),(.small 3,1),(.small 7,1),(.small 23,2),(.small 89,1),(.small 683,1),((.node 142328685277 2 [(.small 2,2),(.small 3,3),(.small 53,1),(.small 199,1),((.node 124951 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 7,2),(.small 17,1)]),1)]),1)])),
   (259,(.node 346783326814001243976097 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 19,1),(.small 97,1),((.node 280003590495246851 2 [(.small 2,1),(.small 5,2),(.small 853,1),((.node 6565148663429 2 [(.small 2,2),(.small 23,1),(.small 67,1),(.small 127,1),(.small 389,1),((.node 21559 15 [(.small 2,1),(.small 3,1),((.node 3593 3 [(.small 2,3),(.small 449,1)]),1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked561 : checkRows 561 rows561 = true := by decide +kernel

private def rows568 : List (ℕ × Cert) :=
  [(257,(.node 359653555953529201100801 3 [(.small 2,11),(.small 5,2),(.small 7,1),(.small 61,1),(.small 89,1),(.small 211,1),((.node 876020079073 5 [(.small 2,5),(.small 3,1),(.small 41,1),(.small 83,1),(.small 167,1),((.node 16057 7 [(.small 2,3),(.small 3,2),(.small 223,1)]),1)]),1)])),
   (184,(.node 691875253548212232548321 3 [(.small 2,5),(.small 5,1),(.small 19,1),(.small 137,1),(.small 677,1),((.node 2453832859980517 2 [(.small 2,2),(.small 3,1),(.small 7,1),((.node 8297 3 [(.small 2,3),(.small 17,1),(.small 61,1)]),1),((.node 3520826317 2 [(.small 2,2),(.small 3,2),(.small 7,1),(.small 29,2),(.small 37,1),(.small 449,1)]),1)]),1)])),
   (561,(.node 22617073555582784081281 37 [(.small 2,7),(.small 3,1),(.small 5,1),(.small 17,1),(.small 179,1),(.small 311,1),((.node 17959 6 [(.small 2,1),(.small 3,1),(.small 41,1),(.small 73,1)]),2),((.node 38593 5 [(.small 2,6),(.small 3,2),(.small 67,1)]),1)])),
   (421,(.node 74827864646554531196897 3 [(.small 2,5),(.small 29,1),(.small 37,1),((.node 12239 13 [(.small 2,1),(.small 29,1),(.small 211,1)]),1),((.node 178060552630049 3 [(.small 2,5),(.small 11,1),(.small 47,1),(.small 317,1),((.node 33952201 7 [(.small 2,3),(.small 3,1),(.small 5,2),(.small 71,1),(.small 797,1)]),1)]),1)])),
   (461,(.node 49952391031484961478177 7 [(.small 2,5),(.small 3,1),((.node 2557 2 [(.small 2,2),(.small 3,2),(.small 71,1)]),1),((.node 389773 2 [(.small 2,2),(.small 3,5),(.small 401,1)]),1),((.node 522086625971 2 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 13,1),(.small 743,1),((.node 772169 3 [(.small 2,3),(.small 263,1),(.small 367,1)]),1)]),1)])),
   (399,(.node 98639367402780927709057 10 [(.small 2,7),(.small 3,2),(.small 7,1),(.small 17,3),(.small 29,1),(.small 401,1),(.small 967,1),((.node 1427 2 [(.small 2,1),(.small 23,1),(.small 31,1)]),1),((.node 155153 3 [(.small 2,4),((.node 9697 10 [(.small 2,5),(.small 3,1),(.small 101,1)]),1)]),1)])),
   (527,(.node 28353432731333163404417 3 [(.small 2,7),(.small 151,1),(.small 421,1),((.node 1423 3 [(.small 2,1),(.small 3,2),(.small 79,1)]),1),((.node 5743 10 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 29,1)]),1),((.node 426376163 5 [(.small 2,1),(.small 23,1),(.small 197,1),((.node 47051 2 [(.small 2,1),(.small 5,2),(.small 941,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked568 : checkRows 568 rows568 = true := by decide +kernel

private def rows575 : List (ℕ × Cert) :=
  [(255,(.node 415415568270788816271361 11 [(.small 2,11),(.small 3,1),(.small 5,1),(.small 29,1),(.small 409,1),((.node 1140092926086733 2 [(.small 2,2),(.small 3,1),(.small 71,1),(.small 311,1),(.small 569,1),((.node 7561849 17 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 19,1),(.small 23,1),(.small 103,1)]),1)]),1)])),
   (406,(.node 97692053508907631489377 15 [(.small 2,5),(.small 3,4),((.node 1858463083 5 [(.small 2,1),(.small 3,3),(.small 7,2),(.small 31,1),(.small 139,1),(.small 163,1)]),1),((.node 20280109841 3 [(.small 2,4),(.small 5,1),(.small 197,1),(.small 401,1),((.node 3209 3 [(.small 2,3),(.small 401,1)]),1)]),1)])),
   (311,(.node 257565186667724462284097 3 [(.small 2,6),(.small 79,1),(.small 151,1),((.node 79999 3 [(.small 2,1),(.small 3,1),(.small 67,1),(.small 199,1)]),1),((.node 317983 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 67,1),(.small 113,1)]),1),((.node 13262173 5 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 11,1),(.small 31,1),(.small 463,1)]),1)])),
   (249,(.node 462062451151288438439617 10 [(.small 2,6),(.small 3,2),((.node 802191755470986872291 2 [(.small 2,1),(.small 5,1),(.small 13,1),(.small 37,1),(.small 829,1),((.node 201177120311521 11 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 19,1),(.small 179,1),((.node 123234049 17 [(.small 2,8),(.small 3,5),(.small 7,1),(.small 283,1)]),1)]),1)]),1)])),
   (205,(.node 686102452918581067894561 29 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 7,1),(.small 229,1),((.node 15893509 2 [(.small 2,2),(.small 3,1),(.small 29,1),(.small 109,1),(.small 419,1)]),1),((.node 56104076761 11 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 67,1),(.small 503,1),((.node 13873 5 [(.small 2,4),(.small 3,1),(.small 17,2)]),1)]),1)])),
   (497,(.node 41509833876397927148417 3 [(.small 2,7),(.small 7,1),(.small 11,2),(.small 83,1),(.small 263,1),((.node 17539765167269 2 [(.small 2,2),(.small 73,1),((.node 60067688929 7 [(.small 2,5),(.small 3,1),(.small 13,2),(.small 19,1),((.node 194863 3 [(.small 2,1),(.small 3,1),(.small 47,1),(.small 691,1)]),1)]),1)]),1)])),
   (524,(.node 33481522708845849209857 5 [(.small 2,10),(.small 3,1),(.small 89,1),((.node 122459923297218257 3 [(.small 2,4),(.small 17,2),(.small 19,1),(.small 53,1),(.small 509,1),((.node 51668863 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 443,1),((.node 2777 3 [(.small 2,3),(.small 347,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked575 : checkRows 575 rows575 = true := by decide +kernel

private def rows582 : List (ℕ × Cert) :=
  [(252,(.node 482815105703532677429377 15 [(.small 2,7),(.small 3,1),(.small 11,1),(.small 233,1),((.node 418799869 13 [(.small 2,2),(.small 3,1),((.node 34899989 2 [(.small 2,2),(.small 79,1),(.small 179,1),(.small 617,1)]),1)]),1),((.node 1171371037 2 [(.small 2,2),(.small 3,1),(.small 11,1),(.small 47,1),(.small 349,1),(.small 541,1)]),1)])),
   (311,(.node 288351321796497101413697 3 [(.small 2,6),(.small 23,1),(.small 73,1),(.small 401,1),((.node 6691860882442891 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 7,2),(.small 11,2),((.node 18869 2 [(.small 2,2),(.small 53,1),(.small 89,1)]),1),((.node 664621 7 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 11,1),(.small 19,1),(.small 53,1)]),1)]),1)])),
   (534,(.node 33047595918876106871521 29 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 7,1),(.small 89,1),(.small 97,1),((.node 25939 3 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 131,1)]),1),((.node 43922355661 10 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 17,1),(.small 389,1),((.node 36899 2 [(.small 2,1),(.small 19,1),(.small 971,1)]),1)]),1)])),
   (447,(.node 77087217556987972071937 5 [(.small 2,9),(.small 3,1),(.small 11,1),(.small 659,1),(.small 919,1),((.node 38639 29 [(.small 2,1),((.node 19319 11 [(.small 2,1),(.small 13,1),(.small 743,1)]),1)]),1),((.node 194971739 6 [(.small 2,1),(.small 13,1),(.small 61,1),(.small 269,1),(.small 457,1)]),1)])),
   (257,(.node 495656110731622514231297 3 [(.small 2,11),((.node 17729 3 [(.small 2,6),(.small 277,1)]),1),((.node 13651056761135713 7 [(.small 2,5),(.small 3,1),(.small 17,1),((.node 133813 2 [(.small 2,2),(.small 3,4),(.small 7,1),(.small 59,1)]),1),((.node 62509757 2 [(.small 2,2),(.small 109,1),(.small 311,1),(.small 461,1)]),1)]),1)])),
   (408,(.node 120541957423651926829057 5 [(.small 2,11),(.small 3,1),(.small 13,2),(.small 17,1),(.small 293,1),(.small 433,1),((.node 53826468827 5 [(.small 2,1),(.small 13,1),((.node 2347 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 23,1)]),1),((.node 882083 2 [(.small 2,1),((.node 441041 3 [(.small 2,4),(.small 5,1),(.small 37,1),(.small 149,1)]),1)]),1)]),1)])),
   (204,(.node 803349159543596661712417 5 [(.small 2,5),(.small 3,5),(.small 7,1),(.small 17,1),(.small 67,1),(.small 337,1),((.node 38450007316991 7 [(.small 2,1),(.small 5,1),((.node 12619 2 [(.small 2,1),(.small 3,2),(.small 701,1)]),1),((.node 304699321 7 [(.small 2,3),(.small 3,4),(.small 5,1),(.small 157,1),(.small 599,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked582 : checkRows 582 rows582 = true := by decide +kernel

private def rows589 : List (ℕ × Cert) :=
  [(488,(.node 55194891185033427690017 3 [(.small 2,5),(.small 7,1),(.small 11,3),(.small 53,1),((.node 3492986748775913 3 [(.small 2,3),(.small 41,1),(.small 919,1),((.node 11587975891 2 [(.small 2,1),(.small 3,1),(.small 5,1),((.node 386265863 5 [(.small 2,1),(.small 103,1),((.node 1875077 2 [(.small 2,2),(.small 7,1),(.small 167,1),(.small 401,1)]),1)]),1)]),1)]),1)])),
   (510,(.node 45670959550654011202561 19 [(.small 2,10),(.small 3,1),(.small 5,1),(.small 17,1),(.small 103,1),(.small 137,1),(.small 331,1),(.small 673,1),((.node 3001 14 [(.small 2,3),(.small 3,1),(.small 5,3)]),1),((.node 18541 6 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 103,1)]),1)])),
   (534,(.node 38086365845080676805697 5 [(.small 2,6),(.small 3,4),(.small 7,1),(.small 43,1),(.small 137,1),((.node 4721 6 [(.small 2,4),(.small 5,1),(.small 59,1)]),1),((.node 13049 3 [(.small 2,3),(.small 7,1),(.small 233,1)]),1),((.node 2892053 2 [(.small 2,2),(.small 31,1),(.small 83,1),(.small 281,1)]),1)])),
   (277,(.node 462082334627646928384097 3 [(.small 2,5),(.small 53,1),(.small 137,1),((.node 1988716837503645023 5 [(.small 2,1),(.small 337,1),((.node 11987 2 [(.small 2,1),(.small 13,1),(.small 461,1)]),1),((.node 246151535269 6 [(.small 2,2),(.small 3,1),(.small 839,1),((.node 24448901 2 [(.small 2,2),(.small 5,2),(.small 7,1),(.small 53,1),(.small 659,1)]),1)]),1)]),1)])),
   (201,(.node 893339659421873624878657 5 [(.small 2,6),(.small 3,1),(.small 23,1),(.small 929,1),((.node 303075361 23 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 7,1),(.small 107,1),(.small 281,1)]),1),((.node 718490789 2 [(.small 2,2),(.small 17,1),(.small 257,1),((.node 41113 5 [(.small 2,3),(.small 3,2),(.small 571,1)]),1)]),1)])),
   (215,(.node 809979641251773511547201 3 [(.small 2,6),(.small 5,2),(.small 19,2),((.node 89653 17 [(.small 2,2),(.small 3,1),(.small 31,1),(.small 241,1)]),1),((.node 15641633001649 13 [(.small 2,4),(.small 3,1),(.small 19,1),((.node 17150913379 2 [(.small 2,1),(.small 3,3),(.small 23,1),(.small 191,1),(.small 197,1),(.small 367,1)]),1)]),1)])),
   (568,(.node 33527597560173043632257 5 [(.small 2,7),(.small 7,1),(.small 43,1),(.small 61,1),(.small 89,1),(.small 103,1),(.small 503,1),((.node 3093861857 3 [(.small 2,5),(.small 37,1),(.small 47,1),(.small 53,1),((.node 1049 3 [(.small 2,3),(.small 131,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked589 : checkRows 589 rows589 = true := by decide +kernel

private def rows596 : List (ℕ × Cert) :=
  [(224,(.node 777309110334130360862017 10 [(.small 2,6),(.small 3,2),(.small 23,1),(.small 523,1),((.node 112186797175074929 3 [(.small 2,4),(.small 59,1),(.small 293,1),((.node 405603911809 7 [(.small 2,7),(.small 3,3),(.small 47,1),(.small 811,1),((.node 3079 6 [(.small 2,1),(.small 3,4),(.small 19,1)]),1)]),1)]),1)])),
   (453,(.node 93655483630186809674977 5 [(.small 2,5),(.small 3,1),(.small 59,1),(.small 443,1),(.small 701,1),((.node 128321 3 [(.small 2,6),(.small 5,1),(.small 401,1)]),1),((.node 414944953 5 [(.small 2,3),(.small 3,1),(.small 19,2),(.small 47,1),((.node 1019 2 [(.small 2,1),(.small 509,1)]),1)]),1)])),
   (214,(.node 871827038187204568088897 3 [(.small 2,6),(.small 463,1),((.node 21011 2 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 191,1)]),1),((.node 93113 3 [(.small 2,3),(.small 103,1),(.small 113,1)]),1),((.node 15038770321 29 [(.small 2,4),(.small 3,2),(.small 5,1),(.small 7,2),(.small 439,1),(.small 971,1)]),1)])),
   (221,(.node 836977514810992192814497 5 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 73,1),(.small 269,1),((.node 26116711787415619 2 [(.small 2,1),(.small 3,5),(.small 283,1),(.small 593,1),((.node 320214577 5 [(.small 2,4),(.small 3,1),(.small 11,1),(.small 37,2),(.small 443,1)]),1)]),1)])),
   (376,(.node 215000411513777371128001 14 [(.small 2,6),(.small 3,1),(.small 5,3),(.small 389,1),((.node 25782181 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 241,1),((.node 1783 10 [(.small 2,1),(.small 3,4),(.small 11,1)]),1)]),1),((.node 893220733 2 [(.small 2,2),(.small 3,2),(.small 17,1),(.small 23,2),(.small 31,1),(.small 89,1)]),1)])),
   (268,(.node 584134252356075539915201 3 [(.small 2,6),(.small 5,2),(.small 17,1),((.node 21475523983679247791 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 11,1),((.node 1439 7 [(.small 2,1),(.small 719,1)]),1),((.node 453553 10 [(.small 2,4),(.small 3,1),(.small 11,1),(.small 859,1)]),1),((.node 42733081 11 [(.small 2,3),(.small 3,2),(.small 5,1),(.small 13,1),(.small 23,1),(.small 397,1)]),1)]),1)])),
   (207,(.node 984114924149344417289857 15 [(.small 2,7),(.small 3,3),(.small 107,1),(.small 293,1),((.node 9082819550816801 7 [(.small 2,5),(.small 5,2),(.small 23,1),(.small 103,2),(.small 811,1),((.node 57373 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 683,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked596 : checkRows 596 rows596 = true := by decide +kernel

private def rows603 : List (ℕ × Cert) :=
  [(201,(.node 1049022851366797058289217 10 [(.small 2,6),(.small 3,1),(.small 7,2),(.small 67,1),((.node 475417 5 [(.small 2,3),(.small 3,3),(.small 31,1),(.small 71,1)]),1),((.node 3500564869993 10 [(.small 2,3),(.small 3,1),(.small 29,2),(.small 139,1),(.small 599,1),((.node 2083 2 [(.small 2,1),(.small 3,1),(.small 347,1)]),1)]),1)])),
   (410,(.node 166900252633475445913601 3 [(.small 2,11),(.small 5,2),(.small 17,1),(.small 509,1),((.node 1033 5 [(.small 2,3),(.small 3,1),(.small 43,1)]),1),((.node 364686769547 2 [(.small 2,1),(.small 11,1),(.small 23,1),(.small 97,1),((.node 7430153 3 [(.small 2,3),((.node 928769 3 [(.small 2,10),(.small 907,1)]),1)]),1)]),1)])),
   (452,(.node 111879482588405658451777 5 [(.small 2,6),(.small 3,1),(.small 11,1),(.small 101,1),(.small 263,1),((.node 1097 3 [(.small 2,3),(.small 137,1)]),1),((.node 1817911703143 3 [(.small 2,1),(.small 3,2),(.small 53,1),(.small 887,1),((.node 2148329 3 [(.small 2,3),(.small 7,1),(.small 13,2),(.small 227,1)]),1)]),1)])),
   (505,(.node 67364309591887808399041 11 [(.small 2,6),(.small 3,2),(.small 5,1),(.small 101,1),(.small 157,1),((.node 1097 3 [(.small 2,3),(.small 137,1)]),1),((.node 1344651440927 5 [(.small 2,1),(.small 823,1),(.small 857,1),(.small 941,1),((.node 1013 3 [(.small 2,2),(.small 11,1),(.small 23,1)]),1)]),1)])),
   (604,(.node 37136736151235654048417 3 [(.small 2,5),(.small 7,1),(.small 31,1),(.small 179,1),((.node 19013 2 [(.small 2,2),(.small 7,2),(.small 97,1)]),1),((.node 1571412996707 2 [(.small 2,1),(.small 7,2),(.small 257,1),((.node 62392321 11 [(.small 2,11),(.small 3,2),(.small 5,1),(.small 677,1)]),1)]),1)])),
   (553,(.node 46533023658176985649217 3 [(.small 2,6),(.small 7,1),(.small 31,1),(.small 419,1),(.small 919,1),((.node 55721 3 [(.small 2,3),(.small 5,1),(.small 7,1),(.small 199,1)]),1),((.node 156161197 5 [(.small 2,2),(.small 3,4),(.small 79,1),((.node 6101 2 [(.small 2,2),(.small 5,2),(.small 61,1)]),1)]),1)])),
   (365,(.node 283234577949949982947361 6 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 11,1),(.small 61,1),(.small 73,1),(.small 83,1),(.small 167,1),(.small 661,1),(.small 761,1),((.node 740461 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 7,1),(.small 41,1),(.small 43,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked603 : checkRows 603 rows603 = true := by decide +kernel

private def rows610 : List (ℕ × Cert) :=
  [(521,(.node 63076784300687024023361 6 [(.small 2,6),(.small 5,1),(.small 271,1),(.small 809,1),((.node 899087073648607 3 [(.small 2,1),(.small 3,2),((.node 1059941 3 [(.small 2,2),(.small 5,1),(.small 7,1),(.small 67,1),(.small 113,1)]),1),((.node 47124587 2 [(.small 2,1),(.small 239,1),(.small 311,1),(.small 317,1)]),1)]),1)])),
   (469,(.node 106805889336965311962977 3 [(.small 2,5),(.small 13,1),(.small 971,1),((.node 1235369 3 [(.small 2,3),(.small 307,1),(.small 503,1)]),1),((.node 214035563789 2 [(.small 2,2),(.small 97,1),(.small 239,1),((.node 2308109 3 [(.small 2,2),(.small 11,1),((.node 52457 3 [(.small 2,3),(.small 79,1),(.small 83,1)]),1)]),1)]),1)])),
   (289,(.node 589172762012183162747137 5 [(.small 2,8),(.small 3,2),(.small 7,1),(.small 17,1),(.small 419,1),((.node 11833 5 [(.small 2,3),(.small 3,1),(.small 17,1),(.small 29,1)]),1),((.node 1584949 6 [(.small 2,2),(.small 3,1),(.small 269,1),(.small 491,1)]),1),((.node 273457 10 [(.small 2,4),(.small 3,4),(.small 211,1)]),1)])),
   (458,(.node 124231650328776179251457 3 [(.small 2,8),((.node 1097 3 [(.small 2,3),(.small 137,1)]),1),((.node 1523 2 [(.small 2,1),(.small 761,1)]),1),((.node 290459615639371 10 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 97,1),(.small 443,1),(.small 509,1),(.small 599,1),(.small 739,1)]),1)])),
   (413,(.node 197418273388544891910817 5 [(.small 2,5),(.small 3,2),(.small 379,1),((.node 1808654659452368183 5 [(.small 2,1),(.small 7,1),(.small 13,1),((.node 9937662964024001 3 [(.small 2,6),(.small 5,3),(.small 163,1),(.small 521,1),((.node 1877 2 [(.small 2,2),(.small 7,1),(.small 67,1)]),1),((.node 7793 3 [(.small 2,4),(.small 487,1)]),1)]),1)]),1)])),
   (367,(.node 310863659866952865108097 5 [(.small 2,7),(.small 3,1),(.small 127,1),(.small 139,1),(.small 617,1),(.small 709,1),((.node 104830778491 10 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 739,1),((.node 4728497 3 [(.small 2,4),(.small 59,1),((.node 5009 3 [(.small 2,4),(.small 313,1)]),1)]),1)]),1)])),
   (221,(.node 1100135923878133504490657 6 [(.small 2,5),(.small 11,1),(.small 17,1),(.small 353,1),((.node 520810889415274303 3 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 59,1),(.small 163,2),((.node 4259496179 2 [(.small 2,1),(.small 7,1),(.small 23,1),(.small 131,1),(.small 241,1),(.small 419,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked610 : checkRows 610 rows610 = true := by decide +kernel

private def rows617 : List (ℕ × Cert) :=
  [(493,(.node 95371767376580956458017 3 [(.small 2,5),(.small 29,1),(.small 223,1),((.node 5411227 5 [(.small 2,1),(.small 3,1),(.small 29,1),(.small 137,1),(.small 227,1)]),1),((.node 85166978257 5 [(.small 2,4),(.small 3,5),(.small 127,1),(.small 173,1),(.small 997,1)]),1)])),
   (516,(.node 78052486498084655600257 10 [(.small 2,7),(.small 3,2),(.small 103,1),(.small 773,1),((.node 850976456996287 6 [(.small 2,1),(.small 3,3),(.small 173,1),(.small 691,1),((.node 131825563 5 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 79,1),(.small 131,1),(.small 193,1)]),1)]),1)])),
   (526,(.node 72650580113717470674497 3 [(.small 2,6),(.small 31,1),(.small 593,1),((.node 82550893 11 [(.small 2,2),(.small 3,1),(.small 31,1),(.small 53,2),(.small 79,1)]),1),((.node 748033331 2 [(.small 2,1),(.small 5,1),(.small 11,1),((.node 1097 3 [(.small 2,3),(.small 137,1)]),1),((.node 6199 3 [(.small 2,1),(.small 3,1),((.node 1033 5 [(.small 2,3),(.small 3,1),(.small 43,1)]),1)]),1)]),1)])),
   (480,(.node 115298432174465635634881 14 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 11,3),(.small 43,1),(.small 379,1),(.small 743,1),((.node 20641 7 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 43,1)]),1),((.node 361033 5 [(.small 2,3),(.small 3,1),(.small 7,2),(.small 307,1)]),1)])),
   (542,(.node 65757369864432414714017 3 [(.small 2,5),(.small 109,1),((.node 18852456956545990457 3 [(.small 2,3),(.small 7,3),((.node 6870428920024049 3 [(.small 2,4),(.small 109,1),((.node 828649 7 [(.small 2,3),(.small 3,2),(.small 17,1),(.small 677,1)]),1),((.node 4754083 2 [(.small 2,1),(.small 3,1),(.small 811,1),(.small 977,1)]),1)]),1)]),1)])),
   (299,(.node 641464080973558059984737 3 [(.small 2,5),(.small 337,1),((.node 60649 11 [(.small 2,3),(.small 3,1),(.small 7,1),(.small 19,2)]),1),((.node 980773717524371 6 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 11,1),((.node 49307 2 [(.small 2,1),(.small 89,1),(.small 277,1)]),1),((.node 25832683 2 [(.small 2,1),(.small 3,4),(.small 181,1),(.small 881,1)]),1)]),1)])),
   (444,(.node 174382184742334479113377 5 [(.small 2,5),(.small 3,1),(.small 107,1),((.node 16976458795009197733 6 [(.small 2,2),(.small 3,1),(.small 23,1),(.small 521,1),((.node 684329 3 [(.small 2,3),(.small 113,1),(.small 757,1)]),1),((.node 172518373 5 [(.small 2,2),(.small 3,2),(.small 13,1),(.small 449,1),(.small 821,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked617 : checkRows 617 rows617 = true := by decide +kernel

private def rows624 : List (ℕ × Cert) :=
  [(535,(.node 74255496477580855222081 11 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 17,1),(.small 409,1),((.node 10169 3 [(.small 2,3),(.small 31,1),(.small 41,1)]),1),((.node 190979 6 [(.small 2,1),(.small 17,1),(.small 41,1),(.small 137,1)]),1),((.node 5728241 6 [(.small 2,4),(.small 5,1),(.small 7,1),(.small 53,1),(.small 193,1)]),1)])),
   (586,(.node 52150185752342297740481 3 [(.small 2,6),(.small 5,1),((.node 20347619 2 [(.small 2,1),(.small 29,1),(.small 461,1),(.small 761,1)]),1),((.node 8009258010781 10 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 13,1),(.small 67,1),(.small 151,1),((.node 1014953 3 [(.small 2,3),(.small 293,1),(.small 433,1)]),1)]),1)])),
   (594,(.node 51068522608451824482337 10 [(.small 2,5),(.small 3,1),(.small 11,1),(.small 19,1),(.small 827,1),((.node 2909 2 [(.small 2,2),(.small 727,1)]),1),((.node 172283 5 [(.small 2,1),(.small 11,1),(.small 41,1),(.small 191,1)]),1),((.node 6141071 19 [(.small 2,1),(.small 5,1),(.small 13,1),(.small 97,1),(.small 487,1)]),1)])),
   (538,(.node 76866607269233385512737 7 [(.small 2,5),(.small 3,1),(.small 19,1),(.small 139,1),(.small 887,1),((.node 341801889005173 2 [(.small 2,2),(.small 3,1),((.node 24077 2 [(.small 2,2),(.small 13,1),(.small 463,1)]),1),((.node 1183016603 5 [(.small 2,1),(.small 43,1),(.small 47,1),(.small 541,2)]),1)]),1)])),
   (520,(.node 92390185824455978878721 3 [(.small 2,8),(.small 5,1),(.small 7,1),(.small 499,1),((.node 327493 2 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 827,1)]),1),((.node 63097952051 2 [(.small 2,1),(.small 5,2),(.small 7,1),(.small 29,1),(.small 71,1),((.node 87557 3 [(.small 2,2),(.small 7,1),(.small 53,1),(.small 59,1)]),1)]),1)])),
   (408,(.node 275833585507755993520417 5 [(.small 2,5),(.small 3,1),(.small 17,1),(.small 37,1),(.small 43,1),(.small 701,1),(.small 967,1),((.node 6991 6 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 233,1)]),1),((.node 22416769 39 [(.small 2,7),(.small 3,2),(.small 11,1),(.small 29,1),(.small 61,1)]),1)])),
   (601,(.node 53025480158613706084801 13 [(.small 2,6),(.small 3,1),(.small 5,2),(.small 47,1),(.small 139,1),(.small 601,1),(.small 821,1),((.node 3426991957 2 [(.small 2,2),(.small 3,3),(.small 61,1),(.small 643,1),(.small 809,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked624 : checkRows 624 rows624 = true := by decide +kernel

private def rows631 : List (ℕ × Cert) :=
  [(545,(.node 78414480161083622310401 3 [(.small 2,9),(.small 5,2),(.small 29,1),(.small 31,1),(.small 149,1),(.small 821,1),((.node 4219 2 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 37,1)]),1),((.node 13203457 5 [(.small 2,11),(.small 3,1),(.small 7,1),(.small 307,1)]),1)])),
   (269,(.node 968471850755953138284577 7 [(.small 2,5),(.small 3,3),(.small 23,2),(.small 37,1),((.node 1258993 5 [(.small 2,4),(.small 3,2),(.small 7,1),((.node 1249 7 [(.small 2,5),(.small 3,1),(.small 13,1)]),1)]),1),((.node 45487550231 7 [(.small 2,1),(.small 5,1),(.small 31,1),(.small 89,1),((.node 1648697 3 [(.small 2,3),(.small 7,1),(.small 59,1),(.small 499,1)]),1)]),1)])),
   (443,(.node 214012055554722077687777 3 [(.small 2,5),(.small 7,1),(.small 43,1),(.small 239,1),(.small 863,1),((.node 259867 2 [(.small 2,1),(.small 3,2),((.node 14437 5 [(.small 2,2),(.small 3,2),(.small 401,1)]),1)]),1),((.node 414535697 3 [(.small 2,4),(.small 137,1),(.small 281,1),(.small 673,1)]),1)])),
   (532,(.node 93460637027065611978497 3 [(.small 2,8),(.small 37,1),(.small 103,1),((.node 75511 3 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 839,1)]),1),((.node 1268643506971 15 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 7,1),(.small 113,1),((.node 53461589 2 [(.small 2,2),(.small 89,1),(.small 263,1),(.small 571,1)]),1)]),1)])),
   (474,(.node 165352722582177772050337 5 [(.small 2,5),(.small 3,1),(.small 83,1),(.small 271,1),(.small 443,1),((.node 16607 5 [(.small 2,1),(.small 19,2),(.small 23,1)]),1),((.node 10408731887 10 [(.small 2,1),(.small 7,1),(.small 19,1),(.small 37,1),(.small 181,1),((.node 5843 2 [(.small 2,1),(.small 23,1),(.small 127,1)]),1)]),1)])),
   (610,(.node 56505049722829342989121 7 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 13,1),(.small 17,1),((.node 3449 3 [(.small 2,3),(.small 431,1)]),1),((.node 844279 3 [(.small 2,1),(.small 3,1),(.small 223,1),(.small 631,1)]),1),((.node 91462817 3 [(.small 2,5),(.small 37,1),((.node 77249 3 [(.small 2,6),(.small 17,1),(.small 71,1)]),1)]),1)])),
   (338,(.node 594348564869915412970817 3 [(.small 2,6),(.small 13,1),((.node 714361255853263717513 7 [(.small 2,3),(.small 3,1),(.small 11,1),(.small 43,1),(.small 127,1),(.small 751,1),((.node 26737 10 [(.small 2,4),(.small 3,1),(.small 557,1)]),1),((.node 24676819 3 [(.small 2,1),(.small 3,1),(.small 61,1),(.small 191,1),(.small 353,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked631 : checkRows 631 rows631 = true := by decide +kernel

private def rows638 : List (ℕ × Cert) :=
  [(613,(.node 57725294479547204222177 3 [(.small 2,5),(.small 101,1),(.small 179,1),((.node 99779603544767417 3 [(.small 2,3),(.small 17,1),(.small 23,1),((.node 31898850238097 3 [(.small 2,4),(.small 53,1),((.node 7993 5 [(.small 2,3),(.small 3,3),(.small 37,1)]),1),((.node 4706189 2 [(.small 2,2),(.small 53,1),(.small 79,1),(.small 281,1)]),1)]),1)]),1)])),
   (569,(.node 75562833974747051784641 6 [(.small 2,6),(.small 5,1),(.small 23,1),(.small 71,1),((.node 20267671 13 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 101,1),((.node 6689 3 [(.small 2,5),(.small 11,1),(.small 19,1)]),1)]),1),((.node 7134576989 2 [(.small 2,2),(.small 7,3),(.small 11,1),(.small 19,1),(.small 139,1),(.small 179,1)]),1)])),
   (457,(.node 214431274397005249197377 5 [(.small 2,6),(.small 7,1),(.small 227,1),((.node 41609 3 [(.small 2,3),(.small 7,1),(.small 743,1)]),1),((.node 50675375688409 7 [(.small 2,3),(.small 3,2),(.small 19,1),(.small 41,1),(.small 79,1),((.node 11436679 3 [(.small 2,1),(.small 3,2),(.small 11,2),(.small 59,1),(.small 89,1)]),1)]),1)])),
   (484,(.node 169113121606902411056897 3 [(.small 2,8),(.small 17,1),((.node 3056129 3 [(.small 2,9),(.small 47,1),(.small 127,1)]),1),((.node 12715010918887 5 [(.small 2,1),(.small 3,1),(.small 17,2),(.small 19,1),(.small 137,1),((.node 2817043 2 [(.small 2,1),(.small 3,1),(.small 653,1),(.small 719,1)]),1)]),1)])),
   (622,(.node 59738190153643141045057 5 [(.small 2,6),(.small 3,3),((.node 54437 2 [(.small 2,2),(.small 31,1),(.small 439,1)]),1),((.node 4225841 3 [(.small 2,4),(.small 5,1),(.small 101,1),(.small 523,1)]),1),((.node 150279931 2 [(.small 2,1),(.small 3,2),(.small 5,1),(.small 19,1),(.small 23,1),((.node 3821 3 [(.small 2,2),(.small 5,1),(.small 191,1)]),1)]),1)])),
   (551,(.node 94599805389611949739457 3 [(.small 2,6),(.small 23,1),(.small 137,1),(.small 193,1),((.node 2430549984481753 5 [(.small 2,3),(.small 3,1),(.small 7,1),((.node 6043 5 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 53,1)]),1),((.node 17623 3 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 89,1)]),1),((.node 135851 2 [(.small 2,1),(.small 5,2),(.small 11,1),(.small 13,1),(.small 19,1)]),1)]),1)])),
   (394,(.node 412283961846884753655041 3 [(.small 2,8),(.small 5,1),(.small 11,2),(.small 73,1),(.small 907,1),((.node 114493 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 29,1),(.small 47,1)]),1),((.node 351149471 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 79,1),((.node 63499 3 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 557,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked638 : checkRows 638 rows638 = true := by decide +kernel

private def rows645 : List (ℕ × Cert) :=
  [(436,(.node 286886587966857522185281 21 [(.small 2,6),(.small 3,1),(.small 5,1),(.small 19,1),(.small 53,1),(.small 409,1),((.node 10584809 3 [(.small 2,3),(.small 13,2),((.node 7829 2 [(.small 2,2),(.small 19,1),(.small 103,1)]),1)]),1),((.node 68549329 11 [(.small 2,4),(.small 3,8),(.small 653,1)]),1)])),
   (646,(.node 61035921090244227752897 3 [(.small 2,6),(.small 17,1),(.small 19,1),(.small 647,1),((.node 17807 5 [(.small 2,1),(.small 29,1),(.small 307,1)]),1),((.node 907297 5 [(.small 2,5),(.small 3,1),(.small 13,1),(.small 727,1)]),1),((.node 282461 2 [(.small 2,2),(.small 5,1),(.small 29,1),(.small 487,1)]),1)])),
   (614,(.node 66456734849854484632897 10 [(.small 2,6),(.small 3,1),(.small 7,2),(.small 97,1),(.small 173,1),((.node 420943544439827 2 [(.small 2,1),(.small 103,1),(.small 283,1),((.node 7220548637 2 [(.small 2,2),(.small 7,1),(.small 199,1),(.small 353,1),((.node 3671 13 [(.small 2,1),(.small 5,1),(.small 367,1)]),1)]),1)]),1)])),
   (488,(.node 186696079018853995518017 3 [(.small 2,6),(.small 83,1),(.small 941,1),((.node 37349733488721223 10 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 313,1),(.small 631,1),((.node 1854016687 3 [(.small 2,1),(.small 3,2),(.small 103,1),(.small 293,1),((.node 3413 2 [(.small 2,2),(.small 853,1)]),1)]),1)]),1)])),
   (364,(.node 584415825001257053970881 3 [(.small 2,6),(.small 5,1),(.small 11,2),(.small 13,1),((.node 2422224221 2 [(.small 2,2),(.small 5,1),(.small 13,1),(.small 103,1),(.small 151,1),(.small 599,1)]),1),((.node 479323723 2 [(.small 2,1),(.small 3,1),((.node 79887287 5 [(.small 2,1),(.small 19,1),(.small 29,1),((.node 72493 2 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 863,1)]),1)]),1)]),1)])),
   (420,(.node 363885227685564712122241 29 [(.small 2,7),(.small 3,2),(.small 5,1),(.small 7,2),(.small 19,1),((.node 67856625881214329 3 [(.small 2,3),((.node 8482078235151791 7 [(.small 2,1),(.small 5,1),(.small 769,1),((.node 4637 2 [(.small 2,2),(.small 19,1),(.small 61,1)]),1),((.node 237869543 5 [(.small 2,1),(.small 17,2),(.small 23,1),(.small 29,1),(.small 617,1)]),1)]),1)]),1)])),
   (291,(.node 1100181654940299343686817 10 [(.small 2,5),(.small 3,1),(.small 19,1),(.small 103,1),(.small 353,1),(.small 359,1),(.small 467,1),((.node 2339 2 [(.small 2,1),(.small 7,1),(.small 167,1)]),1),((.node 42304453 2 [(.small 2,2),(.small 3,1),(.small 23,1),((.node 153277 2 [(.small 2,2),(.small 3,1),(.small 53,1),(.small 241,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked645 : checkRows 645 rows645 = true := by decide +kernel

private def rows652 : List (ℕ × Cert) :=
  [(574,(.node 93318115324488505678817 3 [(.small 2,5),(.small 17,1),((.node 171540653170015635439 3 [(.small 2,1),(.small 3,1),(.small 61,1),(.small 107,1),(.small 257,1),((.node 8707 5 [(.small 2,1),(.small 3,1),((.node 1451 2 [(.small 2,1),(.small 5,2),(.small 29,1)]),1)]),1),((.node 13709 2 [(.small 2,2),(.small 23,1),(.small 149,1)]),1),((.node 142789 2 [(.small 2,2),(.small 3,1),(.small 73,1),(.small 163,1)]),1)]),1)])),
   (284,(.node 1199555625580953528754177 5 [(.small 2,13),(.small 3,1),(.small 67,1),(.small 223,1),((.node 8053 2 [(.small 2,2),(.small 3,1),(.small 11,1),(.small 61,1)]),1),((.node 135893 2 [(.small 2,2),(.small 53,1),(.small 641,1)]),1),((.node 2985209 3 [(.small 2,3),((.node 373151 11 [(.small 2,1),(.small 5,2),(.small 17,1),(.small 439,1)]),1)]),1)])),
   (296,(.node 1108915981824555450530657 3 [(.small 2,5),(.small 7,4),(.small 31,1),(.small 331,1),((.node 475973 2 [(.small 2,2),(.small 7,1),(.small 89,1),(.small 191,1)]),1),((.node 2955183811 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 19,1),(.small 29,1),(.small 31,1),(.small 73,1),(.small 79,1)]),1)])),
   (449,(.node 306482145615244194762497 3 [(.small 2,8),(.small 11,1),(.small 383,1),((.node 284167073655245107 3 [(.small 2,1),(.small 3,2),(.small 17,1),(.small 47,1),(.small 331,1),((.node 261757 5 [(.small 2,2),(.small 3,2),(.small 11,1),(.small 661,1)]),1),((.node 228049 11 [(.small 2,4),(.small 3,1),((.node 4751 19 [(.small 2,1),(.small 5,3),(.small 19,1)]),1)]),1)]),1)])),
   (612,(.node 77989526429561235105697 10 [(.small 2,5),(.small 3,3),(.small 17,1),((.node 7349 2 [(.small 2,2),(.small 11,1),(.small 167,1)]),1),((.node 14887 3 [(.small 2,1),(.small 3,2),(.small 827,1)]),1),((.node 65449 11 [(.small 2,3),(.small 3,4),(.small 101,1)]),1),((.node 741541 6 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 17,1),(.small 727,1)]),1)])),
   (529,(.node 151806047845479385132417 7 [(.small 2,7),(.small 3,1),((.node 1933 5 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 23,1)]),1),((.node 18913 7 [(.small 2,5),(.small 3,1),(.small 197,1)]),1),((.node 10813482280781 3 [(.small 2,2),(.small 5,1),(.small 257,1),((.node 2103790327 3 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 29,1),(.small 37,1),(.small 61,1),(.small 487,1)]),1)]),1)])),
   (548,(.node 130428449925014549764097 3 [(.small 2,11),(.small 29,1),((.node 4737151 3 [(.small 2,1),(.small 3,3),(.small 5,2),(.small 11,2),(.small 29,1)]),1),((.node 463582629313 7 [(.small 2,6),(.small 3,1),(.small 11,1),((.node 219499351 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 7,1),(.small 23,1),(.small 61,1),(.small 149,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked652 : checkRows 652 rows652 = true := by decide +kernel

private def rows659 : List (ℕ × Cert) :=
  [(479,(.node 250647194717113915695361 23 [(.small 2,8),(.small 3,1),(.small 5,1),((.node 1083136529 3 [(.small 2,4),(.small 31,1),(.small 239,1),((.node 9137 3 [(.small 2,4),(.small 571,1)]),1)]),1),((.node 60262677151 12 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 13,1),(.small 19,1),(.small 29,1),((.node 56087 5 [(.small 2,1),(.small 29,1),(.small 967,1)]),1)]),1)])),
   (433,(.node 387872951327621429348737 5 [(.small 2,7),(.small 3,3),(.small 61,1),((.node 3697 5 [(.small 2,4),(.small 3,1),(.small 7,1),(.small 11,1)]),1),((.node 209213 2 [(.small 2,2),(.small 193,1),(.small 271,1)]),1),((.node 2378744561 3 [(.small 2,4),(.small 5,1),(.small 41,1),(.small 191,1),((.node 3797 2 [(.small 2,2),(.small 13,1),(.small 73,1)]),1)]),1)])),
   (356,(.node 764818374993524488382657 3 [(.small 2,6),(.small 89,1),(.small 97,1),(.small 661,1),((.node 2094185455779983 5 [(.small 2,1),(.small 307,1),((.node 38953 5 [(.small 2,3),(.small 3,2),(.small 541,1)]),1),((.node 87560021 2 [(.small 2,2),(.small 5,1),(.small 83,1),((.node 52747 3 [(.small 2,1),(.small 3,1),(.small 59,1),(.small 149,1)]),1)]),1)]),1)])),
   (603,(.node 91320883896209705750497 10 [(.small 2,5),(.small 3,1),(.small 11,1),(.small 29,2),(.small 79,1),((.node 1301616667171369 7 [(.small 2,3),(.small 3,2),(.small 47,1),(.small 89,1),(.small 281,1),((.node 15380003 2 [(.small 2,1),(.small 11,1),(.small 17,2),(.small 41,1),(.small 59,1)]),1)]),1)])),
   (442,(.node 377767078950359969900641 7 [(.small 2,5),(.small 3,2),(.small 5,1),(.small 13,1),(.small 17,1),(.small 23,1),(.small 29,1),(.small 389,1),((.node 2221 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 37,1)]),1),((.node 30269 3 [(.small 2,2),(.small 7,1),(.small 23,1),(.small 47,1)]),1),((.node 68053 5 [(.small 2,2),(.small 3,1),(.small 53,1),(.small 107,1)]),1)])),
   (548,(.node 146555886298001761470497 3 [(.small 2,5),(.small 137,1),(.small 499,1),((.node 66993424027800931 11 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 11,1),(.small 29,1),(.small 229,1),((.node 3396583109 2 [(.small 2,2),(.small 19,1),((.node 44691883 3 [(.small 2,1),(.small 3,1),((.node 7448647 3 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 223,1),(.small 293,1)]),1)]),1)]),1)]),1)])),
   (463,(.node 324335714688619829620097 5 [(.small 2,7),(.small 7,1),(.small 23,1),(.small 173,1),(.small 281,1),(.small 439,1),((.node 737465970841 11 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 53,1),(.small 173,1),(.small 359,1),((.node 1867 2 [(.small 2,1),(.small 3,1),(.small 311,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked659 : checkRows 659 rows659 = true := by decide +kernel

private def rows666 : List (ℕ × Cert) :=
  [(356,(.node 830407868836607090989697 5 [(.small 2,7),(.small 11,3),(.small 487,1),((.node 1976603 2 [(.small 2,1),(.small 683,1),((.node 1447 3 [(.small 2,1),(.small 3,1),(.small 241,1)]),1)]),1),((.node 5063549027 2 [(.small 2,1),(.small 131,1),((.node 19326523 5 [(.small 2,1),(.small 3,1),(.small 43,1),(.small 173,1),(.small 433,1)]),1)]),1)])),
   (607,(.node 97324611535893049236737 3 [(.small 2,8),(.small 89,1),((.node 4271620941708789029 2 [(.small 2,2),(.small 43,1),((.node 1695737 3 [(.small 2,3),(.small 7,1),(.small 107,1),(.small 283,1)]),1),((.node 14645552627 2 [(.small 2,1),(.small 191,1),((.node 38339143 3 [(.small 2,1),(.small 3,1),(.small 67,1),(.small 283,1),(.small 337,1)]),1)]),1)]),1)])),
   (387,(.node 663923569985404512796321 31 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 61,2),((.node 17957 2 [(.small 2,2),(.small 67,2)]),1),((.node 44273 3 [(.small 2,4),((.node 2767 3 [(.small 2,1),(.small 3,1),(.small 461,1)]),1)]),1),((.node 6072307 2 [(.small 2,1),(.small 3,1),(.small 47,1),(.small 61,1),(.small 353,1)]),1)])),
   (642,(.node 84559831569115148746177 7 [(.small 2,6),(.small 3,1),(.small 17,1),(.small 31,1),(.small 41,1),(.small 331,1),((.node 48869 2 [(.small 2,2),(.small 19,1),(.small 643,1)]),1),((.node 1260105661 6 [(.small 2,2),(.small 3,10),(.small 5,1),(.small 11,1),(.small 97,1)]),1)])),
   (430,(.node 475571371130672649470081 3 [(.small 2,7),(.small 5,1),(.small 997,1),((.node 13050673 7 [(.small 2,4),(.small 3,1),(.small 43,1),((.node 6323 2 [(.small 2,1),(.small 29,1),(.small 109,1)]),1)]),1),((.node 57109408537 5 [(.small 2,3),(.small 3,1),(.small 19,1),(.small 37,1),((.node 3384863 5 [(.small 2,1),(.small 13,1),(.small 211,1),(.small 617,1)]),1)]),1)])),
   (540,(.node 180102079003485973683361 14 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 11,1),(.small 197,1),(.small 281,1),((.node 616186611187541 2 [(.small 2,2),(.small 5,1),(.small 137,1),(.small 431,1),((.node 1117 2 [(.small 2,2),(.small 3,2),(.small 31,1)]),1),((.node 467123 2 [(.small 2,1),(.small 311,1),(.small 751,1)]),1)]),1)])),
   (357,(.node 908200512761356719772897 11 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 17,1),((.node 5837329573 2 [(.small 2,2),(.small 3,1),(.small 41,1),((.node 11864491 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 11,1),(.small 157,1),(.small 229,1)]),1)]),1),((.node 39901 2 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 7,1),(.small 19,1)]),1),((.node 341323 3 [(.small 2,1),(.small 3,1),(.small 163,1),(.small 349,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked666 : checkRows 666 rows666 = true := by decide +kernel

private def rows673 : List (ℕ × Cert) :=
  [(622,(.node 98735416676983548446561 3 [(.small 2,5),(.small 5,1),(.small 173,1),(.small 263,1),((.node 6673 5 [(.small 2,4),(.small 3,1),(.small 139,1)]),1),((.node 2032497425533 6 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 23,1),((.node 1052017301 2 [(.small 2,2),(.small 5,2),(.small 37,1),(.small 331,1),(.small 859,1)]),1)]),1)])),
   (346,(.node 1024458921633318308972897 3 [(.small 2,5),(.small 73,1),(.small 101,1),(.small 691,1),((.node 6283799065240621 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 43,3),(.small 67,1),((.node 255329 3 [(.small 2,5),(.small 79,1),(.small 101,1)]),1)]),1)])),
   (408,(.node 626075220779513828351617 10 [(.small 2,7),(.small 3,1),(.small 7,1),(.small 17,1),(.small 31,1),((.node 516839 11 [(.small 2,1),(.small 7,1),(.small 19,1),(.small 29,1),(.small 67,1)]),1),((.node 855128455169 3 [(.small 2,11),(.small 13,1),(.small 101,1),((.node 318007 3 [(.small 2,1),(.small 3,4),(.small 13,1),(.small 151,1)]),1)]),1)])),
   (401,(.node 675345088349193122736257 3 [(.small 2,7),((.node 521567801 3 [(.small 2,3),(.small 5,2),(.small 13,3),((.node 1187 2 [(.small 2,1),(.small 593,1)]),1)]),1),((.node 10115911090777 5 [(.small 2,3),(.small 3,1),(.small 283,1),(.small 433,1),((.node 3439691 2 [(.small 2,1),(.small 5,1),(.small 29,2),(.small 409,1)]),1)]),1)])),
   (668,(.node 89266797815729245562497 5 [(.small 2,7),(.small 3,1),((.node 1414703 5 [(.small 2,1),(.small 19,1),(.small 59,1),(.small 631,1)]),1),((.node 164321146779073 5 [(.small 2,6),(.small 3,1),(.small 359,1),(.small 761,1),((.node 3132659 2 [(.small 2,1),(.small 17,1),(.small 199,1),(.small 463,1)]),1)]),1)])),
   (425,(.node 570346215116392002088001 3 [(.small 2,6),(.small 5,3),(.small 43,1),(.small 491,1),((.node 3677 2 [(.small 2,2),(.small 919,1)]),1),((.node 918343167761 3 [(.small 2,4),(.small 5,1),(.small 683,1),((.node 16807159 3 [(.small 2,1),(.small 3,2),(.small 23,1),((.node 40597 2 [(.small 2,2),(.small 3,1),(.small 17,1),(.small 199,1)]),1)]),1)]),1)])),
   (520,(.node 250870954148769977126081 3 [(.small 2,6),(.small 5,1),((.node 523797503 5 [(.small 2,1),(.small 433,1),(.small 569,1),((.node 1063 3 [(.small 2,1),(.small 3,2),(.small 59,1)]),1)]),1),((.node 1496707653673 5 [(.small 2,3),(.small 3,2),(.small 7,1),(.small 11,1),(.small 163,1),((.node 1656251 6 [(.small 2,1),(.small 5,6),(.small 53,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked673 : checkRows 673 rows673 = true := by decide +kernel

private def rows680 : List (ℕ × Cert) :=
  [(351,(.node 1083087092077505441932801 21 [(.small 2,9),(.small 3,1),(.small 5,2),((.node 28205393022851704217 3 [(.small 2,3),(.small 17,1),(.small 947,1),((.node 6089 3 [(.small 2,3),(.small 761,1)]),1),((.node 35966426857 5 [(.small 2,3),(.small 3,1),(.small 17,2),(.small 313,1),((.node 16567 3 [(.small 2,1),(.small 3,1),(.small 11,1),(.small 251,1)]),1)]),1)]),1)])),
   (530,(.node 238050831748266644151041 6 [(.small 2,8),(.small 5,1),(.small 61,1),((.node 19051 2 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 127,1)]),1),((.node 160033948825313 3 [(.small 2,5),(.small 61,1),(.small 277,1),(.small 347,1),(.small 431,1),((.node 1979 2 [(.small 2,1),(.small 23,1),(.small 43,1)]),1)]),1)])),
   (352,(.node 1109092742280238007745377 5 [(.small 2,5),(.small 7,1),(.small 11,1),(.small 37,1),((.node 12165373182259542907 2 [(.small 2,1),(.small 3,2),(.small 17,1),(.small 89,1),(.small 101,1),(.small 409,1),((.node 10813575601 7 [(.small 2,4),(.small 3,3),(.small 5,2),(.small 37,1),((.node 27061 2 [(.small 2,2),(.small 3,1),(.small 5,1),(.small 11,1),(.small 41,1)]),1)]),1)]),1)])),
   (639,(.node 106692854397754772745217 5 [(.small 2,10),(.small 3,6),(.small 89,1),(.small 239,1),((.node 6719236719301 6 [(.small 2,2),(.small 3,2),(.small 5,2),(.small 7,1),(.small 563,1),((.node 1894397 3 [(.small 2,2),(.small 7,1),(.small 29,1),((.node 2333 2 [(.small 2,2),(.small 11,1),(.small 53,1)]),1)]),1)]),1)])),
   (646,(.node 104992305347835849117217 5 [(.small 2,5),(.small 3,1),(.small 7,1),(.small 17,1),(.small 19,2),(.small 47,1),(.small 139,1),(.small 307,1),((.node 12693489899 2 [(.small 2,1),(.small 89,1),(.small 103,1),((.node 692347 2 [(.small 2,1),(.small 3,1),(.small 23,1),(.small 29,1),(.small 173,1)]),1)]),1)])),
   (604,(.node 137487236846417952434177 3 [(.small 2,11),(.small 199,1),(.small 223,1),((.node 4889 3 [(.small 2,3),(.small 13,1),(.small 47,1)]),1),((.node 309424326829 2 [(.small 2,2),(.small 3,1),(.small 37,1),(.small 61,1),(.small 109,1),(.small 281,1),(.small 373,1)]),1)])),
   (649,(.node 106967729108723508333377 3 [(.small 2,6),(.small 23,1),(.small 157,1),(.small 397,1),((.node 1165882562394227 2 [(.small 2,1),((.node 1509533 2 [(.small 2,2),(.small 17,1),(.small 79,1),(.small 281,1)]),1),((.node 386173261 2 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 11,1),(.small 41,1),(.small 67,1),(.small 71,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked680 : checkRows 680 rows680 = true := by decide +kernel

private def rows687 : List (ℕ × Cert) :=
  [(628,(.node 121146094798917982310497 5 [(.small 2,5),(.small 3,1),(.small 7,1),((.node 180276926784104140343 5 [(.small 2,1),(.small 11,1),(.small 163,1),((.node 13438811 2 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 31,1),(.small 563,1)]),1),((.node 3740838977 3 [(.small 2,6),(.small 7,1),((.node 2087 5 [(.small 2,1),(.small 7,1),(.small 149,1)]),1),((.node 4001 3 [(.small 2,5),(.small 5,3)]),1)]),1)]),1)])),
   (592,(.node 159283326012691696858241 3 [(.small 2,7),(.small 5,1),(.small 11,2),(.small 23,2),(.small 89,1),(.small 167,1),((.node 1931 2 [(.small 2,1),(.small 5,1),(.small 193,1)]),1),((.node 2281 7 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 19,1)]),1),((.node 59393 5 [(.small 2,11),(.small 29,1)]),1)])),
   (678,(.node 102961802015873520306337 5 [(.small 2,5),(.small 3,3),(.small 79,1),(.small 107,1),((.node 14097805788854483 2 [(.small 2,1),((.node 7048902894427241 3 [(.small 2,3),(.small 5,1),(.small 7,2),(.small 11,1),(.small 89,1),(.small 307,1),(.small 443,1),((.node 27011 2 [(.small 2,1),(.small 5,1),(.small 37,1),(.small 73,1)]),1)]),1)]),1)])),
   (558,(.node 219872935578234380652097 11 [(.small 2,6),(.small 3,1),(.small 101,1),(.small 191,1),(.small 509,1),((.node 2903 5 [(.small 2,1),((.node 1451 2 [(.small 2,1),(.small 5,2),(.small 29,1)]),1)]),1),((.node 6043 5 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 53,1)]),1),((.node 6648113 3 [(.small 2,4),((.node 415507 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 13,1),(.small 761,1)]),1)]),1)])),
   (395,(.node 908529290297599077908321 3 [(.small 2,5),(.small 5,1),(.small 13,1),(.small 503,1),((.node 868375602440739293 2 [(.small 2,2),(.small 181,1),(.small 937,1),((.node 1280057433859 19 [(.small 2,1),(.small 3,2),(.small 7,1),(.small 167,1),((.node 60833449 7 [(.small 2,3),(.small 3,2),(.small 13,1),(.small 103,1),(.small 631,1)]),1)]),1)]),1)])),
   (538,(.node 271909773321991467811457 6 [(.small 2,7),(.small 7,2),(.small 11,1),(.small 251,1),((.node 15701905580483693 2 [(.small 2,2),((.node 4712749 2 [(.small 2,2),(.small 3,1),(.small 607,1),(.small 647,1)]),1),((.node 832948327 7 [(.small 2,1),(.small 3,3),(.small 7,1),(.small 83,1),(.small 139,1),(.small 191,1)]),1)]),1)])),
   (689,(.node 107130585009434516484737 3 [(.small 2,7),(.small 211,1),((.node 422291 6 [(.small 2,1),(.small 5,1),(.small 11,2),(.small 349,1)]),1),((.node 425549 2 [(.small 2,2),(.small 191,1),(.small 557,1)]),1),((.node 22072913 3 [(.small 2,4),(.small 409,1),((.node 3373 5 [(.small 2,2),(.small 3,1),(.small 281,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked687 : checkRows 687 rows687 = true := by decide +kernel

private def rows694 : List (ℕ × Cert) :=
  [(449,(.node 611220788998839440166401 3 [(.small 2,9),(.small 5,2),(.small 751,1),((.node 42407 5 [(.small 2,1),(.small 7,1),(.small 13,1),(.small 233,1)]),1),((.node 46691 2 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 23,1),(.small 29,1)]),1),((.node 32112749 2 [(.small 2,2),(.small 101,2),(.small 787,1)]),1)])),
   (679,(.node 111226245718743743736257 3 [(.small 2,6),(.small 83,1),(.small 97,1),(.small 401,1),((.node 3393223 10 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 173,1),(.small 467,1)]),1),((.node 158642923 2 [(.small 2,1),(.small 3,1),(.small 101,1),((.node 261787 3 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 23,1),(.small 271,1)]),1)]),1)])),
   (460,(.node 576191489442277166972641 11 [(.small 2,5),(.small 3,3),(.small 5,1),(.small 7,1),(.small 229,1),(.small 761,1),((.node 109336436029619 2 [(.small 2,1),(.small 7,1),(.small 73,1),(.small 199,1),(.small 929,1),((.node 578689 13 [(.small 2,7),(.small 3,1),(.small 11,1),(.small 137,1)]),1)]),1)])),
   (487,(.node 465211639000814858854337 3 [(.small 2,6),(.small 43,1),(.small 619,1),((.node 8069 2 [(.small 2,2),((.node 2017 5 [(.small 2,5),(.small 3,2),(.small 7,1)]),1)]),1),((.node 146849 3 [(.small 2,5),(.small 13,1),(.small 353,1)]),1),((.node 230473387 2 [(.small 2,1),(.small 3,2),(.small 11,1),(.small 13,1),(.small 17,1),(.small 23,1),(.small 229,1)]),1)])),
   (465,(.node 571467665446962227088001 7 [(.small 2,7),(.small 3,1),(.small 5,3),(.small 23,1),(.small 103,1),(.small 233,1),((.node 2310491 2 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 13,1),((.node 2539 2 [(.small 2,1),(.small 3,3),(.small 47,1)]),1)]),1),((.node 9335233 10 [(.small 2,6),(.small 3,2),(.small 19,1),(.small 853,1)]),1)])),
   (663,(.node 123438157322155929754177 7 [(.small 2,6),(.small 3,1),(.small 13,1),(.small 109,1),((.node 453709999566851659 2 [(.small 2,1),(.small 3,1),((.node 1272559 6 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 41,1),(.small 739,1)]),1),((.node 59422261177 7 [(.small 2,3),(.small 3,3),(.small 17,1),(.small 71,1),(.small 317,1),(.small 719,1)]),1)]),1)])),
   (593,(.node 196964266871383637708417 3 [(.small 2,7),(.small 59,1),((.node 26081073473435333383 5 [(.small 2,1),(.small 3,1),((.node 854017 7 [(.small 2,11),(.small 3,1),(.small 139,1)]),1),((.node 5089881792641 6 [(.small 2,7),(.small 5,1),(.small 257,1),(.small 307,1),((.node 100799 17 [(.small 2,1),(.small 101,1),(.small 499,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked694 : checkRows 694 rows694 = true := by decide +kernel

private def rows701 : List (ℕ × Cert) :=
  [(499,(.node 449857110237736798306337 3 [(.small 2,5),(.small 11,1),(.small 23,1),(.small 67,1),(.small 107,1),((.node 1733 2 [(.small 2,2),(.small 433,1)]),1),((.node 4472464958033 3 [(.small 2,4),(.small 19,1),(.small 151,1),(.small 613,1),((.node 158941 2 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 883,1)]),1)]),1)])),
   (677,(.node 123022784931288058107617 3 [(.small 2,5),(.small 13,2),(.small 73,1),(.small 97,1),(.small 101,1),((.node 31807746612667 2 [(.small 2,1),(.small 3,4),((.node 33247 5 [(.small 2,1),(.small 3,2),((.node 1847 5 [(.small 2,1),(.small 13,1),(.small 71,1)]),1)]),1),((.node 5905619 2 [(.small 2,1),(.small 19,1),(.small 23,1),(.small 29,1),(.small 233,1)]),1)]),1)])),
   (635,(.node 152600496217896011592161 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 109,1),(.small 647,1),((.node 3391 3 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 113,1)]),1),((.node 569743468001 3 [(.small 2,5),(.small 5,3),(.small 7,1),(.small 89,1),(.small 97,1),((.node 2357 2 [(.small 2,2),(.small 19,1),(.small 31,1)]),1)]),1)])),
   (658,(.node 136326219107190235743617 3 [(.small 2,7),(.small 47,1),(.small 61,1),(.small 179,1),((.node 2075337322946579 2 [(.small 2,1),(.small 157,1),(.small 401,1),((.node 16482180877 5 [(.small 2,2),(.small 3,1),(.small 7,1),(.small 19,1),(.small 37,1),(.small 43,1),((.node 6491 2 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 59,1)]),1)]),1)]),1)])),
   (685,(.node 125653655368158744160801 28 [(.small 2,5),(.small 3,2),(.small 5,2),(.small 37,1),(.small 137,1),(.small 233,1),((.node 831301 10 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 17,1),(.small 163,1)]),1),((.node 17774857 5 [(.small 2,3),(.small 3,3),(.small 11,1),((.node 7481 6 [(.small 2,3),(.small 5,1),(.small 11,1),(.small 17,1)]),1)]),1)])),
   (559,(.node 292453978516193721437057 5 [(.small 2,7),(.small 7,1),(.small 11,1),((.node 29672684508542382451 10 [(.small 2,1),(.small 3,4),(.small 5,2),(.small 11,1),(.small 13,2),((.node 3941145114331 23 [(.small 2,1),(.small 3,1),(.small 5,1),((.node 131371503811 2 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 61,1),(.small 347,1),(.small 443,1),(.small 467,1)]),1)]),1)]),1)])),
   (648,(.node 150862618692446410500097 5 [(.small 2,11),(.small 3,1),(.small 19,2),(.small 37,1),(.small 59,1),((.node 31157994573793 5 [(.small 2,5),(.small 3,2),(.small 367,1),(.small 397,1),((.node 742541 2 [(.small 2,2),(.small 5,1),(.small 137,1),(.small 271,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked701 : checkRows 701 rows701 = true := by decide +kernel

private def rows708 : List (ℕ × Cert) :=
  [(623,(.node 180659795955212975860097 3 [(.small 2,7),(.small 11,2),(.small 677,1),((.node 26701 22 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 89,1)]),1),((.node 645282637771 2 [(.small 2,1),(.small 3,1),(.small 5,1),((.node 168449 3 [(.small 2,9),(.small 7,1),(.small 47,1)]),1),((.node 127691 2 [(.small 2,1),(.small 5,1),(.small 113,2)]),1)]),1)])),
   (436,(.node 873128485483442282668097 3 [(.small 2,6),((.node 15737 3 [(.small 2,3),(.small 7,1),(.small 281,1)]),1),((.node 319897 11 [(.small 2,3),(.small 3,3),((.node 1481 3 [(.small 2,3),(.small 5,1),(.small 37,1)]),1)]),1),((.node 2709979908401 6 [(.small 2,4),(.small 5,2),(.small 97,1),(.small 431,1),((.node 162053 2 [(.small 2,2),(.small 11,1),(.small 29,1),(.small 127,1)]),1)]),1)])),
   (620,(.node 191291250569270289926401 23 [(.small 2,8),(.small 3,3),(.small 5,2),(.small 11,1),(.small 139,1),((.node 69705131 2 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 317,1),((.node 1999 3 [(.small 2,1),(.small 3,3),(.small 37,1)]),1)]),1),((.node 10386737 3 [(.small 2,4),(.small 31,1),(.small 43,1),(.small 487,1)]),1)])),
   (480,(.node 628125290130485783568001 14 [(.small 2,7),(.small 3,1),(.small 5,3),(.small 257,1),(.small 811,1),(.small 911,1),((.node 68918003503 12 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 443,1),((.node 1525207 3 [(.small 2,1),(.small 3,1),(.small 17,1),(.small 19,1),(.small 787,1)]),1)]),1)])),
   (466,(.node 717623627802968787510017 3 [(.small 2,8),(.small 11,1),(.small 43,1),((.node 21803 2 [(.small 2,1),(.small 11,1),(.small 991,1)]),1),((.node 655859 2 [(.small 2,1),(.small 7,1),(.small 79,1),(.small 593,1)]),1),((.node 414446891 6 [(.small 2,1),(.small 5,1),(.small 11,1),(.small 13,1),(.small 23,1),((.node 12601 11 [(.small 2,3),(.small 3,2),(.small 5,2),(.small 7,1)]),1)]),1)])),
   (494,(.node 577733355834977040908257 7 [(.small 2,5),(.small 3,2),((.node 38071568027 2 [(.small 2,1),(.small 37,1),(.small 59,1),(.small 61,1),(.small 163,1),(.small 877,1)]),1),((.node 52690726981 14 [(.small 2,2),(.small 3,2),(.small 5,1),(.small 29,1),(.small 53,1),(.small 227,1),(.small 839,1)]),1)])),
   (687,(.node 141501842577599001380737 5 [(.small 2,7),(.small 3,1),(.small 7,3),(.small 23,2),((.node 127207 3 [(.small 2,1),(.small 3,2),(.small 37,1),(.small 191,1)]),1),((.node 15965042101 6 [(.small 2,2),(.small 3,1),(.small 5,2),(.small 7,1),((.node 7602401 3 [(.small 2,5),(.small 5,2),(.small 13,1),(.small 17,1),(.small 43,1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked708 : checkRows 708 rows708 = true := by decide +kernel

private def rows715 : List (ℕ × Cert) :=
  [(533,(.node 429387266000289046124897 3 [(.small 2,5),(.small 13,1),(.small 83,1),((.node 12435914793798918157 2 [(.small 2,2),(.small 3,1),(.small 7,2),(.small 163,1),(.small 257,1),((.node 230959 14 [(.small 2,1),(.small 3,3),(.small 7,1),(.small 13,1),(.small 47,1)]),1),((.node 2185973 2 [(.small 2,2),(.small 137,1),((.node 3989 2 [(.small 2,2),(.small 997,1)]),1)]),1)]),1)])),
   (418,(.node 1127424574452935537473601 3 [(.small 2,6),(.small 5,2),(.small 29,1),(.small 167,1),(.small 601,1),((.node 171679 15 [(.small 2,1),(.small 3,1),(.small 13,1),(.small 31,1),(.small 71,1)]),1),((.node 1410137293 6 [(.small 2,2),(.small 3,1),(.small 53,1),(.small 349,1),((.node 6353 3 [(.small 2,4),(.small 397,1)]),1)]),1)])),
   (629,(.node 202608936439032373166177 3 [(.small 2,5),(.small 13,1),(.small 53,1),(.small 61,1),((.node 671779 3 [(.small 2,1),(.small 3,2),((.node 37321 23 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 311,1)]),1)]),1),((.node 110431 3 [(.small 2,1),(.small 3,3),(.small 5,1),(.small 409,1)]),1),((.node 2030683 3 [(.small 2,1),(.small 3,1),(.small 19,1),(.small 47,1),(.small 379,1)]),1)])),
   (710,(.node 142607811050898272553281 6 [(.small 2,6),(.small 5,1),(.small 97,1),(.small 443,1),(.small 491,1),(.small 857,1),((.node 24646517377 5 [(.small 2,7),(.small 3,1),(.small 13,1),(.small 23,1),(.small 97,1),((.node 2213 2 [(.small 2,2),(.small 7,1),(.small 79,1)]),1)]),1)])),
   (638,(.node 196908698905266157226497 5 [(.small 2,9),(.small 3,2),(.small 31,2),(.small 67,1),(.small 73,1),(.small 269,1),((.node 36191 7 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 11,1),(.small 47,1)]),1),((.node 933853 2 [(.small 2,2),(.small 3,1),(.small 59,1),((.node 1319 13 [(.small 2,1),(.small 659,1)]),1)]),1)])),
   (706,(.node 146894027696701410531841 13 [(.small 2,9),(.small 3,1),(.small 5,1),(.small 7,1),(.small 43,1),(.small 719,1),((.node 7211 2 [(.small 2,1),(.small 5,1),(.small 7,1),(.small 103,1)]),1),((.node 12256092707 2 [(.small 2,1),(.small 11,1),(.small 13,1),(.small 79,1),(.small 359,1),((.node 1511 11 [(.small 2,1),(.small 5,1),(.small 151,1)]),1)]),1)])),
   (508,(.node 588542804455978601275841 3 [(.small 2,6),(.small 5,1),(.small 17,1),(.small 29,1),(.small 421,1),((.node 5641 14 [(.small 2,3),(.small 3,1),(.small 5,1),(.small 47,1)]),1),((.node 159697 5 [(.small 2,4),(.small 3,2),((.node 1109 2 [(.small 2,2),(.small 277,1)]),1)]),1),((.node 9836627 2 [(.small 2,1),(.small 29,1),(.small 181,1),(.small 937,1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked715 : checkRows 715 rows715 = true := by decide +kernel

private def rows722 : List (ℕ × Cert) :=
  [(486,(.node 718512233133132055954177 5 [(.small 2,8),(.small 3,1),(.small 47,1),((.node 2671 7 [(.small 2,1),(.small 3,1),(.small 5,1),(.small 89,1)]),1),((.node 7452486546267361 19 [(.small 2,5),(.small 3,1),(.small 5,1),(.small 13,1),(.small 439,1),((.node 4013 2 [(.small 2,2),(.small 17,1),(.small 59,1)]),1),((.node 677927 5 [(.small 2,1),(.small 17,1),(.small 127,1),(.small 157,1)]),1)]),1)])),
   (432,(.node 1127705612217917271816001 22 [(.small 2,6),(.small 3,1),(.small 5,3),((.node 21851 6 [(.small 2,1),(.small 5,2),(.small 19,1),(.small 23,1)]),1),((.node 194113 5 [(.small 2,6),(.small 3,2),(.small 337,1)]),1),((.node 11077928593 5 [(.small 2,4),(.small 3,1),(.small 139,1),(.small 283,1),((.node 5867 5 [(.small 2,1),(.small 7,1),(.small 419,1)]),1)]),1)])),
   (670,(.node 176219248762111972516961 3 [(.small 2,5),(.small 5,1),(.small 7,1),(.small 41,1),((.node 624953551 12 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 13,2),(.small 89,1),(.small 277,1)]),1),((.node 6140499863 5 [(.small 2,1),(.small 7,1),(.small 139,1),(.small 151,1),((.node 20897 3 [(.small 2,5),(.small 653,1)]),1)]),1)])),
   (720,(.node 153754463689247041379041 7 [(.small 2,5),(.small 3,1),(.small 5,1),((.node 7937 3 [(.small 2,8),(.small 31,1)]),1),((.node 235069 2 [(.small 2,2),(.small 3,1),(.small 19,1),((.node 1031 14 [(.small 2,1),(.small 5,1),(.small 103,1)]),1)]),1),((.node 171685949741 2 [(.small 2,2),(.small 5,1),(.small 757,1),(.small 829,1),((.node 13679 7 [(.small 2,1),(.small 7,1),(.small 977,1)]),1)]),1)])),
   (463,(.node 924856470808465933921921 7 [(.small 2,7),(.small 3,1),(.small 5,1),(.small 11,1),(.small 19,1),(.small 109,1),((.node 37536223 3 [(.small 2,1),(.small 3,1),((.node 6256037 2 [(.small 2,2),(.small 131,1),((.node 11939 2 [(.small 2,1),(.small 47,1),(.small 127,1)]),1)]),1)]),1),((.node 563312977 5 [(.small 2,4),(.small 3,1),(.small 79,1),(.small 149,1),(.small 997,1)]),1)])),
   (451,(.node 1034163241614441865311137 3 [(.small 2,5),(.small 373,1),((.node 3643 2 [(.small 2,1),(.small 3,1),(.small 607,1)]),1),((.node 102451 3 [(.small 2,1),(.small 3,1),(.small 5,2),(.small 683,1)]),1),((.node 232142637257 3 [(.small 2,3),(.small 47,1),(.small 193,1),((.node 3198967 7 [(.small 2,1),(.small 3,1),(.small 563,1),(.small 947,1)]),1)]),1)])),
   (498,(.node 719182856845389929669377 11 [(.small 2,8),(.small 3,1),(.small 7,1),((.node 133776573073919257751 11 [(.small 2,1),(.small 5,3),(.small 41,1),(.small 97,1),(.small 367,1),(.small 461,1),(.small 659,1),((.node 1206791 11 [(.small 2,1),(.small 5,1),(.small 13,1),((.node 9283 2 [(.small 2,1),(.small 3,1),(.small 7,1),(.small 13,1),(.small 17,1)]),1)]),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked722 : checkRows 722 rows722 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem interval_result (n : ℕ) (lo : 364 < n) (hi : n ≤ 728) : good n := by
  by_cases h547 : n < 547
  · by_cases h456 : n < 456
    · by_cases h407 : n < 407
      · by_cases h386 : n < 386
        · by_cases h372 : n < 372
          · exact rows_sound checked365 n (by omega) (by change n < 365 + 7; omega)
          · by_cases h379 : n < 379
            · exact rows_sound checked372 n (by omega) (by change n < 372 + 7; omega)
            · exact rows_sound checked379 n (by omega) (by change n < 379 + 7; omega)
        · by_cases h393 : n < 393
          · exact rows_sound checked386 n (by omega) (by change n < 386 + 7; omega)
          · by_cases h400 : n < 400
            · exact rows_sound checked393 n (by omega) (by change n < 393 + 7; omega)
            · exact rows_sound checked400 n (by omega) (by change n < 400 + 7; omega)
      · by_cases h428 : n < 428
        · by_cases h414 : n < 414
          · exact rows_sound checked407 n (by omega) (by change n < 407 + 7; omega)
          · by_cases h421 : n < 421
            · exact rows_sound checked414 n (by omega) (by change n < 414 + 7; omega)
            · exact rows_sound checked421 n (by omega) (by change n < 421 + 7; omega)
        · by_cases h442 : n < 442
          · by_cases h435 : n < 435
            · exact rows_sound checked428 n (by omega) (by change n < 428 + 7; omega)
            · exact rows_sound checked435 n (by omega) (by change n < 435 + 7; omega)
          · by_cases h449 : n < 449
            · exact rows_sound checked442 n (by omega) (by change n < 442 + 7; omega)
            · exact rows_sound checked449 n (by omega) (by change n < 449 + 7; omega)
    · by_cases h498 : n < 498
      · by_cases h477 : n < 477
        · by_cases h463 : n < 463
          · exact rows_sound checked456 n (by omega) (by change n < 456 + 7; omega)
          · by_cases h470 : n < 470
            · exact rows_sound checked463 n (by omega) (by change n < 463 + 7; omega)
            · exact rows_sound checked470 n (by omega) (by change n < 470 + 7; omega)
        · by_cases h484 : n < 484
          · exact rows_sound checked477 n (by omega) (by change n < 477 + 7; omega)
          · by_cases h491 : n < 491
            · exact rows_sound checked484 n (by omega) (by change n < 484 + 7; omega)
            · exact rows_sound checked491 n (by omega) (by change n < 491 + 7; omega)
      · by_cases h519 : n < 519
        · by_cases h505 : n < 505
          · exact rows_sound checked498 n (by omega) (by change n < 498 + 7; omega)
          · by_cases h512 : n < 512
            · exact rows_sound checked505 n (by omega) (by change n < 505 + 7; omega)
            · exact rows_sound checked512 n (by omega) (by change n < 512 + 7; omega)
        · by_cases h533 : n < 533
          · by_cases h526 : n < 526
            · exact rows_sound checked519 n (by omega) (by change n < 519 + 7; omega)
            · exact rows_sound checked526 n (by omega) (by change n < 526 + 7; omega)
          · by_cases h540 : n < 540
            · exact rows_sound checked533 n (by omega) (by change n < 533 + 7; omega)
            · exact rows_sound checked540 n (by omega) (by change n < 540 + 7; omega)
  · by_cases h638 : n < 638
    · by_cases h589 : n < 589
      · by_cases h568 : n < 568
        · by_cases h554 : n < 554
          · exact rows_sound checked547 n (by omega) (by change n < 547 + 7; omega)
          · by_cases h561 : n < 561
            · exact rows_sound checked554 n (by omega) (by change n < 554 + 7; omega)
            · exact rows_sound checked561 n (by omega) (by change n < 561 + 7; omega)
        · by_cases h575 : n < 575
          · exact rows_sound checked568 n (by omega) (by change n < 568 + 7; omega)
          · by_cases h582 : n < 582
            · exact rows_sound checked575 n (by omega) (by change n < 575 + 7; omega)
            · exact rows_sound checked582 n (by omega) (by change n < 582 + 7; omega)
      · by_cases h610 : n < 610
        · by_cases h596 : n < 596
          · exact rows_sound checked589 n (by omega) (by change n < 589 + 7; omega)
          · by_cases h603 : n < 603
            · exact rows_sound checked596 n (by omega) (by change n < 596 + 7; omega)
            · exact rows_sound checked603 n (by omega) (by change n < 603 + 7; omega)
        · by_cases h624 : n < 624
          · by_cases h617 : n < 617
            · exact rows_sound checked610 n (by omega) (by change n < 610 + 7; omega)
            · exact rows_sound checked617 n (by omega) (by change n < 617 + 7; omega)
          · by_cases h631 : n < 631
            · exact rows_sound checked624 n (by omega) (by change n < 624 + 7; omega)
            · exact rows_sound checked631 n (by omega) (by change n < 631 + 7; omega)
    · by_cases h680 : n < 680
      · by_cases h659 : n < 659
        · by_cases h645 : n < 645
          · exact rows_sound checked638 n (by omega) (by change n < 638 + 7; omega)
          · by_cases h652 : n < 652
            · exact rows_sound checked645 n (by omega) (by change n < 645 + 7; omega)
            · exact rows_sound checked652 n (by omega) (by change n < 652 + 7; omega)
        · by_cases h666 : n < 666
          · exact rows_sound checked659 n (by omega) (by change n < 659 + 7; omega)
          · by_cases h673 : n < 673
            · exact rows_sound checked666 n (by omega) (by change n < 666 + 7; omega)
            · exact rows_sound checked673 n (by omega) (by change n < 673 + 7; omega)
      · by_cases h701 : n < 701
        · by_cases h687 : n < 687
          · exact rows_sound checked680 n (by omega) (by change n < 680 + 7; omega)
          · by_cases h694 : n < 694
            · exact rows_sound checked687 n (by omega) (by change n < 687 + 7; omega)
            · exact rows_sound checked694 n (by omega) (by change n < 694 + 7; omega)
        · by_cases h715 : n < 715
          · by_cases h708 : n < 708
            · exact rows_sound checked701 n (by omega) (by change n < 701 + 7; omega)
            · exact rows_sound checked708 n (by omega) (by change n < 708 + 7; omega)
          · by_cases h722 : n < 722
            · exact rows_sound checked715 n (by omega) (by change n < 715 + 7; omega)
            · exact rows_sound checked722 n (by omega) (by change n < 722 + 7; omega)

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact interval_result
