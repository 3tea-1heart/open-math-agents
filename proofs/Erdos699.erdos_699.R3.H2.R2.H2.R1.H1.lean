import OMAReductions.R_Erdos699_erdos_699_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
For 4 ≤ i ≤ 8, i < j ≤ n/2 and n ≤ 512, use simultaneous base-p carries.
A pair (p,e) in row n covers all i in (n mod p^e, min(p, p^e - 1)]
whenever j mod p^e exceeds n mod p^e. Thus a short row works for many
values of both indices. All primes, exponents and covers are checked here.
-/
namespace DigitCover11

private abbrev Row := List (ℕ × ℕ)

private def good (s : Row) : Bool :=
  s.all fun a => decide (a.1.Prime ∧ 0 < a.2)

-- Cover the remaining indices [L, t], shrinking the right endpoint at each hit.
private def sweep (n j : ℕ) : ℕ → Row → Bool
  | t, [] => decide (t < 4)
  | t, (p,e) :: xs =>
    if t ≤ p ∧ t < p^e ∧ n % p^e < j % p^e then
      sweep n j (min t (n % p^e)) xs
    else sweep n j t xs

private def Hit (n i j : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ i ≤ p ∧ 0 < e ∧ n % p^e < i % p^e ∧ n % p^e < j % p^e

private theorem covers {s : Row} {n j i t : ℕ} (hs : good s = true)
    (hw : sweep n j t s = true) (lo : 4 ≤ i) (hi : i ≤ t) : Hit n i j := by
  induction s generalizing t with
  | nil => simp only [sweep, decide_eq_true_eq] at hw; omega
  | cons a xs ih =>
    rcases a with ⟨p,e⟩
    simp only [good, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [sweep] at hw
    split at hw
    · rename_i h
      rcases le_or_gt i (n % p^e) with h' | h'
      · exact ih hs.2 hw (le_min hi h')
      · refine ⟨p, e, hs.1.1, hi.trans h.1, hs.1.2, ?_, h.2.2⟩
        rwa [Nat.mod_eq_of_lt (hi.trans_lt h.2.1)]
    · exact ih hs.2 hw hi

private def check (n : ℕ) (s : Row) : Bool :=
  good s && (List.range (n/2+1)).all (fun j => sweep n j (min 8 (j-1)) s)

private def rows : ℕ → List Row → Bool
  | _, [] => true
  | n, s :: ss => check n s && rows (n+1) ss

private theorem sound {ss : List Row} {a n i j : ℕ} (h : rows a ss = true)
    (hn : a ≤ n) (hn' : n < a + ss.length) (hl : 4 ≤ i) (hu : i ≤ 8)
    (hij : i < j) (hj : j ≤ n/2) : Hit n i j := by
  induction ss generalizing a with
  | nil => simp at hn'; omega
  | cons s ss ih =>
    rw [rows, Bool.and_eq_true] at h
    rw [List.length_cons] at hn'
    rcases eq_or_ne a n with rfl | hne
    · have hh := h.1
      rw [check, Bool.and_eq_true] at hh
      exact covers hh.1 (List.all_eq_true.mp hh.2 j (List.mem_range.mpr (by omega))) hl
        (le_min hu (by omega))
    · exact ih h.2 (by omega) (by omega)

private def part0 : List Row :=
  [ [], [], [], [], [],
    [], [], [], [], [],
    [(7,1)], [(11,1)], [(11,1)], [(13,1)], [(13,1)],
    [(13,1)], [(13,1)], [(17,1)], [(17,1)], [(19,1)],
    [(19,1)], [(19,1)], [(19,1)], [(23,1)], [(23,1)],
    [(23,1)], [(23,1)], [(23,1), (13,1), (5,1)], [(23,1), (5,2)], [(29,1)],
    [(29,1)], [(31,1)], [(31,1)], [(31,1)], [(31,1)],
    [(17,1), (11,1)], [(17,1), (11,1)], [(37,1)], [(37,1)], [(37,1)],
    [(37,1)], [(41,1)], [(41,1)], [(43,1)], [(43,1)],
    [(43,1)], [(43,1)], [(47,1)], [(47,1)], [(47,1)],
    [(47,1)], [(47,1), (17,1), (7,1)], [(17,1), (13,1)], [(53,1)], [(53,1)],
    [(53,1)], [(53,1)], [(19,1), (11,1)], [(29,1), (19,1)], [(59,1)],
    [(59,1)], [(61,1)], [(61,1)], [(61,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok0 : rows 0 part0 = true := by decide +kernel

private def part64 : List Row :=
  [ [(61,1)], [(31,1), (13,1)], [(13,1), (11,1)], [(67,1)], [(67,1)],
    [(67,1)], [(67,1)], [(71,1)], [(71,1)], [(73,1)],
    [(73,1)], [(73,1)], [(73,1)], [(37,1), (11,1)], [(19,1), (11,1)],
    [(79,1)], [(79,1)], [(79,1)], [(79,1)], [(83,1)],
    [(83,1)], [(83,1)], [(83,1)], [(43,1), (29,1)], [(43,1), (29,1)],
    [(89,1)], [(89,1)], [(89,1)], [(89,1)], [(31,1), (23,1)],
    [(47,1), (31,1)], [(47,1), (31,1)], [(47,1), (31,1)], [(97,1)], [(97,1)],
    [(97,1)], [(97,1)], [(101,1)], [(101,1)], [(103,1)],
    [(103,1)], [(103,1)], [(103,1)], [(107,1)], [(107,1)],
    [(109,1)], [(109,1)], [(109,1)], [(109,1)], [(113,1)],
    [(113,1)], [(113,1)], [(113,1)], [(29,1), (23,1)], [(59,1), (23,1)],
    [(59,1), (17,1)], [(59,1), (17,1)], [(59,1), (17,1)], [(61,1), (17,1)], [(61,1), (41,1)],
    [(61,1), (41,1)], [(61,1), (41,1)], [(41,1), (31,1)], [(127,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok64 : rows 64 part64 = true := by decide +kernel

private def part128 : List Row :=
  [ [(127,1)], [(127,1)], [(127,1)], [(131,1)], [(131,1)],
    [(131,1)], [(131,1)], [(67,1), (19,1)], [(67,1), (19,1)], [(137,1)],
    [(137,1)], [(139,1)], [(139,1)], [(139,1)], [(139,1)],
    [(71,1), (47,1)], [(71,1), (47,1)], [(71,1), (29,1)], [(73,1), (29,1)], [(73,1), (29,1)],
    [(73,1), (29,1)], [(149,1)], [(149,1)], [(151,1)], [(151,1)],
    [(151,1)], [(151,1)], [(31,1), (19,1)], [(31,1), (17,1)], [(157,1)],
    [(157,1)], [(157,1)], [(157,1)], [(79,1), (53,1)], [(53,1), (23,1)],
    [(163,1)], [(163,1)], [(163,1)], [(163,1)], [(167,1)],
    [(167,1)], [(167,1)], [(167,1)], [(19,1), (17,1)], [(43,1), (19,1)],
    [(173,1)], [(173,1)], [(173,1)], [(173,1)], [(59,1), (11,1)],
    [(89,1), (59,1)], [(179,1)], [(179,1)], [(181,1)], [(181,1)],
    [(181,1)], [(181,1)], [(61,1), (37,1)], [(61,1), (37,1)], [(37,1), (31,1)],
    [(47,1), (37,1)], [(47,1), (17,1)], [(47,1), (17,1)], [(191,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok128 : rows 128 part128 = true := by decide +kernel

private def part192 : List Row :=
  [ [(191,1)], [(193,1)], [(193,1)], [(193,1)], [(193,1)],
    [(197,1)], [(197,1)], [(199,1)], [(199,1)], [(199,1)],
    [(199,1)], [(101,1), (67,1)], [(101,1), (67,1)], [(101,1), (41,1)], [(103,1), (41,1)],
    [(103,1), (41,1)], [(103,1), (41,1)], [(103,1), (23,1)], [(23,1), (19,1), (13,1)], [(211,1)],
    [(211,1)], [(211,1)], [(211,1)], [(107,1), (71,1)], [(107,1), (71,1)],
    [(107,1), (43,1)], [(109,1), (43,1)], [(109,1), (73,1)], [(109,1), (73,1)], [(109,1), (73,1)],
    [(73,1), (17,1)], [(223,1)], [(223,1)], [(223,1)], [(223,1)],
    [(227,1)], [(227,1)], [(229,1)], [(229,1)], [(229,1)],
    [(229,1)], [(233,1)], [(233,1)], [(233,1)], [(233,1)],
    [(79,1), (59,1)], [(79,1), (59,1)], [(239,1)], [(239,1)], [(241,1)],
    [(241,1)], [(241,1)], [(241,1)], [(241,1), (61,1), (7,1)], [(241,1), (41,1), (7,1)],
    [(61,1), (19,1)], [(41,1), (19,1)], [(83,1), (31,1)], [(83,1), (31,1)], [(251,1)],
    [(251,1)], [(251,1)], [(251,1)], [(127,1), (23,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok192 : rows 192 part192 = true := by decide +kernel

private def part256 : List Row :=
  [ [(127,1), (23,1)], [(257,1)], [(257,1)], [(257,1)], [(257,1)],
    [(43,1), (37,1)], [(131,1), (37,1)], [(263,1)], [(263,1)], [(263,1)],
    [(263,1)], [(89,1), (53,1)], [(89,1), (67,1)], [(269,1)], [(269,1)],
    [(271,1)], [(271,1)], [(271,1)], [(271,1)], [(137,1), (13,1)],
    [(137,1), (13,1)], [(277,1)], [(277,1)], [(277,1)], [(277,1)],
    [(281,1)], [(281,1)], [(283,1)], [(283,1)], [(283,1)],
    [(283,1)], [(71,1), (41,1)], [(41,1), (19,1), (11,1)], [(41,1), (17,1)], [(41,1), (29,1)],
    [(97,1), (29,1)], [(97,1), (73,1)], [(293,1)], [(293,1)], [(293,1)],
    [(293,1)], [(59,1), (37,1)], [(149,1), (59,1)], [(149,1), (23,1)], [(149,1), (23,1)],
    [(149,1), (43,1)], [(151,1), (43,1)], [(151,1), (101,1)], [(151,1), (101,1)], [(151,1), (101,1)],
    [(101,1), (61,1)], [(307,1)], [(307,1)], [(307,1)], [(307,1)],
    [(311,1)], [(311,1)], [(313,1)], [(313,1)], [(313,1)],
    [(313,1)], [(317,1)], [(317,1)], [(317,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok256 : rows 256 part256 = true := by decide +kernel

private def part320 : List Row :=
  [ [(317,1)], [(107,1), (29,1)], [(107,1), (29,1)], [(107,1), (23,1)], [(107,1), (23,1)],
    [(23,1), (19,1), (17,1)], [(163,1), (19,1)], [(163,1), (109,1)], [(163,1), (109,1)], [(163,1), (109,1)],
    [(109,1), (47,1)], [(331,1)], [(331,1)], [(331,1)], [(331,1)],
    [(167,1), (67,1)], [(167,1), (67,1)], [(337,1)], [(337,1)], [(337,1)],
    [(337,1)], [(113,1), (31,1)], [(113,1), (31,1)], [(31,1), (19,1), (17,1)], [(43,1), (31,1)],
    [(43,1), (23,1)], [(173,1), (23,1)], [(347,1)], [(347,1)], [(349,1)],
    [(349,1)], [(349,1)], [(349,1)], [(353,1)], [(353,1)],
    [(353,1)], [(353,1)], [(89,1), (71,1)], [(179,1), (71,1)], [(359,1)],
    [(359,1)], [(359,1)], [(359,1)], [(181,1), (19,1)], [(181,1), (19,1)],
    [(181,1), (73,1)], [(73,1), (61,1)], [(367,1)], [(367,1)], [(367,1)],
    [(367,1)], [(53,1), (41,1)], [(53,1), (41,1)], [(373,1)], [(373,1)],
    [(373,1)], [(373,1)], [(47,1), (29,1)], [(47,1), (29,1)], [(379,1)],
    [(379,1)], [(379,1)], [(379,1)], [(383,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok320 : rows 320 part320 = true := by decide +kernel

private def part384 : List Row :=
  [ [(383,1)], [(383,1)], [(383,1)], [(193,1), (43,1)], [(193,1), (43,1)],
    [(389,1)], [(389,1)], [(389,1)], [(389,1)], [(131,1), (23,1)],
    [(197,1), (131,1)], [(197,1), (131,1)], [(197,1), (131,1)], [(397,1)], [(397,1)],
    [(397,1)], [(397,1)], [(401,1)], [(401,1)], [(401,1)],
    [(401,1)], [(101,1), (31,1)], [(101,1), (31,1)], [(101,1), (37,1)], [(37,1), (29,1)],
    [(409,1)], [(409,1)], [(409,1)], [(409,1)], [(137,1), (103,1)],
    [(137,1), (103,1)], [(103,1), (83,1)], [(83,1), (59,1)], [(139,1), (83,1)], [(139,1), (83,1)],
    [(419,1)], [(419,1)], [(421,1)], [(421,1)], [(421,1)],
    [(421,1)], [(211,1), (47,1)], [(53,1), (47,1)], [(71,1), (61,1)], [(107,1), (61,1)],
    [(107,1), (61,1)], [(107,1), (61,1)], [(431,1)], [(431,1)], [(433,1)],
    [(433,1)], [(433,1)], [(433,1)], [(109,1), (29,1)], [(109,1), (29,1)],
    [(439,1)], [(439,1)], [(439,1)], [(439,1)], [(443,1)],
    [(443,1)], [(443,1)], [(443,1)], [(223,1), (149,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok384 : rows 384 part384 = true := by decide +kernel

private def part448 : List Row :=
  [ [(223,1), (149,1)], [(449,1)], [(449,1)], [(449,1)], [(449,1)],
    [(151,1), (113,1)], [(227,1), (151,1)], [(227,1), (151,1)], [(227,1), (151,1)], [(457,1)],
    [(457,1)], [(457,1)], [(457,1)], [(461,1)], [(461,1)],
    [(463,1)], [(463,1)], [(463,1)], [(463,1)], [(467,1)],
    [(467,1)], [(467,1)], [(467,1)], [(157,1), (67,1)], [(157,1), (67,1)],
    [(157,1), (59,1)], [(157,1), (59,1)], [(79,1), (43,1)], [(79,1), (43,1)], [(79,1), (19,1)],
    [(239,1), (53,1)], [(479,1)], [(479,1)], [(479,1)], [(479,1)],
    [(241,1), (37,1)], [(241,1), (37,1)], [(241,1), (97,1)], [(97,1), (23,1)], [(487,1)],
    [(487,1)], [(487,1)], [(487,1)], [(491,1)], [(491,1)],
    [(491,1)], [(491,1)], [(41,1), (29,1), (19,1)], [(31,1), (29,1), (19,1)], [(71,1), (31,1)],
    [(83,1), (71,1)], [(499,1)], [(499,1)], [(499,1)], [(499,1)],
    [(503,1)], [(503,1)], [(503,1)], [(503,1)], [(101,1), (23,1)],
    [(127,1), (101,1)], [(509,1)], [(509,1)], [(509,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok448 : rows 448 part448 = true := by decide +kernel

private def part512 : List Row :=
  [ [(509,1)] ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem ok512 : rows 512 part512 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem bounded (n i j : ℕ) (hn : n ≤ 512) (hl : 4 ≤ i) (hu : i ≤ 8)
    (hij : i < j) (hj : j ≤ n/2) : Hit n i j := by
  have len0 : part0.length = 64 := by decide
  by_cases h0 : n < 64
  · exact sound ok0 (by omega) (by omega) hl hu hij hj
  have len64 : part64.length = 64 := by decide
  by_cases h64 : n < 128
  · exact sound ok64 (by omega) (by omega) hl hu hij hj
  have len128 : part128.length = 64 := by decide
  by_cases h128 : n < 192
  · exact sound ok128 (by omega) (by omega) hl hu hij hj
  have len192 : part192.length = 64 := by decide
  by_cases h192 : n < 256
  · exact sound ok192 (by omega) (by omega) hl hu hij hj
  have len256 : part256.length = 64 := by decide
  by_cases h256 : n < 320
  · exact sound ok256 (by omega) (by omega) hl hu hij hj
  have len320 : part320.length = 64 := by decide
  by_cases h320 : n < 384
  · exact sound ok320 (by omega) (by omega) hl hu hij hj
  have len384 : part384.length = 64 := by decide
  by_cases h384 : n < 448
  · exact sound ok384 (by omega) (by omega) hl hu hij hj
  have len448 : part448.length = 64 := by decide
  by_cases h448 : n < 512
  · exact sound ok448 (by omega) (by omega) hl hu hij hj
  have len512 : part512.length = 1 := by decide
  exact sound ok512 (by omega) (by omega) hl hu hij hj

end DigitCover11

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H2_R2_H2_R1.H1 := by
  intro n i j hn hl hu hij hj _
  obtain ⟨p,e,hp,hpi,he,h₁,h₂⟩ := DigitCover11.bounded n i j (by omega) hl hu (by omega) hj
  exact ⟨p, hp, hpi, Nat.dvd_gcd
    (E699B3.dvd_choose_of_digit hp (by omega) he h₁)
    (E699B3.dvd_choose_of_digit hp (by omega) he h₂)⟩
