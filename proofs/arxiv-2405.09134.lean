import OMAStatements.S_arxiv_2405_09134
open OMA.S_arxiv_2405_09134

namespace OMA.CE
open Finset
open scoped symmDiff

/-- blocks: a row permutation, row signs, and a copy number -/
abbrev J : Type := Equiv.Perm (Fin 8) × (Fin 8 → Bool) × Fin 16

/-- the 8 x 8 Sylvester matrix -/
def H (p b : Fin 8) : ℤ :=
  if ((p.val &&& b.val).testBit 0 ^^ (p.val &&& b.val).testBit 1 ^^ (p.val &&& b.val).testBit 2) then -1 else 1

/-- eight rows of a Hadamard matrix of order 12 -/
def B0 : Fin 8 → Fin 12 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![-1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1],
  ![-1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1],
  ![-1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1],
  ![-1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1],
  ![-1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1],
  ![-1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1],
  ![-1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1]]

def sg (b : Bool) : ℤ := if b then -1 else 1

def Bj (j : J) (p : Fin 8) (k : Fin 12) : ℤ := sg (j.2.1 p) * B0 (j.1 p) k

/-- the characters of (J -> F_2), both sides indexed by finsets -/
def ch (c e : Finset J) : ℤ := ∏ j ∈ c, (if j ∈ e then -1 else 1)

structure Sys (U : Finset J → Fin 8 → ℤ) : Prop where
  quadP : ∀ a b p, |U a p + U b p| ≤ U ∅ p + U (a ∆ b) p
  quadM : ∀ a b p, |U a p - U b p| ≤ U ∅ p - U (a ∆ b) p
  posS : ∀ (S e : Finset J) p, 0 ≤ ∑ c ∈ S.powerset, ch c e * U c p
  h0 : ∃ Y : Fin 8 → ℤ, Y 0 = 3 ∧ (∀ b, Y b = -3 ∨ Y b = -1 ∨ Y b = 1 ∨ Y b = 3) ∧
    ∀ p, U ∅ p = ∑ b, Y b * H p b
  hA : ∀ c : Finset J, 2 ≤ c.card → ∃ Y : Fin 8 → ℤ,
    (∀ b, Y b = -3 ∨ Y b = -1 ∨ Y b = 1 ∨ Y b = 3) ∧ ∀ p, U c p = ∑ b, Y b * H p b
  hB : ∀ j : J, ∃ y : Fin 12 → ℤ, (∀ k, y k = -2 ∨ y k = 0 ∨ y k = 2) ∧
    ∀ p, U {j} p = ∑ k, y k * Bj j p k

end OMA.CE


namespace OMA.CE.K3
open Finset OMA.CE
open scoped symmDiff



/-! ### Symmetry -/

/-- the action on blocks of a permutation of the rows -/
def phi (g : Equiv.Perm (Fin 8)) (j : J) : J := (g.symm.trans j.1, fun p => j.2.1 (g.symm p), j.2.2)

lemma phi_inj (g : Equiv.Perm (Fin 8)) : Function.Injective (phi g) := by
  rintro ⟨a, s, i⟩ ⟨a', s', i'⟩ h
  simp only [phi, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext ?_ (Prod.ext ?_ h3)
  · ext p
    have := congrArg (fun e : Equiv.Perm (Fin 8) => e (g p)) h1
    simpa using congrArg Fin.val this
  · funext p
    have := congrFun h2 (g p)
    simpa using this

lemma Bj_phi (g : Equiv.Perm (Fin 8)) (j : J) (p : Fin 8) (k : Fin 12) :
    Bj (phi g j) (g p) k = Bj j p k := by
  simp [Bj, phi]

lemma ch_image {K : Type} [DecidableEq K] (f : K → J) (hf : Function.Injective f) (c e : Finset K) :
    ch (c.image f) (e.image f) = ∏ j ∈ c, (if j ∈ e then -1 else 1) := by
  unfold ch
  rw [Finset.prod_image (fun a _ b _ h => hf h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [hf.mem_finset_image]

lemma transfer (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (g f : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤ)
    (hs : ∀ b, s b = 1 ∨ s b = -1) (hf0 : f 0 = 0) (hs0 : s 0 = 1)
    (hg : ∀ p b, H (g p) b = s b * H p (f b)) :
    Sys (fun c p => U (c.image (phi g)) (g p)) := by
  have key : ∀ (V : Fin 8 → ℤ) (Y : Fin 8 → ℤ),
      (∀ b, Y b = -3 ∨ Y b = -1 ∨ Y b = 1 ∨ Y b = 3) → (∀ p, V p = ∑ b, Y b * H p b) →
      ∃ Y' : Fin 8 → ℤ, Y' 0 = Y 0 ∧ (∀ b, Y' b = -3 ∨ Y' b = -1 ∨ Y' b = 1 ∨ Y' b = 3) ∧
        ∀ p, V (g p) = ∑ b, Y' b * H p b := by
    intro V Y hY hV
    have hf0' : f.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hf0]
    refine ⟨fun b => Y (f.symm b) * s (f.symm b), ?_, ?_, ?_⟩
    · simp [hf0', hs0]
    · intro b
      rcases hs (f.symm b) with h | h <;> rcases hY (f.symm b) with h' | h' | h' | h' <;>
        simp [h, h']
    · intro p
      rw [hV, ← Equiv.sum_comp f (fun b => Y (f.symm b) * s (f.symm b) * H p b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg, Equiv.symm_apply_apply]
      ring
  have hi := phi_inj g
  constructor
  · intro a b p
    have := hU.quadP (a.image (phi g)) (b.image (phi g)) (g p)
    rwa [← Finset.image_symmDiff _ _ hi] at this
  · intro a b p
    have := hU.quadM (a.image (phi g)) (b.image (phi g)) (g p)
    rwa [← Finset.image_symmDiff _ _ hi] at this
  · intro S e p
    have := hU.posS (S.image (phi g)) (e.image (phi g)) (g p)
    rw [Finset.powerset_image, Finset.sum_image (fun a _ b _ h => Finset.image_injective hi h)] at this
    refine this.trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    rw [ch_image _ hi]
    rfl
  · obtain ⟨Y, h3, hY, hV⟩ := hU.h0
    obtain ⟨Y', h0, h1, h2⟩ := key _ Y hY hV
    exact ⟨Y', by rw [h0, h3], h1, h2⟩
  · intro c hc
    obtain ⟨Y, hY, hV⟩ := hU.hA (c.image (phi g)) (by rwa [Finset.card_image_of_injective _ hi])
    obtain ⟨Y', _, h1, h2⟩ := key _ Y hY hV
    exact ⟨Y', h1, h2⟩
  · intro j
    obtain ⟨y, hy, hV⟩ := hU.hB (phi g j)
    refine ⟨y, hy, fun p => ?_⟩
    simp only [Finset.image_singleton]
    rw [hV]
    exact Finset.sum_congr rfl fun k _ => by rw [Bj_phi]

def ul (a b c d e f g : ℕ) : List ℕ := [24 - 2 * (a + b + c + d + e + f + g), 2 * ((a + c + e + g) - (b + d + f)), 2 * ((b + c + f + g) - (a + d + e)), 2 * ((a + b + e + f) - (c + d + g)), 2 * ((d + e + f + g) - (a + b + c)), 2 * ((a + c + d + f) - (b + e + g)), 2 * ((b + c + d + e) - (a + f + g)), 2 * ((a + b + d + g) - (c + e + f))]
def cde (a b c d e f g : ℕ) : ℕ := a + 4 * (b + 4 * (c + 4 * (d + 4 * (e + 4 * (f + 4 * g)))))
def lk : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | x :: t, n => bif Nat.beq n x.1 then x.2 else lk t n
def tbl : List (ℕ × ℕ) := [(340,20), (680,18), (1105,14), (1285,62), (1365,20), (1445,18), (1625,20), (1705,18), (1785,56), (1965,8), (2210,11), (2390,23), (2470,17), (2550,59), (2570,61), (2650,23), (2730,17), (2910,13), (3495,17), (3675,23), (4165,29), (4369,39), (4437,53), (4505,51), (4709,53), (4777,51), (4845,33), (5049,27), (5140,47), (5205,14), (5270,11), (5397,47), (5440,7), (5445,29), (5450,29), (5457,39), (5460,7), (5461,7), (5462,6), (5465,37), (5474,38), (5477,28), (5480,5), (5525,43), (5530,18), (5542,50), (5545,9), (5610,40), (5654,46), (5717,15), (5722,52), (5734,20), (5737,45), (5780,3), (5785,26), (5790,32), (5797,35), (5800,1), (5801,1), (5802,0), (5805,33), (5814,27), (5817,27), (5820,1), (5865,41), (5994,13), (6057,8), (6120,41), (6245,14), (6310,11), (6375,42), (6425,45), (6485,55), (6490,12), (6502,46), (6505,23), (6545,35), (6550,25), (6555,0), (6562,34), (6565,3), (6566,2), (6567,2), (6570,32), (6579,2), (6582,24), (6585,24), (6630,42), (6682,44), (6725,30), (6730,30), (6735,4), (6742,38), (6745,5), (6746,4), (6747,4), (6750,36), (6759,6), (6762,31), (6765,37), (6805,17), (6810,40), (6822,10), (6825,49), (6885,43), (6939,44), (7002,13), (7065,8), (7350,24), (7530,54), (7590,48), (7650,34), (7710,36), (7770,54), (7830,48), (8010,30), (8330,26), (8534,52), (8602,50), (8670,32), (8738,38), (8806,52), (8874,50), (9078,28), (9305,12), (9370,9), (9435,40), (9509,47), (9557,21), (9562,44), (9574,14), (9577,53), (9605,26), (9610,26), (9615,0), (9622,34), (9625,1), (9626,0), (9627,0), (9630,32), (9639,2), (9642,27), (9645,33), (9690,40), (9766,46), (9809,39), (9814,29), (9819,4), (9826,38), (9829,7), (9830,6), (9831,6), (9834,36), (9843,6), (9846,28), (9849,28), (9877,51), (9882,8), (9894,42), (9897,19), (9945,41), (10023,46), (10086,15), (10149,10), (10280,45), (10345,12), (10410,9), (10537,45), (10580,7), (10585,30), (10590,36), (10597,39), (10600,5), (10601,5), (10602,4), (10605,37), (10614,31), (10617,31), (10620,5), (10645,11), (10650,48), (10662,16), (10665,41), (10710,42), (10794,44), (10837,47), (10842,22), (10854,54), (10857,13), (10880,3), (10885,25), (10890,25), (10897,35), (10900,3), (10901,3), (10902,2), (10905,33), (10914,34), (10917,24), (10920,1), (10965,43), (11094,15), (11157,10), (11220,43), (11385,31), (11565,37), (11625,55), (11685,49), (11865,55), (11925,49), (11985,35), (12165,25), (12699,19), (12903,21), (13470,9), (13674,21), (13722,19), (13770,57), (13878,63), (13926,21), (13974,19), (14178,15), (14445,12), (14649,60), (14697,22), (14745,16), (14949,22), (14997,16), (15045,58), (15249,10), (15720,22), (16020,16)]
abbrev Ent : Type := List ℕ × List ℕ × List ℕ × List ℕ × ℕ
def E0 : Ent := ([0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 0)
def G : List Ent := [E0,
  ([1,0,3,2,5,4,7,6], [1,0,3,2,5,4,7,6], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 1),
  ([2,3,0,1,6,7,4,5], [2,3,0,1,6,7,4,5], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 2),
  ([3,2,1,0,7,6,5,4], [3,2,1,0,7,6,5,4], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 3),
  ([4,5,6,7,0,1,2,3], [4,5,6,7,0,1,2,3], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 4),
  ([5,4,7,6,1,0,3,2], [5,4,7,6,1,0,3,2], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 5),
  ([6,7,4,5,2,3,0,1], [6,7,4,5,2,3,0,1], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 6),
  ([7,6,5,4,3,2,1,0], [7,6,5,4,3,2,1,0], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7], 7),
  ([0,1,2,3,5,4,7,6], [0,1,2,3,5,4,7,6], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 0),
  ([1,0,3,2,4,5,6,7], [1,0,3,2,4,5,6,7], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 1),
  ([2,3,0,1,7,6,5,4], [2,3,0,1,7,6,5,4], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 2),
  ([3,2,1,0,6,7,4,5], [3,2,1,0,6,7,4,5], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 3),
  ([4,5,6,7,1,0,3,2], [5,4,7,6,0,1,2,3], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 4),
  ([5,4,7,6,0,1,2,3], [4,5,6,7,1,0,3,2], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 5),
  ([6,7,4,5,3,2,1,0], [7,6,5,4,2,3,0,1], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 6),
  ([7,6,5,4,2,3,0,1], [6,7,4,5,3,2,1,0], [0,5,2,7,4,1,6,3], [0,5,2,7,4,1,6,3], 7),
  ([0,1,3,2,6,7,5,4], [0,1,3,2,7,6,4,5], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 0),
  ([1,0,2,3,7,6,4,5], [1,0,2,3,6,7,5,4], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 1),
  ([2,3,1,0,4,5,7,6], [3,2,0,1,4,5,7,6], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 2),
  ([3,2,0,1,5,4,6,7], [2,3,1,0,5,4,6,7], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 3),
  ([4,5,7,6,2,3,1,0], [7,6,4,5,0,1,3,2], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 4),
  ([5,4,6,7,3,2,0,1], [6,7,5,4,1,0,2,3], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 5),
  ([6,7,5,4,0,1,3,2], [4,5,7,6,3,2,0,1], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 6),
  ([7,6,4,5,1,0,2,3], [5,4,6,7,2,3,1,0], [0,3,6,5,4,7,2,1], [0,7,6,1,4,3,2,5], 7),
  ([0,1,3,2,7,6,4,5], [0,1,3,2,6,7,5,4], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 0),
  ([1,0,2,3,6,7,5,4], [1,0,2,3,7,6,4,5], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 1),
  ([2,3,1,0,5,4,6,7], [3,2,0,1,5,4,6,7], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 2),
  ([3,2,0,1,4,5,7,6], [2,3,1,0,4,5,7,6], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 3),
  ([4,5,7,6,3,2,0,1], [6,7,5,4,0,1,3,2], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 4),
  ([5,4,6,7,2,3,1,0], [7,6,4,5,1,0,2,3], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 5),
  ([6,7,5,4,1,0,2,3], [5,4,6,7,3,2,0,1], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 6),
  ([7,6,4,5,0,1,3,2], [4,5,7,6,2,3,1,0], [0,7,6,1,4,3,2,5], [0,3,6,5,4,7,2,1], 7),
  ([0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 0),
  ([1,3,5,7,0,2,4,6], [4,0,5,1,6,2,7,3], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 1),
  ([2,0,6,4,3,1,7,5], [1,5,0,4,3,7,2,6], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 2),
  ([3,1,7,5,2,0,6,4], [5,1,4,0,7,3,6,2], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 3),
  ([4,6,0,2,5,7,1,3], [2,6,3,7,0,4,1,5], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 4),
  ([5,7,1,3,4,6,0,2], [6,2,7,3,4,0,5,1], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 5),
  ([6,4,2,0,7,5,3,1], [3,7,2,6,1,5,0,4], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 6),
  ([7,5,3,1,6,4,2,0], [7,3,6,2,5,1,4,0], [0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], 7),
  ([0,4,1,5,2,6,3,7], [0,2,4,6,1,3,5,7], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 0),
  ([1,5,0,4,3,7,2,6], [2,0,6,4,3,1,7,5], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 1),
  ([2,6,3,7,0,4,1,5], [4,6,0,2,5,7,1,3], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 2),
  ([3,7,2,6,1,5,0,4], [6,4,2,0,7,5,3,1], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 3),
  ([4,0,5,1,6,2,7,3], [1,3,5,7,0,2,4,6], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 4),
  ([5,1,4,0,7,3,6,2], [3,1,7,5,2,0,6,4], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 5),
  ([6,2,7,3,4,0,5,1], [5,7,1,3,4,6,0,2], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 6),
  ([7,3,6,2,5,1,4,0], [7,5,3,1,6,4,2,0], [0,2,4,6,1,3,5,7], [0,4,1,5,2,6,3,7], 7),
  ([0,2,1,3,6,4,7,5], [0,2,1,3,5,7,4,6], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 0),
  ([1,3,0,2,7,5,6,4], [2,0,3,1,7,5,6,4], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 1),
  ([2,0,3,1,4,6,5,7], [1,3,0,2,4,6,5,7], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 2),
  ([3,1,2,0,5,7,4,6], [3,1,2,0,6,4,7,5], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 3),
  ([4,6,5,7,2,0,3,1], [5,7,4,6,0,2,1,3], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 4),
  ([5,7,4,6,3,1,2,0], [7,5,6,4,2,0,3,1], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 5),
  ([6,4,7,5,0,2,1,3], [4,6,5,7,1,3,0,2], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 6),
  ([7,5,6,4,1,3,0,2], [6,4,7,5,3,1,2,0], [0,2,5,7,4,6,1,3], [0,6,1,7,4,2,5,3], 7),
  ([0,1,4,5,3,2,7,6], [0,1,5,4,2,3,7,6], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 0),
  ([1,0,5,4,2,3,6,7], [1,0,4,5,3,2,6,7], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 1),
  ([2,3,6,7,1,0,5,4], [5,4,0,1,7,6,2,3], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 2),
  ([3,2,7,6,0,1,4,5], [4,5,1,0,6,7,3,2], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 3),
  ([4,5,0,1,7,6,3,2], [2,3,7,6,0,1,5,4], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 4),
  ([5,4,1,0,6,7,2,3], [3,2,6,7,1,0,4,5], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 5),
  ([6,7,2,3,5,4,1,0], [7,6,2,3,5,4,0,1], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 6),
  ([7,6,3,2,4,5,0,1], [6,7,3,2,4,5,1,0], [0,5,4,1,2,7,6,3], [0,3,4,7,2,1,6,5], 7)]
def CC : List (Fin 8 → ℕ) := [![0,0,0,8,0,8,0,8], ![0,4,0,4,0,4,8,4], ![0,4,0,4,0,4,0,12], ![2,2,2,2,2,2,2,10], ![0,0,0,8,0,0,0,16]]
def idx : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

def pk (a b c d e f g : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (142971416741932) (Nat.mul a 4399120515136)) (Nat.mul b 4466766254080)) (Nat.mul c 69793222720)) (Nat.mul d 4467856506880)) (Nat.mul e 68736516160)) (Nat.mul f 1090785280)) (Nat.mul g 4398063292480))
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul a 68736258049) (Nat.mul b 1090519105)) (Nat.mul c 4398063550465)) (Nat.mul d 266305)) (Nat.mul e 4399120257025)) (Nat.mul f 4466765987905)) (Nat.mul g 69793480705))

def tst (x : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div x 32) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 2048) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 131072) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 8388608) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 536870912) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 34359738368) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 2199023255552) 2) 1 && (Nat.beq (Nat.mod (Nat.div x 140737488355328) 2) 1)))))))

lemma pack (r0 r1 r2 r3 r4 r5 r6 r7 : ℕ) (h0 : r0 < 32) (h1 : r1 < 32) (h2 : r2 < 32) (h3 : r3 < 32) (h4 : r4 < 32)
    (h5 : r5 < 32) (h6 : r6 < 32) (h7 : r7 < 32) : tst (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) = true := by
  unfold tst
  simp only [Bool.and_eq_true, Nat.beq_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 32 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 2048 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 131072 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 8388608 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 536870912 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 34359738368 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 2199023255552 % 2 = 1; omega
  · change (1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7)) / 140737488355328 % 2 = 1; omega

lemma lt32 (n m r : ℕ) (h : n = m + r) (hn : n ≤ 12) : r < 32 := by omega
lemma s4 (a b c d : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3) : a + b + c + d ≤ 12 := by omega

set_option maxHeartbeats 1000000 in
lemma tst_pk (a b c d e f g : ℕ) (za : a ≤ 3) (zb : b ≤ 3) (zc : c ≤ 3) (zd : d ≤ 3) (ze : e ≤ 3) (zf : f ≤ 3) (zg : g ≤ 3) (l0 : a + b + c + d + e + f + g ≤ 12)
    (l1 : b + d + f ≤ a + c + e + g) (l2 : a + d + e ≤ b + c + f + g) (l3 : c + d + g ≤ a + b + e + f) (l4 : a + b + c ≤ d + e + f + g) (l5 : b + e + g ≤ a + c + d + f) (l6 : a + f + g ≤ b + c + d + e) (l7 : c + e + f ≤ a + b + d + g) : tst (pk a b c d e f g) = true := by
  obtain ⟨r0, k0⟩ := Nat.exists_eq_add_of_le l0
  obtain ⟨r1, k1⟩ := Nat.exists_eq_add_of_le l1
  obtain ⟨r2, k2⟩ := Nat.exists_eq_add_of_le l2
  obtain ⟨r3, k3⟩ := Nat.exists_eq_add_of_le l3
  obtain ⟨r4, k4⟩ := Nat.exists_eq_add_of_le l4
  obtain ⟨r5, k5⟩ := Nat.exists_eq_add_of_le l5
  obtain ⟨r6, k6⟩ := Nat.exists_eq_add_of_le l6
  obtain ⟨r7, k7⟩ := Nat.exists_eq_add_of_le l7
  have b0 : r0 < 32 := lt32 _ _ _ k0 le_rfl
  have b1 : r1 < 32 := lt32 _ _ _ k1 (s4 _ _ _ _ za zc ze zg)
  have b2 : r2 < 32 := lt32 _ _ _ k2 (s4 _ _ _ _ zb zc zf zg)
  have b3 : r3 < 32 := lt32 _ _ _ k3 (s4 _ _ _ _ za zb ze zf)
  have b4 : r4 < 32 := lt32 _ _ _ k4 (s4 _ _ _ _ zd ze zf zg)
  have b5 : r5 < 32 := lt32 _ _ _ k5 (s4 _ _ _ _ za zc zd zf)
  have b6 : r6 < 32 := lt32 _ _ _ k6 (s4 _ _ _ _ zb zc zd ze)
  have b7 : r7 < 32 := lt32 _ _ _ k7 (s4 _ _ _ _ za zb zd zg)
  have : pk a b c d e f g = 1 * (32 + r0) + 64 * (32 + r1) + 4096 * (32 + r2) + 262144 * (32 + r3) + 16777216 * (32 + r4) + 1073741824 * (32 + r5) + 68719476736 * (32 + r6) + 4398046511104 * (32 + r7) := by
    unfold pk
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    clear l0 l1 l2 l3 l4 l5 l6 l7 za zb zc zd ze zf zg
    refine Nat.sub_eq_of_eq_add ?_
    linear_combination 1 * k0 + 64 * k1 + 4096 * k2 + 262144 * k3 + 16777216 * k4 + 1073741824 * k5 + 68719476736 * k6 + 4398046511104 * k7
  rw [this]
  exact pack r0 r1 r2 r3 r4 r5 r6 r7 b0 b1 b2 b3 b4 b5 b6 b7

def chk (a b c d e f g : ℕ) : Bool :=
  bif tst (pk a b c d e f g) then
    idx.any (fun p => Nat.beq ((ul a b c d e f g).getD p.val 0) 24) ||
    CC.any (fun w => idx.all fun p =>
      Nat.beq ((ul a b c d e f g).getD ((G.getD (lk tbl (cde a b c d e f g)) E0).1.getD p.val 0) 0) (w p))
  else true

def L4 : List ℕ := [0, 1, 2, 3]

def row (a b : ℕ) : Bool := L4.all fun c => L4.all fun d => L4.all fun e =>
  L4.all fun f => L4.all fun g => chk a b c d e f g

/-- characters on the subsets of five blocks -/
def c5 (c e : Finset (Fin 5)) : ℤ := ∏ i ∈ c, (if i ∈ e then -1 else 1)

/-- the only possible values, up to the sign pattern `t` -/
def vv (k : ℤ) (t c : Finset (Fin 5)) : ℤ :=
  if c.card = 0 then 6 else if c.card = 1 then k * c5 c t else 2 * c5 c t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- all the heavy finite checks, in one theorem so that they run one after the other -/
def heavy : (∀ a ∈ L4, ∀ b ∈ L4, row a b = true) ∧
    (∀ c : Finset (Fin 5), ∑ e, c5 c e = if c = ∅ then 32 else 0) ∧
    (∀ c e : Finset (Fin 5), c5 c e = 1 ∨ c5 c e = -1) ∧
    (∀ t : Finset (Fin 5), ∑ c, c5 c tᶜ * vv 3 t c < 0) ∧
    (∀ t : Finset (Fin 5), ∑ c, c5 c (t ∆ {0}) * vv 0 t c < 0) ∧
    (∀ s1 s2 s3 s4 s5 : Bool, ∃ t : Finset (Fin 5), c5 {0,1} t = sg s1 ∧ c5 {0,2} t = sg s2 ∧
    c5 {0,3} t = sg s3 ∧ c5 {0,4} t = sg s4 ∧ c5 {0,1,2} t = sg s5) ∧
    (∀ c : Finset (Fin 5), 2 ≤ c.card → ∃ k : Fin 5, 2 ≤ (c ∆ {k}).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem chk_all : ∀ a ∈ L4, ∀ b ∈ L4, row a b = true := heavy.1

def hb (p b : ℕ) : Bool := Nat.testBit 10825627592855169536 (8 * p + b)

lemma H_hb : ∀ p b : Fin 8, H p b = bif hb p.val b.val then -1 else 1 := by decide +kernel

def N8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

lemma mem_N8 : ∀ p : Fin 8, p.val ∈ N8 := by decide

def ckE (x : Ent) : Bool := Nat.beq (x.2.2.1.getD 0 0) 0 && Nat.ble (x.2.2.2.2 + 1) 8 && N8.all fun p =>
  Nat.ble (x.1.getD p 0 + 1) 8 && Nat.ble (x.2.1.getD p 0 + 1) 8 &&
  Nat.ble (x.2.2.1.getD p 0 + 1) 8 && Nat.ble (x.2.2.2.1.getD p 0 + 1) 8 &&
  Nat.beq (x.2.1.getD (x.1.getD p 0) 0) p && Nat.beq (x.1.getD (x.2.1.getD p 0) 0) p &&
  Nat.beq (x.2.2.2.1.getD (x.2.2.1.getD p 0) 0) p && Nat.beq (x.2.2.1.getD (x.2.2.2.1.getD p 0) 0) p &&
  N8.all fun b => Bool.xor (hb (x.1.getD p 0) b) (Bool.xor (hb x.2.2.2.2 b) (hb p (x.2.2.1.getD b 0))) |>.not

theorem G_ck : G.all ckE = true := by decide +kernel

def gf (l : List ℕ) (p : Fin 8) : Fin 8 := if h : l.getD p.val 0 < 8 then ⟨_, h⟩ else 0

lemma gf_val (l : List ℕ) (p : Fin 8) (h : l.getD p.val 0 < 8) : (gf l p).val = l.getD p.val 0 := by
  unfold gf
  rw [dif_pos h]

lemma G_good (x : Ent) (hx : x ∈ G) : (∀ p, gf x.2.1 (gf x.1 p) = p) ∧ (∀ p, gf x.1 (gf x.2.1 p) = p) ∧
    (∀ p, gf x.2.2.2.1 (gf x.2.2.1 p) = p) ∧ (∀ p, gf x.2.2.1 (gf x.2.2.2.1 p) = p) ∧ gf x.2.2.1 0 = 0 ∧
    (∃ t : Fin 8, ∀ p b, H (gf x.1 p) b = H t b * H p (gf x.2.2.1 b)) ∧
    ∀ p : Fin 8, x.1.getD p.val 0 < 8 := by
  have h := List.all_eq_true.1 G_ck x hx
  unfold ckE at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h0, ht⟩, hh⟩ := h
  have h0 := Nat.eq_of_beq_eq_true h0
  have ht := Nat.le_of_ble_eq_true ht
  have hh := fun p : Fin 8 => hh p.val (mem_N8 p)
  simp only [Bool.and_eq_true, List.all_eq_true] at hh
  have a1 := fun p => Nat.le_of_ble_eq_true (hh p).1.1.1.1.1.1.1.1
  have a2 := fun p => Nat.le_of_ble_eq_true (hh p).1.1.1.1.1.1.1.2
  have a3 := fun p => Nat.le_of_ble_eq_true (hh p).1.1.1.1.1.1.2
  have a4 := fun p => Nat.le_of_ble_eq_true (hh p).1.1.1.1.1.2
  have a5 := fun p => Nat.eq_of_beq_eq_true (hh p).1.1.1.1.2
  have a6 := fun p => Nat.eq_of_beq_eq_true (hh p).1.1.1.2
  have a7 := fun p => Nat.eq_of_beq_eq_true (hh p).1.1.2
  have a8 := fun p => Nat.eq_of_beq_eq_true (hh p).1.2
  have a9 := fun p (b : Fin 8) => (hh p).2 b.val (mem_N8 b)
  refine ⟨fun p => Fin.ext ?_, fun p => Fin.ext ?_, fun p => Fin.ext ?_, fun p => Fin.ext ?_,
    Fin.ext ?_, ⟨⟨x.2.2.2.2, ht⟩, fun p b => ?_⟩, a1⟩
  · rw [gf_val _ _ (a2 _), gf_val _ _ (a1 _), a5]
  · rw [gf_val _ _ (a1 _), gf_val _ _ (a2 _), a6]
  · rw [gf_val _ _ (a4 _), gf_val _ _ (a3 _), a7]
  · rw [gf_val _ _ (a3 _), gf_val _ _ (a4 _), a8]
  · rw [gf_val _ _ (a3 _)]; exact h0
  · have := a9 p b
    rw [H_hb, H_hb, H_hb, gf_val _ _ (a1 _), gf_val _ _ (a3 _)]
    revert this
    generalize hb (x.1.getD p.val 0) b.val = r1
    generalize hb x.2.2.2.2 b.val = r2
    generalize hb p.val (x.2.2.1.getD b.val 0) = r3
    revert r1 r2 r3
    decide

lemma getD_mem (n : ℕ) : G.getD n E0 ∈ G := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : G[n]? with _ | x
  · simp [G]
  · exact List.mem_of_getElem? h

lemma H_pm : ∀ p b, H p b = 1 ∨ H p b = -1 := by decide +kernel
lemma H_zero : ∀ p, H p 0 = 1 := by decide +kernel

lemma transfer_G (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (n : ℕ) :
    ∃ U' : Finset J → Fin 8 → ℤ, Sys U' ∧ ∀ p, ∃ q : Fin 8, q.val = (G.getD n E0).1.getD p.val 0 ∧
      U' ∅ p = U ∅ q := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨t, h6⟩, h7⟩ := G_good _ (getD_mem n)
  refine ⟨_, transfer U hU ⟨_, _, h1, h2⟩ ⟨_, _, h3, h4⟩ (fun b => H t b)
    (fun b => H_pm _ b) h5 (H_zero _) h6, fun p => ⟨_, gf_val _ p (h7 p), ?_⟩⟩
  simp

lemma L4_le (z : ℕ) (h : z ∈ L4) : z ≤ 3 := by
  revert z
  decide

lemma L4_mem (y : ℤ) (h : y = -3 ∨ y = -1 ∨ y = 1 ∨ y = 3) : ∃ z ∈ L4, y = 3 - 2 * (z : ℤ) := by
  rcases h with h | h | h | h
  · exact ⟨3, by simp [L4], by rw [h]; norm_num⟩
  · exact ⟨2, by simp [L4], by rw [h]; norm_num⟩
  · exact ⟨1, by simp [L4], by rw [h]; norm_num⟩
  · exact ⟨0, by simp [L4], by rw [h]; norm_num⟩

lemma expand (V Y : Fin 8 → ℤ) (hV : ∀ p, V p = ∑ b, Y b * H p b) :
    V 0 = Y 0 + Y 1 + Y 2 + Y 3 + Y 4 + Y 5 + Y 6 + Y 7 ∧
    V 1 = Y 0 - Y 1 + Y 2 - Y 3 + Y 4 - Y 5 + Y 6 - Y 7 ∧
    V 2 = Y 0 + Y 1 - Y 2 - Y 3 + Y 4 + Y 5 - Y 6 - Y 7 ∧
    V 3 = Y 0 - Y 1 - Y 2 + Y 3 + Y 4 - Y 5 - Y 6 + Y 7 ∧
    V 4 = Y 0 + Y 1 + Y 2 + Y 3 - Y 4 - Y 5 - Y 6 - Y 7 ∧
    V 5 = Y 0 - Y 1 + Y 2 - Y 3 - Y 4 + Y 5 - Y 6 + Y 7 ∧
    V 6 = Y 0 + Y 1 - Y 2 - Y 3 - Y 4 - Y 5 + Y 6 + Y 7 ∧
    V 7 = Y 0 - Y 1 - Y 2 + Y 3 - Y 4 + Y 5 + Y 6 - Y 7 := by
  have e0 : V 0 = Y 0 + Y 1 + Y 2 + Y 3 + Y 4 + Y 5 + Y 6 + Y 7 := by
    rw [hV 0, Fin.sum_univ_eight, show H 0 0 = 1 by decide, show H 0 1 = 1 by decide, show H 0 2 = 1 by decide, show H 0 3 = 1 by decide, show H 0 4 = 1 by decide, show H 0 5 = 1 by decide, show H 0 6 = 1 by decide, show H 0 7 = 1 by decide]; ring
  have e1 : V 1 = Y 0 - Y 1 + Y 2 - Y 3 + Y 4 - Y 5 + Y 6 - Y 7 := by
    rw [hV 1, Fin.sum_univ_eight, show H 1 0 = 1 by decide, show H 1 1 = -1 by decide, show H 1 2 = 1 by decide, show H 1 3 = -1 by decide, show H 1 4 = 1 by decide, show H 1 5 = -1 by decide, show H 1 6 = 1 by decide, show H 1 7 = -1 by decide]; ring
  have e2 : V 2 = Y 0 + Y 1 - Y 2 - Y 3 + Y 4 + Y 5 - Y 6 - Y 7 := by
    rw [hV 2, Fin.sum_univ_eight, show H 2 0 = 1 by decide, show H 2 1 = 1 by decide, show H 2 2 = -1 by decide, show H 2 3 = -1 by decide, show H 2 4 = 1 by decide, show H 2 5 = 1 by decide, show H 2 6 = -1 by decide, show H 2 7 = -1 by decide]; ring
  have e3 : V 3 = Y 0 - Y 1 - Y 2 + Y 3 + Y 4 - Y 5 - Y 6 + Y 7 := by
    rw [hV 3, Fin.sum_univ_eight, show H 3 0 = 1 by decide, show H 3 1 = -1 by decide, show H 3 2 = -1 by decide, show H 3 3 = 1 by decide, show H 3 4 = 1 by decide, show H 3 5 = -1 by decide, show H 3 6 = -1 by decide, show H 3 7 = 1 by decide]; ring
  have e4 : V 4 = Y 0 + Y 1 + Y 2 + Y 3 - Y 4 - Y 5 - Y 6 - Y 7 := by
    rw [hV 4, Fin.sum_univ_eight, show H 4 0 = 1 by decide, show H 4 1 = 1 by decide, show H 4 2 = 1 by decide, show H 4 3 = 1 by decide, show H 4 4 = -1 by decide, show H 4 5 = -1 by decide, show H 4 6 = -1 by decide, show H 4 7 = -1 by decide]; ring
  have e5 : V 5 = Y 0 - Y 1 + Y 2 - Y 3 - Y 4 + Y 5 - Y 6 + Y 7 := by
    rw [hV 5, Fin.sum_univ_eight, show H 5 0 = 1 by decide, show H 5 1 = -1 by decide, show H 5 2 = 1 by decide, show H 5 3 = -1 by decide, show H 5 4 = -1 by decide, show H 5 5 = 1 by decide, show H 5 6 = -1 by decide, show H 5 7 = 1 by decide]; ring
  have e6 : V 6 = Y 0 + Y 1 - Y 2 - Y 3 - Y 4 - Y 5 + Y 6 + Y 7 := by
    rw [hV 6, Fin.sum_univ_eight, show H 6 0 = 1 by decide, show H 6 1 = 1 by decide, show H 6 2 = -1 by decide, show H 6 3 = -1 by decide, show H 6 4 = -1 by decide, show H 6 5 = -1 by decide, show H 6 6 = 1 by decide, show H 6 7 = 1 by decide]; ring
  have e7 : V 7 = Y 0 - Y 1 - Y 2 + Y 3 - Y 4 + Y 5 + Y 6 - Y 7 := by
    rw [hV 7, Fin.sum_univ_eight, show H 7 0 = 1 by decide, show H 7 1 = -1 by decide, show H 7 2 = -1 by decide, show H 7 3 = 1 by decide, show H 7 4 = -1 by decide, show H 7 5 = 1 by decide, show H 7 6 = 1 by decide, show H 7 7 = -1 by decide]; ring
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

lemma abs_le_zero (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (c : Finset J) (p : Fin 8) :
    |U c p| ≤ U ∅ p := by
  have h := hU.quadP c c p
  rw [symmDiff_self, Finset.bot_eq_empty] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma sub0 (u : ℤ) (m : ℕ) (h : u = 24 - 2 * (m : ℤ)) (hu : 0 ≤ u) : u = ((24 - 2 * m : ℕ) : ℤ) := by
  omega
lemma sub1 (u : ℤ) (m n : ℕ) (h : u = 2 * ((m : ℤ) - (n : ℤ))) (hu : 0 ≤ u) :
    u = ((2 * (m - n) : ℕ) : ℤ) := by omega
lemma le0 (u : ℤ) (m : ℕ) (h : u = 24 - 2 * (m : ℤ)) (hu : 0 ≤ u) : m ≤ 12 := by omega
lemma le1 (u : ℤ) (m n : ℕ) (h : u = 2 * ((m : ℤ) - (n : ℤ))) (hu : 0 ≤ u) : n ≤ m := by omega

theorem sym (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : (∃ p0, U ∅ p0 = 24) ∨
    ∃ U' : Finset J → Fin 8 → ℤ, Sys U' ∧ (U' ∅ = ![0,0,0,8,0,8,0,8] ∨ U' ∅ = ![0,4,0,4,0,4,8,4] ∨
      U' ∅ = ![0,4,0,4,0,4,0,12] ∨ U' ∅ = ![2,2,2,2,2,2,2,10] ∨ U' ∅ = ![0,0,0,8,0,0,0,16]) := by
  obtain ⟨Y, h3, hY, hV⟩ := hU.h0
  have hpos : ∀ p, 0 ≤ U ∅ p := fun p => (abs_nonneg _).trans (abs_le_zero U hU ∅ p)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := expand _ Y hV
  obtain ⟨a, ha, ya⟩ := L4_mem _ (hY 1)
  obtain ⟨b, hb, yb⟩ := L4_mem _ (hY 2)
  obtain ⟨c, hc, yc⟩ := L4_mem _ (hY 3)
  obtain ⟨d, hd, yd⟩ := L4_mem _ (hY 4)
  obtain ⟨e, he, ye⟩ := L4_mem _ (hY 5)
  obtain ⟨f, hf, yf⟩ := L4_mem _ (hY 6)
  obtain ⟨g, hg, yg⟩ := L4_mem _ (hY 7)
  rw [h3, ya, yb, yc, yd, ye, yf, yg] at e0 e1 e2 e3 e4 e5 e6 e7
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  have p3 := hpos 3
  have p4 := hpos 4
  have p5 := hpos 5
  have p6 := hpos 6
  have p7 := hpos 7
  have q1 : U ∅ 1 = 2 * (((a + c + e + g : ℕ) : ℤ) - ((b + d + f : ℕ) : ℤ)) := by rw [e1]; push_cast; ring
  have q2 : U ∅ 2 = 2 * (((b + c + f + g : ℕ) : ℤ) - ((a + d + e : ℕ) : ℤ)) := by rw [e2]; push_cast; ring
  have q3 : U ∅ 3 = 2 * (((a + b + e + f : ℕ) : ℤ) - ((c + d + g : ℕ) : ℤ)) := by rw [e3]; push_cast; ring
  have q4 : U ∅ 4 = 2 * (((d + e + f + g : ℕ) : ℤ) - ((a + b + c : ℕ) : ℤ)) := by rw [e4]; push_cast; ring
  have q5 : U ∅ 5 = 2 * (((a + c + d + f : ℕ) : ℤ) - ((b + e + g : ℕ) : ℤ)) := by rw [e5]; push_cast; ring
  have q6 : U ∅ 6 = 2 * (((b + c + d + e : ℕ) : ℤ) - ((a + f + g : ℕ) : ℤ)) := by rw [e6]; push_cast; ring
  have q7 : U ∅ 7 = 2 * (((a + b + d + g : ℕ) : ℤ) - ((c + e + f : ℕ) : ℤ)) := by rw [e7]; push_cast; ring
  have q0 : U ∅ 0 = 24 - 2 * ((a + b + c + d + e + f + g : ℕ) : ℤ) := by rw [e0]; push_cast; ring
  have hu : ∀ q : Fin 8, U ∅ q = (((ul a b c d e f g).getD q.val 0 : ℕ) : ℤ) := by
    intro q
    match q with
    | 0 => exact sub0 _ _ q0 p0
    | 1 => exact sub1 _ _ _ q1 p1
    | 2 => exact sub1 _ _ _ q2 p2
    | 3 => exact sub1 _ _ _ q3 p3
    | 4 => exact sub1 _ _ _ q4 p4
    | 5 => exact sub1 _ _ _ q5 p5
    | 6 => exact sub1 _ _ _ q6 p6
    | 7 => exact sub1 _ _ _ q7 p7
  have hcnd : tst (pk a b c d e f g) = true :=
    tst_pk a b c d e f g (L4_le _ ha) (L4_le _ hb) (L4_le _ hc) (L4_le _ hd) (L4_le _ he) (L4_le _ hf)
      (L4_le _ hg) (le0 _ _ q0 p0) (le1 _ _ _ q1 p1) (le1 _ _ _ q2 p2) (le1 _ _ _ q3 p3)
      (le1 _ _ _ q4 p4) (le1 _ _ _ q5 p5) (le1 _ _ _ q6 p6) (le1 _ _ _ q7 p7)
  have hall := chk_all a ha b hb
  simp only [row, List.all_eq_true] at hall
  have h := hall c hc d hd e he f hf g hg
  rw [chk, hcnd, cond_true, Bool.or_eq_true] at h
  rcases h with h | h
  · left
    obtain ⟨p, _, hp⟩ := List.any_eq_true.1 h
    exact ⟨p, by rw [hu, Nat.eq_of_beq_eq_true hp]; rfl⟩
  · right
    obtain ⟨w, hw, hp⟩ := List.any_eq_true.1 h
    rw [List.all_eq_true] at hp
    obtain ⟨U', hS, hU'⟩ := transfer_G U hU (lk tbl (cde a b c d e f g))
    refine ⟨U', hS, ?_⟩
    have hk : ∀ p, U' ∅ p = (w p : ℤ) := fun p => by
      obtain ⟨q, hq, hq'⟩ := hU' p
      rw [hq', hu, hq, Nat.eq_of_beq_eq_true (hp p (by fin_cases p <;> simp [idx]))]
    clear hp h hU' hall
    simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · left; funext p; rw [hk]; fin_cases p <;> rfl
    · right; left; funext p; rw [hk]; fin_cases p <;> rfl
    · right; right; left; funext p; rw [hk]; fin_cases p <;> rfl
    · right; right; right; left; funext p; rw [hk]; fin_cases p <;> rfl
    · right; right; right; right; funext p; rw [hk]; fin_cases p <;> rfl

/-! ### The fibre case -/

lemma c5_mul (a b e : Finset (Fin 5)) : c5 a e * c5 b e = c5 (a ∆ b) e := by
  have h : ∀ c : Finset (Fin 5),
      c5 c e = ∏ i, (if i ∈ c then (if i ∈ e then (-1 : ℤ) else 1) else 1) := by
    intro c
    unfold c5
    have := Finset.prod_ite_mem Finset.univ c (fun i => if i ∈ e then (-1 : ℤ) else 1)
    rw [Finset.univ_inter] at this
    exact this.symm
  rw [h, h, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ a <;> by_cases h2 : i ∈ b <;> by_cases h3 : i ∈ e <;>
    simp [Finset.mem_symmDiff, h1, h2, h3]

lemma c5_sum : ∀ c : Finset (Fin 5), ∑ e, c5 c e = if c = ∅ then 32 else 0 :=
  heavy.2.1
lemma c5_pm : ∀ c e : Finset (Fin 5), c5 c e = 1 ∨ c5 c e = -1 :=
  heavy.2.2.1

lemma fin3 : ∀ t : Finset (Fin 5), ∑ c, c5 c tᶜ * vv 3 t c < 0 :=
  heavy.2.2.2.1
lemma fin0 : ∀ t : Finset (Fin 5), ∑ c, c5 c (t ∆ {0}) * vv 0 t c < 0 :=
  heavy.2.2.2.2.1

lemma base5 : ∀ s1 s2 s3 s4 s5 : Bool, ∃ t : Finset (Fin 5), c5 {0,1} t = sg s1 ∧ c5 {0,2} t = sg s2 ∧
    c5 {0,3} t = sg s3 ∧ c5 {0,4} t = sg s4 ∧ c5 {0,1,2} t = sg s5 :=
  heavy.2.2.2.2.2.1

lemma core3 (x : Finset (Fin 5) → ℤ) (h0 : x ∅ = 6)
    (hp : ∀ a b, |x a + x b| ≤ 6 + x (a ∆ b)) (hm : ∀ a b, |x a - x b| ≤ 6 - x (a ∆ b))
    (hs : ∀ e, 0 ≤ ∑ c, c5 c e * x c)
    (h2 : ∀ c, 2 ≤ c.card → x c = 2 ∨ x c = -2)
    (h1 : ∀ i, x {i} = 3 ∨ x {i} = -3) : False := by
  obtain ⟨t, ht⟩ : ∃ t : Finset (Fin 5), ∀ i, x {i} = 3 * c5 {i} t := by
    refine ⟨Finset.univ.filter fun i => x {i} = -3, fun i => ?_⟩
    unfold c5
    rw [Finset.prod_singleton]
    rcases h1 i with h | h <;> simp [h]
  have hx : ∀ c, x c = vv 3 t c := by
    intro c
    induction c using Finset.induction_on with
    | empty => simp [h0, vv]
    | insert i s hi ih =>
      have hc : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem hi
      have e : s ∆ {i} = insert i s := by
        ext k
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · tauto
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, hi⟩
          · exact Or.inl ⟨h, fun h' => hi (h' ▸ h)⟩
      by_cases hs0 : s.card = 0
      · rw [Finset.card_eq_zero] at hs0
        subst hs0
        have : (insert i ∅ : Finset (Fin 5)) = {i} := by simp
        rw [this, ht]
        simp [vv]
      · have a1 := hp s {i}
        have a2 := hm s {i}
        rw [e, abs_le] at a1 a2
        have a3 := h2 (insert i s) (by omega)
        have a4 := ht i
        have a5 := c5_mul s {i} t
        rw [e] at a5
        have a6 : vv 3 t (insert i s) = 2 * c5 (insert i s) t := by
          unfold vv
          rw [if_neg (by omega), if_neg (by omega)]
        have a7 : vv 3 t s = 3 * c5 s t ∨ vv 3 t s = 2 * c5 s t := by
          unfold vv
          rw [if_neg hs0]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [a6, ← a5]
        rw [← ih] at a7
        rcases c5_pm s t with b1 | b1 <;> rcases c5_pm {i} t with b2 | b2 <;>
          rw [b1] at a7 ⊢ <;> rw [b2] at a4 ⊢ <;> rcases a7 with a7 | a7 <;>
          rcases a3 with a3 | a3 <;> rw [a3, a4, a7] at a1 a2 <;> omega
  have := hs tᶜ
  simp only [hx] at this
  exact absurd this (not_le.2 (fin3 t))

lemma core0 (x : Finset (Fin 5) → ℤ) (h0 : x ∅ = 6)
    (hs : ∀ e, 0 ≤ ∑ c, c5 c e * x c)
    (h2 : ∀ c, 2 ≤ c.card → x c = 2 ∨ x c = -2)
    (h1 : ∀ i, x {i} = 0) : False := by
  have hn : ∀ e, 0 ≤ (∑ c, c5 c e * x c) - 2 := by
    intro e
    have : ∀ c, ∃ q, c5 c e * x c = (if c.card = 1 then 0 else 2) + 4 * q := by
      intro c
      split_ifs with hc
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
        exact ⟨0, by rw [h1]; ring⟩
      · by_cases h : c.card = 0
        · rw [Finset.card_eq_zero] at h
          subst h
          exact ⟨1, by rw [h0]; simp [c5]⟩
        · rcases c5_pm c e with b | b <;> rcases h2 c (by omega) with d | d <;> rw [b, d]
          · exact ⟨0, by norm_num⟩
          · exact ⟨-1, by norm_num⟩
          · exact ⟨-1, by norm_num⟩
          · exact ⟨0, by norm_num⟩
    choose q hq using this
    have h := hs e
    rw [Finset.sum_congr rfl fun c _ => hq c, Finset.sum_add_distrib, ← Finset.mul_sum,
      show (∑ c : Finset (Fin 5), (if c.card = 1 then (0 : ℤ) else 2)) = 54 by decide +kernel] at h ⊢
    omega
  have F : ∀ a, ∑ e, (∑ c, c5 c e * x c) * c5 a e = 32 * x a := by
    intro a
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ c, ∑ e, c5 c e * x c * c5 a e = if c = a then 32 * x a else 0 := by
      intro c
      have : ∀ e, c5 c e * x c * c5 a e = x c * c5 (c ∆ a) e := fun e => by rw [← c5_mul]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, c5_sum]
      by_cases h : c = a
      · subst h; simp; ring
      · have h' : c ∆ a ≠ ∅ := fun h' => h (symmDiff_eq_bot.1 h')
        simp [h, h']
    simp_rw [this]
    simp
  have Q : ∀ a b u v, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → a ≠ ∅ → b ≠ ∅ → a ∆ b ≠ ∅ →
      0 ≤ 4 + u * x a + v * x b + u * v * x (a ∆ b) := by
    intro a b u v hu hv ha hb hab
    have h5 : 0 ≤ ∑ e, ((∑ c, c5 c e * x c) - 2) * ((1 + u * c5 a e) * (1 + v * c5 b e)) := by
      refine Finset.sum_nonneg fun e _ => mul_nonneg (hn e) (mul_nonneg ?_ ?_)
      · rcases hu with rfl | rfl <;> rcases c5_pm a e with h | h <;> rw [h] <;> norm_num
      · rcases hv with rfl | rfl <;> rcases c5_pm b e with h | h <;> rw [h] <;> norm_num
    have h6 : ∀ e, ((∑ c, c5 c e * x c) - 2) * ((1 + u * c5 a e) * (1 + v * c5 b e)) =
        (∑ c, c5 c e * x c) * c5 ∅ e + u * ((∑ c, c5 c e * x c) * c5 a e) +
        v * ((∑ c, c5 c e * x c) * c5 b e) + u * v * ((∑ c, c5 c e * x c) * c5 (a ∆ b) e) +
        (-2) * c5 ∅ e + (-2 * u) * c5 a e + (-2 * v) * c5 b e + (-2 * u * v) * c5 (a ∆ b) e := by
      intro e
      rw [← c5_mul, show c5 ∅ e = 1 by simp [c5]]
      ring
    rw [Finset.sum_congr rfl fun e _ => h6 e] at h5
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F, c5_sum, if_neg ha, if_neg hb, if_neg hab,
      if_true, h0] at h5
    linarith
  obtain ⟨t, t1, t2, t3, t4, t5⟩ := base5 (decide (x {0,1} = -2)) (decide (x {0,2} = -2))
    (decide (x {0,3} = -2)) (decide (x {0,4} = -2)) (decide (x {0,1,2} = -2))
  have hb : ∀ c, 2 ≤ c.card → c5 c t = sg (decide (x c = -2)) → x c = 2 * c5 c t := by
    intro c hc h
    rw [h]
    rcases h2 c hc with h | h <;> rw [h] <;> decide
  have h01 := hb {0,1} (by decide) t1
  have h02 := hb {0,2} (by decide) t2
  have h03 := hb {0,3} (by decide) t3
  have h04 := hb {0,4} (by decide) t4
  have h012 := hb {0,1,2} (by decide) t5
  have step : ∀ a b c : Finset (Fin 5), a ∆ b = c → 2 ≤ a.card → 2 ≤ b.card → 2 ≤ c.card →
      x a = 2 * c5 a t → x b = 2 * c5 b t → x c = 2 * c5 c t := by
    intro a b c hab ha hb hc xa xb
    subst hab
    have q := Q a b (-c5 a t) (-c5 b t)
      (by rcases c5_pm a t with h | h <;> rw [h] <;> norm_num)
      (by rcases c5_pm b t with h | h <;> rw [h] <;> norm_num)
      (by rintro rfl; simp at ha) (by rintro rfl; simp at hb)
      (by intro h; rw [h] at hc; simp at hc)
    rw [← c5_mul]
    rw [xa, xb] at q
    rcases c5_pm a t with h | h <;> rcases c5_pm b t with h' | h' <;>
      rcases h2 _ hc with h3 | h3 <;> rw [h, h', h3] at q <;> rw [h, h', h3] <;> omega
  have hx2 : ∀ c : Finset (Fin 5), 2 ≤ c.card → x c = 2 * c5 c t := by
    have h12 := step {0,1} {0,2} {1,2} (by decide) (by decide) (by decide) (by decide) h01 h02
    have h13 := step {0,1} {0,3} {1,3} (by decide) (by decide) (by decide) (by decide) h01 h03
    have h14 := step {0,1} {0,4} {1,4} (by decide) (by decide) (by decide) (by decide) h01 h04
    have h23 := step {0,2} {0,3} {2,3} (by decide) (by decide) (by decide) (by decide) h02 h03
    have h0123 := step {0,1} {2,3} {0,1,2,3} (by decide) (by decide) (by decide) (by decide) h01 h23
    have h24 := step {0,2} {0,4} {2,4} (by decide) (by decide) (by decide) (by decide) h02 h04
    have h0124 := step {0,1} {2,4} {0,1,2,4} (by decide) (by decide) (by decide) (by decide) h01 h24
    have h34 := step {0,3} {0,4} {3,4} (by decide) (by decide) (by decide) (by decide) h03 h04
    have h0134 := step {0,1} {3,4} {0,1,3,4} (by decide) (by decide) (by decide) (by decide) h01 h34
    have h0234 := step {0,2} {3,4} {0,2,3,4} (by decide) (by decide) (by decide) (by decide) h02 h34
    have h1234 := step {0,1} {0,2,3,4} {1,2,3,4} (by decide) (by decide) (by decide) (by decide) h01 h0234
    have h123 := step {0,3} {0,1,2} {1,2,3} (by decide) (by decide) (by decide) (by decide) h03 h012
    have h023 := step {0,1} {1,2,3} {0,2,3} (by decide) (by decide) (by decide) (by decide) h01 h123
    have h013 := step {0,2} {1,2,3} {0,1,3} (by decide) (by decide) (by decide) (by decide) h02 h123
    have h124 := step {0,4} {0,1,2} {1,2,4} (by decide) (by decide) (by decide) (by decide) h04 h012
    have h024 := step {0,1} {1,2,4} {0,2,4} (by decide) (by decide) (by decide) (by decide) h01 h124
    have h014 := step {0,2} {1,2,4} {0,1,4} (by decide) (by decide) (by decide) (by decide) h02 h124
    have h01234 := step {0,3} {1,2,4} {0,1,2,3,4} (by decide) (by decide) (by decide) (by decide) h03 h124
    have h234 := step {0,1} {0,1,2,3,4} {2,3,4} (by decide) (by decide) (by decide) (by decide) h01 h01234
    have h134 := step {0,2} {0,1,2,3,4} {1,3,4} (by decide) (by decide) (by decide) (by decide) h02 h01234
    have h034 := step {0,1} {1,3,4} {0,3,4} (by decide) (by decide) (by decide) (by decide) h01 h134
    have hl : ∀ c : Finset (Fin 5), 2 ≤ c.card → c ∈ ([{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}, {0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}, {0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}] : List (Finset (Fin 5))) := by decide +kernel
    intro c hc
    have := hl c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h12
    · exact h13
    · exact h14
    · exact h23
    · exact h24
    · exact h34
    · exact h012
    · exact h013
    · exact h014
    · exact h023
    · exact h024
    · exact h034
    · exact h123
    · exact h124
    · exact h134
    · exact h234
    · exact h0123
    · exact h0124
    · exact h0134
    · exact h0234
    · exact h1234
    · exact h01234
  have hx : ∀ c, x c = vv 0 t c := by
    intro c
    unfold vv
    split_ifs with a b
    · rw [Finset.card_eq_zero] at a
      rw [a, h0]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 b
      rw [h1]; ring
    · exact hx2 c (by omega)
  have := hs (t ∆ {0})
  simp only [hx] at this
  exact absurd this (not_le.2 (fin0 t))

def hh1 : Fin 8 → ℤ := ![0,1,0,1,2,2,2,1]
def hh2 : Fin 8 → ℤ := ![1,0,1,1,2,1,0,2]
lemma hh1_dvd : ∀ k, (3 : ℤ) ∣ ∑ q, hh1 q * B0 q k := by decide +kernel
lemma hh2_dvd : ∀ k, (3 : ℤ) ∣ ∑ q, hh2 q * B0 q k := by decide +kernel
lemma hh_or : ∀ q, (hh1 q = 1 ∨ hh1 q = 2) ∨ (hh2 q = 1 ∨ hh2 q = 2) := by decide +kernel
lemma B0_pm : ∀ q k, B0 q k = 1 ∨ B0 q k = -1 := by decide +kernel
lemma sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma Bj_pm (j : J) (p : Fin 8) (k : Fin 12) : Bj j p k = 1 ∨ Bj j p k = -1 := by
  unfold Bj
  rcases sg_pm (j.2.1 p) with h | h <;> rcases B0_pm (j.1 p) k with h' | h' <;> rw [h, h'] <;> norm_num

lemma three_dvd (V : Fin 8 → ℤ) (j : J) (y : Fin 12 → ℤ) (hV : ∀ p, V p = ∑ k, y k * Bj j p k)
    (p0 : Fin 8) (hz : ∀ p, p ≠ p0 → V p = 0) (h : Fin 8 → ℤ)
    (hh : ∀ k, (3 : ℤ) ∣ ∑ q, h q * B0 q k) : (3 : ℤ) ∣ h (j.1 p0) * (sg (j.2.1 p0) * V p0) := by
  have e1 : ∑ p, h (j.1 p) * (sg (j.2.1 p) * V p) = h (j.1 p0) * (sg (j.2.1 p0) * V p0) := by
    refine Finset.sum_eq_single p0 (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [hz p hp]; ring
  have e2 : ∑ p, h (j.1 p) * (sg (j.2.1 p) * V p) = ∑ k, y k * ∑ q, h q * B0 q k := by
    have : ∀ k, ∑ q, h q * B0 q k = ∑ p, h (j.1 p) * B0 (j.1 p) k := fun k =>
      (Equiv.sum_comp j.1 (fun q => h q * B0 q k)).symm
    simp_rw [this, hV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    unfold Bj
    rcases sg_pm (j.2.1 p) with h | h <;> rw [h] <;> ring
  rw [← e1, e2]
  exact Finset.dvd_sum fun k _ => (hh k).mul_left _

lemma four_dvd (V : Fin 8 → ℤ) (j : J) (y : Fin 12 → ℤ) (hy : ∀ k, y k = -2 ∨ y k = 0 ∨ y k = 2)
    (hV : ∀ p, V p = ∑ k, y k * Bj j p k)
    (p0 q : Fin 8) (hz : V q = 0) : (4 : ℤ) ∣ V p0 := by
  have : V p0 = ∑ k, y k * (Bj j p0 k - Bj j q k) := by
    have h : ∑ k, y k * (Bj j p0 k - Bj j q k) = V p0 - V q := by
      rw [hV, hV, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h, hz, sub_zero]
  rw [this]
  refine Finset.dvd_sum fun k _ => ?_
  rcases hy k with h | h | h <;> rcases Bj_pm j p0 k with h1 | h1 <;>
    rcases Bj_pm j q k with h2 | h2 <;> rw [h, h1, h2] <;> norm_num

lemma room : ∀ c : Finset (Fin 5), 2 ≤ c.card → ∃ k : Fin 5, 2 ≤ (c ∆ {k}).card :=
  heavy.2.2.2.2.2.2

/-- the copies of the unsigned, unpermuted block -/
def cp (i : Fin 16) : J := (1, fun _ => false, i)

lemma cp_inj : Function.Injective cp := fun a b h => by
  simpa [cp] using h

/-- the values in units of four -/
lemma units (v : Finset J → ℤ) (h0 : v ∅ = 6)
    (hp : ∀ a b, |v a + v b| ≤ 6 + v (a ∆ b)) (hm : ∀ a b, |v a - v b| ≤ 6 - v (a ∆ b))
    (hs : ∀ S e : Finset J, 0 ≤ ∑ c ∈ S.powerset, ch c e * v c)
    (h2 : ∀ c, 2 ≤ c.card → v c = 2 ∨ v c = -2 ∨ v c = 6 ∨ v c = -6)
    (h1 : ∀ j, v {j} = 0 ∨ v {j} = 3 ∨ v {j} = -3 ∨ v {j} = 6 ∨ v {j} = -6) :
    ∀ c, v c = 6 ∨ v c = -6 := by
  have six : ∀ a b, (v a = 6 ∨ v a = -6) → v (a ∆ b) = v b ∨ v (a ∆ b) = - v b := by
    intro a b h
    have a1 := hp a b
    have a2 := hm a b
    rw [abs_le] at a1 a2
    omega
  by_cases hex : ∃ j, v {j} = 6 ∨ v {j} = -6
  · obtain ⟨j, hj⟩ := hex
    have hall : ∀ i, v {i} = 6 ∨ v {i} = -6 := by
      intro i
      by_cases hij : j = i
      · rwa [← hij]
      · have hc : (({j} : Finset J) ∆ {i}).card = 2 := by
          have : (({j} : Finset J) ∆ {i}) = {j, i} := by
            ext k
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · tauto
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, hij⟩
              · exact Or.inr ⟨rfl, fun h => hij h.symm⟩
          rw [this, Finset.card_pair hij]
        have a1 := h2 _ hc.ge
        have a2 := six {j} {i} hj
        have a3 := h1 i
        omega
    intro c
    induction c using Finset.induction_on with
    | empty => exact Or.inl h0
    | insert i s hi ih =>
      have e : ({i} : Finset J) ∆ s = insert i s := by
        ext k
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · tauto
        · rintro (rfl | h)
          · exact Or.inl ⟨rfl, hi⟩
          · exact Or.inr ⟨h, fun h' => hi (h' ▸ h)⟩
      have a2 := six {i} s (hall i)
      rw [e] at a2
      omega
  · exfalso
    push Not at hex
    obtain ⟨S, hS, hS'⟩ : ∃ S : Finset (Fin 16), 5 ≤ S.card ∧
        ((∀ i ∈ S, v {cp i} = 0) ∨ (∀ i ∈ S, v {cp i} = 3 ∨ v {cp i} = -3)) := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
        (fun i => v {cp i} = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hc
      by_cases h : 5 ≤ (Finset.univ.filter fun i : Fin 16 => v {cp i} = 0).card
      · exact ⟨_, h, Or.inl fun i hi => (Finset.mem_filter.1 hi).2⟩
      · refine ⟨Finset.univ.filter fun i : Fin 16 => ¬ v {cp i} = 0, by omega, Or.inr fun i hi => ?_⟩
        have a1 := (Finset.mem_filter.1 hi).2
        have a2 := h1 (cp i)
        have a3 := hex (cp i)
        omega
    have hf : Function.Injective (fun i : Fin 5 => cp (S.orderEmbOfCardLe hS i)) :=
      cp_inj.comp (S.orderEmbOfCardLe hS).injective
    have hfS : ∀ i, S.orderEmbOfCardLe hS i ∈ S := fun i => Finset.orderEmbOfCardLe_mem S hS i
    generalize hfe : (fun i : Fin 5 => cp (S.orderEmbOfCardLe hS i)) = f at hf
    have hf1 : (∀ i, v {f i} = 0) ∨ (∀ i, v {f i} = 3 ∨ v {f i} = -3) := by
      subst hfe
      exact hS'.imp (fun h i => h _ (hfS i)) (fun h i => h _ (hfS i))
    have x0 : v ((∅ : Finset (Fin 5)).image f) = 6 := by rw [Finset.image_empty, h0]
    have xp : ∀ a b : Finset (Fin 5), |v (a.image f) + v (b.image f)| ≤ 6 + v ((a ∆ b).image f) :=
      fun a b => by rw [Finset.image_symmDiff _ _ hf]; exact hp _ _
    have xm : ∀ a b : Finset (Fin 5), |v (a.image f) - v (b.image f)| ≤ 6 - v ((a ∆ b).image f) :=
      fun a b => by rw [Finset.image_symmDiff _ _ hf]; exact hm _ _
    have xs : ∀ e : Finset (Fin 5), 0 ≤ ∑ c : Finset (Fin 5), c5 c e * v (c.image f) := by
      intro e
      have := hs (Finset.univ.image f) (e.image f)
      rw [Finset.powerset_image, Finset.sum_image (fun a _ b _ h => Finset.image_injective hf h),
        Finset.powerset_univ] at this
      refine this.trans_eq (Finset.sum_congr rfl fun c _ => ?_)
      rw [ch_image _ hf]
      rfl
    have x2 : ∀ c : Finset (Fin 5), 2 ≤ c.card → v (c.image f) = 2 ∨ v (c.image f) = -2 := by
      intro c hc
      obtain ⟨k, hk⟩ := room c hc
      have a1 := h2 (c.image f) (by rwa [Finset.card_image_of_injective _ hf])
      have a2 := h2 ((c ∆ {k}).image f) (by rwa [Finset.card_image_of_injective _ hf])
      have a3 := six (c.image f) (({k} : Finset (Fin 5)).image f)
      rw [← Finset.image_symmDiff _ _ hf, Finset.image_singleton] at a3
      have a4 := hex (f k)
      have a5 := h1 (f k)
      omega
    rcases hf1 with h | h
    · exact core0 (fun c => v (c.image f)) x0 xs x2 (fun i => by simpa using h i)
    · exact core3 (fun c => v (c.image f)) x0 xp xm xs x2 (fun i => by simpa using h i)

theorem fiber (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (p0 : Fin 8) (h : U ∅ p0 = 24) :
    ∀ c, |U c p0| = 24 := by
  have habs := abs_le_zero U hU
  have hpos : ∀ p, 0 ≤ U ∅ p := fun p => (abs_nonneg _).trans (habs ∅ p)
  have sumV : ∀ V Y : Fin 8 → ℤ, (∀ p, V p = ∑ b, Y b * H p b) → ∑ p, V p = 8 * Y 0 := by
    intro V Y hV
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := expand V Y hV
    rw [Fin.sum_univ_eight]
    linarith
  have hz : ∀ p, p ≠ p0 → U ∅ p = 0 := by
    obtain ⟨Y, h3, -, hV⟩ := hU.h0
    have a1 := sumV _ Y hV
    rw [h3, ← Finset.add_sum_erase _ _ (Finset.mem_univ p0), h] at a1
    have a2 : ∑ p ∈ Finset.univ.erase p0, U ∅ p = 0 := by linarith
    intro p hp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).1 a2 p
      (Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩)
  have hzc : ∀ c p, p ≠ p0 → U c p = 0 := by
    intro c p hp
    have := habs c p
    rw [hz p hp] at this
    exact abs_nonpos_iff.1 this
  have h24 : ∀ c, -24 ≤ U c p0 ∧ U c p0 ≤ 24 := fun c => by
    have := habs c p0
    rwa [h, abs_le] at this
  have big : ∀ c : Finset J, 2 ≤ c.card →
      U c p0 = 8 ∨ U c p0 = -8 ∨ U c p0 = 24 ∨ U c p0 = -24 := by
    intro c hc
    obtain ⟨Y, hY, hV⟩ := hU.hA c hc
    have a1 := sumV _ Y hV
    rw [Finset.sum_eq_single p0 (fun p _ hp => hzc c p hp)
      (fun h => absurd (Finset.mem_univ _) h)] at a1
    have a2 := hY 0
    omega
  have sing : ∀ j : J, U {j} p0 = 0 ∨ U {j} p0 = 12 ∨ U {j} p0 = -12 ∨ U {j} p0 = 24 ∨
      U {j} p0 = -24 := by
    intro j
    obtain ⟨y, hy, hV⟩ := hU.hB j
    obtain ⟨q, hq⟩ : ∃ q : Fin 8, q ≠ p0 := exists_ne p0
    have a4 := four_dvd _ j y hy hV p0 q (hzc _ q hq)
    have b1 := three_dvd _ j y hV p0 (hzc _) hh1 hh1_dvd
    have b2 := three_dvd _ j y hV p0 (hzc _) hh2 hh2_dvd
    have a3 : (3 : ℤ) ∣ U {j} p0 := by
      rcases sg_pm (j.2.1 p0) with s | s <;> rw [s] at b1 b2 <;>
        rcases hh_or (j.1 p0) with (r | r) | (r | r) <;> first | (rw [r] at b1; omega) | (rw [r] at b2; omega)
    have a5 := h24 {j}
    omega
  have hv : ∀ c, ∃ v, U c p0 = 4 * v := by
    intro c
    by_cases c0 : c.card = 0
    · rw [Finset.card_eq_zero] at c0
      exact ⟨6, by rw [c0, h]; norm_num⟩
    · by_cases c1 : c.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 c1
        have := sing j
        exact ⟨U {j} p0 / 4, by omega⟩
      · have := big c (by omega)
        exact ⟨U c p0 / 4, by omega⟩
  choose v hv using hv
  have := units v (by have := hv ∅; omega)
    (fun a b => by
      have := hU.quadP a b p0
      rw [abs_le, h, hv, hv, hv] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2])
    (fun a b => by
      have := hU.quadM a b p0
      rw [abs_le, h, hv, hv, hv] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2])
    (fun S e => by
      have := hU.posS S e p0
      have e1 : ∑ c ∈ S.powerset, ch c e * U c p0 = 4 * ∑ c ∈ S.powerset, ch c e * v c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [hv]; ring
      rw [e1] at this
      linarith)
    (fun c hc => by have a1 := big c hc; rw [hv] at a1; omega)
    (fun j => by have a1 := sing j; rw [hv] at a1; omega)
  intro c
  rw [hv]
  rcases this c with h | h <;> rw [h] <;> norm_num


end OMA.CE.K3

namespace OMA.CE.K2
open Finset OMA.CE
open scoped symmDiff


/-! the system on five killers, indexed by numbers -/

def h1 : Fin 8 → ℤ := ![0, 1, 0, 1, 2, 2, 2, 1]
def h2 : Fin 8 → ℤ := ![1, 0, 1, 1, 2, 1, 0, 2]

theorem h1B (k : Fin 12) : ∃ a, ∑ q, h1 q * B0 q k = 3 * a := by
  revert k
  have : ∀ k : Fin 12, (∑ q, h1 q * B0 q k) % 3 = 0 := by decide +kernel
  intro k; exact ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (this k))).symm⟩
theorem h2B (k : Fin 12) : ∃ a, ∑ q, h2 q * B0 q k = 3 * a := by
  revert k
  have : ∀ k : Fin 12, (∑ q, h2 q * B0 q k) % 3 = 0 := by decide +kernel
  intro k; exact ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (this k))).symm⟩

theorem HH (b b' : Fin 8) : ∑ p, H p b' * H p b = if b' = b then 8 else 0 := by
  revert b b'; decide +kernel

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl
theorem B0_pm (p k) : B0 p k = 1 ∨ B0 p k = -1 := by revert p k; decide +kernel
theorem H_pm (p b) : H p b = 1 ∨ H p b = -1 := by revert p b; decide +kernel
theorem sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

theorem congA (V Y : Fin 8 → ℤ) (hY : ∀ b, Y b = -3 ∨ Y b = -1 ∨ Y b = 1 ∨ Y b = 3)
    (hV : ∀ p, V p = ∑ b, Y b * H p b) (b : Fin 8) : (∑ p, V p * H p b) % 16 = 8 := by
  have : ∑ p, V p * H p b = 8 * Y b := by
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, HH]
    simp [mul_comm]
  rw [this]
  rcases hY b with h | h | h | h <;> rw [h] <;> rfl

theorem congB (V : Fin 8 → ℤ) (y : Fin 12 → ℤ) (j : J)
    (hV : ∀ p, V p = ∑ k, y k * Bj j p k) (h : Fin 8 → ℤ)
    (hh : ∀ k, ∃ a, ∑ q, h q * B0 q k = 3 * a) :
    (∑ p, V p * (sg (j.2.1 p) * h (j.1 p))) % 3 = 0 := by
  choose a ha using hh
  have : ∑ p, V p * (sg (j.2.1 p) * h (j.1 p)) = 3 * ∑ k, y k * a k := by
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∑ p, h (j.1 p) * B0 (j.1 p) k = 3 * a k := by
      rw [← ha k]; exact Equiv.sum_comp j.1 (fun q => h q * B0 q k)
    calc _ = ∑ p, y k * (h (j.1 p) * B0 (j.1 p) k) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold Bj
          linear_combination (y k * B0 (j.1 p) k * h (j.1 p)) * sg_sq (j.2.1 p)
      _ = _ := by rw [← Finset.mul_sum, e]; ring
  rw [this]; simp

theorem mod4A (V Y : Fin 8 → ℤ) (hY : ∀ b, Y b = -3 ∨ Y b = -1 ∨ Y b = 1 ∨ Y b = 3)
    (hV : ∀ p, V p = ∑ b, Y b * H p b) : ∃ r, (r = 0 ∨ r = 2) ∧ ∀ p, V p % 4 = r := by
  have e : ∀ p, ∃ d, V p = ∑ b, Y b + 4 * d - (8 - ∑ b, H p b) := by
    intro p
    have : ∀ b, ∃ d, Y b * H p b = Y b + 4 * d - (1 - H p b) := by
      intro b
      rcases H_pm p b with h | h <;> rw [h]
      · exact ⟨0, by ring⟩
      · rcases hY b with h | h | h | h <;> rw [h]
        exacts [⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    choose d hd using this
    refine ⟨∑ b, d b, ?_⟩
    rw [hV]
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp
  have e2 : ∀ p, (8 - ∑ b, H p b) % 4 = 0 := by decide +kernel
  have e3 : ∃ a, ∑ b, Y b = 2 * a := by
    have : ∀ b, ∃ a, Y b = 2 * a + 1 := fun b => by
      rcases hY b with h | h | h | h
      exacts [⟨-2, by omega⟩, ⟨-1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    choose a ha using this
    refine ⟨∑ b, a b + 4, ?_⟩
    simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    ring
  clear hY hV
  obtain ⟨a, ha⟩ := e3
  refine ⟨(∑ b, Y b) % 4, by omega, fun p => ?_⟩
  obtain ⟨d, hd⟩ := e p
  have := e2 p
  omega

theorem mod4B (V : Fin 8 → ℤ) (y : Fin 12 → ℤ) (j : J)
    (hy : ∀ k, y k = -2 ∨ y k = 0 ∨ y k = 2)
    (hV : ∀ p, V p = ∑ k, y k * Bj j p k) : ∃ r, (r = 0 ∨ r = 2) ∧ ∀ p, V p % 4 = r := by
  have e3 : ∃ a, ∑ k, y k = 2 * a := by
    have : ∀ k, ∃ a, y k = 2 * a := fun k => by
      rcases hy k with h | h | h
      exacts [⟨-1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    choose a ha using this
    exact ⟨∑ k, a k, by simp only [ha, Finset.mul_sum]⟩
  have e : ∀ p, ∃ d, V p = ∑ k, y k + 4 * d := by
    intro p
    have : ∀ k, ∃ d, y k * Bj j p k = y k + 4 * d := by
      intro k
      have : Bj j p k = 1 ∨ Bj j p k = -1 := by
        unfold Bj
        rcases sg_pm (j.2.1 p) with h | h <;> rcases B0_pm (j.1 p) k with h' | h' <;> rw [h, h'] <;> simp
      rcases this with h | h <;> rw [h]
      · exact ⟨0, by ring⟩
      · rcases hy k with h | h | h <;> rw [h]
        exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    choose d hd using this
    refine ⟨∑ k, d k, ?_⟩
    rw [hV]
    simp only [hd, Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨a, ha⟩ := e3
  refine ⟨(2 * a) % 4, by omega, fun p => ?_⟩
  obtain ⟨d, hd⟩ := e p
  omega


/-! the numbered system -/

def par (c e : ℕ) : Bool :=
  (c.testBit 0 && e.testBit 0) ^^ (c.testBit 1 && e.testBit 1) ^^ (c.testBit 2 && e.testBit 2) ^^
  (c.testBit 3 && e.testBit 3) ^^ (c.testBit 4 && e.testBit 4)

def F5 (m : ℕ) : Finset (Fin 5) := Finset.univ.filter (fun i => m.testBit i.val = true)

structure VS (V : ℕ → Fin 8 → ℤ) (f : Fin 5 → Fin 8 → Fin 8) (s : Fin 5 → Fin 8 → Bool) : Prop where
  q1 : ∀ a b p, |V a p + V b p| ≤ V 0 p + V (a ^^^ b) p
  q2 : ∀ a b p, |V a p - V b p| ≤ V 0 p - V (a ^^^ b) p
  ps : ∀ χ : ℕ → ℤ, (∀ a b, χ (a ^^^ b) = χ a * χ b) → (∀ a, χ a = 1 ∨ χ a = -1) →
    ∀ k ≤ 5, ∀ p, 0 ≤ ∑ m ∈ Finset.range (2 ^ k), χ m * V m p
  a : ∀ m < 32, 2 ≤ (F5 m).card → ∀ b, (∑ p, V m p * H p b) % 16 = 8
  b1 : ∀ i : Fin 5, (∑ p, V (2 ^ i.val) p * (sg (s i p) * h1 (f i p))) % 3 = 0
  b2 : ∀ i : Fin 5, (∑ p, V (2 ^ i.val) p * (sg (s i p) * h2 (f i p))) % 3 = 0
  m4 : ∀ m < 32, m ≠ 0 → ∃ r, (r = 0 ∨ r = 2) ∧ ∀ p, V m p % 4 = r

def tw (i m : ℕ) : ℤ := if m.testBit i then -1 else 1

theorem tw_pm (i m) : tw i m = 1 ∨ tw i m = -1 := by unfold tw; split <;> simp
theorem tw_xor (i a b) : tw i (a ^^^ b) = tw i a * tw i b := by
  unfold tw; rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem VS.flip {V f s} (h : VS V f s) (i : ℕ) : VS (fun m p => tw i m * V m p) f s := by
  have t0 : tw i 0 = 1 := by simp [tw]
  constructor
  · intro a b p
    have g1 := abs_le.1 (h.q1 a b p); have g2 := abs_le.1 (h.q2 a b p)
    simp only [t0, tw_xor]
    rcases tw_pm i a with ha | ha <;> rcases tw_pm i b with hb | hb <;> rw [ha, hb] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [g1.1, g1.2, g2.1, g2.2]
  · intro a b p
    have g1 := abs_le.1 (h.q1 a b p); have g2 := abs_le.1 (h.q2 a b p)
    simp only [t0, tw_xor]
    rcases tw_pm i a with ha | ha <;> rcases tw_pm i b with hb | hb <;> rw [ha, hb] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [g1.1, g1.2, g2.1, g2.2]
  · intro χ h1 h2 k hk p
    have := h.ps (fun m => χ m * tw i m) (fun a b => by simp only [h1, tw_xor]; ring)
      (fun a => by rcases h2 a with h | h <;> rcases tw_pm i a with h' | h' <;> rw [h, h'] <;> simp) k hk p
    simpa only [mul_assoc] using this
  · intro m hm hc b
    have := h.a m hm hc b
    simp only [mul_assoc, ← Finset.mul_sum]
    rcases tw_pm i m with ha | ha <;> rw [ha] <;> omega
  · intro j
    have := h.b1 j
    simp only [mul_assoc, ← Finset.mul_sum] at this ⊢
    rcases tw_pm i (2 ^ j.val) with ha | ha <;> rw [ha] <;> omega
  · intro j
    have := h.b2 j
    simp only [mul_assoc, ← Finset.mul_sum] at this ⊢
    rcases tw_pm i (2 ^ j.val) with ha | ha <;> rw [ha] <;> omega
  · intro m hm h0
    obtain ⟨r, hr, h2⟩ := h.m4 m hm h0
    refine ⟨r, hr, fun p => ?_⟩
    have := h2 p
    rcases tw_pm i m with ha | ha <;> simp only [ha] <;> omega

theorem VS.fix {V f s} (h : VS V f s) (q : Fin 8) (i m : ℕ) (hm : m.testBit i = true)
    (P : List ℕ) (hP : ∀ k ∈ P, k.testBit i = false ∧ 0 ≤ V k q) :
    ∃ V', VS V' f s ∧ V' 0 = V 0 ∧ ∀ k ∈ m :: P, 0 ≤ V' k q := by
  by_cases c : 0 ≤ V m q
  · refine ⟨V, h, rfl, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    exacts [c, (hP k hk).2]
  · refine ⟨_, h.flip i, by funext p; simp [tw], fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · simp only [tw, hm, if_true]; omega
    · simp only [tw, (hP k hk).1]; simpa using (hP k hk).2

theorem VS.wlog {V f s} (h : VS V f s) (q : Fin 8) :
    ∃ V', VS V' f s ∧ V' 0 = V 0 ∧ ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V' k q := by
  obtain ⟨V1, a1, b1, c1⟩ := h.fix q 0 1 (by decide) [] (by simp)
  obtain ⟨V2, a2, b2, c2⟩ := a1.fix q 1 3 (by decide) [1] (fun k hk => ⟨by
    revert k; decide, c1 k hk⟩)
  obtain ⟨V3, a3, b3, c3⟩ := a2.fix q 2 5 (by decide) [3, 1] (fun k hk => ⟨by
    revert k; decide, c2 k hk⟩)
  obtain ⟨V4, a4, b4, c4⟩ := a3.fix q 3 9 (by decide) [5, 3, 1] (fun k hk => ⟨by
    revert k; decide, c3 k hk⟩)
  obtain ⟨V5, a5, b5, c5⟩ := a4.fix q 4 17 (by decide) [9, 5, 3, 1] (fun k hk => ⟨by
    revert k; decide, c4 k hk⟩)
  exact ⟨V5, a5, by rw [b5, b4, b3, b2, b1], c5⟩

theorem F5_xor (a b : ℕ) : F5 (a ^^^ b) = F5 a ∆ F5 b := by
  ext i
  simp only [F5, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

def jk (π : Fin 5 → Equiv.Perm (Fin 8)) (s : Fin 5 → Fin 8 → Bool) : Fin 5 ↪ J :=
  ⟨fun i => (π i, s i, ⟨i.val, by omega⟩), fun a b h => by
    have := congrArg (fun j : J => j.2.2.val) h
    exact Fin.ext this⟩

theorem chi_eq (χ : ℕ → ℤ) (h1 : ∀ a b, χ (a ^^^ b) = χ a * χ b) (h2 : ∀ a, χ a = 1 ∨ χ a = -1) :
    ∀ m < 32, (∏ i ∈ F5 m, χ (2 ^ i.val)) = χ m := by
  have h0 : χ 0 = 1 := by
    have := h1 0 0
    rcases h2 0 with h | h <;> simp [h] at this ⊢
  have key : ∀ m < 32, m = (if m.testBit 0 then 1 else 0) ^^^ (if m.testBit 1 then 2 else 0) ^^^
      (if m.testBit 2 then 4 else 0) ^^^ (if m.testBit 3 then 8 else 0) ^^^
      (if m.testBit 4 then 16 else 0) := by decide +kernel
  intro m hm
  conv_rhs => rw [key m hm]
  simp only [h1, F5, Finset.prod_filter, Fin.prod_univ_five]
  have c : ∀ (b : Bool) (n : ℕ), χ (if b = true then n else 0) = if b = true then χ n else 1 := by
    intro b n; cases b <;> simp [h0]
  simp only [c]
  rfl

theorem F5_pow : ∀ k ≤ 5, (F5 (2 ^ k - 1)).powerset = (Finset.range (2 ^ k)).image F5 := by
  decide +kernel
theorem F5_inj : ∀ a < 32, ∀ b < 32, F5 a = F5 b → a = b := by decide +kernel
theorem F5_two : ∀ i : Fin 5, F5 (2 ^ i.val) = {i} := by decide +kernel
theorem F5_one : ∀ m < 32, m ≠ 0 → (F5 m).card < 2 → ∃ i : Fin 5, m = 2 ^ i.val := by decide +kernel

theorem mkVS (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (π : Fin 5 → Equiv.Perm (Fin 8))
    (s : Fin 5 → Fin 8 → Bool) :
    VS (fun m => U ((F5 m).map (jk π s))) (fun i => π i) s := by
  have e0 : (F5 0).map (jk π s) = ∅ := by
    have : F5 0 = ∅ := by decide +kernel
    rw [this]; rfl
  have ex : ∀ a b, (F5 (a ^^^ b)).map (jk π s) = (F5 a).map (jk π s) ∆ (F5 b).map (jk π s) := by
    intro a b
    rw [F5_xor]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hi with h | h
      · exact Or.inl ⟨⟨i, h.1, rfl⟩, by rintro ⟨i', h', e⟩; rw [(jk π s).injective e] at h'; exact h.2 h'⟩
      · exact Or.inr ⟨⟨i, h.1, rfl⟩, by rintro ⟨i', h', e⟩; rw [(jk π s).injective e] at h'; exact h.2 h'⟩
    · rintro (⟨⟨i, hi, rfl⟩, h⟩ | ⟨⟨i, hi, rfl⟩, h⟩)
      · exact ⟨i, Or.inl ⟨hi, fun h' => h ⟨i, h', rfl⟩⟩, rfl⟩
      · exact ⟨i, Or.inr ⟨hi, fun h' => h ⟨i, h', rfl⟩⟩, rfl⟩
  constructor
  · intro a b p; simp only [e0, ex]; exact hU.quadP _ _ p
  · intro a b p; simp only [e0, ex]; exact hU.quadM _ _ p
  · intro χ h1 h2 k hk p
    have key := hU.posS ((F5 (2 ^ k - 1)).map (jk π s))
      ((Finset.univ.filter (fun i : Fin 5 => χ (2 ^ i.val) = -1)).map (jk π s)) p
    have lt : ∀ m ∈ Finset.range (2 ^ k), m < 32 := fun m hm =>
      lt_of_lt_of_le (Finset.mem_range.1 hm) (Nat.pow_le_pow_right (by norm_num) hk)
    have ep : ((F5 (2 ^ k - 1)).map (jk π s)).powerset =
        (Finset.range (2 ^ k)).image (fun m => (F5 m).map (jk π s)) := by
      rw [Finset.map_eq_image, Finset.powerset_image, F5_pow k hk, Finset.image_image]
      refine Finset.image_congr fun m _ => ?_
      simp [Finset.map_eq_image]
    rw [ep, Finset.sum_image] at key
    · refine le_of_le_of_eq key (Finset.sum_congr rfl fun m hm => ?_)
      congr 1
      rw [← chi_eq χ h1 h2 m (lt m hm)]
      unfold ch
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h2 (2 ^ i.val) with h | h <;> rw [h] <;> simp
    · intro a ha b hb h
      exact F5_inj a (lt a ha) b (lt b hb) (Finset.map_injective _ h)
  · intro m hm hc b
    obtain ⟨Y, hY, hV⟩ := hU.hA ((F5 m).map (jk π s)) (by rwa [Finset.card_map])
    exact congA _ Y hY hV b
  · intro i
    obtain ⟨y, hy, hV⟩ := hU.hB (jk π s i)
    have := congB _ y _ hV h1 h1B
    simp only [F5_two, Finset.map_singleton]
    exact this
  · intro i
    obtain ⟨y, hy, hV⟩ := hU.hB (jk π s i)
    have := congB _ y _ hV h2 h2B
    simp only [F5_two, Finset.map_singleton]
    exact this
  · intro m hm h0
    by_cases hc : 2 ≤ (F5 m).card
    · obtain ⟨Y, hY, hV⟩ := hU.hA ((F5 m).map (jk π s)) (by rwa [Finset.card_map])
      exact mod4A _ Y hY hV
    · obtain ⟨i, rfl⟩ := F5_one m hm h0 (by omega)
      obtain ⟨y, hy, hV⟩ := hU.hB (jk π s i)
      simp only [F5_two, Finset.map_singleton]
      exact mod4B _ y _ hy hV

/-! packed search: a vector is one number in base 256, bit 7 of a digit is a guard -/

def pk (f : Fin 8 → ℕ) (T : List (Fin 8)) : ℕ := T.foldr (fun p a => f p + 256 * a) 0

def an (a b : Bool) : Bool := Bool.rec false b a
def oi (a b : Bool) : Bool := Bool.rec true b a

def ck (M MZ Z A B c : ℕ) : Bool :=
  an (Nat.beq (Nat.land (Nat.add c (Nat.sub MZ (Nat.add A B))) M) M)
  (an (Nat.beq (Nat.land (Nat.add c (Nat.sub (Nat.add (Nat.add A B) M) Z)) M) M)
  (an (Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add MZ B) A) c) M) M)
    (Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add MZ A) B) c) M) M)))

def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih i => Nat.rec a (fun k _ => ih k) i) l

def al {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun c _ ih => an (p c) ih) l

def go2 (M MZ Z : ℕ) (steps : List (List ℕ × List (ℕ × ℕ))) : List ℕ → Bool :=
  List.rec (fun _ => false) (fun s _ ih st =>
    al s.1 (fun c => oi (al s.2 (fun p => ck M MZ Z (nth st p.1) (nth st p.2) c)) (ih (c :: st)))) steps

theorem land_guard (x y m : ℕ) (h : 128 ≤ x) (h' : x < 256) (hy : Nat.land y m = m) :
    Nat.land (x + 256 * y) (128 + 256 * m) = 128 + 256 * m := by
  have e0 : ∀ x : Fin 256, 128 ≤ x.val → x.val &&& 128 = 128 := by decide +kernel
  have e1 := e0 ⟨x, h'⟩ h
  have hy' : y &&& m = m := hy
  change (x + 256 * y) &&& (128 + 256 * m) = 128 + 256 * m
  have a1 : ((x + 256 * y) &&& (128 + 256 * m)) % 2 ^ 8 = 128 := by
    rw [Nat.and_mod_two_pow]
    have : (x + 256 * y) % 2 ^ 8 = x := by omega
    have h2 : (128 + 256 * m) % 2 ^ 8 = 128 := by omega
    rw [this, h2]; exact e1
  have a2 : ((x + 256 * y) &&& (128 + 256 * m)) / 2 ^ 8 = m := by
    rw [Nat.and_div_two_pow]
    have : (x + 256 * y) / 2 ^ 8 = y := by omega
    have h2 : (128 + 256 * m) / 2 ^ 8 = m := by omega
    rw [this, h2]; exact hy'
  omega

theorem pk_guard (g : Fin 8 → ℕ) (h : ∀ p, 128 ≤ g p ∧ g p < 256) (T : List (Fin 8)) :
    Nat.land (pk g T) (pk (fun _ => 128) T) = pk (fun _ => 128) T := by
  induction T with
  | nil => exact Nat.zero_and 0
  | cons t T ih => exact land_guard _ _ _ (h t).1 (h t).2 ih

theorem pk_ck (z a b c : Fin 8 → ℕ) (T : List (Fin 8)) (hz : ∀ p, z p ≤ 16)
    (ha : ∀ p, a p ≤ 2 * z p) (hb : ∀ p, b p ≤ 2 * z p) (hc : ∀ p, c p ≤ 2 * z p)
    (h : ∀ p, a p + b p ≤ c p + 2 * z p ∧ 2 * z p ≤ c p + (a p + b p) ∧
      c p + a p ≤ 2 * z p + b p ∧ c p + b p ≤ 2 * z p + a p) :
    ck (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T) (pk (fun p => 2 * z p) T)
      (pk a T) (pk b T) (pk c T) = true := by
  have e : ∀ T : List (Fin 8),
      (pk a T + pk b T ≤ pk (fun p => 128 + 2 * z p) T ∧
      pk (fun p => 2 * z p) T ≤ pk (fun _ => 128) T ∧
      pk a T ≤ pk (fun p => 128 + 2 * z p) T ∧ pk b T ≤ pk (fun p => 128 + 2 * z p) T ∧
      pk a T + pk c T ≤ pk (fun p => 128 + 2 * z p) T ∧ pk b T + pk c T ≤ pk (fun p => 128 + 2 * z p) T) ∧
      pk c T + (pk (fun p => 128 + 2 * z p) T - (pk a T + pk b T)) =
        pk (fun p => c p + (128 + 2 * z p - (a p + b p))) T ∧
      pk c T + (pk a T + pk b T + pk (fun _ => 128) T - pk (fun p => 2 * z p) T) =
        pk (fun p => c p + (a p + b p + 128 - 2 * z p)) T ∧
      pk (fun p => 128 + 2 * z p) T + pk b T - pk a T - pk c T =
        pk (fun p => 128 + 2 * z p + b p - a p - c p) T ∧
      pk (fun p => 128 + 2 * z p) T + pk a T - pk b T - pk c T =
        pk (fun p => 128 + 2 * z p + a p - b p - c p) T := by
    intro T
    induction T with
    | nil => simp [pk]
    | cons t T ih =>
      have h1 := hz t; have h2 := ha t; have h3 := hb t; have h4 := hc t
      simp only [pk, List.foldr_cons] at ih ⊢
      omega
  obtain ⟨-, e1, e2, e3, e4⟩ := e T
  have an1 : ∀ x y, x = true → y = true → an x y = true := by decide
  unfold ck
  simp only [Nat.add_eq, Nat.sub_eq, e1, e2, e3, e4]
  refine an1 _ _ ?_ (an1 _ _ ?_ (an1 _ _ ?_ ?_)) <;>
  · rw [pk_guard]
    · simp
    · intro p
      have h1 := hz p; have h2 := ha p; have h3 := hb p; have h4 := hc p; have h5 := h p
      omega

def Good2 (R : ℕ → ℕ) : List ℕ → List (List ℕ × List (ℕ × ℕ)) → List ℕ → Prop
  | [], [], _ => True
  | m :: ms, s :: r, idx => R m ∈ s.1 ∧
      (∀ p ∈ s.2, p.1 < idx.length ∧ p.2 < idx.length ∧ idx.getD p.1 0 ^^^ idx.getD p.2 0 = m) ∧
      Good2 R ms r (m :: idx)
  | _, _, _ => False

theorem nth_map (R : ℕ → ℕ) (idx : List ℕ) : ∀ (i : ℕ), i < idx.length →
    nth (idx.map R) i = R (idx.getD i 0) := by
  induction idx with
  | nil => intro i h; simp at h
  | cons a l ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem al_true {α : Type} (l : List α) (p : α → Bool) (h : ∀ x ∈ l, p x = true) : al l p = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change an (p a) (al l p) = true
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem al_false {α : Type} (l : List α) (p : α → Bool) (x : α) (hx : x ∈ l) (h : p x = false) :
    al l p = false := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    change an (p a) (al l p) = false
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h]; rfl
    · rw [ih hx]; cases p a <;> rfl

theorem go2_sound (T : List (Fin 8)) (z : Fin 8 → ℕ) (hz : ∀ p, z p ≤ 16) (r : ℕ → Fin 8 → ℕ)
    (hr : ∀ m p, r m p ≤ 2 * z p)
    (hq : ∀ a b p, r a p + r b p ≤ r (a ^^^ b) p + 2 * z p ∧
      2 * z p ≤ r (a ^^^ b) p + (r a p + r b p) ∧
      r (a ^^^ b) p + r a p ≤ 2 * z p + r b p ∧ r (a ^^^ b) p + r b p ≤ 2 * z p + r a p)
    (steps : List (List ℕ × List (ℕ × ℕ))) : ∀ ms idx : List ℕ,
    Good2 (fun m => pk (r m) T) ms steps idx →
    go2 (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T) (pk (fun p => 2 * z p) T) steps
      (idx.map (fun m => pk (r m) T)) = false := by
  induction steps with
  | nil => intro ms idx _; rfl
  | cons s steps ih =>
    intro ms idx hG
    cases ms with
    | nil => exact hG.elim
    | cons m ms =>
    obtain ⟨g1, g2, g3⟩ := hG
    refine al_false _ _ _ g1 ?_
    have i2 := ih _ _ g3
    have i1 : al s.2 (fun p => ck (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T)
        (pk (fun p => 2 * z p) T) (nth (idx.map (fun m => pk (r m) T)) p.1)
        (nth (idx.map (fun m => pk (r m) T)) p.2) (pk (r m) T)) = true := by
      refine al_true _ _ fun p hp => ?_
      obtain ⟨k1, k2, k3⟩ := g2 p hp
      rw [nth_map _ _ _ k1, nth_map _ _ _ k2]
      refine pk_ck z _ _ _ T hz (hr _) (hr _) (hr _) fun q => ?_
      have := hq (idx.getD p.1 0) (idx.getD p.2 0) q
      rwa [k3] at this
    rw [i1]
    exact i2

theorem go2_split (M MZ Z : ℕ) (l l' : List ℕ) (p : List (ℕ × ℕ)) (r : List (List ℕ × List (ℕ × ℕ))) (st : List ℕ) :
    go2 M MZ Z ((l ++ l', p) :: r) st = true ↔
      (go2 M MZ Z ((l, p) :: r) st = true ∧ go2 M MZ Z ((l', p) :: r) st = true) := by
  have ap : ∀ (f : ℕ → Bool), al (l ++ l') f = true ↔ (al l f = true ∧ al l' f = true) := by
    intro f
    induction l with
    | nil => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
    | cons a l ih =>
      change an (f a) (al (l ++ l') f) = true ↔ (an (f a) (al l f) = true ∧ al l' f = true)
      cases f a
      · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
      · exact ih
  exact ap _

/-! assembly -/

def rr (V : ℕ → Fin 8 → ℤ) (z : Fin 8 → ℕ) (m : ℕ) (p : Fin 8) : ℕ := (V m p + z p).toNat

theorem close (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (π : Fin 5 → Equiv.Perm (Fin 8))
    (s : Fin 5 → Fin 8 → Bool) (z : Fin 8 → ℕ) (hz : ∀ p, z p ≤ 16) (T : List (Fin 8)) (q : Fin 8)
    (steps : List (List ℕ × List (ℕ × ℕ))) (ms : List ℕ)
    (hgo : go2 (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T) (pk (fun p => 2 * z p) T) steps
      [pk (fun p => 2 * z p) T] = true)
    (hG : ∀ V, VS V (fun i => π i) s → (∀ p, V 0 p = z p) → (∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k q) →
      Good2 (fun m => pk (rr V z m) T) ms steps [0]) : ¬ ∀ p, U ∅ p = z p := by
  intro h0
  obtain ⟨V, hV, e, hs⟩ := (mkVS U hU π s).wlog q
  have e0 : ∀ p, V 0 p = z p := by
    intro p; rw [e, ← h0 p]
    have : F5 0 = ∅ := by decide +kernel
    simp only [this]; rfl
  have bd : ∀ m p, |V m p| ≤ z p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, e0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  have cast : ∀ m p, ((rr V z m p : ℕ) : ℤ) = V m p + z p := by
    intro m p
    have := abs_le.1 (bd m p)
    exact Int.toNat_of_nonneg (by linarith [this.1])
  have key := go2_sound T z hz (rr V z) (fun m p => by
      have := abs_le.1 (bd m p); have := cast m p; omega) (fun a b p => by
      have g1 := abs_le.1 (hV.q1 a b p); have g2 := abs_le.1 (hV.q2 a b p)
      rw [e0] at g1 g2
      have c1 := cast a p; have c2 := cast b p; have c3 := cast (a ^^^ b) p
      omega) steps ms [0] (hG V hV e0 hs)
  have e1 : rr V z 0 = fun p => 2 * z p := by
    funext p
    have := cast 0 p
    rw [e0] at this
    omega
  rw [List.map_cons, List.map_nil, e1, hgo] at key
  exact Bool.noConfusion key

noncomputable def mkp (f : Fin 8 → Fin 8) (h : Function.Bijective f) : Equiv.Perm (Fin 8) := Equiv.ofBijective f h

/-! candidate lists -/

def cell (r z : ℕ) : List ℕ := (List.range (2 * z + 1)).filter (fun x => x % 4 == r)

def dn (f : Fin 8 → ℤ) (z : Fin 8 → ℕ) : List (Fin 8) → List ℕ → ℤ
  | t :: T, w :: ws => ((w : ℤ) - z t) * f t + dn f z T ws
  | _, _ => 0

def cands (r : ℕ) (z : Fin 8 → ℕ) : List (Fin 8) → List (List ℕ)
  | [] => [[]]
  | t :: T => (cell r (z t)).flatMap (fun x => (cands r z T).map (fun l => x :: l))

def pl (w : List ℕ) : ℕ := w.foldr (fun x a => x + 256 * a) 0

theorem pl_map (r : Fin 8 → ℕ) (T : List (Fin 8)) : pl (T.map r) = pk r T := by
  induction T with
  | nil => rfl
  | cons t T ih => simp only [pl, pk, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]

theorem mem_cands (r : ℕ) (z u : Fin 8 → ℕ) (h : ∀ p, u p ≤ 2 * z p ∧ u p % 4 = r) (T : List (Fin 8)) :
    T.map u ∈ cands r z T := by
  induction T with
  | nil => simp [cands]
  | cons t T ih =>
    simp only [cands, List.map_cons, List.mem_flatMap, List.mem_map]
    refine ⟨u t, ?_, _, ih, rfl⟩
    have := h t
    simp only [cell, List.mem_filter, List.mem_range, beq_iff_eq]
    omega

theorem dn_map (f : Fin 8 → ℤ) (z u : Fin 8 → ℕ) (T : List (Fin 8)) :
    dn f z T (T.map u) = (T.map (fun p => ((u p : ℤ) - z p) * f p)).sum := by
  induction T with
  | nil => rfl
  | cons t T ih => simp only [dn, List.map_cons, List.sum_cons, ih]

def pw : ℕ → Option (Fin 5)
  | 1 => some 0
  | 2 => some 1
  | 4 => some 2
  | 8 => some 3
  | 16 => some 4
  | _ => none

def isF (m : ℕ) : Bool := [17, 9, 5, 3, 1].contains m

def tA (z : Fin 8 → ℕ) (T : List (Fin 8)) (w : List ℕ) : Bool :=
  al (List.finRange 8) (fun b => dn (fun p => H p b) z T w % 16 == 8)
def tB (z : Fin 8 → ℕ) (T : List (Fin 8)) (π : Fin 8 → Fin 8) (s : Fin 8 → Bool) (w : List ℕ) : Bool :=
  an (dn (fun p => sg (s p) * h1 (π p)) z T w % 3 == 0) (dn (fun p => sg (s p) * h2 (π p)) z T w % 3 == 0)
def tt (z : Fin 8 → ℕ) (T : List (Fin 8)) (q : Fin 8) (π : Fin 5 → Fin 8 → Fin 8) (s : Fin 5 → Fin 8 → Bool)
    (m : ℕ) (w : List ℕ) : Bool :=
  an (oi (isF m) (Nat.ble (z q) (w.headD 0)))
    (match pw m with
    | some i => tB z T (π i) (s i) w
    | none => tA z T w)

def gc (z : Fin 8 → ℕ) (T : List (Fin 8)) (q : Fin 8) (π : Fin 5 → Fin 8 → Fin 8) (s : Fin 5 → Fin 8 → Bool)
    (rs : List ℕ) : List ℕ → List (List ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], [], _ => true
  | m :: ms, t :: r, idx =>
    an (al (rs.flatMap fun r => cands r z T) (fun w => oi (tt z T q π s m w) (t.1.contains (pl w))))
      (an (al t.2 (fun p => decide (p.1 < idx.length ∧ p.2 < idx.length ∧ idx.getD p.1 0 ^^^ idx.getD p.2 0 = m)))
        (gc z T q π s rs ms r (m :: idx)))
  | _, _, _ => false

theorem an_iff {a b : Bool} : an a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem al_mem {α : Type} (l : List α) (p : α → Bool) (h : al l p = true) : ∀ x ∈ l, p x = true := by
  intro x hx
  cases e : p x
  · rw [al_false l p x hx e] at h; exact h
  · rfl

theorem gc_sound (z : Fin 8 → ℕ) (T : List (Fin 8)) (q : Fin 8) (π : Fin 5 → Fin 8 → Fin 8)
    (s : Fin 5 → Fin 8 → Bool) (rs : List ℕ) (u : ℕ → Fin 8 → ℕ) (steps : List (List ℕ × List (ℕ × ℕ))) :
    ∀ ms idx : List ℕ, (∀ m ∈ ms, tt z T q π s m (T.map (u m)) = true ∧
      ∃ r ∈ rs, ∀ p, u m p ≤ 2 * z p ∧ u m p % 4 = r) →
    gc z T q π s rs ms steps idx = true → Good2 (fun m => pk (u m) T) ms steps idx := by
  induction steps with
  | nil => intro ms idx _ h; cases ms <;> [trivial; exact Bool.noConfusion h]
  | cons t steps ih =>
    intro ms idx hm h
    cases ms with
    | nil => exact Bool.noConfusion h
    | cons m ms =>
    simp only [gc, an_iff] at h
    obtain ⟨g1, g2, g3⟩ := h
    obtain ⟨k1, r, hr, k2⟩ := hm m List.mem_cons_self
    refine ⟨?_, fun p hp => of_decide_eq_true (al_mem _ _ g2 p hp),
      ih _ _ (fun m' h' => hm m' (List.mem_cons_of_mem _ h')) g3⟩
    have := al_mem _ _ g1 (T.map (u m)) (List.mem_flatMap.2 ⟨r, hr, mem_cands r z _ k2 T⟩)
    rw [k1, pl_map] at this
    exact List.contains_iff_mem.1 this

theorem pw_spec : ∀ m < 32, m ≠ 0 → (∀ i, pw m = some i → m = 2 ^ i.val) ∧
    (pw m = none → 2 ≤ (F5 m).card) := by decide +kernel

theorem tt_true (V : ℕ → Fin 8 → ℤ) (π : Fin 5 → Fin 8 → Fin 8) (s : Fin 5 → Fin 8 → Bool) (hV : VS V π s)
    (z : Fin 8 → ℕ) (T' : List (Fin 8)) (q : Fin 8) (bd : ∀ m p, |V m p| ≤ z p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k q)
    (hT : ∀ g : Fin 8 → ℤ, (∀ p, z p = 0 → g p = 0) → ((q :: T').map g).sum = ∑ p, g p)
    (m : ℕ) (hm : m < 32) (h0 : m ≠ 0) : tt z (q :: T') q π s m ((q :: T').map (rr V z m)) = true := by
  have cast : ∀ m p, ((rr V z m p : ℕ) : ℤ) = V m p + z p := by
    intro m p
    have := abs_le.1 (bd m p)
    exact Int.toNat_of_nonneg (by linarith [this.1])
  have D : ∀ f : Fin 8 → ℤ, dn f z (q :: T') ((q :: T').map (rr V z m)) = ∑ p, V m p * f p := by
    intro f
    rw [dn_map]
    simp only [cast, add_sub_cancel_right]
    refine hT (fun p => V m p * f p) fun p hp => ?_
    have := bd m p
    rw [hp] at this
    have : V m p = 0 := abs_nonpos_iff.1 (by simpa using this)
    simp [this]
  unfold tt
  rw [an_iff]
  constructor
  · cases e : isF m
    · rfl
    · have := hs m (List.contains_iff_mem.1 e)
      have c := cast m q
      change Nat.ble (z q) (rr V z m q) = true
      rw [Nat.ble_eq]; omega
  · obtain ⟨p1, p2⟩ := pw_spec m hm h0
    split
    · next i hi =>
      have e := p1 i hi
      unfold tB
      rw [an_iff, D, D, e]
      exact ⟨beq_iff_eq.2 (hV.b1 i), beq_iff_eq.2 (hV.b2 i)⟩
    · next hi =>
      refine al_true _ _ fun b _ => ?_
      simp only [D]
      exact beq_iff_eq.2 (hV.a m hm (p2 hi) b)


/-! one check per list -/

def lq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => an (Nat.beq a b) (lq l m)
  | _, _ => false

theorem lq_eq : ∀ l m : List ℕ, lq l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [lq, an_iff] at h
    rw [Nat.eq_of_beq_eq_true h.1, lq_eq l m h.2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

def ce (q0 m : ℕ) (L t : List ℕ) : Bool :=
  cond (isF m) (al L (fun x => oi (Nat.ble q0 (x % 256)) (t.contains x))) (lq L t)

def gd (q0 : ℕ) (is : List (Fin 5)) (A : List ℕ) (B : Fin 5 → List ℕ) :
    List ℕ → List (List ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], [], _ => true
  | m :: ms, t :: r, idx =>
    an (match pw m with
        | some i => an (is.contains i) (ce q0 m (B i) t.1)
        | none => ce q0 m A t.1)
      (an (al t.2 (fun p => decide (p.1 < idx.length ∧ p.2 < idx.length ∧ idx.getD p.1 0 ^^^ idx.getD p.2 0 = m)))
        (gd q0 is A B ms r (m :: idx)))
  | _, _, _ => false

theorem oi_mp {a b : Bool} (h : oi a b = true) (ha : a = true) : b = true := by
  subst ha; exact h

theorem gd_sound (z : Fin 8 → ℕ) (T' : List (Fin 8)) (q : Fin 8) (hz : z q ≤ 16) (π : Fin 5 → Fin 8 → Fin 8)
    (s : Fin 5 → Fin 8 → Bool) (rs : List ℕ) (is : List (Fin 5)) (A : List ℕ) (B : Fin 5 → List ℕ)
    (hAB : al (rs.flatMap fun r => cands r z (q :: T')) (fun w => oi (tA z (q :: T') w) (A.contains (pl w))) = true ∧
      ∀ i ∈ is, al (rs.flatMap fun r => cands r z (q :: T'))
        (fun w => oi (tB z (q :: T') (π i) (s i) w) ((B i).contains (pl w))) = true)
    (u : ℕ → Fin 8 → ℕ) (steps : List (List ℕ × List (ℕ × ℕ))) :
    ∀ ms idx : List ℕ, (∀ m ∈ ms, tt z (q :: T') q π s m ((q :: T').map (u m)) = true ∧
      ∃ r ∈ rs, ∀ p, u m p ≤ 2 * z p ∧ u m p % 4 = r) →
    gd (z q) is A B ms steps idx = true → Good2 (fun m => pk (u m) (q :: T')) ms steps idx := by
  induction steps with
  | nil => intro ms idx _ h; cases ms <;> [trivial; exact Bool.noConfusion h]
  | cons t steps ih =>
    intro ms idx hm h
    cases ms with
    | nil => exact Bool.noConfusion h
    | cons m ms =>
    simp only [gd, an_iff] at h
    obtain ⟨g1, g2, g3⟩ := h
    obtain ⟨k1, r, hr, k2⟩ := hm m List.mem_cons_self
    refine ⟨?_, fun p hp => of_decide_eq_true (al_mem _ _ g2 p hp),
      ih _ _ (fun m' h' => hm m' (List.mem_cons_of_mem _ h')) g3⟩
    have hW : (q :: T').map (u m) ∈ rs.flatMap fun r => cands r z (q :: T') :=
      List.mem_flatMap.2 ⟨r, hr, mem_cands r z _ k2 _⟩
    have hx : pk (u m) (q :: T') % 256 = u m q := by
      have := (k2 q).1
      simp only [pk, List.foldr_cons]
      omega
    unfold tt at k1
    rw [an_iff] at k1
    obtain ⟨c1, c2⟩ := k1
    have fin : ∀ L : List ℕ, pk (u m) (q :: T') ∈ L →
        ce (z q) m L t.1 = true → pk (u m) (q :: T') ∈ t.1 := by
      intro L hL ha
      unfold ce at ha
      cases hf : isF m with
      | false => rw [hf] at ha; rw [← lq_eq _ _ ha]; exact hL
      | true =>
        rw [hf] at ha c1
        have := oi_mp (al_mem _ _ ha _ hL) (by rw [hx]; exact c1)
        exact List.contains_iff_mem.1 this
    cases hp : pw m with
    | some i =>
      rw [hp] at g1 c2
      simp only [an_iff] at g1
      have := oi_mp (al_mem _ _ (hAB.2 i (List.contains_iff_mem.1 g1.1)) _ hW) c2
      rw [pl_map] at this
      exact fin _ (List.contains_iff_mem.1 this) g1.2
    | none =>
      rw [hp] at g1 c2
      have := oi_mp (al_mem _ _ hAB.1 _ hW) c2
      rw [pl_map] at this
      exact fin _ (List.contains_iff_mem.1 this) g1

/-! positivity tests at complete subgroups (needed for the last two types) -/

theorem VS.pos {V f s} (h : VS V f s) (e : ℕ) (k : ℕ) (hk : k ≤ 5) (p : Fin 8) :
    0 ≤ ∑ m ∈ Finset.range (2 ^ k), (if par m e then -1 else 1) * V m p := by
  refine h.ps (fun m => if par m e then -1 else 1) (fun a b => ?_) (fun a => ?_) k hk p
  · have : par (a ^^^ b) e = (par a e ^^ par b e) := by
      simp only [par, Nat.testBit_xor]
      generalize a.testBit 0 = a0; generalize a.testBit 1 = a1; generalize a.testBit 2 = a2
      generalize a.testBit 3 = a3; generalize a.testBit 4 = a4
      generalize b.testBit 0 = b0; generalize b.testBit 1 = b1; generalize b.testBit 2 = b2
      generalize b.testBit 3 = b3; generalize b.testBit 4 = b4
      generalize e.testBit 0 = e0; generalize e.testBit 1 = e1; generalize e.testBit 2 = e2
      generalize e.testBit 3 = e3; generalize e.testBit 4 = e4
      cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;>
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] <;>
        first | rfl | simp only [Bool.xor_left_comm, Bool.xor_comm, Bool.xor_assoc]
    rw [this]
    cases par a e <;> cases par b e <;> simp
  · cases par a e <;> simp


/-! search with positivity tests -/

def sgs (e : ℕ) (b : Bool) (d zq : ℕ) : List ℕ → List ℕ → ℕ
  | m :: idx, x :: st => Nat.add (cond (par m e ^^ b) zq (Nat.mod (Nat.div x d) 256)) (sgs e b d zq idx st)
  | _, _ => 0

def ea (n : ℕ) : List ℕ :=
  cond (Nat.beq n 8) [1, 6, 3, 4, 5, 2, 7] (cond (Nat.beq n 16) [14, 1, 3, 10, 5, 12, 8, 7, 13, 6, 9, 4, 11, 2, 0, 15]
    (cond (Nat.beq n 32) [3, 19] []))

def GG (idx : List ℕ) (cells : List (ℕ × ℕ)) (st : List ℕ) : Bool :=
  al (ea idx.length) (fun e => al cells (fun c =>
    Nat.ble (sgs e true c.1 c.2 idx st) (sgs e false c.1 c.2 idx st)))

def ta (n : ℕ) : List ℕ :=
  cond (Nat.beq n 8) [nat_lit 7, nat_lit 6, nat_lit 4, nat_lit 5, nat_lit 2, nat_lit 3, nat_lit 1, nat_lit 0] (cond (Nat.beq n 16) [nat_lit 15, nat_lit 14, nat_lit 13, nat_lit 12, nat_lit 11, nat_lit 10, nat_lit 8, nat_lit 9, nat_lit 7, nat_lit 6, nat_lit 4, nat_lit 5, nat_lit 2, nat_lit 3, nat_lit 1, nat_lit 0] (cond (Nat.beq n 32) [nat_lit 31, nat_lit 30, nat_lit 29, nat_lit 28, nat_lit 27, nat_lit 26, nat_lit 25, nat_lit 24, nat_lit 23, nat_lit 22, nat_lit 21, nat_lit 20, nat_lit 19, nat_lit 18, nat_lit 16, nat_lit 17, nat_lit 15, nat_lit 14, nat_lit 13, nat_lit 12, nat_lit 11, nat_lit 10, nat_lit 8, nat_lit 9, nat_lit 7, nat_lit 6, nat_lit 4, nat_lit 5, nat_lit 2, nat_lit 3, nat_lit 1, nat_lit 0] []))

def go3 (M MZ Z : ℕ) (cells : List (ℕ × ℕ)) (steps : List (List ℕ × List (ℕ × ℕ))) : List ℕ → Bool :=
  List.rec (fun _ => false) (fun s _ ih st =>
    al s.1 (fun c => oi (al s.2 (fun p => ck M MZ Z (nth st p.1) (nth st p.2) c))
      (oi (GG (ta (Nat.succ st.length)) cells (c :: st)) (ih (c :: st))))) steps

theorem go3_at (M MZ Z : ℕ) (cells : List (ℕ × ℕ)) (l : List ℕ) (p : List (ℕ × ℕ))
    (r : List (List ℕ × List (ℕ × ℕ))) (pre : List (List ℕ × List (ℕ × ℕ))) : ∀ st : List ℕ,
    (∀ c ∈ l, go3 M MZ Z cells (pre ++ ([c], p) :: r) st = true) →
      go3 M MZ Z cells (pre ++ (l, p) :: r) st = true := by
  induction pre with
  | nil =>
    intro st h
    refine al_true _ _ fun c hc => ?_
    exact (an_iff.1 (h c hc)).1
  | cons s pre ih =>
    intro st h
    refine al_true _ _ fun c hc => ?_
    have h' := fun d hd => al_mem _ _ (h d hd) c hc
    revert h'
    cases (al s.2 (fun p => ck M MZ Z (nth st p.1) (nth st p.2) c))
    · intro _; rfl
    cases (GG (ta (Nat.succ st.length)) cells (c :: st))
    · intro _; rfl
    · intro h'; exact ih _ h'

def GF : List ℕ → List ℕ → Bool
  | [], _ => true
  | m :: ms, idx => an (decide (ta (Nat.succ idx.length) = [] ∨ (ta (Nat.succ idx.length) = m :: idx ∧
      ∃ k : Fin 6, (m :: idx).Perm (List.range (2 ^ k.val))))) (GF ms (m :: idx))

theorem sgs_sub (V : ℕ → Fin 8 → ℤ) (z : Fin 8 → ℕ) (T : List (Fin 8)) (p : Fin 8) (d e : ℕ)
    (cast : ∀ m p, ((rr V z m p : ℕ) : ℤ) = V m p + z p)
    (hd : ∀ m, pk (rr V z m) T / d % 256 = rr V z m p) (idx : List ℕ) :
    ((sgs e false d (z p) idx (idx.map (fun m => pk (rr V z m) T)) : ℕ) : ℤ) -
      (sgs e true d (z p) idx (idx.map (fun m => pk (rr V z m) T)) : ℕ) =
      (idx.map (fun m => (if par m e then -1 else 1) * V m p)).sum := by
  induction idx with
  | nil => rfl
  | cons m idx ih =>
    have h : Nat.mod (Nat.div (pk (rr V z m) T) d) 256 = rr V z m p := hd m
    have c := cast m p
    simp only [List.map_cons, List.sum_cons, ← ih, sgs, Nat.add_eq, h]
    cases par m e <;> simp [c] <;> ring

theorem GG_true (V : ℕ → Fin 8 → ℤ) (f s) (hV : VS V f s) (z : Fin 8 → ℕ) (T : List (Fin 8))
    (cast : ∀ m p, ((rr V z m p : ℕ) : ℤ) = V m p + z p) (cells : List (ℕ × ℕ))
    (hc : ∀ c ∈ cells, ∃ p, z p = c.2 ∧ ∀ m, pk (rr V z m) T / c.1 % 256 = rr V z m p)
    (idx : List ℕ) (k : ℕ) (hk : k ≤ 5) (hp : idx.Perm (List.range (2 ^ k))) :
    GG idx cells (idx.map (fun m => pk (rr V z m) T)) = true := by
  refine al_true _ _ fun e _ => al_true _ _ fun c hcc => ?_
  obtain ⟨p, h1, h2⟩ := hc c hcc
  have key := sgs_sub V z T p c.1 e cast h2 idx
  have pos := hV.pos e k hk p
  have e1 : (idx.map (fun m => (if par m e then (-1 : ℤ) else 1) * V m p)).sum =
      ∑ m ∈ Finset.range (2 ^ k), (if par m e then -1 else 1) * V m p := by
    rw [(hp.map _).sum_eq]
    rfl
  rw [e1] at key
  rw [h1] at key
  change Nat.ble _ _ = true
  rw [Nat.ble_eq]
  omega

theorem go3_sound (T : List (Fin 8)) (z : Fin 8 → ℕ) (hz : ∀ p, z p ≤ 16) (r : ℕ → Fin 8 → ℕ)
    (hr : ∀ m p, r m p ≤ 2 * z p)
    (hq : ∀ a b p, r a p + r b p ≤ r (a ^^^ b) p + 2 * z p ∧
      2 * z p ≤ r (a ^^^ b) p + (r a p + r b p) ∧
      r (a ^^^ b) p + r a p ≤ 2 * z p + r b p ∧ r (a ^^^ b) p + r b p ≤ 2 * z p + r a p)
    (cells : List (ℕ × ℕ))
    (hG' : ∀ idx : List ℕ, ∀ k ≤ 5, idx.Perm (List.range (2 ^ k)) →
      GG idx cells (idx.map (fun m => pk (r m) T)) = true)
    (steps : List (List ℕ × List (ℕ × ℕ))) : ∀ ms idx : List ℕ,
    Good2 (fun m => pk (r m) T) ms steps idx → GF ms idx = true →
    go3 (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T) (pk (fun p => 2 * z p) T) cells steps
      (idx.map (fun m => pk (r m) T)) = false := by
  induction steps with
  | nil => intro ms idx _ _; rfl
  | cons s steps ih =>
    intro ms idx hG hF
    cases ms with
    | nil => exact hG.elim
    | cons m ms =>
    obtain ⟨g1, g2, g3⟩ := hG
    simp only [GF, an_iff] at hF
    obtain ⟨f1, f2⟩ := hF
    refine al_false _ _ _ g1 ?_
    have i2 := ih _ _ g3 f2
    have i1 : al s.2 (fun p => ck (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T)
        (pk (fun p => 2 * z p) T) (nth (idx.map (fun m => pk (r m) T)) p.1)
        (nth (idx.map (fun m => pk (r m) T)) p.2) (pk (r m) T)) = true := by
      refine al_true _ _ fun p hp => ?_
      obtain ⟨k1, k2, k3⟩ := g2 p hp
      rw [nth_map _ _ _ k1, nth_map _ _ _ k2]
      refine pk_ck z _ _ _ T hz (hr _) (hr _) (hr _) fun q => ?_
      have := hq (idx.getD p.1 0) (idx.getD p.2 0) q
      rwa [k3] at this
    have i3 : GG (ta (Nat.succ (idx.map (fun m => pk (r m) T)).length)) cells
        (pk (r m) T :: idx.map (fun m => pk (r m) T)) = true := by
      rw [List.length_map]
      rcases of_decide_eq_true f1 with h | ⟨h, k, hk⟩
      · rw [h]; rfl
      · rw [h]
        have := hG' (m :: idx) k.val (by omega) hk
        rwa [List.map_cons] at this
    rw [i1, i3]
    exact i2

theorem close3 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (π : Fin 5 → Equiv.Perm (Fin 8))
    (s : Fin 5 → Fin 8 → Bool) (z : Fin 8 → ℕ) (hz : ∀ p, z p ≤ 16) (T : List (Fin 8)) (q : Fin 8)
    (steps : List (List ℕ × List (ℕ × ℕ))) (ms : List ℕ) (cells : List (ℕ × ℕ))
    (hc : ∀ c ∈ cells, ∃ p, z p = c.2 ∧ ∀ u : Fin 8 → ℕ, (∀ p, u p ≤ 32) → pk u T / c.1 % 256 = u p)
    (hF : GF ms [0] = true)
    (hgo : go3 (pk (fun _ => 128) T) (pk (fun p => 128 + 2 * z p) T) (pk (fun p => 2 * z p) T) cells steps
      [pk (fun p => 2 * z p) T] = true)
    (hG : ∀ V, VS V (fun i => π i) s → (∀ p, V 0 p = z p) → (∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k q) →
      Good2 (fun m => pk (rr V z m) T) ms steps [0]) : ¬ ∀ p, U ∅ p = z p := by
  intro h0
  obtain ⟨V, hV, e, hs⟩ := (mkVS U hU π s).wlog q
  have e0 : ∀ p, V 0 p = z p := by
    intro p; rw [e, ← h0 p]
    have : F5 0 = ∅ := by decide +kernel
    simp only [this]; rfl
  have bd : ∀ m p, |V m p| ≤ z p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, e0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  have cast : ∀ m p, ((rr V z m p : ℕ) : ℤ) = V m p + z p := by
    intro m p
    have := abs_le.1 (bd m p)
    exact Int.toNat_of_nonneg (by linarith [this.1])
  have le2 : ∀ m p, rr V z m p ≤ 2 * z p := fun m p => by
      have := abs_le.1 (bd m p); have := cast m p; omega
  have key := go3_sound T z hz (rr V z) le2 (fun a b p => by
      have g1 := abs_le.1 (hV.q1 a b p); have g2 := abs_le.1 (hV.q2 a b p)
      rw [e0] at g1 g2
      have c1 := cast a p; have c2 := cast b p; have c3 := cast (a ^^^ b) p
      omega) cells (fun idx k hk hp => GG_true V _ _ hV z T cast cells (fun c h => by
        obtain ⟨p, h1, h2⟩ := hc c h
        exact ⟨p, h1, fun m => h2 _ fun p' => by have := le2 m p'; have := hz p'; omega⟩) idx k hk hp)
      steps ms [0] (hG V hV e0 hs) hF
  have e1 : rr V z 0 = fun p => 2 * z p := by
    funext p
    have := cast 0 p
    rw [e0] at this
    omega
  rw [List.map_cons, List.map_nil, e1, hgo] at key
  exact Bool.noConfusion key
/-! type 83 -/

def z83 : Fin 8 → ℕ := ![0, 0, 0, 8, 0, 8, 0, 8]
def T83 : List (Fin 8) := [3, 5, 7]
noncomputable def p83 : Fin 5 → Equiv.Perm (Fin 8) := ![mkp ![4, 0, 3, 7, 1, 6, 2, 5] (by decide +kernel),
  mkp ![3, 4, 0, 1, 6, 7, 5, 2] (by decide +kernel),
  mkp ![3, 2, 7, 1, 4, 6, 0, 5] (by decide +kernel),
  mkp ![6, 0, 7, 2, 1, 3, 5, 4] (by decide +kernel),
  mkp ![6, 0, 7, 2, 1, 3, 5, 4] (by decide +kernel)]
def s83 : Fin 5 → Fin 8 → Bool := ![![true, false, true, false, false, true, true, false],
  ![true, false, true, true, true, false, true, true],
  ![true, true, false, true, true, false, false, true],
  ![true, true, false, true, true, false, false, false],
  ![true, true, false, true, true, false, false, false]]
def rs83 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], []),
  ([nat_lit 262144, nat_lit 1048576, nat_lit 265216, nat_lit 1051648, nat_lit 1028, nat_lit 787460, nat_lit 4100, nat_lit 790532, nat_lit 526344, nat_lit 262156, nat_lit 1048588, nat_lit 265228, nat_lit 1051660, nat_lit 1040, nat_lit 787472, nat_lit 4112, nat_lit 790544], [(nat_lit 0, nat_lit 1)]),
  ([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], []),
  ([nat_lit 525312, nat_lit 528384, nat_lit 524292, nat_lit 527364, nat_lit 526344, nat_lit 525324, nat_lit 528396, nat_lit 524304, nat_lit 527376], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]),
  ([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], []),
  ([nat_lit 8, nat_lit 786440, nat_lit 263176, nat_lit 1049608, nat_lit 526344, nat_lit 3080, nat_lit 789512, nat_lit 266248, nat_lit 1052680], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)])]
def go83_0 : go2 (nat_lit 8421504) (nat_lit 9474192) (nat_lit 1052688) (([nat_lit 526344, nat_lit 2060, nat_lit 788492, nat_lit 264208, nat_lit 1050640], []) :: rs83) [nat_lit 1052688] = true := by
  decide +kernel
def st83 : List (List ℕ × List (ℕ × ℕ)) := ([526344, 2060, 788492, 264208, 1050640], []) :: rs83
def go83 : go2 (nat_lit 8421504) (nat_lit 9474192) (nat_lit 1052688) st83 [nat_lit 1052688] = true := by
  unfold st83
  simp only [go2_split, go83_0, and_self]
def gs83_0 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 1 w) (([nat_lit 526344, nat_lit 2060, nat_lit 788492, nat_lit 264208, nat_lit 1050640] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_1 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 3 w) (([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_2 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 2 w) (([nat_lit 262144, nat_lit 1048576, nat_lit 265216, nat_lit 1051648, nat_lit 1028, nat_lit 787460, nat_lit 4100, nat_lit 790532, nat_lit 526344, nat_lit 262156, nat_lit 1048588, nat_lit 265228, nat_lit 1051660, nat_lit 1040, nat_lit 787472, nat_lit 4112, nat_lit 790544] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_3 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 5 w) (([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_4 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 4 w) (([nat_lit 525312, nat_lit 528384, nat_lit 524292, nat_lit 527364, nat_lit 526344, nat_lit 525324, nat_lit 528396, nat_lit 524304, nat_lit 527376] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_5 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 6 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_6 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 7 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_7 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 9 w) (([nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_8 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 8 w) (([nat_lit 8, nat_lit 786440, nat_lit 263176, nat_lit 1049608, nat_lit 526344, nat_lit 3080, nat_lit 789512, nat_lit 266248, nat_lit 1052680] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_9 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 10 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_10 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 11 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_11 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 12 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_12 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 13 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_13 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 14 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gs83_14 : al (([0] : List ℕ).flatMap fun r => cands r z83 T83) (fun w => oi (tt z83 T83 3 (fun i => p83 i) s83 15 w) (([nat_lit 0, nat_lit 1048576, nat_lit 526336, nat_lit 4096, nat_lit 1052672, nat_lit 524296, nat_lit 2056, nat_lit 1050632, nat_lit 528392, nat_lit 16, nat_lit 1048592, nat_lit 526352, nat_lit 4112, nat_lit 1052688] : List ℕ).contains (pl w))) = true := by
  decide +kernel
def gc83 : gc z83 T83 3 (fun i => p83 i) s83 [0] [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st83 [0] = true :=
  an_iff.2 ⟨gs83_0, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_1, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_2, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_3, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_4, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_5, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_6, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_7, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_8, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_9, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_10, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_11, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_12, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_13, an_iff.2 ⟨by decide +kernel, an_iff.2 ⟨gs83_14, an_iff.2 ⟨by decide +kernel, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem mem83 (V : ℕ → Fin 8 → ℤ) (hV : VS V (fun i => p83 i) s83) (h0 : ∀ p, V 0 p = z83 p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k 3) :
    Good2 (fun m => pk (rr V z83 m) T83) [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st83 [0] := by
  have bd : ∀ m p, |V m p| ≤ z83 p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, h0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  refine gc_sound z83 T83 3 (fun i => p83 i) s83 [0] _ _ _ _ (fun m hm => ?_) gc83
  have h32 : m < 32 ∧ m ≠ 0 := by revert m; decide
  refine ⟨tt_true V _ _ hV z83 _ 3 bd hs (fun g hg => ?_) m h32.1 h32.2, ?_⟩
  · have z0 : ∀ p, z83 p = 0 → g p = 0 := hg
    rw [Fin.sum_univ_eight]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0 0 rfl, z0 1 rfl, z0 2 rfl, z0 4 rfl, z0 6 rfl]; ring
  · obtain ⟨r, hr, h4⟩ := hV.m4 m h32.1 h32.2
    have zm : ∀ p, z83 p % 4 = 0 := by decide +kernel
    have := bd m 0; rw [show z83 0 = 0 from rfl] at this; have v0 : V m 0 = 0 := abs_nonpos_iff.1 (by simpa using this)
    refine ⟨(r.toNat + 0) % 4, ?_, fun p => ?_⟩
    · rcases hr with rfl | rfl
      · decide
      · have := h4 0; omega
    · have b1 := abs_le.1 (bd m p); have b2 := h4 p; have b3 := zm p
      unfold rr
      rcases hr with rfl | rfl <;> constructor <;> omega
theorem kill83 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : U ∅ ≠ ![0, 0, 0, 8, 0, 8, 0, 8] := by
  intro h
  refine close U hU p83 s83 z83 (by decide +kernel) T83 3 st83 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] go83 mem83 ?_
  rw [h]; decide +kernel


/-! type 85 -/

def z85 : Fin 8 → ℕ := ![0, 4, 0, 4, 0, 4, 8, 4]
def T85 : List (Fin 8) := [6, 1, 3, 5, 7]
noncomputable def p85 : Fin 5 → Equiv.Perm (Fin 8) := ![mkp ![1, 5, 0, 6, 2, 3, 7, 4] (by decide +kernel),
  mkp ![1, 2, 3, 6, 7, 0, 5, 4] (by decide +kernel),
  mkp ![2, 7, 0, 4, 5, 1, 6, 3] (by decide +kernel),
  mkp ![5, 3, 1, 0, 6, 7, 4, 2] (by decide +kernel),
  mkp ![5, 3, 1, 0, 6, 7, 4, 2] (by decide +kernel)]
def s85 : Fin 5 → Fin 8 → Bool := ![![true, true, true, false, true, true, true, true],
  ![false, true, true, false, false, false, true, false],
  ![false, false, false, false, false, false, false, true],
  ![true, true, false, true, true, false, true, false],
  ![true, true, false, true, true, false, true, false]]
def rs85 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], []),
  ([nat_lit 0, nat_lit 34494218240, nat_lit 17247502336, nat_lit 67109888, nat_lit 34360001536, nat_lit 17314612224, nat_lit 134219776, nat_lit 34427111424, nat_lit 17180395520, nat_lit 17314086916, nat_lit 67371012, nat_lit 34360262660, nat_lit 17179870212, nat_lit 134480900, nat_lit 34427372548, nat_lit 17246980100, nat_lit 264196, nat_lit 34494482436, nat_lit 34426847240, nat_lit 17180131336, nat_lit 134742024, nat_lit 34493957128, nat_lit 17247241224, nat_lit 525320, nat_lit 34359740424, nat_lit 17314351112, nat_lit 67635208, nat_lit 12, nat_lit 34494218252, nat_lit 17247502348, nat_lit 67109900, nat_lit 34360001548, nat_lit 17314612236, nat_lit 134219788, nat_lit 34427111436, nat_lit 17180395532, nat_lit 17314086928, nat_lit 67371024, nat_lit 34360262672, nat_lit 17179870224, nat_lit 134480912, nat_lit 34427372560, nat_lit 17246980112, nat_lit 264208, nat_lit 34494482448], [(nat_lit 0, nat_lit 1)]),
  ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], []),
  ([nat_lit 67108864, nat_lit 34427109376, nat_lit 17247502336, nat_lit 34493957120, nat_lit 17314350080, nat_lit 134743040, nat_lit 17179871232, nat_lit 264192, nat_lit 34360264704, nat_lit 134217732, nat_lit 34494218244, nat_lit 17314611204, nat_lit 34359739396, nat_lit 17180132356, nat_lit 525316, nat_lit 17246980100, nat_lit 67373060, nat_lit 34427373572, nat_lit 8, nat_lit 34360000520, nat_lit 17180393480, nat_lit 34426848264, nat_lit 17247241224, nat_lit 67634184, nat_lit 17314088968, nat_lit 134481928, nat_lit 34494482440, nat_lit 67108876, nat_lit 34427109388, nat_lit 17247502348, nat_lit 34493957132, nat_lit 17314350092, nat_lit 134743052, nat_lit 17179871244, nat_lit 264204, nat_lit 34360264716, nat_lit 134217744, nat_lit 34494218256, nat_lit 17314611216, nat_lit 34359739408, nat_lit 17180132368, nat_lit 525328, nat_lit 17246980112, nat_lit 67373072, nat_lit 34427373584], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]),
  ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], []),
  ([nat_lit 34493956096, nat_lit 134479872, nat_lit 17314611200, nat_lit 17179870208, nat_lit 34360001536, nat_lit 525312, nat_lit 67110912, nat_lit 17247242240, nat_lit 34427373568, nat_lit 67108868, nat_lit 17247240196, nat_lit 34427371524, nat_lit 34493957124, nat_lit 134480900, nat_lit 17314612228, nat_lit 17179871236, nat_lit 34360002564, nat_lit 526340, nat_lit 17179869192, nat_lit 34360000520, nat_lit 524296, nat_lit 67109896, nat_lit 17247241224, nat_lit 34427372552, nat_lit 34493958152, nat_lit 134481928, nat_lit 17314613256, nat_lit 34493956108, nat_lit 134479884, nat_lit 17314611212, nat_lit 17179870220, nat_lit 34360001548, nat_lit 525324, nat_lit 67110924, nat_lit 17247242252, nat_lit 34427373580, nat_lit 67108880, nat_lit 17247240208, nat_lit 34427371536, nat_lit 34493957136, nat_lit 134480912, nat_lit 17314612240, nat_lit 17179871248, nat_lit 34360002576, nat_lit 526352], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)])]
def st85 : List (List ℕ × List (ℕ × ℕ)) := ([nat_lit 34360262664, nat_lit 67633160, nat_lit 17314611208, nat_lit 263176, nat_lit 17247241224, nat_lit 34494219272, nat_lit 17179871240, nat_lit 34426849288, nat_lit 134219784, nat_lit 17179869196, nat_lit 34426847244, nat_lit 134217740, nat_lit 34360263692, nat_lit 67634188, nat_lit 17314612236, nat_lit 264204, nat_lit 17247242252, nat_lit 34494220300, nat_lit 262160, nat_lit 17247240208, nat_lit 34494218256, nat_lit 17179870224, nat_lit 34426848272, nat_lit 134218768, nat_lit 34360264720, nat_lit 67635216, nat_lit 17314613264], []) :: rs85
def cl85 : List (ℕ × ℕ) := [(nat_lit 1, nat_lit 8), (nat_lit 256, nat_lit 4), (nat_lit 65536, nat_lit 4), (nat_lit 16777216, nat_lit 4), (nat_lit 4294967296, nat_lit 4)]
def rt85 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 34493956096, nat_lit 134479872, nat_lit 17314611200, nat_lit 17179870208, nat_lit 34360001536, nat_lit 525312, nat_lit 67110912, nat_lit 17247242240, nat_lit 34427373568, nat_lit 67108868, nat_lit 17247240196, nat_lit 34427371524, nat_lit 34493957124, nat_lit 134480900, nat_lit 17314612228, nat_lit 17179871236, nat_lit 34360002564, nat_lit 526340, nat_lit 17179869192, nat_lit 34360000520, nat_lit 524296, nat_lit 67109896, nat_lit 17247241224, nat_lit 34427372552, nat_lit 34493958152, nat_lit 134481928, nat_lit 17314613256, nat_lit 34493956108, nat_lit 134479884, nat_lit 17314611212, nat_lit 17179870220, nat_lit 34360001548, nat_lit 525324, nat_lit 67110924, nat_lit 17247242252, nat_lit 34427373580, nat_lit 67108880, nat_lit 17247240208, nat_lit 34427371536, nat_lit 34493957136, nat_lit 134480912, nat_lit 17314612240, nat_lit 17179871248, nat_lit 34360002576, nat_lit 526352], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)])]
def pq85_0 : List (ℕ × ℕ) := []
def pq85_1 : List (ℕ × ℕ) := []
def pq85_2 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 1)]
def pq85_3 : List (ℕ × ℕ) := []
def pq85_4 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 3)]
def pq85_5 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]
def pq85_6 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]
def pq85_7 : List (ℕ × ℕ) := []
def sl85_0 : List ℕ × List (ℕ × ℕ) := ([nat_lit 34360262664, nat_lit 67633160, nat_lit 17314611208, nat_lit 263176, nat_lit 17247241224, nat_lit 34494219272, nat_lit 17179871240, nat_lit 34426849288, nat_lit 134219784, nat_lit 17179869196, nat_lit 34426847244, nat_lit 134217740, nat_lit 34360263692, nat_lit 67634188, nat_lit 17314612236, nat_lit 264204, nat_lit 17247242252, nat_lit 34494220300, nat_lit 262160, nat_lit 17247240208, nat_lit 34494218256, nat_lit 17179870224, nat_lit 34426848272, nat_lit 134218768, nat_lit 34360264720, nat_lit 67635216, nat_lit 17314613264], pq85_0)
def sl85_1 : List ℕ × List (ℕ × ℕ) := ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_1)
def sl85_2 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 34494218240, nat_lit 17247502336, nat_lit 67109888, nat_lit 34360001536, nat_lit 17314612224, nat_lit 134219776, nat_lit 34427111424, nat_lit 17180395520, nat_lit 17314086916, nat_lit 67371012, nat_lit 34360262660, nat_lit 17179870212, nat_lit 134480900, nat_lit 34427372548, nat_lit 17246980100, nat_lit 264196, nat_lit 34494482436, nat_lit 34426847240, nat_lit 17180131336, nat_lit 134742024, nat_lit 34493957128, nat_lit 17247241224, nat_lit 525320, nat_lit 34359740424, nat_lit 17314351112, nat_lit 67635208, nat_lit 12, nat_lit 34494218252, nat_lit 17247502348, nat_lit 67109900, nat_lit 34360001548, nat_lit 17314612236, nat_lit 134219788, nat_lit 34427111436, nat_lit 17180395532, nat_lit 17314086928, nat_lit 67371024, nat_lit 34360262672, nat_lit 17179870224, nat_lit 134480912, nat_lit 34427372560, nat_lit 17246980112, nat_lit 264208, nat_lit 34494482448], pq85_2)
def sl85_3 : List ℕ × List (ℕ × ℕ) := ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_3)
def sl85_4 : List ℕ × List (ℕ × ℕ) := ([nat_lit 67108864, nat_lit 34427109376, nat_lit 17247502336, nat_lit 34493957120, nat_lit 17314350080, nat_lit 134743040, nat_lit 17179871232, nat_lit 264192, nat_lit 34360264704, nat_lit 134217732, nat_lit 34494218244, nat_lit 17314611204, nat_lit 34359739396, nat_lit 17180132356, nat_lit 525316, nat_lit 17246980100, nat_lit 67373060, nat_lit 34427373572, nat_lit 8, nat_lit 34360000520, nat_lit 17180393480, nat_lit 34426848264, nat_lit 17247241224, nat_lit 67634184, nat_lit 17314088968, nat_lit 134481928, nat_lit 34494482440, nat_lit 67108876, nat_lit 34427109388, nat_lit 17247502348, nat_lit 34493957132, nat_lit 17314350092, nat_lit 134743052, nat_lit 17179871244, nat_lit 264204, nat_lit 34360264716, nat_lit 134217744, nat_lit 34494218256, nat_lit 17314611216, nat_lit 34359739408, nat_lit 17180132368, nat_lit 525328, nat_lit 17246980112, nat_lit 67373072, nat_lit 34427373584], pq85_4)
def sl85_5 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_5)
def sl85_6 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_6)
def sl85_7 : List ℕ × List (ℕ × ℕ) := ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_7)
def go85_0 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34360262664], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_1 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 67633160], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_2 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17314611208], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_3 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 263176], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_4 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34359738376], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_5 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 134217736], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_6 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 524296], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_7 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34494480392], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_8 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 2056], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_9 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34493958152], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_10 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34360264712], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_11 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 134744072], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_12 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 16], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_13 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34493956112], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_14 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34360262672], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_15 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 134742032], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_16 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 0], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_17 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34494218240], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_18 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247502336], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_19 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 67109888], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_20 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34360001536], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_21 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17314612224], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_22 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 134219776], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_23 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34427111424], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_24 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17180395520], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_25 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17314086916], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_26 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 67371012], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_27 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34360262660], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_28 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17179870212], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_29 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 134480900], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_30 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34427372548], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_31 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17246980100], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_32 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 264196], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_33 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34494482436], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_34 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34426847240], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_35 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17180131336], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_36 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 134742024], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_37 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34493957128], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_38 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34359738376], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_39 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 134217736], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_40 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 524296], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_41 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34494480392], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_42 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 2056], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_43 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34493958152], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_44 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34360264712], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_45 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 134744072], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_46 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 16], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_47 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34493956112], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_48 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34360262672], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_49 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 134742032], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_50 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67108864], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_51 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34427109376], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_52 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247502336], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_53 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34493957120], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_54 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17314350080], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_55 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 134743040], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_56 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17179871232], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_57 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 264192], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_58 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34360264704], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_59 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 134217732], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_60 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34494218244], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_61 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17314611204], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_62 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34359739396], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_63 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17180132356], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_64 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 525316], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_65 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17246980100], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_66 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67373060], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_67 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34427373572], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_68 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 8], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_69 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34360000520], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_70 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17180393480], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_71 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34426848264], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_72 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 0], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_73 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34493956096], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_74 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34360262656], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_75 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134742016], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_76 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241216], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_77 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34359740416], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_78 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134219776], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_79 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 526336], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_80 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34494482432], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_81 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34359738376], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_82 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134217736], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_83 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 524296], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_84 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34494480392], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_85 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 2056], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_86 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34493958152], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_87 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34360264712], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_88 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134744072], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_89 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 16], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_90 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34493956112], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_91 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34360262672], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_92 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134742032], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_93 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 0], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_94 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34493956096], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_95 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34360262656], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_96 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134742016], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_97 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 17247241216], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_98 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34359740416], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_99 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134219776], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_100 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 526336], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_101 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34494482432], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_102 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34359738376], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_103 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134217736], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_104 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 524296], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_105 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34494480392], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_106 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 2056], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_107 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34493958152], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_108 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34360264712], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_109 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134744072], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_110 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 16], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_111 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34493956112], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_112 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34360262672], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_113 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134742032], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_114 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 17247241232], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_115 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34359740432], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_116 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 134219792], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_117 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 526352], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_118 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 34494482448], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_119 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 17247241232], pq85_5) :: ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_6) :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0), ([nat_lit 17247241232], pq85_1), ([nat_lit 17247241224], pq85_2), ([nat_lit 17247241232], pq85_3), ([nat_lit 17247241224], pq85_4), ([nat_lit 17247241232], pq85_5)] _ (List.forall_mem_cons.2 ⟨go85_93, List.forall_mem_cons.2 ⟨go85_94, List.forall_mem_cons.2 ⟨go85_95, List.forall_mem_cons.2 ⟨go85_96, List.forall_mem_cons.2 ⟨go85_97, List.forall_mem_cons.2 ⟨go85_98, List.forall_mem_cons.2 ⟨go85_99, List.forall_mem_cons.2 ⟨go85_100, List.forall_mem_cons.2 ⟨go85_101, List.forall_mem_cons.2 ⟨go85_102, List.forall_mem_cons.2 ⟨go85_103, List.forall_mem_cons.2 ⟨go85_104, List.forall_mem_cons.2 ⟨go85_105, List.forall_mem_cons.2 ⟨go85_106, List.forall_mem_cons.2 ⟨go85_107, List.forall_mem_cons.2 ⟨go85_108, List.forall_mem_cons.2 ⟨go85_109, List.forall_mem_cons.2 ⟨go85_110, List.forall_mem_cons.2 ⟨go85_111, List.forall_mem_cons.2 ⟨go85_112, List.forall_mem_cons.2 ⟨go85_113, List.forall_mem_cons.2 ⟨go85_114, List.forall_mem_cons.2 ⟨go85_115, List.forall_mem_cons.2 ⟨go85_116, List.forall_mem_cons.2 ⟨go85_117, List.forall_mem_cons.2 ⟨go85_118, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_120 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34359740432], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_121 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 134219792], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_122 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 526352], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_123 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 34494482448], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_124 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247241224], pq85_4) :: ([nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_5) :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_6 :: sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0), ([nat_lit 17247241232], pq85_1), ([nat_lit 17247241224], pq85_2), ([nat_lit 17247241232], pq85_3), ([nat_lit 17247241224], pq85_4)] _ (List.forall_mem_cons.2 ⟨go85_72, List.forall_mem_cons.2 ⟨go85_73, List.forall_mem_cons.2 ⟨go85_74, List.forall_mem_cons.2 ⟨go85_75, List.forall_mem_cons.2 ⟨go85_76, List.forall_mem_cons.2 ⟨go85_77, List.forall_mem_cons.2 ⟨go85_78, List.forall_mem_cons.2 ⟨go85_79, List.forall_mem_cons.2 ⟨go85_80, List.forall_mem_cons.2 ⟨go85_81, List.forall_mem_cons.2 ⟨go85_82, List.forall_mem_cons.2 ⟨go85_83, List.forall_mem_cons.2 ⟨go85_84, List.forall_mem_cons.2 ⟨go85_85, List.forall_mem_cons.2 ⟨go85_86, List.forall_mem_cons.2 ⟨go85_87, List.forall_mem_cons.2 ⟨go85_88, List.forall_mem_cons.2 ⟨go85_89, List.forall_mem_cons.2 ⟨go85_90, List.forall_mem_cons.2 ⟨go85_91, List.forall_mem_cons.2 ⟨go85_92, List.forall_mem_cons.2 ⟨gp85_119, List.forall_mem_cons.2 ⟨go85_120, List.forall_mem_cons.2 ⟨go85_121, List.forall_mem_cons.2 ⟨go85_122, List.forall_mem_cons.2 ⟨go85_123, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_125 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67634184], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_126 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17314088968], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_127 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 134481928], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_128 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34494482440], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_129 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67108876], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_130 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34427109388], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_131 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17247502348], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_132 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34493957132], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_133 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17314350092], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_134 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 134743052], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_135 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17179871244], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_136 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 264204], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_137 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34360264716], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_138 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 134217744], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_139 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34494218256], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_140 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17314611216], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_141 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34359739408], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_142 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17180132368], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_143 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 525328], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_144 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 17246980112], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_145 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67373072], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_146 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 34427373584], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_147 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 17247241232], pq85_3) :: ([nat_lit 67108864, nat_lit 34427109376, nat_lit 17247502336, nat_lit 34493957120, nat_lit 17314350080, nat_lit 134743040, nat_lit 17179871232, nat_lit 264192, nat_lit 34360264704, nat_lit 134217732, nat_lit 34494218244, nat_lit 17314611204, nat_lit 34359739396, nat_lit 17180132356, nat_lit 525316, nat_lit 17246980100, nat_lit 67373060, nat_lit 34427373572, nat_lit 8, nat_lit 34360000520, nat_lit 17180393480, nat_lit 34426848264, nat_lit 17247241224, nat_lit 67634184, nat_lit 17314088968, nat_lit 134481928, nat_lit 34494482440, nat_lit 67108876, nat_lit 34427109388, nat_lit 17247502348, nat_lit 34493957132, nat_lit 17314350092, nat_lit 134743052, nat_lit 17179871244, nat_lit 264204, nat_lit 34360264716, nat_lit 134217744, nat_lit 34494218256, nat_lit 17314611216, nat_lit 34359739408, nat_lit 17180132368, nat_lit 525328, nat_lit 17246980112, nat_lit 67373072, nat_lit 34427373584], pq85_4) :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_5 :: sl85_6 :: sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0), ([nat_lit 17247241232], pq85_1), ([nat_lit 17247241224], pq85_2), ([nat_lit 17247241232], pq85_3)] _ (List.forall_mem_cons.2 ⟨go85_50, List.forall_mem_cons.2 ⟨go85_51, List.forall_mem_cons.2 ⟨go85_52, List.forall_mem_cons.2 ⟨go85_53, List.forall_mem_cons.2 ⟨go85_54, List.forall_mem_cons.2 ⟨go85_55, List.forall_mem_cons.2 ⟨go85_56, List.forall_mem_cons.2 ⟨go85_57, List.forall_mem_cons.2 ⟨go85_58, List.forall_mem_cons.2 ⟨go85_59, List.forall_mem_cons.2 ⟨go85_60, List.forall_mem_cons.2 ⟨go85_61, List.forall_mem_cons.2 ⟨go85_62, List.forall_mem_cons.2 ⟨go85_63, List.forall_mem_cons.2 ⟨go85_64, List.forall_mem_cons.2 ⟨go85_65, List.forall_mem_cons.2 ⟨go85_66, List.forall_mem_cons.2 ⟨go85_67, List.forall_mem_cons.2 ⟨go85_68, List.forall_mem_cons.2 ⟨go85_69, List.forall_mem_cons.2 ⟨go85_70, List.forall_mem_cons.2 ⟨go85_71, List.forall_mem_cons.2 ⟨gp85_124, List.forall_mem_cons.2 ⟨go85_125, List.forall_mem_cons.2 ⟨go85_126, List.forall_mem_cons.2 ⟨go85_127, List.forall_mem_cons.2 ⟨go85_128, List.forall_mem_cons.2 ⟨go85_129, List.forall_mem_cons.2 ⟨go85_130, List.forall_mem_cons.2 ⟨go85_131, List.forall_mem_cons.2 ⟨go85_132, List.forall_mem_cons.2 ⟨go85_133, List.forall_mem_cons.2 ⟨go85_134, List.forall_mem_cons.2 ⟨go85_135, List.forall_mem_cons.2 ⟨go85_136, List.forall_mem_cons.2 ⟨go85_137, List.forall_mem_cons.2 ⟨go85_138, List.forall_mem_cons.2 ⟨go85_139, List.forall_mem_cons.2 ⟨go85_140, List.forall_mem_cons.2 ⟨go85_141, List.forall_mem_cons.2 ⟨go85_142, List.forall_mem_cons.2 ⟨go85_143, List.forall_mem_cons.2 ⟨go85_144, List.forall_mem_cons.2 ⟨go85_145, List.forall_mem_cons.2 ⟨go85_146, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_148 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34359740432], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_149 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 134219792], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_150 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 526352], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_151 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34494482448], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_152 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247241224], pq85_2) :: ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_3) :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0), ([nat_lit 17247241232], pq85_1), ([nat_lit 17247241224], pq85_2)] _ (List.forall_mem_cons.2 ⟨go85_38, List.forall_mem_cons.2 ⟨go85_39, List.forall_mem_cons.2 ⟨go85_40, List.forall_mem_cons.2 ⟨go85_41, List.forall_mem_cons.2 ⟨go85_42, List.forall_mem_cons.2 ⟨go85_43, List.forall_mem_cons.2 ⟨go85_44, List.forall_mem_cons.2 ⟨go85_45, List.forall_mem_cons.2 ⟨go85_46, List.forall_mem_cons.2 ⟨go85_47, List.forall_mem_cons.2 ⟨go85_48, List.forall_mem_cons.2 ⟨go85_49, List.forall_mem_cons.2 ⟨gp85_147, List.forall_mem_cons.2 ⟨go85_148, List.forall_mem_cons.2 ⟨go85_149, List.forall_mem_cons.2 ⟨go85_150, List.forall_mem_cons.2 ⟨go85_151, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_153 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 525320], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_154 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34359740424], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_155 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17314351112], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_156 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 67635208], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_157 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 12], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_158 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34494218252], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_159 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17247502348], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_160 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 67109900], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_161 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34360001548], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_162 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17314612236], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_163 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 134219788], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_164 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34427111436], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_165 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17180395532], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_166 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17314086928], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_167 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 67371024], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_168 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34360262672], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_169 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17179870224], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_170 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 134480912], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_171 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34427372560], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_172 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 17246980112], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_173 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 264208], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_174 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 34494482448], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_175 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 17247241232], pq85_1) :: ([nat_lit 0, nat_lit 34494218240, nat_lit 17247502336, nat_lit 67109888, nat_lit 34360001536, nat_lit 17314612224, nat_lit 134219776, nat_lit 34427111424, nat_lit 17180395520, nat_lit 17314086916, nat_lit 67371012, nat_lit 34360262660, nat_lit 17179870212, nat_lit 134480900, nat_lit 34427372548, nat_lit 17246980100, nat_lit 264196, nat_lit 34494482436, nat_lit 34426847240, nat_lit 17180131336, nat_lit 134742024, nat_lit 34493957128, nat_lit 17247241224, nat_lit 525320, nat_lit 34359740424, nat_lit 17314351112, nat_lit 67635208, nat_lit 12, nat_lit 34494218252, nat_lit 17247502348, nat_lit 67109900, nat_lit 34360001548, nat_lit 17314612236, nat_lit 134219788, nat_lit 34427111436, nat_lit 17180395532, nat_lit 17314086928, nat_lit 67371024, nat_lit 34360262672, nat_lit 17179870224, nat_lit 134480912, nat_lit 34427372560, nat_lit 17246980112, nat_lit 264208, nat_lit 34494482448], pq85_2) :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0), ([nat_lit 17247241232], pq85_1)] _ (List.forall_mem_cons.2 ⟨go85_16, List.forall_mem_cons.2 ⟨go85_17, List.forall_mem_cons.2 ⟨go85_18, List.forall_mem_cons.2 ⟨go85_19, List.forall_mem_cons.2 ⟨go85_20, List.forall_mem_cons.2 ⟨go85_21, List.forall_mem_cons.2 ⟨go85_22, List.forall_mem_cons.2 ⟨go85_23, List.forall_mem_cons.2 ⟨go85_24, List.forall_mem_cons.2 ⟨go85_25, List.forall_mem_cons.2 ⟨go85_26, List.forall_mem_cons.2 ⟨go85_27, List.forall_mem_cons.2 ⟨go85_28, List.forall_mem_cons.2 ⟨go85_29, List.forall_mem_cons.2 ⟨go85_30, List.forall_mem_cons.2 ⟨go85_31, List.forall_mem_cons.2 ⟨go85_32, List.forall_mem_cons.2 ⟨go85_33, List.forall_mem_cons.2 ⟨go85_34, List.forall_mem_cons.2 ⟨go85_35, List.forall_mem_cons.2 ⟨go85_36, List.forall_mem_cons.2 ⟨go85_37, List.forall_mem_cons.2 ⟨gp85_152, List.forall_mem_cons.2 ⟨go85_153, List.forall_mem_cons.2 ⟨go85_154, List.forall_mem_cons.2 ⟨go85_155, List.forall_mem_cons.2 ⟨go85_156, List.forall_mem_cons.2 ⟨go85_157, List.forall_mem_cons.2 ⟨go85_158, List.forall_mem_cons.2 ⟨go85_159, List.forall_mem_cons.2 ⟨go85_160, List.forall_mem_cons.2 ⟨go85_161, List.forall_mem_cons.2 ⟨go85_162, List.forall_mem_cons.2 ⟨go85_163, List.forall_mem_cons.2 ⟨go85_164, List.forall_mem_cons.2 ⟨go85_165, List.forall_mem_cons.2 ⟨go85_166, List.forall_mem_cons.2 ⟨go85_167, List.forall_mem_cons.2 ⟨go85_168, List.forall_mem_cons.2 ⟨go85_169, List.forall_mem_cons.2 ⟨go85_170, List.forall_mem_cons.2 ⟨go85_171, List.forall_mem_cons.2 ⟨go85_172, List.forall_mem_cons.2 ⟨go85_173, List.forall_mem_cons.2 ⟨go85_174, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_176 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34359740432], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_177 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 134219792], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_178 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 526352], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_179 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34494482448], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_180 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247241224], pq85_0) :: ([nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448], pq85_1) :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [([nat_lit 17247241224], pq85_0)] _ (List.forall_mem_cons.2 ⟨go85_4, List.forall_mem_cons.2 ⟨go85_5, List.forall_mem_cons.2 ⟨go85_6, List.forall_mem_cons.2 ⟨go85_7, List.forall_mem_cons.2 ⟨go85_8, List.forall_mem_cons.2 ⟨go85_9, List.forall_mem_cons.2 ⟨go85_10, List.forall_mem_cons.2 ⟨go85_11, List.forall_mem_cons.2 ⟨go85_12, List.forall_mem_cons.2 ⟨go85_13, List.forall_mem_cons.2 ⟨go85_14, List.forall_mem_cons.2 ⟨go85_15, List.forall_mem_cons.2 ⟨gp85_175, List.forall_mem_cons.2 ⟨go85_176, List.forall_mem_cons.2 ⟨go85_177, List.forall_mem_cons.2 ⟨go85_178, List.forall_mem_cons.2 ⟨go85_179, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85_181 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34494219272], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_182 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17179871240], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_183 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34426849288], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_184 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 134219784], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_185 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17179869196], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_186 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34426847244], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_187 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 134217740], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_188 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34360263692], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_189 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 67634188], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_190 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17314612236], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_191 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 264204], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_192 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247242252], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_193 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34494220300], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_194 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 262160], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_195 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17247240208], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_196 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34494218256], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_197 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17179870224], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_198 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34426848272], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_199 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 134218768], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_200 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34360264720], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_201 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 67635216], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
def go85_202 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 17314613264], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true := by
  decide +kernel
theorem gp85_203 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 (([nat_lit 34360262664, nat_lit 67633160, nat_lit 17314611208, nat_lit 263176, nat_lit 17247241224, nat_lit 34494219272, nat_lit 17179871240, nat_lit 34426849288, nat_lit 134219784, nat_lit 17179869196, nat_lit 34426847244, nat_lit 134217740, nat_lit 34360263692, nat_lit 67634188, nat_lit 17314612236, nat_lit 264204, nat_lit 17247242252, nat_lit 34494220300, nat_lit 262160, nat_lit 17247240208, nat_lit 34494218256, nat_lit 17179870224, nat_lit 34426848272, nat_lit 134218768, nat_lit 34360264720, nat_lit 67635216, nat_lit 17314613264], pq85_0) :: sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [nat_lit 34494482448] = true :=
  go3_at _ _ _ _ _ _ (sl85_1 :: sl85_2 :: sl85_3 :: sl85_4 :: sl85_5 :: sl85_6 :: sl85_7 :: rt85) [] _ (List.forall_mem_cons.2 ⟨go85_0, List.forall_mem_cons.2 ⟨go85_1, List.forall_mem_cons.2 ⟨go85_2, List.forall_mem_cons.2 ⟨go85_3, List.forall_mem_cons.2 ⟨gp85_180, List.forall_mem_cons.2 ⟨go85_181, List.forall_mem_cons.2 ⟨go85_182, List.forall_mem_cons.2 ⟨go85_183, List.forall_mem_cons.2 ⟨go85_184, List.forall_mem_cons.2 ⟨go85_185, List.forall_mem_cons.2 ⟨go85_186, List.forall_mem_cons.2 ⟨go85_187, List.forall_mem_cons.2 ⟨go85_188, List.forall_mem_cons.2 ⟨go85_189, List.forall_mem_cons.2 ⟨go85_190, List.forall_mem_cons.2 ⟨go85_191, List.forall_mem_cons.2 ⟨go85_192, List.forall_mem_cons.2 ⟨go85_193, List.forall_mem_cons.2 ⟨go85_194, List.forall_mem_cons.2 ⟨go85_195, List.forall_mem_cons.2 ⟨go85_196, List.forall_mem_cons.2 ⟨go85_197, List.forall_mem_cons.2 ⟨go85_198, List.forall_mem_cons.2 ⟨go85_199, List.forall_mem_cons.2 ⟨go85_200, List.forall_mem_cons.2 ⟨go85_201, List.forall_mem_cons.2 ⟨go85_202, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go85 : go3 (nat_lit 551911719040) (nat_lit 586406201488) (nat_lit 34494482448) cl85 st85 [nat_lit 34494482448] = true := gp85_203
theorem hc85 : ∀ c ∈ cl85, ∃ p, z85 p = c.2 ∧ ∀ u : Fin 8 → ℕ, (∀ p, u p ≤ 32) → pk u T85 / c.1 % 256 = u p := by
  intro c hc
  simp only [cl85, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨6, rfl, fun u h => ?_⟩
    have h6 := h 6; have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
    simp only [pk, T85, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨1, rfl, fun u h => ?_⟩
    have h6 := h 6; have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
    simp only [pk, T85, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨3, rfl, fun u h => ?_⟩
    have h6 := h 6; have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
    simp only [pk, T85, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨5, rfl, fun u h => ?_⟩
    have h6 := h 6; have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
    simp only [pk, T85, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨7, rfl, fun u h => ?_⟩
    have h6 := h 6; have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
    simp only [pk, T85, List.foldr_cons, List.foldr_nil]
    omega
def LA85 : List ℕ := [nat_lit 0, nat_lit 34493956096, nat_lit 34360262656, nat_lit 134742016, nat_lit 17247241216, nat_lit 34359740416, nat_lit 134219776, nat_lit 526336, nat_lit 34494482432, nat_lit 34359738376, nat_lit 134217736, nat_lit 524296, nat_lit 34494480392, nat_lit 2056, nat_lit 34493958152, nat_lit 34360264712, nat_lit 134744072, nat_lit 16, nat_lit 34493956112, nat_lit 34360262672, nat_lit 134742032, nat_lit 17247241232, nat_lit 34359740432, nat_lit 134219792, nat_lit 526352, nat_lit 34494482448]
def LB85 : Fin 5 → List ℕ := ![[nat_lit 17179869184, nat_lit 34426847232, nat_lit 134217728, nat_lit 34360263680, nat_lit 67634176, nat_lit 17314612224, nat_lit 264192, nat_lit 17247242240, nat_lit 34494220288, nat_lit 262148, nat_lit 17247240196, nat_lit 34494218244, nat_lit 17179870212, nat_lit 34426848260, nat_lit 134218756, nat_lit 34360264708, nat_lit 67635204, nat_lit 17314613252, nat_lit 34360262664, nat_lit 67633160, nat_lit 17314611208, nat_lit 263176, nat_lit 17247241224, nat_lit 34494219272, nat_lit 17179871240, nat_lit 34426849288, nat_lit 134219784, nat_lit 17179869196, nat_lit 34426847244, nat_lit 134217740, nat_lit 34360263692, nat_lit 67634188, nat_lit 17314612236, nat_lit 264204, nat_lit 17247242252, nat_lit 34494220300, nat_lit 262160, nat_lit 17247240208, nat_lit 34494218256, nat_lit 17179870224, nat_lit 34426848272, nat_lit 134218768, nat_lit 34360264720, nat_lit 67635216, nat_lit 17314613264],
  [nat_lit 0, nat_lit 34494218240, nat_lit 17247502336, nat_lit 67109888, nat_lit 34360001536, nat_lit 17314612224, nat_lit 134219776, nat_lit 34427111424, nat_lit 17180395520, nat_lit 17314086916, nat_lit 67371012, nat_lit 34360262660, nat_lit 17179870212, nat_lit 134480900, nat_lit 34427372548, nat_lit 17246980100, nat_lit 264196, nat_lit 34494482436, nat_lit 34426847240, nat_lit 17180131336, nat_lit 134742024, nat_lit 34493957128, nat_lit 17247241224, nat_lit 525320, nat_lit 34359740424, nat_lit 17314351112, nat_lit 67635208, nat_lit 12, nat_lit 34494218252, nat_lit 17247502348, nat_lit 67109900, nat_lit 34360001548, nat_lit 17314612236, nat_lit 134219788, nat_lit 34427111436, nat_lit 17180395532, nat_lit 17314086928, nat_lit 67371024, nat_lit 34360262672, nat_lit 17179870224, nat_lit 134480912, nat_lit 34427372560, nat_lit 17246980112, nat_lit 264208, nat_lit 34494482448],
  [nat_lit 67108864, nat_lit 34427109376, nat_lit 17247502336, nat_lit 34493957120, nat_lit 17314350080, nat_lit 134743040, nat_lit 17179871232, nat_lit 264192, nat_lit 34360264704, nat_lit 134217732, nat_lit 34494218244, nat_lit 17314611204, nat_lit 34359739396, nat_lit 17180132356, nat_lit 525316, nat_lit 17246980100, nat_lit 67373060, nat_lit 34427373572, nat_lit 8, nat_lit 34360000520, nat_lit 17180393480, nat_lit 34426848264, nat_lit 17247241224, nat_lit 67634184, nat_lit 17314088968, nat_lit 134481928, nat_lit 34494482440, nat_lit 67108876, nat_lit 34427109388, nat_lit 17247502348, nat_lit 34493957132, nat_lit 17314350092, nat_lit 134743052, nat_lit 17179871244, nat_lit 264204, nat_lit 34360264716, nat_lit 134217744, nat_lit 34494218256, nat_lit 17314611216, nat_lit 34359739408, nat_lit 17180132368, nat_lit 525328, nat_lit 17246980112, nat_lit 67373072, nat_lit 34427373584],
  [nat_lit 34493956096, nat_lit 134479872, nat_lit 17314611200, nat_lit 17179870208, nat_lit 34360001536, nat_lit 525312, nat_lit 67110912, nat_lit 17247242240, nat_lit 34427373568, nat_lit 67108868, nat_lit 17247240196, nat_lit 34427371524, nat_lit 34493957124, nat_lit 134480900, nat_lit 17314612228, nat_lit 17179871236, nat_lit 34360002564, nat_lit 526340, nat_lit 17179869192, nat_lit 34360000520, nat_lit 524296, nat_lit 67109896, nat_lit 17247241224, nat_lit 34427372552, nat_lit 34493958152, nat_lit 134481928, nat_lit 17314613256, nat_lit 34493956108, nat_lit 134479884, nat_lit 17314611212, nat_lit 17179870220, nat_lit 34360001548, nat_lit 525324, nat_lit 67110924, nat_lit 17247242252, nat_lit 34427373580, nat_lit 67108880, nat_lit 17247240208, nat_lit 34427371536, nat_lit 34493957136, nat_lit 134480912, nat_lit 17314612240, nat_lit 17179871248, nat_lit 34360002576, nat_lit 526352],
  [nat_lit 34493956096, nat_lit 134479872, nat_lit 17314611200, nat_lit 17179870208, nat_lit 34360001536, nat_lit 525312, nat_lit 67110912, nat_lit 17247242240, nat_lit 34427373568, nat_lit 67108868, nat_lit 17247240196, nat_lit 34427371524, nat_lit 34493957124, nat_lit 134480900, nat_lit 17314612228, nat_lit 17179871236, nat_lit 34360002564, nat_lit 526340, nat_lit 17179869192, nat_lit 34360000520, nat_lit 524296, nat_lit 67109896, nat_lit 17247241224, nat_lit 34427372552, nat_lit 34493958152, nat_lit 134481928, nat_lit 17314613256, nat_lit 34493956108, nat_lit 134479884, nat_lit 17314611212, nat_lit 17179870220, nat_lit 34360001548, nat_lit 525324, nat_lit 67110924, nat_lit 17247242252, nat_lit 34427373580, nat_lit 67108880, nat_lit 17247240208, nat_lit 34427371536, nat_lit 34493957136, nat_lit 134480912, nat_lit 17314612240, nat_lit 17179871248, nat_lit 34360002576, nat_lit 526352]]
def ls85_9 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tA z85 T85 w) (LA85.contains (pl w))) = true := by
  decide +kernel
def ls85_0 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tB z85 T85 (p85 0) (s85 0) w) ((LB85 0).contains (pl w))) = true := by
  decide +kernel
def ls85_1 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tB z85 T85 (p85 1) (s85 1) w) ((LB85 1).contains (pl w))) = true := by
  decide +kernel
def ls85_2 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tB z85 T85 (p85 2) (s85 2) w) ((LB85 2).contains (pl w))) = true := by
  decide +kernel
def ls85_3 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tB z85 T85 (p85 3) (s85 3) w) ((LB85 3).contains (pl w))) = true := by
  decide +kernel
def ls85 : al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tA z85 T85 w) (LA85.contains (pl w))) = true ∧
    ∀ i ∈ ([0, 1, 2, 3] : List (Fin 5)), al (([0] : List ℕ).flatMap fun r => cands r z85 T85) (fun w => oi (tB z85 T85 (p85 i) (s85 i) w) ((LB85 i).contains (pl w))) = true :=
  ⟨ls85_9, List.forall_mem_cons.2 ⟨ls85_0, List.forall_mem_cons.2 ⟨ls85_1, List.forall_mem_cons.2 ⟨ls85_2, List.forall_mem_cons.2 ⟨ls85_3, List.forall_mem_nil _⟩⟩⟩⟩⟩
def gd85 : gd (z85 6) [0, 1, 2, 3] LA85 LB85 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st85 [0] = true := by
  decide +kernel
theorem mem85 (V : ℕ → Fin 8 → ℤ) (hV : VS V (fun i => p85 i) s85) (h0 : ∀ p, V 0 p = z85 p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k 6) :
    Good2 (fun m => pk (rr V z85 m) T85) [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st85 [0] := by
  have bd : ∀ m p, |V m p| ≤ z85 p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, h0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  refine gd_sound z85 [1, 3, 5, 7] 6 (by decide +kernel) (fun i => p85 i) s85 [0] [0, 1, 2, 3] LA85 LB85 ls85 _ _ _ _ (fun m hm => ?_) gd85
  have h32 : m < 32 ∧ m ≠ 0 := by revert m; decide
  refine ⟨tt_true V _ _ hV z85 _ 6 bd hs (fun g hg => ?_) m h32.1 h32.2, ?_⟩
  · have z0 : ∀ p, z85 p = 0 → g p = 0 := hg
    rw [Fin.sum_univ_eight]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0 0 rfl, z0 2 rfl, z0 4 rfl]; ring
  · obtain ⟨r, hr, h4⟩ := hV.m4 m h32.1 h32.2
    have zm : ∀ p, z85 p % 4 = 0 := by decide +kernel
    have := bd m 0; rw [show z85 0 = 0 from rfl] at this; have v0 : V m 0 = 0 := abs_nonpos_iff.1 (by simpa using this)
    refine ⟨(r.toNat + 0) % 4, ?_, fun p => ?_⟩
    · rcases hr with rfl | rfl
      · decide
      · have := h4 0; omega
    · have b1 := abs_le.1 (bd m p); have b2 := h4 p; have b3 := zm p
      unfold rr
      rcases hr with rfl | rfl <;> constructor <;> omega
theorem kill85 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : U ∅ ≠ ![0, 4, 0, 4, 0, 4, 8, 4] := by
  intro h
  refine close3 U hU p85 s85 z85 (by decide +kernel) T85 6 st85 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] cl85 (hc85) (by decide +kernel) go85 mem85 ?_
  rw [h]; decide +kernel

/-! type 108 -/

def z108 : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 10]
def T108 : List (Fin 8) := [7, 0, 1, 2, 3, 4, 5, 6]
noncomputable def p108 : Fin 5 → Equiv.Perm (Fin 8) := ![mkp ![7, 0, 2, 5, 4, 3, 6, 1] (by decide +kernel),
  mkp ![2, 4, 5, 3, 0, 7, 6, 1] (by decide +kernel),
  mkp ![5, 3, 0, 1, 7, 6, 2, 4] (by decide +kernel),
  mkp ![5, 3, 0, 1, 7, 6, 2, 4] (by decide +kernel),
  mkp ![5, 3, 0, 1, 7, 6, 2, 4] (by decide +kernel)]
def s108 : Fin 5 → Fin 8 → Bool := ![![false, true, false, false, true, true, true, false],
  ![false, false, true, false, false, false, false, true],
  ![false, true, false, true, false, true, false, true],
  ![false, true, false, true, false, true, false, true],
  ![false, true, false, true, false, true, false, true]]
def rs108 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 16, nat_lit 1130315200331792, nat_lit 288234791378354192, nat_lit 289356276125925392, nat_lit 289356293238424592, nat_lit 288234774265332752, nat_lit 1130297953616912, nat_lit 17247241232, nat_lit 289360674105065492, nat_lit 288230393398689812, nat_lit 1125917086973972, nat_lit 4398113882132, nat_lit 4415226381332, nat_lit 1125899973952532, nat_lit 288230376151974932, nat_lit 289360691352306708, nat_lit 144680345676153362], []),
  ([nat_lit 1130297953353728, nat_lit 289356293238423552, nat_lit 4398113619968, nat_lit 288230393398689792, nat_lit 288234774198484992, nat_lit 1130315133485056, nat_lit 1125899974213632, nat_lit 4415293751296, nat_lit 1125899906843648, nat_lit 4415226381312, nat_lit 67109888, nat_lit 289360674172175360, nat_lit 288230376151974912, nat_lit 1125917086974976, nat_lit 17247241216, nat_lit 289360691352306688, nat_lit 288230376151711748, nat_lit 1125917086711812, nat_lit 17246978052, nat_lit 289360691352043524, nat_lit 4398046773252, nat_lit 288230393331843076, nat_lit 1130298020463620, nat_lit 289356293305533444, nat_lit 263172, nat_lit 289360674105328644, nat_lit 288234774265594884, nat_lit 1130315200594948, nat_lit 8, nat_lit 289360674105065480, nat_lit 288234774265331720, nat_lit 1130315200331784, nat_lit 17180131336, nat_lit 289360691285196808, nat_lit 289356276125925384, nat_lit 288234791445463048, nat_lit 289356276058555400, nat_lit 288234791378093064, nat_lit 288230376218821640, nat_lit 1125917153821704, nat_lit 1130297953616904, nat_lit 289356293238686728, nat_lit 4398113883144, nat_lit 288230393398952968, nat_lit 1130297953353740, nat_lit 289356293238423564, nat_lit 4398113619980, nat_lit 288230393398689804, nat_lit 288234774198485004, nat_lit 1130315133485068, nat_lit 1125899974213644, nat_lit 4415293751308, nat_lit 1125899906843660, nat_lit 4415226381324, nat_lit 67109900, nat_lit 289360674172175372, nat_lit 288230376151974924, nat_lit 1125917086974988, nat_lit 17247241228, nat_lit 289360691352306700, nat_lit 288230376151711760, nat_lit 1125917086711824, nat_lit 17246978064, nat_lit 289360691352043536, nat_lit 4398046773264, nat_lit 288230393331843088, nat_lit 1130298020463632, nat_lit 289356293305533456, nat_lit 263184, nat_lit 289360674105328656, nat_lit 288234774265594896, nat_lit 1130315200594960, nat_lit 20, nat_lit 289360674105065492, nat_lit 288234774265331732, nat_lit 1130315200331796, nat_lit 17180131348, nat_lit 289360691285196820, nat_lit 289356276125925396, nat_lit 288234791445463060, nat_lit 289356276058555412, nat_lit 288234791378093076, nat_lit 288230376218821652, nat_lit 1125917153821716, nat_lit 1130297953616916, nat_lit 289356293238686740, nat_lit 4398113883156, nat_lit 288230393398952980, nat_lit 144680345676153354], [(nat_lit 0, nat_lit 1)]),
  ([nat_lit 16, nat_lit 1130315200331792, nat_lit 288234791378354192, nat_lit 289356276125925392, nat_lit 289356293238424592, nat_lit 288234774265332752, nat_lit 1130297953616912, nat_lit 17247241232, nat_lit 289360674105065492, nat_lit 288230393398689812, nat_lit 1125917086973972, nat_lit 4398113882132, nat_lit 4415226381332, nat_lit 1125899973952532, nat_lit 288230376151974932, nat_lit 289360691352306708, nat_lit 144680345676153362], []),
  ([nat_lit 289360674105065472, nat_lit 17179869184, nat_lit 1130298020462592, nat_lit 288230376151973888, nat_lit 289356293238685696, nat_lit 67371008, nat_lit 1125917154082816, nat_lit 288234791445463040, nat_lit 4415226381312, nat_lit 288230376218821632, nat_lit 289356293305533440, nat_lit 1125899907105792, nat_lit 288234774198486016, nat_lit 289360691285197824, nat_lit 4398113883136, nat_lit 1130315200594944, nat_lit 4398046511108, nat_lit 1130315133222916, nat_lit 289356276125663236, nat_lit 289360674105327620, nat_lit 17180131332, nat_lit 1130298020724740, nat_lit 288230393331581956, nat_lit 289360674172175364, nat_lit 17246979076, nat_lit 4415226643460, nat_lit 288230376219083780, nat_lit 289356293305795588, nat_lit 288230376151711752, nat_lit 289356293238423560, nat_lit 67108872, nat_lit 1125917153820680, nat_lit 288234791445200904, nat_lit 4398046773256, nat_lit 1130315133485064, nat_lit 289356276125925384, nat_lit 1125899906843656, nat_lit 288234774198223880, nat_lit 289360691284935688, nat_lit 4398113621000, nat_lit 1130315200332808, nat_lit 288230393331844104, nat_lit 289360674172437512, nat_lit 17247241224, nat_lit 289360674105065484, nat_lit 17179869196, nat_lit 1130298020462604, nat_lit 288230376151973900, nat_lit 289356293238685708, nat_lit 67371020, nat_lit 1125917154082828, nat_lit 288234791445463052, nat_lit 4415226381324, nat_lit 288230376218821644, nat_lit 289356293305533452, nat_lit 1125899907105804, nat_lit 288234774198486028, nat_lit 289360691285197836, nat_lit 4398113883148, nat_lit 1130315200594956, nat_lit 4398046511120, nat_lit 1130315133222928, nat_lit 289356276125663248, nat_lit 289360674105327632, nat_lit 17180131344, nat_lit 1130298020724752, nat_lit 288230393331581968, nat_lit 289360674172175376, nat_lit 17246979088, nat_lit 4415226643472, nat_lit 288230376219083792, nat_lit 289356293305795600, nat_lit 288230376151711764, nat_lit 289356293238423572, nat_lit 67108884, nat_lit 1125917153820692, nat_lit 288234791445200916, nat_lit 4398046773268, nat_lit 1130315133485076, nat_lit 289356276125925396, nat_lit 1125899906843668, nat_lit 288234774198223892, nat_lit 289360691284935700, nat_lit 4398113621012, nat_lit 1130315200332820, nat_lit 288230393331844116, nat_lit 289360674172437524, nat_lit 17247241236, nat_lit 144680345676153354], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 1130315200331776, nat_lit 288234791378354176, nat_lit 289356276125925376, nat_lit 289356293238424576, nat_lit 288234774265332736, nat_lit 1130297953616896, nat_lit 17247241216, nat_lit 289360674105065476, nat_lit 288230393398689796, nat_lit 1125917086973956, nat_lit 4398113882116, nat_lit 4415226381316, nat_lit 1125899973952516, nat_lit 288230376151974916, nat_lit 289360691352306692, nat_lit 16, nat_lit 1130315200331792, nat_lit 288234791378354192, nat_lit 289356276125925392, nat_lit 289356293238424592, nat_lit 288234774265332752, nat_lit 1130297953616912, nat_lit 17247241232, nat_lit 289360674105065492, nat_lit 288230393398689812, nat_lit 1125917086973972, nat_lit 4398113882132, nat_lit 4415226381332, nat_lit 1125899973952532, nat_lit 288230376151974932, nat_lit 289360691352306708, nat_lit 144680345676153346, nat_lit 144680345676153362], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 1130315200331776, nat_lit 288234791378354176, nat_lit 289356276125925376, nat_lit 289356293238424576, nat_lit 288234774265332736, nat_lit 1130297953616896, nat_lit 17247241216, nat_lit 289360674105065476, nat_lit 288230393398689796, nat_lit 1125917086973956, nat_lit 4398113882116, nat_lit 4415226381316, nat_lit 1125899973952516, nat_lit 288230376151974916, nat_lit 289360691352306692, nat_lit 16, nat_lit 1130315200331792, nat_lit 288234791378354192, nat_lit 289356276125925392, nat_lit 289356293238424592, nat_lit 288234774265332752, nat_lit 1130297953616912, nat_lit 17247241232, nat_lit 289360674105065492, nat_lit 288230393398689812, nat_lit 1125917086973972, nat_lit 4398113882132, nat_lit 4415226381332, nat_lit 1125899973952532, nat_lit 288230376151974932, nat_lit 289360691352306708, nat_lit 144680345676153346, nat_lit 144680345676153362], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)])]
def go108_0 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 12, nat_lit 289356293238423568, nat_lit 4398046773268], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_1 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 1130297953353740, nat_lit 1125899973951504, nat_lit 288230376219082772], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_2 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 289356276125663244, nat_lit 288234774198485008, nat_lit 289360674172436500], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_3 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 4415293489164, nat_lit 17180131344, nat_lit 1125917154082836], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_4 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 288230393331843084, nat_lit 1130315133485072, nat_lit 288230393331581972], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_5 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 289360691285196812, nat_lit 289356293305794576, nat_lit 289360691284935700], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_6 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 67371020, nat_lit 4398046512144, nat_lit 67109908], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_7 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 1130298020724748, nat_lit 288230376218821648, nat_lit 1130298020463636], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_8 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 288234774198223884, nat_lit 289360674172175376, nat_lit 289356276058817556], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_9 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 17179870220, nat_lit 1125917153821712, nat_lit 4415226643476], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_10 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 1130315133223948, nat_lit 288234791378355216, nat_lit 288230393398952980], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_11 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 289356293305533452, nat_lit 4398113883152, nat_lit 289360691352306708], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_12 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 1125899907105804, nat_lit 288230376151711764, nat_lit 144680345676153354], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_13 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 288234774265594892, nat_lit 289360674105065492], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_14 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 17247241228, nat_lit 1125917086711828], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def go108_15 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) (([nat_lit 1130315200594956, nat_lit 288234791445200916], []) :: rs108) [nat_lit 289360691352306708] = true := by
  decide +kernel
def st108 : List (List ℕ × List (ℕ × ℕ)) := ([12, 289356293238423568, 4398046773268] ++ [1130297953353740, 1125899973951504, 288230376219082772] ++ [289356276125663244, 288234774198485008, 289360674172436500] ++ [4415293489164, 17180131344, 1125917154082836] ++ [288230393331843084, 1130315133485072, 288230393331581972] ++ [289360691285196812, 289356293305794576, 289360691284935700] ++ [67371020, 4398046512144, 67109908] ++ [1130298020724748, 288230376218821648, 1130298020463636] ++ [288234774198223884, 289360674172175376, 289356276058817556] ++ [17179870220, 1125917153821712, 4415226643476] ++ [1130315133223948, 288234791378355216, 288230393398952980] ++ [289356293305533452, 4398113883152, 289360691352306708] ++ [1125899907105804, 288230376151711764, 144680345676153354] ++ [288234774265594892, 289360674105065492] ++ [17247241228, 1125917086711828] ++ [1130315200594956, 288234791445200916], []) :: rs108
def go108 : go2 (nat_lit 9259542123273814144) (nat_lit 9548902814626120852) (nat_lit 289360691352306708) st108 [nat_lit 289360691352306708] = true := by
  unfold st108
  simp only [go2_split, go108_0, go108_1, go108_2, go108_3, go108_4, go108_5, go108_6, go108_7, go108_8, go108_9, go108_10, go108_11, go108_12, go108_13, go108_14, go108_15, and_self]
def LA108 : List ℕ := [nat_lit 0, nat_lit 1130315200331776, nat_lit 288234791378354176, nat_lit 289356276125925376, nat_lit 289356293238424576, nat_lit 288234774265332736, nat_lit 1130297953616896, nat_lit 17247241216, nat_lit 289360674105065476, nat_lit 288230393398689796, nat_lit 1125917086973956, nat_lit 4398113882116, nat_lit 4415226381316, nat_lit 1125899973952516, nat_lit 288230376151974916, nat_lit 289360691352306692, nat_lit 16, nat_lit 1130315200331792, nat_lit 288234791378354192, nat_lit 289356276125925392, nat_lit 289356293238424592, nat_lit 288234774265332752, nat_lit 1130297953616912, nat_lit 17247241232, nat_lit 289360674105065492, nat_lit 288230393398689812, nat_lit 1125917086973972, nat_lit 4398113882132, nat_lit 4415226381332, nat_lit 1125899973952532, nat_lit 288230376151974932, nat_lit 289360691352306708, nat_lit 144680345676153346, nat_lit 144680345676153362]
def LB108 : Fin 5 → List ℕ := ![[nat_lit 0, nat_lit 1130297953353728, nat_lit 289356276125663232, nat_lit 4415293489152, nat_lit 288230393331843072, nat_lit 289360691285196800, nat_lit 67371008, nat_lit 1130298020724736, nat_lit 288234774198223872, nat_lit 17179870208, nat_lit 1130315133223936, nat_lit 289356293305533440, nat_lit 1125899907105792, nat_lit 288234774265594880, nat_lit 17247241216, nat_lit 1130315200594944, nat_lit 289356293238423556, nat_lit 1125899973951492, nat_lit 288234774198484996, nat_lit 17180131332, nat_lit 1130315133485060, nat_lit 289356293305794564, nat_lit 4398046512132, nat_lit 288230376218821636, nat_lit 289360674172175364, nat_lit 1125917153821700, nat_lit 288234791378355204, nat_lit 4398113883140, nat_lit 288230376151711752, nat_lit 289360674105065480, nat_lit 1125917086711816, nat_lit 288234791445200904, nat_lit 4398046773256, nat_lit 288230376219082760, nat_lit 289360674172436488, nat_lit 1125917154082824, nat_lit 288230393331581960, nat_lit 289360691284935688, nat_lit 67109896, nat_lit 1130298020463624, nat_lit 289356276058817544, nat_lit 4415226643464, nat_lit 288230393398952968, nat_lit 289360691352306696, nat_lit 12, nat_lit 1130297953353740, nat_lit 289356276125663244, nat_lit 4415293489164, nat_lit 288230393331843084, nat_lit 289360691285196812, nat_lit 67371020, nat_lit 1130298020724748, nat_lit 288234774198223884, nat_lit 17179870220, nat_lit 1130315133223948, nat_lit 289356293305533452, nat_lit 1125899907105804, nat_lit 288234774265594892, nat_lit 17247241228, nat_lit 1130315200594956, nat_lit 289356293238423568, nat_lit 1125899973951504, nat_lit 288234774198485008, nat_lit 17180131344, nat_lit 1130315133485072, nat_lit 289356293305794576, nat_lit 4398046512144, nat_lit 288230376218821648, nat_lit 289360674172175376, nat_lit 1125917153821712, nat_lit 288234791378355216, nat_lit 4398113883152, nat_lit 288230376151711764, nat_lit 289360674105065492, nat_lit 1125917086711828, nat_lit 288234791445200916, nat_lit 4398046773268, nat_lit 288230376219082772, nat_lit 289360674172436500, nat_lit 1125917154082836, nat_lit 288230393331581972, nat_lit 289360691284935700, nat_lit 67109908, nat_lit 1130298020463636, nat_lit 289356276058817556, nat_lit 4415226643476, nat_lit 288230393398952980, nat_lit 289360691352306708, nat_lit 144680345676153354],
  [nat_lit 1130297953353728, nat_lit 289356293238423552, nat_lit 4398113619968, nat_lit 288230393398689792, nat_lit 288234774198484992, nat_lit 1130315133485056, nat_lit 1125899974213632, nat_lit 4415293751296, nat_lit 1125899906843648, nat_lit 4415226381312, nat_lit 67109888, nat_lit 289360674172175360, nat_lit 288230376151974912, nat_lit 1125917086974976, nat_lit 17247241216, nat_lit 289360691352306688, nat_lit 288230376151711748, nat_lit 1125917086711812, nat_lit 17246978052, nat_lit 289360691352043524, nat_lit 4398046773252, nat_lit 288230393331843076, nat_lit 1130298020463620, nat_lit 289356293305533444, nat_lit 263172, nat_lit 289360674105328644, nat_lit 288234774265594884, nat_lit 1130315200594948, nat_lit 8, nat_lit 289360674105065480, nat_lit 288234774265331720, nat_lit 1130315200331784, nat_lit 17180131336, nat_lit 289360691285196808, nat_lit 289356276125925384, nat_lit 288234791445463048, nat_lit 289356276058555400, nat_lit 288234791378093064, nat_lit 288230376218821640, nat_lit 1125917153821704, nat_lit 1130297953616904, nat_lit 289356293238686728, nat_lit 4398113883144, nat_lit 288230393398952968, nat_lit 1130297953353740, nat_lit 289356293238423564, nat_lit 4398113619980, nat_lit 288230393398689804, nat_lit 288234774198485004, nat_lit 1130315133485068, nat_lit 1125899974213644, nat_lit 4415293751308, nat_lit 1125899906843660, nat_lit 4415226381324, nat_lit 67109900, nat_lit 289360674172175372, nat_lit 288230376151974924, nat_lit 1125917086974988, nat_lit 17247241228, nat_lit 289360691352306700, nat_lit 288230376151711760, nat_lit 1125917086711824, nat_lit 17246978064, nat_lit 289360691352043536, nat_lit 4398046773264, nat_lit 288230393331843088, nat_lit 1130298020463632, nat_lit 289356293305533456, nat_lit 263184, nat_lit 289360674105328656, nat_lit 288234774265594896, nat_lit 1130315200594960, nat_lit 20, nat_lit 289360674105065492, nat_lit 288234774265331732, nat_lit 1130315200331796, nat_lit 17180131348, nat_lit 289360691285196820, nat_lit 289356276125925396, nat_lit 288234791445463060, nat_lit 289356276058555412, nat_lit 288234791378093076, nat_lit 288230376218821652, nat_lit 1125917153821716, nat_lit 1130297953616916, nat_lit 289356293238686740, nat_lit 4398113883156, nat_lit 288230393398952980, nat_lit 144680345676153354],
  [nat_lit 289360674105065472, nat_lit 17179869184, nat_lit 1130298020462592, nat_lit 288230376151973888, nat_lit 289356293238685696, nat_lit 67371008, nat_lit 1125917154082816, nat_lit 288234791445463040, nat_lit 4415226381312, nat_lit 288230376218821632, nat_lit 289356293305533440, nat_lit 1125899907105792, nat_lit 288234774198486016, nat_lit 289360691285197824, nat_lit 4398113883136, nat_lit 1130315200594944, nat_lit 4398046511108, nat_lit 1130315133222916, nat_lit 289356276125663236, nat_lit 289360674105327620, nat_lit 17180131332, nat_lit 1130298020724740, nat_lit 288230393331581956, nat_lit 289360674172175364, nat_lit 17246979076, nat_lit 4415226643460, nat_lit 288230376219083780, nat_lit 289356293305795588, nat_lit 288230376151711752, nat_lit 289356293238423560, nat_lit 67108872, nat_lit 1125917153820680, nat_lit 288234791445200904, nat_lit 4398046773256, nat_lit 1130315133485064, nat_lit 289356276125925384, nat_lit 1125899906843656, nat_lit 288234774198223880, nat_lit 289360691284935688, nat_lit 4398113621000, nat_lit 1130315200332808, nat_lit 288230393331844104, nat_lit 289360674172437512, nat_lit 17247241224, nat_lit 289360674105065484, nat_lit 17179869196, nat_lit 1130298020462604, nat_lit 288230376151973900, nat_lit 289356293238685708, nat_lit 67371020, nat_lit 1125917154082828, nat_lit 288234791445463052, nat_lit 4415226381324, nat_lit 288230376218821644, nat_lit 289356293305533452, nat_lit 1125899907105804, nat_lit 288234774198486028, nat_lit 289360691285197836, nat_lit 4398113883148, nat_lit 1130315200594956, nat_lit 4398046511120, nat_lit 1130315133222928, nat_lit 289356276125663248, nat_lit 289360674105327632, nat_lit 17180131344, nat_lit 1130298020724752, nat_lit 288230393331581968, nat_lit 289360674172175376, nat_lit 17246979088, nat_lit 4415226643472, nat_lit 288230376219083792, nat_lit 289356293305795600, nat_lit 288230376151711764, nat_lit 289356293238423572, nat_lit 67108884, nat_lit 1125917153820692, nat_lit 288234791445200916, nat_lit 4398046773268, nat_lit 1130315133485076, nat_lit 289356276125925396, nat_lit 1125899906843668, nat_lit 288234774198223892, nat_lit 289360691284935700, nat_lit 4398113621012, nat_lit 1130315200332820, nat_lit 288230393331844116, nat_lit 289360674172437524, nat_lit 17247241236, nat_lit 144680345676153354],
  [nat_lit 289360674105065472, nat_lit 17179869184, nat_lit 1130298020462592, nat_lit 288230376151973888, nat_lit 289356293238685696, nat_lit 67371008, nat_lit 1125917154082816, nat_lit 288234791445463040, nat_lit 4415226381312, nat_lit 288230376218821632, nat_lit 289356293305533440, nat_lit 1125899907105792, nat_lit 288234774198486016, nat_lit 289360691285197824, nat_lit 4398113883136, nat_lit 1130315200594944, nat_lit 4398046511108, nat_lit 1130315133222916, nat_lit 289356276125663236, nat_lit 289360674105327620, nat_lit 17180131332, nat_lit 1130298020724740, nat_lit 288230393331581956, nat_lit 289360674172175364, nat_lit 17246979076, nat_lit 4415226643460, nat_lit 288230376219083780, nat_lit 289356293305795588, nat_lit 288230376151711752, nat_lit 289356293238423560, nat_lit 67108872, nat_lit 1125917153820680, nat_lit 288234791445200904, nat_lit 4398046773256, nat_lit 1130315133485064, nat_lit 289356276125925384, nat_lit 1125899906843656, nat_lit 288234774198223880, nat_lit 289360691284935688, nat_lit 4398113621000, nat_lit 1130315200332808, nat_lit 288230393331844104, nat_lit 289360674172437512, nat_lit 17247241224, nat_lit 289360674105065484, nat_lit 17179869196, nat_lit 1130298020462604, nat_lit 288230376151973900, nat_lit 289356293238685708, nat_lit 67371020, nat_lit 1125917154082828, nat_lit 288234791445463052, nat_lit 4415226381324, nat_lit 288230376218821644, nat_lit 289356293305533452, nat_lit 1125899907105804, nat_lit 288234774198486028, nat_lit 289360691285197836, nat_lit 4398113883148, nat_lit 1130315200594956, nat_lit 4398046511120, nat_lit 1130315133222928, nat_lit 289356276125663248, nat_lit 289360674105327632, nat_lit 17180131344, nat_lit 1130298020724752, nat_lit 288230393331581968, nat_lit 289360674172175376, nat_lit 17246979088, nat_lit 4415226643472, nat_lit 288230376219083792, nat_lit 289356293305795600, nat_lit 288230376151711764, nat_lit 289356293238423572, nat_lit 67108884, nat_lit 1125917153820692, nat_lit 288234791445200916, nat_lit 4398046773268, nat_lit 1130315133485076, nat_lit 289356276125925396, nat_lit 1125899906843668, nat_lit 288234774198223892, nat_lit 289360691284935700, nat_lit 4398113621012, nat_lit 1130315200332820, nat_lit 288230393331844116, nat_lit 289360674172437524, nat_lit 17247241236, nat_lit 144680345676153354],
  [nat_lit 289360674105065472, nat_lit 17179869184, nat_lit 1130298020462592, nat_lit 288230376151973888, nat_lit 289356293238685696, nat_lit 67371008, nat_lit 1125917154082816, nat_lit 288234791445463040, nat_lit 4415226381312, nat_lit 288230376218821632, nat_lit 289356293305533440, nat_lit 1125899907105792, nat_lit 288234774198486016, nat_lit 289360691285197824, nat_lit 4398113883136, nat_lit 1130315200594944, nat_lit 4398046511108, nat_lit 1130315133222916, nat_lit 289356276125663236, nat_lit 289360674105327620, nat_lit 17180131332, nat_lit 1130298020724740, nat_lit 288230393331581956, nat_lit 289360674172175364, nat_lit 17246979076, nat_lit 4415226643460, nat_lit 288230376219083780, nat_lit 289356293305795588, nat_lit 288230376151711752, nat_lit 289356293238423560, nat_lit 67108872, nat_lit 1125917153820680, nat_lit 288234791445200904, nat_lit 4398046773256, nat_lit 1130315133485064, nat_lit 289356276125925384, nat_lit 1125899906843656, nat_lit 288234774198223880, nat_lit 289360691284935688, nat_lit 4398113621000, nat_lit 1130315200332808, nat_lit 288230393331844104, nat_lit 289360674172437512, nat_lit 17247241224, nat_lit 289360674105065484, nat_lit 17179869196, nat_lit 1130298020462604, nat_lit 288230376151973900, nat_lit 289356293238685708, nat_lit 67371020, nat_lit 1125917154082828, nat_lit 288234791445463052, nat_lit 4415226381324, nat_lit 288230376218821644, nat_lit 289356293305533452, nat_lit 1125899907105804, nat_lit 288234774198486028, nat_lit 289360691285197836, nat_lit 4398113883148, nat_lit 1130315200594956, nat_lit 4398046511120, nat_lit 1130315133222928, nat_lit 289356276125663248, nat_lit 289360674105327632, nat_lit 17180131344, nat_lit 1130298020724752, nat_lit 288230393331581968, nat_lit 289360674172175376, nat_lit 17246979088, nat_lit 4415226643472, nat_lit 288230376219083792, nat_lit 289356293305795600, nat_lit 288230376151711764, nat_lit 289356293238423572, nat_lit 67108884, nat_lit 1125917153820692, nat_lit 288234791445200916, nat_lit 4398046773268, nat_lit 1130315133485076, nat_lit 289356276125925396, nat_lit 1125899906843668, nat_lit 288234774198223892, nat_lit 289360691284935700, nat_lit 4398113621012, nat_lit 1130315200332820, nat_lit 288230393331844116, nat_lit 289360674172437524, nat_lit 17247241236, nat_lit 144680345676153354]]
def ls108_9 : al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tA z108 T108 w) (LA108.contains (pl w))) = true := by
  decide +kernel
def ls108_0 : al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tB z108 T108 (p108 0) (s108 0) w) ((LB108 0).contains (pl w))) = true := by
  decide +kernel
def ls108_1 : al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tB z108 T108 (p108 1) (s108 1) w) ((LB108 1).contains (pl w))) = true := by
  decide +kernel
def ls108_2 : al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tB z108 T108 (p108 2) (s108 2) w) ((LB108 2).contains (pl w))) = true := by
  decide +kernel
def ls108 : al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tA z108 T108 w) (LA108.contains (pl w))) = true ∧
    ∀ i ∈ ([0, 1, 2] : List (Fin 5)), al (([0, 2] : List ℕ).flatMap fun r => cands r z108 T108) (fun w => oi (tB z108 T108 (p108 i) (s108 i) w) ((LB108 i).contains (pl w))) = true :=
  ⟨ls108_9, List.forall_mem_cons.2 ⟨ls108_0, List.forall_mem_cons.2 ⟨ls108_1, List.forall_mem_cons.2 ⟨ls108_2, List.forall_mem_nil _⟩⟩⟩⟩
def gd108 : gd (z108 7) [0, 1, 2] LA108 LB108 [1, 3, 2, 5, 4, 6, 7] st108 [0] = true := by
  decide +kernel
theorem mem108 (V : ℕ → Fin 8 → ℤ) (hV : VS V (fun i => p108 i) s108) (h0 : ∀ p, V 0 p = z108 p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k 7) :
    Good2 (fun m => pk (rr V z108 m) T108) [1, 3, 2, 5, 4, 6, 7] st108 [0] := by
  have bd : ∀ m p, |V m p| ≤ z108 p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, h0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  refine gd_sound z108 [0, 1, 2, 3, 4, 5, 6] 7 (by decide +kernel) (fun i => p108 i) s108 [0, 2] [0, 1, 2] LA108 LB108 ls108 _ _ _ _ (fun m hm => ?_) gd108
  have h32 : m < 32 ∧ m ≠ 0 := by revert m; decide
  refine ⟨tt_true V _ _ hV z108 _ 7 bd hs (fun g hg => ?_) m h32.1 h32.2, ?_⟩
  · have z0 : ∀ p, z108 p = 0 → g p = 0 := hg
    rw [Fin.sum_univ_eight]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · obtain ⟨r, hr, h4⟩ := hV.m4 m h32.1 h32.2
    have zm : ∀ p, z108 p % 4 = 2 := by decide +kernel
    refine ⟨(r.toNat + 2) % 4, ?_, fun p => ?_⟩
    · rcases hr with rfl | rfl
      all_goals decide
    · have b1 := abs_le.1 (bd m p); have b2 := h4 p; have b3 := zm p
      unfold rr
      rcases hr with rfl | rfl <;> constructor <;> omega
theorem kill108 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : U ∅ ≠ ![2, 2, 2, 2, 2, 2, 2, 10] := by
  intro h
  refine close U hU p108 s108 z108 (by decide +kernel) T108 7 st108 [1, 3, 2, 5, 4, 6, 7] go108 mem108 ?_
  rw [h]; decide +kernel

/-! type 124 -/

def z124 : Fin 8 → ℕ := ![0, 4, 0, 4, 0, 4, 0, 12]
def T124 : List (Fin 8) := [7, 1, 3, 5]
noncomputable def p124 : Fin 5 → Equiv.Perm (Fin 8) := ![mkp ![2, 7, 0, 5, 3, 1, 4, 6] (by decide +kernel),
  mkp ![6, 1, 2, 3, 4, 7, 5, 0] (by decide +kernel),
  mkp ![7, 1, 5, 4, 0, 6, 2, 3] (by decide +kernel),
  mkp ![2, 7, 6, 3, 0, 5, 4, 1] (by decide +kernel),
  mkp ![2, 7, 6, 3, 0, 5, 4, 1] (by decide +kernel)]
def s124 : Fin 5 → Fin 8 → Bool := ![![false, true, false, false, true, false, true, true],
  ![false, false, true, true, false, true, false, false],
  ![false, true, true, true, true, false, false, false],
  ![false, false, true, true, false, true, true, false],
  ![false, false, true, true, false, true, true, false]]
def rs124 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], []),
  ([nat_lit 134742016, nat_lit 67372032, nat_lit 2048, nat_lit 262148, nat_lit 134218756, nat_lit 67635204, nat_lit 67108872, nat_lit 525320, nat_lit 134481928, nat_lit 134742028, nat_lit 67372044, nat_lit 2060, nat_lit 262160, nat_lit 134218768, nat_lit 67635216, nat_lit 67108884, nat_lit 525332, nat_lit 134481940, nat_lit 134742040, nat_lit 67372056, nat_lit 2072], [(nat_lit 0, nat_lit 1)]),
  ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], []),
  ([nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 134217732, nat_lit 67109892, nat_lit 2052, nat_lit 134742024, nat_lit 67634184, nat_lit 526344, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 134217744, nat_lit 67109904, nat_lit 2064, nat_lit 134742036, nat_lit 67634196, nat_lit 526356, nat_lit 134479896, nat_lit 67372056, nat_lit 264216], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]),
  ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], []),
  ([nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 4, nat_lit 134218756, nat_lit 67110916, nat_lit 67633160, nat_lit 525320, nat_lit 134744072, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 16, nat_lit 134218768, nat_lit 67110928, nat_lit 67633172, nat_lit 525332, nat_lit 134744084, nat_lit 134479896, nat_lit 67372056, nat_lit 264216], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)])]
def st124 : List (List ℕ × List (ℕ × ℕ)) := ([nat_lit 67633164, nat_lit 67372044, nat_lit 67110924, nat_lit 524304, nat_lit 263184, nat_lit 2064, nat_lit 134742036, nat_lit 134480916, nat_lit 134219796, nat_lit 67633176, nat_lit 67372056, nat_lit 67110936], []) :: rs124
def cl124 : List (ℕ × ℕ) := [(nat_lit 1, nat_lit 12), (nat_lit 256, nat_lit 4), (nat_lit 65536, nat_lit 4), (nat_lit 16777216, nat_lit 4)]
def rt124 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 134217732, nat_lit 67109892, nat_lit 2052, nat_lit 134742024, nat_lit 67634184, nat_lit 526344, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 134217744, nat_lit 67109904, nat_lit 2064, nat_lit 134742036, nat_lit 67634196, nat_lit 526356, nat_lit 134479896, nat_lit 67372056, nat_lit 264216], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]),
  ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], []),
  ([nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 4, nat_lit 134218756, nat_lit 67110916, nat_lit 67633160, nat_lit 525320, nat_lit 134744072, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 16, nat_lit 134218768, nat_lit 67110928, nat_lit 67633172, nat_lit 525332, nat_lit 134744084, nat_lit 134479896, nat_lit 67372056, nat_lit 264216], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)])]
def pq124_0 : List (ℕ × ℕ) := []
def pq124_1 : List (ℕ × ℕ) := []
def pq124_2 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 1)]
def pq124_3 : List (ℕ × ℕ) := []
def sl124_0 : List ℕ × List (ℕ × ℕ) := ([nat_lit 67633164, nat_lit 67372044, nat_lit 67110924, nat_lit 524304, nat_lit 263184, nat_lit 2064, nat_lit 134742036, nat_lit 134480916, nat_lit 134219796, nat_lit 67633176, nat_lit 67372056, nat_lit 67110936], pq124_0)
def sl124_1 : List ℕ × List (ℕ × ℕ) := ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], pq124_1)
def sl124_2 : List ℕ × List (ℕ × ℕ) := ([nat_lit 134742016, nat_lit 67372032, nat_lit 2048, nat_lit 262148, nat_lit 134218756, nat_lit 67635204, nat_lit 67108872, nat_lit 525320, nat_lit 134481928, nat_lit 134742028, nat_lit 67372044, nat_lit 2060, nat_lit 262160, nat_lit 134218768, nat_lit 67635216, nat_lit 67108884, nat_lit 525332, nat_lit 134481940, nat_lit 134742040, nat_lit 67372056, nat_lit 2072], pq124_2)
def sl124_3 : List ℕ × List (ℕ × ℕ) := ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], pq124_3)
def go124_0 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67633164], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_1 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 16], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_2 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 134742032], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_3 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 134219792], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_4 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 526352], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_5 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134742016], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_6 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372032], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_7 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 2048], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_8 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 262148], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_9 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134218756], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_10 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67635204], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_11 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67108872], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_12 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 525320], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_13 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134481928], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_14 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134742028], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_15 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 16], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_16 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 134742032], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_17 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 134219792], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_18 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 526352], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_19 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 67372052], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_20 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 134217752], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_21 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 524312], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_22 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 2072], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_23 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 134744088], pq124_3) :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
theorem gp124_24 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372044], pq124_2) :: ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], pq124_3) :: rt124) [nat_lit 134744088] = true :=
  go3_at _ _ _ _ _ _ (rt124) [([nat_lit 67372044], pq124_0), ([nat_lit 67372052], pq124_1), ([nat_lit 67372044], pq124_2)] _ (List.forall_mem_cons.2 ⟨go124_15, List.forall_mem_cons.2 ⟨go124_16, List.forall_mem_cons.2 ⟨go124_17, List.forall_mem_cons.2 ⟨go124_18, List.forall_mem_cons.2 ⟨go124_19, List.forall_mem_cons.2 ⟨go124_20, List.forall_mem_cons.2 ⟨go124_21, List.forall_mem_cons.2 ⟨go124_22, List.forall_mem_cons.2 ⟨go124_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go124_25 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 2060], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_26 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 262160], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_27 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134218768], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_28 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67635216], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_29 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67108884], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_30 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 525332], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_31 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134481940], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_32 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134742040], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_33 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 67372056], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_34 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 2072], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
theorem gp124_35 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 67372052], pq124_1) :: ([nat_lit 134742016, nat_lit 67372032, nat_lit 2048, nat_lit 262148, nat_lit 134218756, nat_lit 67635204, nat_lit 67108872, nat_lit 525320, nat_lit 134481928, nat_lit 134742028, nat_lit 67372044, nat_lit 2060, nat_lit 262160, nat_lit 134218768, nat_lit 67635216, nat_lit 67108884, nat_lit 525332, nat_lit 134481940, nat_lit 134742040, nat_lit 67372056, nat_lit 2072], pq124_2) :: sl124_3 :: rt124) [nat_lit 134744088] = true :=
  go3_at _ _ _ _ _ _ (sl124_3 :: rt124) [([nat_lit 67372044], pq124_0), ([nat_lit 67372052], pq124_1)] _ (List.forall_mem_cons.2 ⟨go124_5, List.forall_mem_cons.2 ⟨go124_6, List.forall_mem_cons.2 ⟨go124_7, List.forall_mem_cons.2 ⟨go124_8, List.forall_mem_cons.2 ⟨go124_9, List.forall_mem_cons.2 ⟨go124_10, List.forall_mem_cons.2 ⟨go124_11, List.forall_mem_cons.2 ⟨go124_12, List.forall_mem_cons.2 ⟨go124_13, List.forall_mem_cons.2 ⟨go124_14, List.forall_mem_cons.2 ⟨gp124_24, List.forall_mem_cons.2 ⟨go124_25, List.forall_mem_cons.2 ⟨go124_26, List.forall_mem_cons.2 ⟨go124_27, List.forall_mem_cons.2 ⟨go124_28, List.forall_mem_cons.2 ⟨go124_29, List.forall_mem_cons.2 ⟨go124_30, List.forall_mem_cons.2 ⟨go124_31, List.forall_mem_cons.2 ⟨go124_32, List.forall_mem_cons.2 ⟨go124_33, List.forall_mem_cons.2 ⟨go124_34, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go124_36 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 134217752], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_37 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 524312], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_38 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 2072], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_39 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 134744088], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
theorem gp124_40 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372044], pq124_0) :: ([nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088], pq124_1) :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true :=
  go3_at _ _ _ _ _ _ (sl124_2 :: sl124_3 :: rt124) [([nat_lit 67372044], pq124_0)] _ (List.forall_mem_cons.2 ⟨go124_1, List.forall_mem_cons.2 ⟨go124_2, List.forall_mem_cons.2 ⟨go124_3, List.forall_mem_cons.2 ⟨go124_4, List.forall_mem_cons.2 ⟨gp124_35, List.forall_mem_cons.2 ⟨go124_36, List.forall_mem_cons.2 ⟨go124_37, List.forall_mem_cons.2 ⟨go124_38, List.forall_mem_cons.2 ⟨go124_39, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go124_41 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67110924], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_42 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 524304], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_43 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 263184], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_44 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 2064], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_45 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 134742036], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_46 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 134480916], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_47 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 134219796], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_48 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67633176], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_49 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67372056], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
def go124_50 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67110936], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true := by
  decide +kernel
theorem gp124_51 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 (([nat_lit 67633164, nat_lit 67372044, nat_lit 67110924, nat_lit 524304, nat_lit 263184, nat_lit 2064, nat_lit 134742036, nat_lit 134480916, nat_lit 134219796, nat_lit 67633176, nat_lit 67372056, nat_lit 67110936], pq124_0) :: sl124_1 :: sl124_2 :: sl124_3 :: rt124) [nat_lit 134744088] = true :=
  go3_at _ _ _ _ _ _ (sl124_1 :: sl124_2 :: sl124_3 :: rt124) [] _ (List.forall_mem_cons.2 ⟨go124_0, List.forall_mem_cons.2 ⟨gp124_40, List.forall_mem_cons.2 ⟨go124_41, List.forall_mem_cons.2 ⟨go124_42, List.forall_mem_cons.2 ⟨go124_43, List.forall_mem_cons.2 ⟨go124_44, List.forall_mem_cons.2 ⟨go124_45, List.forall_mem_cons.2 ⟨go124_46, List.forall_mem_cons.2 ⟨go124_47, List.forall_mem_cons.2 ⟨go124_48, List.forall_mem_cons.2 ⟨go124_49, List.forall_mem_cons.2 ⟨go124_50, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
def go124 : go3 (nat_lit 2155905152) (nat_lit 2290649240) (nat_lit 134744088) cl124 st124 [nat_lit 134744088] = true := gp124_51
theorem hc124 : ∀ c ∈ cl124, ∃ p, z124 p = c.2 ∧ ∀ u : Fin 8 → ℕ, (∀ p, u p ≤ 32) → pk u T124 / c.1 % 256 = u p := by
  intro c hc
  simp only [cl124, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨7, rfl, fun u h => ?_⟩
    have h7 := h 7; have h1 := h 1; have h3 := h 3; have h5 := h 5
    simp only [pk, T124, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨1, rfl, fun u h => ?_⟩
    have h7 := h 7; have h1 := h 1; have h3 := h 3; have h5 := h 5
    simp only [pk, T124, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨3, rfl, fun u h => ?_⟩
    have h7 := h 7; have h1 := h 1; have h3 := h 3; have h5 := h 5
    simp only [pk, T124, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨5, rfl, fun u h => ?_⟩
    have h7 := h 7; have h1 := h 1; have h3 := h 3; have h5 := h 5
    simp only [pk, T124, List.foldr_cons, List.foldr_nil]
    omega
def LA124 : List ℕ := [nat_lit 0, nat_lit 134742016, nat_lit 134219776, nat_lit 526336, nat_lit 67372036, nat_lit 134217736, nat_lit 524296, nat_lit 2056, nat_lit 134744072, nat_lit 16, nat_lit 134742032, nat_lit 134219792, nat_lit 526352, nat_lit 67372052, nat_lit 134217752, nat_lit 524312, nat_lit 2072, nat_lit 134744088]
def LB124 : Fin 5 → List ℕ := ![[nat_lit 67633152, nat_lit 67372032, nat_lit 67110912, nat_lit 524292, nat_lit 263172, nat_lit 2052, nat_lit 134742024, nat_lit 134480904, nat_lit 134219784, nat_lit 67633164, nat_lit 67372044, nat_lit 67110924, nat_lit 524304, nat_lit 263184, nat_lit 2064, nat_lit 134742036, nat_lit 134480916, nat_lit 134219796, nat_lit 67633176, nat_lit 67372056, nat_lit 67110936],
  [nat_lit 134742016, nat_lit 67372032, nat_lit 2048, nat_lit 262148, nat_lit 134218756, nat_lit 67635204, nat_lit 67108872, nat_lit 525320, nat_lit 134481928, nat_lit 134742028, nat_lit 67372044, nat_lit 2060, nat_lit 262160, nat_lit 134218768, nat_lit 67635216, nat_lit 67108884, nat_lit 525332, nat_lit 134481940, nat_lit 134742040, nat_lit 67372056, nat_lit 2072],
  [nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 134217732, nat_lit 67109892, nat_lit 2052, nat_lit 134742024, nat_lit 67634184, nat_lit 526344, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 134217744, nat_lit 67109904, nat_lit 2064, nat_lit 134742036, nat_lit 67634196, nat_lit 526356, nat_lit 134479896, nat_lit 67372056, nat_lit 264216],
  [nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 4, nat_lit 134218756, nat_lit 67110916, nat_lit 67633160, nat_lit 525320, nat_lit 134744072, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 16, nat_lit 134218768, nat_lit 67110928, nat_lit 67633172, nat_lit 525332, nat_lit 134744084, nat_lit 134479896, nat_lit 67372056, nat_lit 264216],
  [nat_lit 134479872, nat_lit 67372032, nat_lit 264192, nat_lit 4, nat_lit 134218756, nat_lit 67110916, nat_lit 67633160, nat_lit 525320, nat_lit 134744072, nat_lit 134479884, nat_lit 67372044, nat_lit 264204, nat_lit 16, nat_lit 134218768, nat_lit 67110928, nat_lit 67633172, nat_lit 525332, nat_lit 134744084, nat_lit 134479896, nat_lit 67372056, nat_lit 264216]]
def ls124_9 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tA z124 T124 w) (LA124.contains (pl w))) = true := by
  decide +kernel
def ls124_0 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tB z124 T124 (p124 0) (s124 0) w) ((LB124 0).contains (pl w))) = true := by
  decide +kernel
def ls124_1 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tB z124 T124 (p124 1) (s124 1) w) ((LB124 1).contains (pl w))) = true := by
  decide +kernel
def ls124_2 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tB z124 T124 (p124 2) (s124 2) w) ((LB124 2).contains (pl w))) = true := by
  decide +kernel
def ls124_3 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tB z124 T124 (p124 3) (s124 3) w) ((LB124 3).contains (pl w))) = true := by
  decide +kernel
def ls124 : al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tA z124 T124 w) (LA124.contains (pl w))) = true ∧
    ∀ i ∈ ([0, 1, 2, 3] : List (Fin 5)), al (([0] : List ℕ).flatMap fun r => cands r z124 T124) (fun w => oi (tB z124 T124 (p124 i) (s124 i) w) ((LB124 i).contains (pl w))) = true :=
  ⟨ls124_9, List.forall_mem_cons.2 ⟨ls124_0, List.forall_mem_cons.2 ⟨ls124_1, List.forall_mem_cons.2 ⟨ls124_2, List.forall_mem_cons.2 ⟨ls124_3, List.forall_mem_nil _⟩⟩⟩⟩⟩
def gd124 : gd (z124 7) [0, 1, 2, 3] LA124 LB124 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st124 [0] = true := by
  decide +kernel
theorem mem124 (V : ℕ → Fin 8 → ℤ) (hV : VS V (fun i => p124 i) s124) (h0 : ∀ p, V 0 p = z124 p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k 7) :
    Good2 (fun m => pk (rr V z124 m) T124) [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] st124 [0] := by
  have bd : ∀ m p, |V m p| ≤ z124 p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, h0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  refine gd_sound z124 [1, 3, 5] 7 (by decide +kernel) (fun i => p124 i) s124 [0] [0, 1, 2, 3] LA124 LB124 ls124 _ _ _ _ (fun m hm => ?_) gd124
  have h32 : m < 32 ∧ m ≠ 0 := by revert m; decide
  refine ⟨tt_true V _ _ hV z124 _ 7 bd hs (fun g hg => ?_) m h32.1 h32.2, ?_⟩
  · have z0 : ∀ p, z124 p = 0 → g p = 0 := hg
    rw [Fin.sum_univ_eight]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0 0 rfl, z0 2 rfl, z0 4 rfl, z0 6 rfl]; ring
  · obtain ⟨r, hr, h4⟩ := hV.m4 m h32.1 h32.2
    have zm : ∀ p, z124 p % 4 = 0 := by decide +kernel
    have := bd m 0; rw [show z124 0 = 0 from rfl] at this; have v0 : V m 0 = 0 := abs_nonpos_iff.1 (by simpa using this)
    refine ⟨(r.toNat + 0) % 4, ?_, fun p => ?_⟩
    · rcases hr with rfl | rfl
      · decide
      · have := h4 0; omega
    · have b1 := abs_le.1 (bd m p); have b2 := h4 p; have b3 := zm p
      unfold rr
      rcases hr with rfl | rfl <;> constructor <;> omega
theorem kill124 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : U ∅ ≠ ![0, 4, 0, 4, 0, 4, 0, 12] := by
  intro h
  refine close3 U hU p124 s124 z124 (by decide +kernel) T124 7 st124 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15] cl124 (hc124) (by decide +kernel) go124 mem124 ?_
  rw [h]; decide +kernel

/-! type 162 -/

def z162 : Fin 8 → ℕ := ![0, 0, 0, 8, 0, 0, 0, 16]
def T162 : List (Fin 8) := [7, 3]
noncomputable def p162 : Fin 5 → Equiv.Perm (Fin 8) := ![mkp ![1, 0, 2, 7, 5, 3, 6, 4] (by decide +kernel),
  mkp ![1, 0, 2, 7, 5, 3, 6, 4] (by decide +kernel),
  mkp ![1, 0, 2, 7, 5, 3, 6, 4] (by decide +kernel),
  mkp ![1, 0, 2, 7, 5, 3, 6, 4] (by decide +kernel),
  mkp ![1, 0, 2, 7, 5, 3, 6, 4] (by decide +kernel)]
def s162 : Fin 5 → Fin 8 → Bool := ![![false, false, true, true, false, true, false, true],
  ![false, false, true, true, false, true, false, true],
  ![false, false, true, true, false, true, false, true],
  ![false, false, true, true, false, true, false, true],
  ![false, false, true, true, false, true, false, true]]
def rs162 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], []),
  ([nat_lit 2052, nat_lit 2064, nat_lit 2076], [(nat_lit 0, nat_lit 1)]),
  ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], []),
  ([nat_lit 2052, nat_lit 2064, nat_lit 2076], [(nat_lit 0, nat_lit 3)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]),
  ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], []),
  ([nat_lit 2052, nat_lit 2064, nat_lit 2076], [(nat_lit 0, nat_lit 7)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)]),
  ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], []),
  ([nat_lit 2052, nat_lit 2064, nat_lit 2076], [(nat_lit 0, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 14), (nat_lit 1, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 17), (nat_lit 1, nat_lit 16), (nat_lit 2, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 12), (nat_lit 1, nat_lit 13), (nat_lit 2, nat_lit 14), (nat_lit 3, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 19), (nat_lit 1, nat_lit 14), (nat_lit 2, nat_lit 13), (nat_lit 3, nat_lit 16), (nat_lit 4, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 19), (nat_lit 1, nat_lit 18), (nat_lit 2, nat_lit 17), (nat_lit 3, nat_lit 16), (nat_lit 4, nat_lit 15), (nat_lit 5, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 21), (nat_lit 1, nat_lit 19), (nat_lit 2, nat_lit 20), (nat_lit 3, nat_lit 17), (nat_lit 4, nat_lit 18), (nat_lit 5, nat_lit 15), (nat_lit 6, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 8), (nat_lit 1, nat_lit 9), (nat_lit 2, nat_lit 10), (nat_lit 3, nat_lit 11), (nat_lit 4, nat_lit 12), (nat_lit 5, nat_lit 13), (nat_lit 6, nat_lit 14), (nat_lit 7, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 23), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 12), (nat_lit 4, nat_lit 11), (nat_lit 5, nat_lit 14), (nat_lit 6, nat_lit 13), (nat_lit 7, nat_lit 16), (nat_lit 8, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 23), (nat_lit 1, nat_lit 22), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 13), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 11), (nat_lit 6, nat_lit 17), (nat_lit 7, nat_lit 16), (nat_lit 8, nat_lit 15), (nat_lit 9, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 25), (nat_lit 1, nat_lit 23), (nat_lit 2, nat_lit 24), (nat_lit 3, nat_lit 14), (nat_lit 4, nat_lit 13), (nat_lit 5, nat_lit 12), (nat_lit 6, nat_lit 11), (nat_lit 7, nat_lit 17), (nat_lit 8, nat_lit 18), (nat_lit 9, nat_lit 15), (nat_lit 10, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 20), (nat_lit 1, nat_lit 21), (nat_lit 2, nat_lit 23), (nat_lit 3, nat_lit 22), (nat_lit 4, nat_lit 16), (nat_lit 5, nat_lit 17), (nat_lit 6, nat_lit 19), (nat_lit 7, nat_lit 18), (nat_lit 8, nat_lit 12), (nat_lit 9, nat_lit 13), (nat_lit 10, nat_lit 15), (nat_lit 11, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 27), (nat_lit 1, nat_lit 22), (nat_lit 2, nat_lit 21), (nat_lit 3, nat_lit 23), (nat_lit 4, nat_lit 24), (nat_lit 5, nat_lit 18), (nat_lit 6, nat_lit 17), (nat_lit 7, nat_lit 19), (nat_lit 8, nat_lit 20), (nat_lit 9, nat_lit 14), (nat_lit 10, nat_lit 13), (nat_lit 11, nat_lit 15), (nat_lit 12, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 27), (nat_lit 1, nat_lit 26), (nat_lit 2, nat_lit 25), (nat_lit 3, nat_lit 24), (nat_lit 4, nat_lit 22), (nat_lit 5, nat_lit 23), (nat_lit 6, nat_lit 21), (nat_lit 7, nat_lit 20), (nat_lit 8, nat_lit 18), (nat_lit 9, nat_lit 19), (nat_lit 10, nat_lit 16), (nat_lit 11, nat_lit 17), (nat_lit 12, nat_lit 15), (nat_lit 13, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 29), (nat_lit 1, nat_lit 27), (nat_lit 2, nat_lit 28), (nat_lit 3, nat_lit 25), (nat_lit 4, nat_lit 26), (nat_lit 5, nat_lit 24), (nat_lit 6, nat_lit 23), (nat_lit 7, nat_lit 21), (nat_lit 8, nat_lit 22), (nat_lit 9, nat_lit 20), (nat_lit 10, nat_lit 19), (nat_lit 11, nat_lit 18), (nat_lit 12, nat_lit 17), (nat_lit 13, nat_lit 15), (nat_lit 14, nat_lit 16)])]
def st162 : List (List ℕ × List (ℕ × ℕ)) := ([nat_lit 2064, nat_lit 2076], []) :: rs162
def cl162 : List (ℕ × ℕ) := [(nat_lit 1, nat_lit 16), (nat_lit 256, nat_lit 8)]
def rt162 : List (List ℕ × List (ℕ × ℕ)) := [
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 13), (nat_lit 1, nat_lit 11), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 9), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 7), (nat_lit 6, nat_lit 8)]),
  ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], []),
  ([nat_lit 2052, nat_lit 2064, nat_lit 2076], [(nat_lit 0, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 14), (nat_lit 1, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 17), (nat_lit 1, nat_lit 16), (nat_lit 2, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 12), (nat_lit 1, nat_lit 13), (nat_lit 2, nat_lit 14), (nat_lit 3, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 19), (nat_lit 1, nat_lit 14), (nat_lit 2, nat_lit 13), (nat_lit 3, nat_lit 16), (nat_lit 4, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 19), (nat_lit 1, nat_lit 18), (nat_lit 2, nat_lit 17), (nat_lit 3, nat_lit 16), (nat_lit 4, nat_lit 15), (nat_lit 5, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 21), (nat_lit 1, nat_lit 19), (nat_lit 2, nat_lit 20), (nat_lit 3, nat_lit 17), (nat_lit 4, nat_lit 18), (nat_lit 5, nat_lit 15), (nat_lit 6, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 8), (nat_lit 1, nat_lit 9), (nat_lit 2, nat_lit 10), (nat_lit 3, nat_lit 11), (nat_lit 4, nat_lit 12), (nat_lit 5, nat_lit 13), (nat_lit 6, nat_lit 14), (nat_lit 7, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 23), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 12), (nat_lit 4, nat_lit 11), (nat_lit 5, nat_lit 14), (nat_lit 6, nat_lit 13), (nat_lit 7, nat_lit 16), (nat_lit 8, nat_lit 15)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 23), (nat_lit 1, nat_lit 22), (nat_lit 2, nat_lit 12), (nat_lit 3, nat_lit 13), (nat_lit 4, nat_lit 10), (nat_lit 5, nat_lit 11), (nat_lit 6, nat_lit 17), (nat_lit 7, nat_lit 16), (nat_lit 8, nat_lit 15), (nat_lit 9, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 25), (nat_lit 1, nat_lit 23), (nat_lit 2, nat_lit 24), (nat_lit 3, nat_lit 14), (nat_lit 4, nat_lit 13), (nat_lit 5, nat_lit 12), (nat_lit 6, nat_lit 11), (nat_lit 7, nat_lit 17), (nat_lit 8, nat_lit 18), (nat_lit 9, nat_lit 15), (nat_lit 10, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 20), (nat_lit 1, nat_lit 21), (nat_lit 2, nat_lit 23), (nat_lit 3, nat_lit 22), (nat_lit 4, nat_lit 16), (nat_lit 5, nat_lit 17), (nat_lit 6, nat_lit 19), (nat_lit 7, nat_lit 18), (nat_lit 8, nat_lit 12), (nat_lit 9, nat_lit 13), (nat_lit 10, nat_lit 15), (nat_lit 11, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 27), (nat_lit 1, nat_lit 22), (nat_lit 2, nat_lit 21), (nat_lit 3, nat_lit 23), (nat_lit 4, nat_lit 24), (nat_lit 5, nat_lit 18), (nat_lit 6, nat_lit 17), (nat_lit 7, nat_lit 19), (nat_lit 8, nat_lit 20), (nat_lit 9, nat_lit 14), (nat_lit 10, nat_lit 13), (nat_lit 11, nat_lit 15), (nat_lit 12, nat_lit 16)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 27), (nat_lit 1, nat_lit 26), (nat_lit 2, nat_lit 25), (nat_lit 3, nat_lit 24), (nat_lit 4, nat_lit 22), (nat_lit 5, nat_lit 23), (nat_lit 6, nat_lit 21), (nat_lit 7, nat_lit 20), (nat_lit 8, nat_lit 18), (nat_lit 9, nat_lit 19), (nat_lit 10, nat_lit 16), (nat_lit 11, nat_lit 17), (nat_lit 12, nat_lit 15), (nat_lit 13, nat_lit 14)]),
  ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], [(nat_lit 0, nat_lit 29), (nat_lit 1, nat_lit 27), (nat_lit 2, nat_lit 28), (nat_lit 3, nat_lit 25), (nat_lit 4, nat_lit 26), (nat_lit 5, nat_lit 24), (nat_lit 6, nat_lit 23), (nat_lit 7, nat_lit 21), (nat_lit 8, nat_lit 22), (nat_lit 9, nat_lit 20), (nat_lit 10, nat_lit 19), (nat_lit 11, nat_lit 18), (nat_lit 12, nat_lit 17), (nat_lit 13, nat_lit 15), (nat_lit 14, nat_lit 16)])]
def pq162_0 : List (ℕ × ℕ) := []
def pq162_1 : List (ℕ × ℕ) := []
def pq162_2 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 1)]
def pq162_3 : List (ℕ × ℕ) := []
def pq162_4 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 3)]
def pq162_5 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 2), (nat_lit 1, nat_lit 3)]
def pq162_6 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 5), (nat_lit 1, nat_lit 4), (nat_lit 2, nat_lit 3)]
def pq162_7 : List (ℕ × ℕ) := []
def pq162_8 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 7)]
def pq162_9 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 6), (nat_lit 1, nat_lit 7)]
def pq162_10 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 9), (nat_lit 1, nat_lit 8), (nat_lit 2, nat_lit 7)]
def pq162_11 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 4), (nat_lit 1, nat_lit 5), (nat_lit 2, nat_lit 6), (nat_lit 3, nat_lit 7)]
def pq162_12 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 6), (nat_lit 2, nat_lit 5), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7)]
def pq162_13 : List (ℕ × ℕ) := [(nat_lit 0, nat_lit 11), (nat_lit 1, nat_lit 10), (nat_lit 2, nat_lit 9), (nat_lit 3, nat_lit 8), (nat_lit 4, nat_lit 7), (nat_lit 5, nat_lit 6)]
def sl162_0 : List ℕ × List (ℕ × ℕ) := ([nat_lit 2064, nat_lit 2076], pq162_0)
def sl162_1 : List ℕ × List (ℕ × ℕ) := ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_1)
def sl162_2 : List ℕ × List (ℕ × ℕ) := ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_2)
def sl162_3 : List ℕ × List (ℕ × ℕ) := ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_3)
def sl162_4 : List ℕ × List (ℕ × ℕ) := ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_4)
def sl162_5 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_5)
def sl162_6 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_6)
def sl162_7 : List ℕ × List (ℕ × ℕ) := ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_7)
def sl162_8 : List ℕ × List (ℕ × ℕ) := ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_8)
def sl162_9 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_9)
def sl162_10 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_10)
def sl162_11 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_11)
def sl162_12 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_12)
def sl162_13 : List ℕ × List (ℕ × ℕ) := ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_13)
def go162_0 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2052], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_1 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_2 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4112], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_3 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_4 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 32], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_5 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_6 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 16], pq162_1), ([nat_lit 2064], pq162_2)] _ (List.forall_mem_cons.2 ⟨go162_1, List.forall_mem_cons.2 ⟨go162_2, List.forall_mem_cons.2 ⟨go162_3, List.forall_mem_cons.2 ⟨go162_4, List.forall_mem_cons.2 ⟨go162_5, List.forall_mem_nil _⟩⟩⟩⟩⟩)
def go162_7 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_8 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16], pq162_1) :: ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 16], pq162_1)] _ (List.forall_mem_cons.2 ⟨go162_0, List.forall_mem_cons.2 ⟨gp162_6, List.forall_mem_cons.2 ⟨go162_7, List.forall_mem_nil _⟩⟩⟩)
def go162_9 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2052], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_10 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_11 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4112], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_12 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_13 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 32], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_14 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_15 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 4112], pq162_1), ([nat_lit 2064], pq162_2)] _ (List.forall_mem_cons.2 ⟨go162_10, List.forall_mem_cons.2 ⟨go162_11, List.forall_mem_cons.2 ⟨go162_12, List.forall_mem_cons.2 ⟨go162_13, List.forall_mem_cons.2 ⟨go162_14, List.forall_mem_nil _⟩⟩⟩⟩⟩)
def go162_16 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_17 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4112], pq162_1) :: ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 4112], pq162_1)] _ (List.forall_mem_cons.2 ⟨go162_9, List.forall_mem_cons.2 ⟨gp162_15, List.forall_mem_cons.2 ⟨go162_16, List.forall_mem_nil _⟩⟩⟩)
def go162_18 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2052], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_19 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_20 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4112], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_21 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2052], pq162_4) :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_22 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 0], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_23 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 4096], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_24 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2056], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_25 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 16], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_26 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 4112], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_27 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 0], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_28 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 4096], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_29 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 2056], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_30 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 16], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_31 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 4112], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_32 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 2072], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_33 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 32], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_34 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 4128], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_35 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 2072], pq162_5) :: ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_6) :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 2072], pq162_1), ([nat_lit 2064], pq162_2), ([nat_lit 2072], pq162_3), ([nat_lit 2064], pq162_4), ([nat_lit 2072], pq162_5)] _ (List.forall_mem_cons.2 ⟨go162_27, List.forall_mem_cons.2 ⟨go162_28, List.forall_mem_cons.2 ⟨go162_29, List.forall_mem_cons.2 ⟨go162_30, List.forall_mem_cons.2 ⟨go162_31, List.forall_mem_cons.2 ⟨go162_32, List.forall_mem_cons.2 ⟨go162_33, List.forall_mem_cons.2 ⟨go162_34, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩)
def go162_36 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 32], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_37 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 4128], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_38 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2064], pq162_4) :: ([nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_5) :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 2072], pq162_1), ([nat_lit 2064], pq162_2), ([nat_lit 2072], pq162_3), ([nat_lit 2064], pq162_4)] _ (List.forall_mem_cons.2 ⟨go162_22, List.forall_mem_cons.2 ⟨go162_23, List.forall_mem_cons.2 ⟨go162_24, List.forall_mem_cons.2 ⟨go162_25, List.forall_mem_cons.2 ⟨go162_26, List.forall_mem_cons.2 ⟨gp162_35, List.forall_mem_cons.2 ⟨go162_36, List.forall_mem_cons.2 ⟨go162_37, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩)
def go162_39 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2076], pq162_4) :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_40 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 2072], pq162_3) :: ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_4) :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 2072], pq162_1), ([nat_lit 2064], pq162_2), ([nat_lit 2072], pq162_3)] _ (List.forall_mem_cons.2 ⟨go162_21, List.forall_mem_cons.2 ⟨gp162_38, List.forall_mem_cons.2 ⟨go162_39, List.forall_mem_nil _⟩⟩⟩)
def go162_41 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 32], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_42 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_43 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2064], pq162_2) :: ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_3) :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 2072], pq162_1), ([nat_lit 2064], pq162_2)] _ (List.forall_mem_cons.2 ⟨go162_19, List.forall_mem_cons.2 ⟨go162_20, List.forall_mem_cons.2 ⟨gp162_40, List.forall_mem_cons.2 ⟨go162_41, List.forall_mem_cons.2 ⟨go162_42, List.forall_mem_nil _⟩⟩⟩⟩⟩)
def go162_44 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_45 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 2072], pq162_1) :: ([nat_lit 2052, nat_lit 2064, nat_lit 2076], pq162_2) :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0), ([nat_lit 2072], pq162_1)] _ (List.forall_mem_cons.2 ⟨go162_18, List.forall_mem_cons.2 ⟨gp162_43, List.forall_mem_cons.2 ⟨go162_44, List.forall_mem_nil _⟩⟩⟩)
def go162_46 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 32], pq162_1) :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
def go162_47 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 4128], pq162_1) :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_48 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064], pq162_0) :: ([nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128], pq162_1) :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [([nat_lit 2064], pq162_0)] _ (List.forall_mem_cons.2 ⟨gp162_8, List.forall_mem_cons.2 ⟨gp162_17, List.forall_mem_cons.2 ⟨gp162_45, List.forall_mem_cons.2 ⟨go162_46, List.forall_mem_cons.2 ⟨go162_47, List.forall_mem_nil _⟩⟩⟩⟩⟩)
def go162_49 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2076], pq162_0) :: sl162_1 :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true := by
  decide +kernel
theorem gp162_50 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 (([nat_lit 2064, nat_lit 2076], pq162_0) :: sl162_1 :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [nat_lit 4128] = true :=
  go3_at _ _ _ _ _ _ (sl162_1 :: sl162_2 :: sl162_3 :: sl162_4 :: sl162_5 :: sl162_6 :: sl162_7 :: sl162_8 :: sl162_9 :: sl162_10 :: sl162_11 :: sl162_12 :: sl162_13 :: rt162) [] _ (List.forall_mem_cons.2 ⟨gp162_48, List.forall_mem_cons.2 ⟨go162_49, List.forall_mem_nil _⟩⟩)
def go162 : go3 (nat_lit 32896) (nat_lit 37024) (nat_lit 4128) cl162 st162 [nat_lit 4128] = true := gp162_50
theorem hc162 : ∀ c ∈ cl162, ∃ p, z162 p = c.2 ∧ ∀ u : Fin 8 → ℕ, (∀ p, u p ≤ 32) → pk u T162 / c.1 % 256 = u p := by
  intro c hc
  simp only [cl162, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨7, rfl, fun u h => ?_⟩
    have h7 := h 7; have h3 := h 3
    simp only [pk, T162, List.foldr_cons, List.foldr_nil]
    omega
  · refine ⟨3, rfl, fun u h => ?_⟩
    have h7 := h 7; have h3 := h 3
    simp only [pk, T162, List.foldr_cons, List.foldr_nil]
    omega
def LA162 : List ℕ := [nat_lit 0, nat_lit 4096, nat_lit 2056, nat_lit 16, nat_lit 4112, nat_lit 2072, nat_lit 32, nat_lit 4128]
def LB162 : Fin 5 → List ℕ := ![[nat_lit 2052, nat_lit 2064, nat_lit 2076],
  [nat_lit 2052, nat_lit 2064, nat_lit 2076],
  [nat_lit 2052, nat_lit 2064, nat_lit 2076],
  [nat_lit 2052, nat_lit 2064, nat_lit 2076],
  [nat_lit 2052, nat_lit 2064, nat_lit 2076]]
def ls162_9 : al (([0] : List ℕ).flatMap fun r => cands r z162 T162) (fun w => oi (tA z162 T162 w) (LA162.contains (pl w))) = true := by
  decide +kernel
def ls162_0 : al (([0] : List ℕ).flatMap fun r => cands r z162 T162) (fun w => oi (tB z162 T162 (p162 0) (s162 0) w) ((LB162 0).contains (pl w))) = true := by
  decide +kernel
def ls162 : al (([0] : List ℕ).flatMap fun r => cands r z162 T162) (fun w => oi (tA z162 T162 w) (LA162.contains (pl w))) = true ∧
    ∀ i ∈ ([0, 1, 2, 3, 4] : List (Fin 5)), al (([0] : List ℕ).flatMap fun r => cands r z162 T162) (fun w => oi (tB z162 T162 (p162 i) (s162 i) w) ((LB162 i).contains (pl w))) = true :=
  ⟨ls162_9, List.forall_mem_cons.2 ⟨ls162_0, List.forall_mem_cons.2 ⟨ls162_0, List.forall_mem_cons.2 ⟨ls162_0, List.forall_mem_cons.2 ⟨ls162_0, List.forall_mem_cons.2 ⟨ls162_0, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
def gd162 : gd (z162 7) [0, 1, 2, 3, 4] LA162 LB162 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] st162 [0] = true := by
  decide +kernel
theorem mem162 (V : ℕ → Fin 8 → ℤ) (hV : VS V (fun i => p162 i) s162) (h0 : ∀ p, V 0 p = z162 p)
    (hs : ∀ k ∈ [17, 9, 5, 3, 1], 0 ≤ V k 7) :
    Good2 (fun m => pk (rr V z162 m) T162) [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] st162 [0] := by
  have bd : ∀ m p, |V m p| ≤ z162 p := by
    intro m p
    have g1 := abs_le.1 (hV.q1 m m p)
    rw [Nat.xor_self, h0] at g1
    exact abs_le.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩
  refine gd_sound z162 [3] 7 (by decide +kernel) (fun i => p162 i) s162 [0] [0, 1, 2, 3, 4] LA162 LB162 ls162 _ _ _ _ (fun m hm => ?_) gd162
  have h32 : m < 32 ∧ m ≠ 0 := by revert m; decide
  refine ⟨tt_true V _ _ hV z162 _ 7 bd hs (fun g hg => ?_) m h32.1 h32.2, ?_⟩
  · have z0 : ∀ p, z162 p = 0 → g p = 0 := hg
    rw [Fin.sum_univ_eight]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0 0 rfl, z0 1 rfl, z0 2 rfl, z0 4 rfl, z0 5 rfl, z0 6 rfl]; ring
  · obtain ⟨r, hr, h4⟩ := hV.m4 m h32.1 h32.2
    have zm : ∀ p, z162 p % 4 = 0 := by decide +kernel
    have := bd m 0; rw [show z162 0 = 0 from rfl] at this; have v0 : V m 0 = 0 := abs_nonpos_iff.1 (by simpa using this)
    refine ⟨(r.toNat + 0) % 4, ?_, fun p => ?_⟩
    · rcases hr with rfl | rfl
      · decide
      · have := h4 0; omega
    · have b1 := abs_le.1 (bd m p); have b2 := h4 p; have b3 := zm p
      unfold rr
      rcases hr with rfl | rfl <;> constructor <;> omega
theorem kill162 (U : Finset J → Fin 8 → ℤ) (hU : Sys U) : U ∅ ≠ ![0, 0, 0, 8, 0, 0, 0, 16] := by
  intro h
  refine close3 U hU p162 s162 z162 (by decide +kernel) T162 7 st162 [1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] cl162 (hc162) (by decide +kernel) go162 mem162 ?_
  rw [h]; decide +kernel

theorem kill (U : Finset J → Fin 8 → ℤ) (hU : Sys U) :
  U ∅ ≠ ![0,0,0,8,0,8,0,8] ∧ U ∅ ≠ ![0,4,0,4,0,4,8,4] ∧ U ∅ ≠ ![0,4,0,4,0,4,0,12] ∧ U ∅ ≠ ![2,2,2,2,2,2,2,10] ∧ U ∅ ≠ ![0,0,0,8,0,0,0,16] :=
  ⟨kill83 U hU, kill85 U hU, kill124 U hU, kill108 U hU, kill162 U hU⟩


end OMA.CE.K2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-355828.lean (via LTS Wiki)

-- === Brouwer.lean ===
/-
Adapted from harfe/fixed-point-theorems-lean4 for Lean 4.33.1.
https://github.com/harfe/fixed-point-theorems-lean4

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the Software), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/


/-!
# Brouwer fixed-point theorem

Kuhn's cubical Sperner lemma gives fixed points for continuous self-maps
of a cube. Homeomorphisms then extend the result to nonempty compact convex
sets in finite-dimensional real normed spaces.
-/

namespace MO355828Proof.Brouwer

/-! ## Kuhn triangulation -/

section KuhnTriangulation

/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 Some Combinatorial Lemmas in Topology
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

/-- The vertices of the cube: functions from coordinates to grid positions.

This is `abbrev` (i.e. reducible) rather than `def` on purpose.  `G` is used purely as a
type synonym, and instance search only unfolds reducible definitions: with a plain `def`,
even the type of an application `v i` for `v : SC.G` cannot be computed during instance
resolution, so `DecidableEq SC.G` and `DecidablePred fun i => v1 i ≠ v2 i` both fail and
silently fall back to `Classical.propDecidable`. -/
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

/-! ### Decidability

The predicates above are `def`s, so instance search does not unfold them, and every one of
them quantifies only over finite types.  Rather than let `Classical.propDecidable` supply
the instances (which is what an unscoped `open Classical` used to do, silently), the genuine
decision procedures are given here; this is what keeps `Finset.card {J | is_face SC I J}`
and friends computable. -/

instance decidableRangeSubset {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I : α → γ) (J : β → γ) : Decidable (Set.range I ⊆ Set.range J) :=
  decidable_of_iff (∀ a, ∃ b, J b = I a) (by simp [Set.range_subset_iff, Set.mem_range])

instance decidableSimplex (m : ℕ) (I : Fin (m+1) → SC.G) : Decidable (simplex SC m I) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableCompleteSimplex (m : ℕ) (I : Fin (m+1) → SC.G) :
    Decidable (complete_simplex SC m I) :=
  have : Decidable (Set.range (fun (i : Fin (m+1)) ↦ SC.RL (I i)) = {j : ℕ | j ≤ m}) :=
    decidable_of_iff ((∀ i, SC.RL (I i) ≤ m) ∧ ∀ c ≤ m, ∃ i, SC.RL (I i) = c) (by
      simp only [Set.ext_iff, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ h.1 i, fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i, rfl⟩, fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableIsFace (I : Fin (n1+1) → SC.G) (J : Fin (SC.n+1) → SC.G) :
    Decidable (@is_face SC n1 I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Set.range I ⊆ Set.range J))

instance decidableIsBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@is_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (∃ J, @is_face SC n1 I J ∧ ∀ J', @is_face SC n1 I J' → J' = J))

instance decidableCompleteBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@complete_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction a
  {
    intro k h1
    omega
  }
  {
    rename_i a ha
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      rcases h13 with h13 | h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    rcases h3 with h3 | h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  assumption
  rcases h1 with h1 | h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  rcases h1 with h1 | h1
  left
  rcases h1 with h2 | h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  rcases h1 with h2 | h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end KuhnTriangulation

/-! ## Cubical Sperner’s lemma -/

section CubicalSperner

section completeness

lemma complete_simplex_iff {SC} m I (hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, (c ≤ m) → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

/-- The cube of one lower dimension obtained by fixing the last coordinate.

Reducible on purpose: `(child_cube SC).n` is definitionally `n1`, but instance search and
unification only unfold reducible definitions, so without this the index `n1` and the
projection `(child_cube SC).n` behave as two different naturals and every statement about
the child cube needs a type ascription to stay well typed. -/
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction k
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    rename_i k hind
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end CubicalSperner

/-! ## Fixed points in a cube -/

section UnitCube

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

-- genuinely noncomputable: the comparisons are on real numbers (`Real.decidableEq`)
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

-- genuinely noncomputable: division of real numbers
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

-- genuinely noncomputable: depends on `rl_point`
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end UnitCube

/-! ## Homeomorphisms of compact convex sets -/

/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

/-! ## Brouwer’s fixed-point theorem -/

/-- Every continuous self-map of a nonempty compact convex set has a fixed point. -/
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

/-- Brouwer's fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f

/-- The fixed-point set of a continuous self-map on a Brouwer domain is nonempty. -/
theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

/-! ## The sphere is not a retract of the ball -/

open Metric

/-- The boundary inclusion of the unit sphere into the closed unit ball. -/
def unitSphereInclusion {V : Type*} [NormedAddCommGroup V] :
    C(sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨Set.inclusion sphere_subset_closedBall, continuous_subtype_val.subtype_mk _⟩

/-- A continuous retraction of the closed unit ball onto the sphere would give a
fixed point of its composite with the antipodal map, which is impossible. -/
theorem no_retraction_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ ∃ r : C(closedBall (0 : V) 1, sphere (0 : V) 1),
      Function.LeftInverse r unitSphereInclusion := by
  rintro ⟨r, hr⟩
  let f : C(closedBall (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun x => ⟨-(r x : V), mem_closedBall_zero_iff.mpr
      (by rw [norm_neg, norm_eq_of_mem_sphere (r x)])⟩,
      ((continuous_subtype_val.comp r.continuous).neg).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point _ (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩ f
  have hfix : -(r x : V) = (x : V) := congrArg Subtype.val hx
  have hnorm : ‖(x : V)‖ = 1 := by
    rw [← hfix, norm_neg, norm_eq_of_mem_sphere (r x)]
  let y : sphere (0 : V) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hry : r x = y := hr y
  have hneg : -(x : V) = (x : V) := by simpa only [hry] using hfix
  have hzero : (2 : ℝ) • (x : V) = 0 := by
    calc
      (2 : ℝ) • (x : V) = (x : V) + x := two_smul ℝ _
      _ = -(x : V) + x := congrArg (· + (x : V)) hneg.symm
      _ = 0 := neg_add_cancel _
  have hnormzero := congrArg norm hzero
  norm_num [norm_smul, hnorm] at hnormzero

open scoped unitInterval

private def radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
  ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : V), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg p.1),
        norm_eq_of_mem_sphere p.2, mul_one]
      exact unitInterval.le_one p.1)⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private theorem norm_radialProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : I) (x : sphere (0 : V) 1) : ‖(radialProjection (t, x) : V)‖ = (t : ℝ) := by
  change ‖(t : ℝ) • (x : V)‖ = (t : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t),
    norm_eq_of_mem_sphere x, mul_one]

/-- The identity on the unit sphere of a finite-dimensional real normed space
is not nullhomotopic. A nullhomotopy would descend to a retraction of the ball. -/
theorem unit_sphere_id_not_nullhomotopic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ¬ (ContinuousMap.id (sphere (0 : V) 1)).Nullhomotopic := by
  rintro ⟨basepoint, ⟨homotopy⟩⟩
  let reverse := homotopy.symm
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) := radialProjection
  have surjective : Function.Surjective q := by
    intro z
    by_cases hz : (z : V) = 0
    · exact ⟨(0, basepoint), Subtype.ext (by
        change (0 : ℝ) • (basepoint : V) = (z : V)
        rw [zero_smul, hz])⟩
    · let t : I := ⟨‖(z : V)‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
      have hn : ‖(z : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let x : sphere (0 : V) 1 := ⟨‖(z : V)‖⁻¹ • (z : V), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hn])⟩
      exact ⟨(t, x), Subtype.ext (by
        change ‖(z : V)‖ • (‖(z : V)‖⁻¹ • (z : V)) = (z : V)
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul])⟩
  have quotient := Topology.IsQuotientMap.of_surjective_continuous surjective q.continuous
  have factors : Function.FactorsThrough reverse.toContinuousMap q := by
    rintro ⟨t, x⟩ ⟨u, y⟩ h
    have htu : t = u := Subtype.ext (by
      rw [← norm_radialProjection t x, ← norm_radialProjection u y]
      exact congrArg (fun p : closedBall (0 : V) 1 => ‖(p : V)‖) h)
    subst u
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      change reverse (0, x) = reverse (0, y)
      rw [reverse.apply_zero, reverse.apply_zero]
      rfl
    · have hxy : (t : ℝ) • (x : V) = (t : ℝ) • (y : V) :=
        congrArg Subtype.val h
      have hs : x = y := Subtype.ext (by
        have hh := congrArg ((t : ℝ)⁻¹ • ·) hxy
        simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using hh)
      subst y
      rfl
  refine no_retraction_unit_ball ⟨quotient.lift reverse.toContinuousMap factors, ?_⟩
  intro x
  have hx : q (1, x) = unitSphereInclusion x := Subtype.ext (by
    change (1 : ℝ) • (x : V) = (x : V)
    exact one_smul ℝ _)
  rw [← hx]
  have h := congrArg (fun g : C(I × sphere (0 : V) 1, sphere (0 : V) 1) => g (1, x))
    (quotient.lift_comp reverse.toContinuousMap factors)
  exact h.trans (reverse.apply_one x)

end MO355828Proof.Brouwer

namespace OMA.Disp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2405.09134.R2.lean (via LTS Wiki)
section Weak
open Finset Filter Topology
variable {n : ℕ} {r : ℝ}

lemma eval_cont (x : Lattice n) : Continuous (fun p : Realization n r => p.val x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma nz (p : Realization n r) : ∃ x, 0 < p.val x := by
  obtain ⟨s, -, -, h, e⟩ := p.property
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y ∈ s, p.val y) ≠ 0 by rw [e]; exact one_ne_zero)
  exact ⟨x, lt_of_le_of_ne (h x hx) (Ne.symm hx')⟩

lemma near (p : Realization n r) {x y : Lattice n}
    (hx : p.val x ≠ 0) (hy : p.val y ≠ 0) : (l1Distance x y : ℝ) ≤ r := by
  obtain ⟨s, hs, off, -⟩ := p.property
  exact hs x (by_contra fun h => hx (off x h)) y (by_contra fun h => hy (off y h))

lemma finite_star (p : Realization n r) :
    ∃ B : Finset (Lattice n), ∀ᶠ q : Realization n r in 𝓝 p, ∀ x, q.val x ≠ 0 → x ∈ B := by
  obtain ⟨a,ha⟩ := nz p
  obtain ⟨m, hm⟩ := exists_nat_gt r
  let lo : Lattice n := fun i => a i - m
  let hi : Lattice n := fun i => a i + m
  refine ⟨Icc lo hi, ?_⟩
  filter_upwards [(isOpen_lt continuous_const (eval_cont (r := r) a)).mem_nhds ha] with q hq
  intro x hx
  have hp : 0 < q.val a := hq
  have hle : l1Distance a x < m := by exact_mod_cast (near q hp.ne' hx).trans_lt hm
  have hcoord (i) : (a i - x i).natAbs < m :=
    lt_of_le_of_lt (single_le_sum (f := fun j => (a j - x j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)) hle
  rw [mem_Icc]
  constructor <;> intro i <;> dsimp [lo,hi] <;> specialize hcoord i <;> omega

/-- Weak openness on every simplex suffices locally, since only finitely
many supports occur near a probability vector with a positive coordinate. -/
theorem weak_eq (n : ℕ) (r : ℝ) :
    weakTopology n r = (inferInstance : TopologicalSpace (Realization n r)) := by
  classical
  apply le_antisymm
  · exact iSup_le fun _ => continuous_iff_coinduced_le.mp continuous_subtype_val
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨B,hB⟩ := finite_star p
  let good := B.powerset.filter (Small r)
  have step : ∀ᶠ q : Realization n r in 𝓝 p, ∀ s ∈ good, (∀ x ∉ s, q.val x = 0) → q ∈ U := by
    refine good.eventually_all.mpr ?_
    intro s hs
    let D : Set (Realization n r) := {q | ∀ x ∉ s, q.val x = 0}
    by_cases hd : p ∈ D
    · have op := isOpen_coinduced.mp
        (isOpen_iSup_iff.mp hU ⟨s,(mem_filter.mp hs).2⟩)
      obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp op
      have hv : p ∈ V := by
        change (⟨p,hd⟩ : FaceRealization (r := r) s) ∈ Subtype.val ⁻¹' V
        rw [he]
        exact hp
      filter_upwards [hV.mem_nhds hv] with q hq
      intro h
      have hm : (⟨q,h⟩ : FaceRealization (r := r) s) ∈ Subtype.val ⁻¹' V := hq
      rw [he] at hm
      exact hm
    · change ¬ ∀ x ∉ s, p.val x = 0 at hd
      push Not at hd
      obtain ⟨x,hx,h0⟩ := hd
      filter_upwards [(isOpen_ne_fun (eval_cont (r := r) x) continuous_const).mem_nhds h0] with q hq
      intro h
      exact False.elim (hq (h x hx))
  filter_upwards [hB,step] with q hq hh
  let s := B.filter (fun x => q.val x ≠ 0)
  have hs : Small r s := fun _ hu _ hv => near q (mem_filter.mp hu).2 (mem_filter.mp hv).2
  apply hh s (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hs⟩)
  intro x hx
  by_contra e
  exact hx (mem_filter.mpr ⟨hq x e,e⟩)

end Weak

section Cross
open Finset

lemma sum_of_supp {n : ℕ} {r : ℝ} (p : Realization n r) (T : Finset (Lattice n))
    (hT : ∀ x, p.val x ≠ 0 → x ∈ T) : ∑ x ∈ T, p.val x = 1 := by
  classical
  obtain ⟨S, -, off, -, e⟩ := p.property
  have h1 : ∑ x ∈ T, p.val x = ∑ x ∈ T ∪ S, p.val x :=
    sum_subset subset_union_left fun x _ hx => by
      by_contra h
      exact hx (hT x h)
  have h2 : ∑ x ∈ S, p.val x = ∑ x ∈ T ∪ S, p.val x :=
    sum_subset subset_union_right fun x _ hx => off x hx
  rw [h1, ← h2, e]

lemma l1_comm {n : ℕ} (x y : Lattice n) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  exact sum_congr rfl fun i _ => by rw [← Int.natAbs_neg, neg_sub]

/-- The segment from the evaluation vector of the point over v to v avoids zero. -/
lemma arith {I : Type} [Fintype I] [Nonempty I] (v a : I → ℝ) (m N τ : ℝ)
    (hN : 0 < N) (hNs : N = ∑ i, |v i|) (ha : ∀ i, a i = N⁻¹ * max (v i) 0)
    (hm : ∃ j, m = a j) (hm' : ∀ i, m ≤ a i) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (h : ∀ i, (1 - τ) * (2 * (Fintype.card I : ℝ) ^ 2 * m * a i - 1) + τ * v i = 0) :
    False := by
  have hNi : 0 < N⁻¹ := inv_pos.mpr hN
  have an : ∀ i, 0 ≤ a i := fun i => by
    rw [ha]
    exact mul_nonneg hNi.le (le_max_right _ _)
  obtain ⟨j, hj⟩ := hm
  by_cases hp : ∀ i, 0 < v i
  · have ha' : ∀ i, a i * N = v i := fun i => by
      rw [ha, max_eq_left (hp i).le, mul_right_comm, inv_mul_cancel₀ hN.ne', one_mul]
    have mpos : 0 < m := by
      rw [hj, ha, max_eq_left (hp j).le]
      exact mul_pos hNi (hp j)
    have key : ∀ i, a i * ((1 - τ) * (2 * (Fintype.card I : ℝ) ^ 2 * m) + τ * N) = 1 - τ :=
      fun i => by
        have := h i
        rw [← ha' i] at this
        linear_combination this
    have cpos : 0 < (1 - τ) * (2 * (Fintype.card I : ℝ) ^ 2 * m) + τ * N := by
      have f0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
      rcases eq_or_lt_of_le h1 with e | e
      · rw [e]
        simpa using hN
      · have b1 := mul_pos (sub_pos.mpr e)
          (show 0 < 2 * (Fintype.card I : ℝ) ^ 2 * m by positivity)
        have b2 := mul_nonneg h0 hN.le
        linarith
    have const : ∀ i, a i = m := fun i => by
      rw [hj]
      exact mul_right_cancel₀ cpos.ne' ((key i).trans (key j).symm)
    have sum1 : ∑ i, a i = 1 := by
      have : (∑ i, a i) * N = N := by
        rw [sum_mul]
        conv_rhs => rw [hNs]
        exact sum_congr rfl fun i _ => by rw [ha' i, abs_of_pos (hp i)]
      exact mul_right_cancel₀ hN.ne' (this.trans (one_mul N).symm)
    have fm : (Fintype.card I : ℝ) * m = 1 := by simpa [const] using sum1
    have e2 : (1 - τ) + τ * (N * m) = 0 := by
      have := key j
      rw [const j] at this
      linear_combination this - (1 - τ) * 2 * ((Fintype.card I : ℝ) * m + 1) * fm
    have nm := mul_pos hN mpos
    have t1 : τ = 1 := by linarith [mul_nonneg h0 nm.le]
    rw [t1] at e2
    linarith
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    have hi := not_lt.mp hi
    have ai : a i = 0 := by rw [ha, max_eq_right hi, mul_zero]
    have m0 : m = 0 := le_antisymm (by rw [← ai]; exact hm' i) (by rw [hj]; exact an j)
    have h' : ∀ k, τ * v k = 1 - τ := fun k => by
      have := h k
      rw [m0] at this
      linear_combination this
    have b := mul_nonpos_of_nonneg_of_nonpos h0 hi
    have t1 : τ = 1 := by linarith [h' i]
    have vz : ∀ k, v k = 0 := fun k => by
      have := h' k
      rw [t1] at this
      linarith
    rw [hNs] at hN
    simp [vz] at hN

variable {n : ℕ} {I : Type} [Fintype I] [Nonempty I]

noncomputable def ev {r : ℝ} (s : I → Lattice n) (p : Realization n r) : I → ℝ :=
  fun i => 2 * (Fintype.card I : ℝ) ^ 2 *
    (univ.inf' univ_nonempty (fun j => p.val (s j))) * p.val (s i) - 1

lemma ev_cont {r : ℝ} (s : I → Lattice n) : Continuous (ev (r := r) s) := by
  refine continuous_pi fun i => ?_
  refine ((continuous_const.mul ?_).mul (eval_cont (s i))).sub continuous_const
  exact Continuous.finset_inf'_apply univ_nonempty fun j _ => eval_cont (s j)

lemma ev_ne {t : ℕ} (s : I → Lattice n)
    (hmax : ∀ p : Lattice n, (∀ i, l1Distance p (s i) ≤ t) → ∃ i, p = s i)
    (hinj : Function.Injective s) (p : Realization n (t : ℝ)) : ev s p ≠ 0 := by
  classical
  intro h
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) (fun j => p.val (s j))
  obtain ⟨m, hm⟩ : ∃ m, m = univ.inf' univ_nonempty (fun j => p.val (s j)) := ⟨_, rfl⟩
  have e : ∀ i, 2 * (Fintype.card I : ℝ) ^ 2 * m * p.val (s i) = 1 := fun i => by
    have := congrFun h i
    simp only [ev, Pi.zero_apply, ← hm] at this
    linarith
  have hnz : ∀ i, p.val (s i) ≠ 0 := fun i h0 => by
    have := e i
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have cne : 2 * (Fintype.card I : ℝ) ^ 2 * m ≠ 0 := fun h0 => by
    have := e j
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have const : ∀ i, p.val (s i) = m := fun i => by
    rw [hm, hj]
    exact mul_left_cancel₀ cne ((e i).trans (e j).symm)
  have supp : ∀ x, p.val x ≠ 0 → x ∈ univ.image s := fun x hx => by
    obtain ⟨i, rfl⟩ := hmax x fun i => by exact_mod_cast near p hx (hnz i)
    exact mem_image_of_mem s (mem_univ i)
  have sum := sum_of_supp p _ supp
  rw [sum_image fun a _ b _ hab => hinj hab] at sum
  have fm : (Fintype.card I : ℝ) * m = 1 := by simpa [const] using sum
  have e1 := e j
  rw [const j] at e1
  have e2 : 2 * ((Fintype.card I : ℝ) * m) ^ 2 = 1 := by linear_combination e1
  rw [fm] at e2
  norm_num at e2

omit [Nonempty I] in
lemma abs_sum_pos (v : Metric.sphere (0 : I → ℝ) 1) : 0 < ∑ i, |v.val i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_zero_of_mem_unit_sphere v)
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.mpr hi⟩

noncomputable def cr (s s' : I → Lattice n) (v : I → ℝ) (x : Lattice n) : ℝ :=
  (∑ i, |v i|)⁻¹ * ∑ i, ((if x = s i then max (v i) 0 else 0) +
    (if x = s' i then max (-(v i)) 0 else 0))

omit [Nonempty I] in
lemma cr_cont (s s' : I → Lattice n) (x : Lattice n) :
    Continuous fun v : Metric.sphere (0 : I → ℝ) 1 => cr s s' v.val x := by
  have hc : ∀ i, Continuous fun v : Metric.sphere (0 : I → ℝ) 1 => v.val i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  refine Continuous.mul (Continuous.inv₀ (continuous_finsetSum _ fun i _ => (hc i).abs)
    fun v => (abs_sum_pos v).ne') (continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_)
  · split_ifs
    · exact (hc i).max continuous_const
    · exact continuous_const
  · split_ifs
    · exact (hc i).neg.max continuous_const
    · exact continuous_const

omit [Nonempty I] in
lemma cr_mem {t : ℕ} (s s' : I → Lattice n)
    (h1 : ∀ i j, l1Distance (s i) (s j) ≤ t)
    (h2 : ∀ i j, l1Distance (s' i) (s' j) ≤ t)
    (h3 : ∀ i j, i ≠ j → l1Distance (s i) (s' j) ≤ t)
    (v : I → ℝ) (hv : 0 < ∑ i, |v i|) :
    ∃ S : Finset (Lattice n), Small (t : ℝ) S ∧ (∀ x ∉ S, cr s s' v x = 0) ∧
      (∀ x ∈ S, 0 ≤ cr s s' v x) ∧ ∑ x ∈ S, cr s s' v x = 1 := by
  let c : I → Lattice n := fun i => if 0 ≤ v i then s i else s' i
  have cp : ∀ i, 0 ≤ v i → c i = s i := fun i h => if_pos h
  have cn : ∀ i, v i < 0 → c i = s' i := fun i h => if_neg (not_le.mpr h)
  have cm : ∀ i, c i ∈ univ.image c := fun i => mem_image_of_mem c (mem_univ i)
  refine ⟨univ.image c, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have : l1Distance (c i) (c j) ≤ t := by
      rcases le_or_gt 0 (v i) with hi | hi <;> rcases le_or_gt 0 (v j) with hj | hj
      · rw [cp i hi, cp j hj]
        exact h1 i j
      · rw [cp i hi, cn j hj]
        exact h3 i j (by rintro rfl; exact absurd hi (not_le.mpr hj))
      · rw [cn i hi, cp j hj, l1_comm]
        exact h3 j i (by rintro rfl; exact absurd hj (not_le.mpr hi))
      · rw [cn i hi, cn j hj]
        exact h2 i j
    exact_mod_cast this
  · intro x hx
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
    rcases le_or_gt 0 (v i) with hi | hi
    · have hne : x ≠ s i := fun e => hx (by rw [e, ← cp i hi]; exact cm i)
      rw [if_neg hne, max_eq_right (neg_nonpos.mpr hi), ite_self, add_zero]
    · have hne : x ≠ s' i := fun e => hx (by rw [e, ← cn i hi]; exact cm i)
      rw [if_neg hne, max_eq_right hi.le, ite_self, add_zero]
  · intro x _
    refine mul_nonneg (inv_nonneg.mpr hv.le) (sum_nonneg fun i _ => add_nonneg ?_ ?_)
    · split_ifs
      exacts [le_max_right _ _, le_rfl]
    · split_ifs
      exacts [le_max_right _ _, le_rfl]
  · unfold cr
    rw [← mul_sum, sum_comm]
    have key : ∀ i, ∑ x ∈ univ.image c, ((if x = s i then max (v i) 0 else 0) +
        (if x = s' i then max (-(v i)) 0 else 0)) = |v i| := fun i => by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      rcases le_or_gt 0 (v i) with hi | hi
      · have hs : s i ∈ univ.image c := by rw [← cp i hi]; exact cm i
        rw [if_pos hs, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), ite_self, add_zero,
          abs_of_nonneg hi]
      · have hs : s' i ∈ univ.image c := by rw [← cn i hi]; exact cm i
        rw [if_pos hs, max_eq_right hi.le, max_eq_left (neg_nonneg.mpr hi.le), ite_self, zero_add,
          abs_of_neg hi]
    rw [sum_congr rfl fun i _ => key i]
    exact inv_mul_cancel₀ hv.ne'

omit [Nonempty I] in
lemma cr_s (s s' : I → Lattice n) (hinj : Function.Injective s) (hne : ∀ i j, s i ≠ s' j)
    (v : I → ℝ) (i : I) : cr s s' v (s i) = (∑ i, |v i|)⁻¹ * max (v i) 0 := by
  unfold cr
  congr 1
  rw [sum_eq_single i]
  · rw [if_pos rfl, if_neg (hne i i), add_zero]
  · intro j _ hj
    have hs : s i ≠ s j := fun e => hj (hinj e).symm
    rw [if_neg hs, if_neg (hne i j), add_zero]
  · intro h
    exact absurd (mem_univ i) h

noncomputable def nrm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C({w : V // w ≠ 0}, Metric.sphere (0 : V) 1) where
  toFun w := ⟨‖w.val‖⁻¹ • w.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.property)]⟩
  continuous_toFun := ((continuous_subtype_val.norm.inv₀
    fun w => norm_ne_zero_iff.mpr w.property).smul continuous_subtype_val).subtype_mk _

end Cross

end OMA.Disp

open Finset in
theorem OMA.Disp.not_contractible_of_crosspolytope {n t : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (s s' : I → Lattice n)
  (h1 : ∀ i j, l1Distance (s i) (s j) ≤ t)
  (h2 : ∀ i j, l1Distance (s' i) (s' j) ≤ t)
  (h3 : ∀ i j, i ≠ j → l1Distance (s i) (s' j) ≤ t)
  (h4 : ∀ i, t < l1Distance (s i) (s' i))
  (hmax : ∀ p : Lattice n, (∀ i, l1Distance p (s i) ≤ t) → ∃ i, p = s i)
  (hinj : Function.Injective s) :
  ¬ @ContractibleSpace (Realization n (t:ℝ)) (weakTopology n (t:ℝ)) := by
  rw [weak_eq]
  intro hc
  have : ContractibleSpace (Realization n (t:ℝ)) := hc
  have hne : ∀ i j, s i ≠ s' j := fun i j e => by
    have a := h4 j
    rw [← e] at a
    exact absurd (h1 j i) (not_le.mpr a)
  let g : C(Metric.sphere (0 : I → ℝ) 1, Realization n (t:ℝ)) :=
    ⟨fun v => ⟨cr s s' v.val, cr_mem s s' h1 h2 h3 v.val (abs_sum_pos v)⟩,
      Continuous.subtype_mk (continuous_pi fun x => cr_cont s s' x) _⟩
  let F : C(Realization n (t:ℝ), {w : I → ℝ // w ≠ 0}) :=
    ⟨fun p => ⟨ev s p, ev_ne s hmax hinj p⟩, (ev_cont s).subtype_mk _⟩
  have hl : ∀ (τ : unitInterval) (v : Metric.sphere (0 : I → ℝ) 1),
      (1 - (τ:ℝ)) • ev s (g v) + (τ:ℝ) • v.val ≠ 0 := by
    intro τ v h
    have ga : ∀ i, (g v).val (s i) = (∑ i, |v.val i|)⁻¹ * max (v.val i) 0 :=
      fun i => cr_s s s' hinj hne v.val i
    refine arith v.val (fun i => (g v).val (s i))
      (univ.inf' univ_nonempty fun j => (g v).val (s j)) _ τ (abs_sum_pos v) rfl ga ?_ ?_
      τ.2.1 τ.2.2 fun i => congrFun h i
    · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) fun j => (g v).val (s j)
      exact ⟨j, hj⟩
    · exact fun i => inf'_le _ (mem_univ i)
  let H : C(unitInterval × Metric.sphere (0 : I → ℝ) 1, {w : I → ℝ // w ≠ 0}) :=
    ⟨fun q => ⟨(1 - (q.1:ℝ)) • ev s (g q.2) + (q.1:ℝ) • q.2.val, hl q.1 q.2⟩,
      Continuous.subtype_mk (by
        have c1 : Continuous fun q : unitInterval × Metric.sphere (0 : I → ℝ) 1 => (q.1:ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub c1).smul
          ((ev_cont s).comp (g.continuous.comp continuous_snd))).add
          (c1.smul (continuous_subtype_val.comp continuous_snd))) _⟩
  have hom : ((nrm (I → ℝ)).comp (F.comp g)).Homotopic (ContinuousMap.id _) := ⟨{
    toContinuousMap := (nrm (I → ℝ)).comp H
    map_zero_left := fun v => by
      refine congrArg (nrm (I → ℝ)) (Subtype.ext ?_)
      change (1 - ((0 : unitInterval) : ℝ)) • ev s (g v) + ((0 : unitInterval) : ℝ) • v.val =
        ev s (g v)
      simp
    map_one_left := fun v => by
      have hw : (1 - ((1 : unitInterval) : ℝ)) • ev s (g v) + ((1 : unitInterval) : ℝ) • v.val =
        v.val := by simp
      refine Subtype.ext ?_
      change ‖(1 - ((1 : unitInterval) : ℝ)) • ev s (g v) + ((1 : unitInterval) : ℝ) • v.val‖⁻¹ •
        ((1 - ((1 : unitInterval) : ℝ)) • ev s (g v) + ((1 : unitInterval) : ℝ) • v.val) = v.val
      rw [hw, norm_eq_of_mem_sphere v, inv_one, one_smul] }⟩
  have null : ((nrm (I → ℝ)).comp (F.comp g)).Nullhomotopic :=
    ((id_nullhomotopic (Realization n (t:ℝ))).comp_left g).comp_right
      ((nrm (I → ℝ)).comp F)
  obtain ⟨y, hy⟩ := null
  exact MO355828Proof.Brouwer.unit_sphere_id_not_nullhomotopic ⟨y, hom.symm.trans hy⟩

/-! ## Sign form of the criterion -/

namespace OMA.Disp
open Finset

/-- One coordinate: distance between two corners of `{0, c}`. -/
lemma corner_dist (c a b : ℤ) (hc : 0 ≤ c) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    2 * |c * (1 + a) / 2 - c * (1 + b) / 2| = c - c * a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega

/-- One coordinate: distance from a point of the box to a corner. -/
lemma box_dist (c a x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ c) (ha : a = 1 ∨ a = -1) :
    2 * |x - c * (1 + a) / 2| = c - (2 * x - c) * a := by
  rcases ha with rfl | rfl <;> simp only [abs_eq_max_neg] <;> omega

lemma cast_l1 {n : ℕ} (x y : Lattice n) : ((l1Distance x y : ℕ) : ℤ) = ∑ k, |x k - y k| := by
  simp [l1Distance]

/-- One coordinate: clamping to the box subtracts the same amount from every corner distance. -/
lemma clamp_dist (c a x : ℤ) (hc : 0 ≤ c) (ha : a = 1 ∨ a = -1) :
    |x - c * (1 + a) / 2| = |max 0 (min x c) - c * (1 + a) / 2| + |x - max 0 (min x c)| := by
  have h : c * (1 + a) / 2 = c ∨ c * (1 + a) / 2 = 0 := by
    rcases ha with rfl | rfl
    · left; omega
    · right; omega
  generalize c * (1 + a) / 2 = e at h
  simp only [abs_eq_max_neg]
  rcases h with rfl | rfl <;> omega

/-- A finite sign configuration that refutes the conjecture. `c` are the widths of the box, `σ i`
the corners. (M) says that no further lattice point of the box is close to all of them. -/
theorem not_main_of_signs {n t : ℕ} (hn : 0 < n) (hnt : n ≤ t) {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] (c : Fin n → ℤ) (σ : I → Fin n → ℤ)
    (hc : ∀ k, 0 < c k) (hσ : ∀ i k, σ i k = 1 ∨ σ i k = -1)
    (hW : (t : ℤ) < ∑ k, c k)
    (hlo : ∀ i j, i ≠ j → (∑ k, c k) - 2 * t ≤ ∑ k, c k * σ i k * σ j k)
    (hhi : ∀ i j, i ≠ j → ∑ k, c k * σ i k * σ j k ≤ 2 * t - ∑ k, c k)
    (htight : ∀ i, ∃ j, ∑ k, c k * σ i k * σ j k = (∑ k, c k) - 2 * t)
    (hM : ∀ y : Fin n → ℤ, (∀ k, |y k| ≤ c k ∧ y k % 2 = c k % 2) →
      (∀ i, (∑ k, c k) - 2 * t ≤ ∑ k, y k * σ i k) → ∃ i, ∀ k, y k = c k * σ i k) :
    ¬ (type_of% @OMA.S_arxiv_2405_09134.main) := by
  intro main
  have sq : ∀ i, ∑ k, c k * σ i k * σ i k = ∑ k, c k := fun i => by
    refine sum_congr rfl fun k _ => ?_
    rcases hσ i k with h | h <;> rw [h] <;> ring
  let s : I → Lattice n := fun i k => c k * (1 + σ i k) / 2
  let s' : I → Lattice n := fun i k => c k * (1 + -σ i k) / 2
  have neg : ∀ i k, -σ i k = 1 ∨ -σ i k = -1 := fun i k => by
    rcases hσ i k with h | h <;> rw [h] <;> simp
  have dss : ∀ i j, 2 * ((l1Distance (s i) (s j) : ℕ) : ℤ) =
      (∑ k, c k) - ∑ k, c k * σ i k * σ j k := fun i j => by
    rw [cast_l1, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => corner_dist _ _ _ (hc k).le (hσ i k) (hσ j k)
  have dss' : ∀ i j, 2 * ((l1Distance (s i) (s' j) : ℕ) : ℤ) =
      (∑ k, c k) + ∑ k, c k * σ i k * σ j k := fun i j => by
    rw [cast_l1, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [corner_dist _ _ _ (hc k).le (hσ i k) (neg j k)]; ring
  have ds's' : ∀ i j, 2 * ((l1Distance (s' i) (s' j) : ℕ) : ℤ) =
      (∑ k, c k) - ∑ k, c k * σ i k * σ j k := fun i j => by
    rw [cast_l1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [corner_dist _ _ _ (hc k).le (neg i k) (neg j k)]; ring
  have le1 : ∀ i j, (∑ k, c k) - ∑ k, c k * σ i k * σ j k ≤ 2 * t := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rw [sq]; omega
    · linarith [hlo i j h]
  refine OMA.Disp.not_contractible_of_crosspolytope (n := n) (t := t) s s' ?_ ?_ ?_ ?_ ?_ ?_
    (main n t hn (by exact_mod_cast hnt))
  · intro i j
    have := dss i j; have := le1 i j; omega
  · intro i j
    have := ds's' i j; have := le1 i j; omega
  · intro i j h
    have := dss' i j; have := hhi i j h; omega
  · intro i
    have := dss' i i; rw [sq] at this; omega
  · intro p hp
    let q : Lattice n := fun k => max 0 (min (p k) (c k))
    have q0 : ∀ k, 0 ≤ q k := fun k => le_max_left _ _
    have q1 : ∀ k, q k ≤ c k := fun k => max_le (hc k).le (min_le_right _ _)
    have split : ∀ i, ((l1Distance p (s i) : ℕ) : ℤ) =
        ((l1Distance q (s i) : ℕ) : ℤ) + ∑ k, |p k - q k| := fun i => by
      rw [cast_l1, cast_l1, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => clamp_dist _ _ _ (hc k).le (hσ i k)
    have pos : 0 ≤ ∑ k, |p k - q k| := sum_nonneg fun k _ => abs_nonneg _
    have dq : ∀ i, 2 * ((l1Distance q (s i) : ℕ) : ℤ) =
        (∑ k, c k) - ∑ k, (2 * q k - c k) * σ i k := fun i => by
      rw [cast_l1, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => box_dist _ _ _ (q0 k) (q1 k) (hσ i k)
    obtain ⟨i, hi⟩ := hM (fun k => 2 * q k - c k)
      (fun k => ⟨abs_le.mpr ⟨by have := q0 k; omega, by have := q1 k; omega⟩, by omega⟩)
      (fun i => by
        have h1 := dq i; have h2 := split i
        have h3 : ((l1Distance p (s i) : ℕ) : ℤ) ≤ t := by exact_mod_cast hp i
        linarith)
    have qs : q = s i := by
      funext k
      have h := hi k
      change 2 * q k - c k = c k * σ i k at h
      change q k = c k * (1 + σ i k) / 2
      have : c k * (1 + σ i k) = 2 * q k := by linarith
      rw [this]; omega
    obtain ⟨j, hj⟩ := htight i
    have h1 := dss i j
    have h2 := split j
    have h3 : ((l1Distance p (s j) : ℕ) : ℤ) ≤ t := by exact_mod_cast hp j
    rw [qs] at h2
    have h4 : ∑ k, |p k - s i k| = 0 := le_antisymm (by rw [qs] at pos; linarith) (by rw [qs] at pos; exact pos)
    refine ⟨i, funext fun k => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg (p k - s i k)).mp h4 k (mem_univ k)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · intro i j h
    by_contra ne
    have e : ∑ k, c k * σ i k * σ j k = ∑ k, c k := by
      rw [← sq i]
      refine sum_congr rfl fun k _ => ?_
      have hk : c k * (1 + σ i k) / 2 = c k * (1 + σ j k) / 2 := congrFun h k
      have := hc k
      rcases hσ i k with a | a <;> rcases hσ j k with b | b <;> rw [a, b] at hk ⊢ <;>
        first | rfl | (exfalso; omega)
    have := hhi i j ne
    omega

end OMA.Disp

/-! ## BEGIN reduce -/

namespace OMA.CE
open Finset
open scoped symmDiff

theorem signsK {K I : Type} [Fintype K] [Fintype I] [DecidableEq I] [Nonempty I] (t : ℕ)
    (hn : 0 < Fintype.card K) (hnt : Fintype.card K ≤ t) (c : K → ℤ) (σ : I → K → ℤ)
    (hc : ∀ k, 0 < c k) (hσ : ∀ i k, σ i k = 1 ∨ σ i k = -1)
    (hW : (t : ℤ) < ∑ k, c k)
    (hlo : ∀ i j, i ≠ j → (∑ k, c k) - 2 * t ≤ ∑ k, c k * σ i k * σ j k)
    (hhi : ∀ i j, i ≠ j → ∑ k, c k * σ i k * σ j k ≤ 2 * t - ∑ k, c k)
    (htight : ∀ i, ∃ j, ∑ k, c k * σ i k * σ j k = (∑ k, c k) - 2 * t)
    (hM : ∀ y : K → ℤ, (∀ k, |y k| ≤ c k ∧ y k % 2 = c k % 2) →
      (∀ i, (∑ k, c k) - 2 * t ≤ ∑ k, y k * σ i k) → ∃ i, ∀ k, y k = c k * σ i k) :
    ¬ (type_of% @OMA.S_arxiv_2405_09134.main) := by
  obtain ⟨φ⟩ : Nonempty (K ≃ Fin (Fintype.card K)) := ⟨Fintype.equivFin K⟩
  have tr : ∀ f : K → ℤ, ∑ k, f (φ.symm k) = ∑ k, f k := fun f => Equiv.sum_comp φ.symm f
  refine OMA.Disp.not_main_of_signs hn hnt (fun k => c (φ.symm k)) (fun i k => σ i (φ.symm k))
    (fun k => hc _) (fun i k => hσ _ _) ?_ ?_ ?_ ?_ ?_
  · rw [tr c]; exact hW
  · intro i j h; rw [tr c, tr (fun k => c k * σ i k * σ j k)]; exact hlo i j h
  · intro i j h; rw [tr c, tr (fun k => c k * σ i k * σ j k)]; exact hhi i j h
  · intro i
    obtain ⟨j, h⟩ := htight i
    refine ⟨j, ?_⟩
    rw [tr c, tr (fun k => c k * σ i k * σ j k)]; exact h
  · intro y hy hs
    obtain ⟨i, hi⟩ := hM (fun k => y (φ k)) (fun k => by simpa using hy (φ k)) (fun i => by
      have := hs i
      rw [tr c] at this
      rw [← tr (fun k => y (φ k) * σ i k)]
      simpa using this)
    exact ⟨i, fun k => by simpa using hi (φ.symm k)⟩

lemma prod_zero_gen {ι : Type} [Fintype ι] (f : ι → ℤ) (j : ι) (h : f j = 0) : ∏ i, f i = 0 :=
  prod_eq_zero (mem_univ j) h

lemma mem_filter_gen {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (j : ι) :
    j ∈ univ.filter P ↔ P j := by simp

lemma exists_NJ : ∃ N : ℕ, Fintype.card J = N := ⟨_, rfl⟩

/-- the number of blocks, opaque to the kernel -/
noncomputable def NJ : ℕ := exists_NJ.choose

lemma NJ_eq : Fintype.card J = NJ := exists_NJ.choose_spec

lemma ch_univ (c e : Finset J) :
    ch c e = ∏ j : J, (if j ∈ c then (if j ∈ e then (-1:ℤ) else 1) else 1) := by
  unfold ch; rw [Finset.prod_ite_mem univ c (fun j => if j ∈ e then (-1:ℤ) else 1), Finset.univ_inter]

lemma ch_pm (c e : Finset J) : ch c e = 1 ∨ ch c e = -1 := by
  unfold ch
  induction c using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> split_ifs <;> simp

lemma ch_empty (e : Finset J) : ch ∅ e = 1 := by unfold ch; exact prod_empty

lemma ch_sd (a b e : Finset J) : ch (a ∆ b) e = ch a e * ch b e := by
  rw [ch_univ, ch_univ, ch_univ, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h1 : j ∈ a <;> by_cases h2 : j ∈ b <;> by_cases h3 : j ∈ e <;>
    simp only [mem_symmDiff, h1, h2, h3] <;> norm_num

lemma ch_symm (a b : Finset J) : ch a b = ch b a := by
  rw [ch_univ, ch_univ]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> rfl

lemma ch_sum (S e e' : Finset J) : ∑ c ∈ S.powerset, ch c e * ch c e' =
    ∏ j ∈ S, (1 + (if j ∈ e then (-1:ℤ) else 1) * (if j ∈ e' then (-1:ℤ) else 1)) := by
  rw [prod_one_add]
  refine sum_congr rfl fun c _ => ?_
  unfold ch; rw [prod_mul_distrib]

lemma ch_sum_nonneg (S e e' : Finset J) : 0 ≤ ∑ c ∈ S.powerset, ch c e * ch c e' := by
  rw [ch_sum]
  refine prod_nonneg fun j _ => ?_
  split_ifs <;> norm_num

lemma ch_orth (e e' : Finset J) :
    ∑ c : Finset J, ch c e * ch c e' = if e = e' then (2:ℤ) ^ NJ else 0 := by
  have h := ch_sum univ e e'
  rw [powerset_univ] at h
  rw [h]
  by_cases he : e = e'
  · rw [if_pos he, ← he]
    have h2 : ∀ j ∈ (univ : Finset J), (1 + (if j ∈ e then (-1:ℤ) else 1) *
        (if j ∈ e then (-1:ℤ) else 1)) = 2 := fun j _ => by
      by_cases hj : j ∈ e
      · rw [if_pos hj]; norm_num
      · rw [if_neg hj]; norm_num
    rw [prod_congr rfl h2, prod_const, card_univ, NJ_eq]
  · rw [if_neg he]
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ e ↔ j ∈ e') := by
      by_contra hh
      exact he (Finset.ext fun j => not_not.mp fun hn => hh ⟨j, hn⟩)
    refine prod_zero_gen _ j ?_
    by_cases h1 : j ∈ e <;> by_cases h2 : j ∈ e' <;> simp only [h1, h2] at hj ⊢ <;>
      first | exact absurd trivial hj | norm_num

lemma ch_orth' (a c : Finset J) :
    ∑ e : Finset J, ch a e * ch c e = if a = c then (2:ℤ) ^ NJ else 0 := by
  rw [← ch_orth a c]
  exact sum_congr rfl fun e _ => by rw [ch_symm a e, ch_symm c e]

lemma ch_inv (U : Finset J → ℤ) (a : Finset J) :
    ∑ e : Finset J, ch a e * ∑ c : Finset J, ch c e * U c = (2:ℤ) ^ NJ * U a := by
  have h1 : ∀ e : Finset J, ch a e * ∑ c : Finset J, ch c e * U c =
      ∑ c : Finset J, ch a e * ch c e * U c := fun e => by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  rw [sum_congr rfl fun e _ => h1 e, sum_comm]
  have h2 : ∀ c : Finset J, ∑ e : Finset J, ch a e * ch c e * U c =
      if a = c then (2:ℤ) ^ NJ * U c else 0 := fun c => by
    rw [← sum_mul, ch_orth', ite_mul, zero_mul]
  rw [sum_congr rfl fun c _ => h2 c, sum_ite_eq, if_pos (mem_univ a)]

lemma two_pos : (0:ℤ) < 2 ^ NJ := pow_pos (by norm_num) _

lemma quad_aux (U : Finset J → ℤ) (h : ∀ e : Finset J, 0 ≤ ∑ c : Finset J, ch c e * U c)
    (a b : Finset J) (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    0 ≤ U ∅ + s * U a + t * U b + s * t * U (a ∆ b) := by
  refine (mul_nonneg_iff_of_pos_left two_pos).mp ?_
  have key : (2:ℤ) ^ NJ * (U ∅ + s * U a + t * U b + s * t * U (a ∆ b)) =
      ∑ e : Finset J, (1 + s * ch a e) * (1 + t * ch b e) * ∑ c : Finset J, ch c e * U c := by
    have h1 : ∀ e : Finset J, (1 + s * ch a e) * (1 + t * ch b e) * ∑ c : Finset J, ch c e * U c =
        ch ∅ e * (∑ c : Finset J, ch c e * U c) + s * (ch a e * ∑ c : Finset J, ch c e * U c)
        + t * (ch b e * ∑ c : Finset J, ch c e * U c)
        + s * t * (ch (a ∆ b) e * ∑ c : Finset J, ch c e * U c) := fun e => by
      rw [ch_sd, ch_empty]; ring
    rw [sum_congr rfl fun e _ => h1 e, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ch_inv, ch_inv, ch_inv, ch_inv]
    ring
  rw [key]
  refine sum_nonneg fun e _ => mul_nonneg (mul_nonneg ?_ ?_) (h e)
  · rcases hs with rfl | rfl <;> rcases ch_pm a e with h | h <;> rw [h] <;> norm_num
  · rcases ht with rfl | rfl <;> rcases ch_pm b e with h | h <;> rw [h] <;> norm_num

lemma posS_aux (U : Finset J → ℤ) (h : ∀ e : Finset J, 0 ≤ ∑ c : Finset J, ch c e * U c)
    (S e : Finset J) : 0 ≤ ∑ c ∈ S.powerset, ch c e * U c := by
  refine (mul_nonneg_iff_of_pos_left two_pos).mp ?_
  have key : (2:ℤ) ^ NJ * ∑ c ∈ S.powerset, ch c e * U c =
      ∑ e' : Finset J, (∑ c ∈ S.powerset, ch c e * ch c e') * ∑ c : Finset J, ch c e' * U c := by
    rw [sum_congr rfl fun e' _ => sum_mul _ _ _, sum_comm, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl fun e' _ => mul_assoc _ _ _, ← mul_sum, ch_inv]
    ring
  rw [key]
  exact sum_nonneg fun e' _ => mul_nonneg (ch_sum_nonneg S e e') (h e')

/-! ### the columns -/

abbrev C2 : Type := {c : Finset J // 2 ≤ c.card}
abbrev KK : Type := Fin 7 ⊕ ((J × Fin 12) ⊕ (C2 × Fin 8))

def sig (i : Finset J × Fin 8) : KK → ℤ
  | .inl b => H i.2 b.succ
  | .inr (.inl jk) => ch {jk.1} i.1 * Bj jk.1 i.2 jk.2
  | .inr (.inr cb) => ch cb.1.1 i.1 * H i.2 cb.2

def wd : KK → ℤ
  | .inl _ => 3
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

def UU (y : KK → ℤ) (c : Finset J) (p : Fin 8) : ℤ :=
  if h : 2 ≤ c.card then ∑ b, y (.inr (.inr (⟨c, h⟩, b))) * H p b
  else if c = ∅ then 3 + ∑ b : Fin 7, y (.inl b) * H p b.succ
  else ∑ j ∈ c, ∑ k, y (.inr (.inl (j, k))) * Bj j p k

lemma UU0 (y : KK → ℤ) (p : Fin 8) : UU y ∅ p = 3 + ∑ b : Fin 7, y (.inl b) * H p b.succ := by
  unfold UU; rw [dif_neg (by rw [card_empty]; norm_num), if_pos rfl]

lemma UU1 (y : KK → ℤ) (j : J) (p : Fin 8) :
    UU y {j} p = ∑ k, y (.inr (.inl (j, k))) * Bj j p k := by
  unfold UU
  rw [dif_neg (by rw [card_singleton]; norm_num), if_neg (singleton_ne_empty j), sum_singleton]

lemma UU2 (y : KK → ℤ) (c : C2) (p : Fin 8) :
    UU y c.1 p = ∑ b, y (.inr (.inr (c, b))) * H p b := by
  unfold UU; rw [dif_pos c.2]

lemma split_gen {ι : Type} [Fintype ι] [DecidableEq ι] (g : Finset ι → ℤ) :
    ∑ c : Finset ι, g c = g ∅ + ∑ j : ι, g {j} + ∑ c : {c : Finset ι // 2 ≤ c.card}, g c.1 := by
  have h1 : (univ.filter fun c : Finset ι => ¬ 2 ≤ c.card) =
      insert ∅ (univ.image fun j : ι => ({j} : Finset ι)) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · intro h
      have : c.card = 0 ∨ c.card = 1 := by omega
      rcases this with h | h
      · left; exact card_eq_zero.mp h
      · right; obtain ⟨a, ha⟩ := card_eq_one.mp h; exact ⟨a, ha.symm⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · rw [card_empty]; norm_num
      · rw [card_singleton]; norm_num
  rw [← sum_filter_add_sum_filter_not univ (fun c : Finset ι => 2 ≤ c.card) g, h1, sum_insert,
    sum_image, add_comm]
  · congr 1
    exact sum_subtype _ (fun c => by simp) g
  · intro a _ b _ hab; exact singleton_injective hab
  · intro h
    obtain ⟨a, _, ha⟩ := mem_image.mp h
    exact singleton_ne_empty a ha

lemma sum_id (y : KK → ℤ) (e : Finset J) (p : Fin 8) :
    ∑ k, y k * sig (e, p) k = (∑ c : Finset J, ch c e * UU y c p) - 3 := by
  have e1 : ∑ x : J × Fin 12, y (.inr (.inl x)) * sig (e, p) (.inr (.inl x)) =
      ∑ j : J, ∑ k : Fin 12, y (.inr (.inl (j, k))) * sig (e, p) (.inr (.inl (j, k))) :=
    Fintype.sum_prod_type _
  have e2 : ∑ x : C2 × Fin 8, y (.inr (.inr x)) * sig (e, p) (.inr (.inr x)) =
      ∑ c : C2, ∑ b : Fin 8, y (.inr (.inr (c, b))) * sig (e, p) (.inr (.inr (c, b))) :=
    Fintype.sum_prod_type _
  rw [split_gen, UU0, ch_empty, Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2]
  have h1 : ∀ j : J, ch {j} e * UU y {j} p =
      ∑ k, y (.inr (.inl (j, k))) * sig (e, p) (.inr (.inl (j, k))) := fun j => by
    rw [UU1, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [sig]; ring
  have h2 : ∀ c : C2, ch c.1 e * UU y c.1 p =
      ∑ b, y (.inr (.inr (c, b))) * sig (e, p) (.inr (.inr (c, b))) := fun c => by
    rw [UU2, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [sig]; ring
  rw [sum_congr rfl fun j _ => h1 j, sum_congr rfl fun c _ => h2 c]
  simp only [sig]
  ring

lemma H_pm : ∀ p b, H p b = 1 ∨ H p b = -1 := by decide
lemma H_gram : ∀ p q, ∑ b, H p b * H q b = if p = q then 8 else 0 := by decide
lemma H_zero : ∀ p, H p 0 = 1 := by decide
set_option maxRecDepth 4000 in
lemma B0_pm : ∀ p k, B0 p k = 1 ∨ B0 p k = -1 := by decide
set_option maxRecDepth 4000 in
lemma B0_gram : ∀ p q, ∑ k, B0 p k * B0 q k = if p = q then 12 else 0 := by decide

lemma sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma Bj_pm (j : J) (p : Fin 8) (k : Fin 12) : Bj j p k = 1 ∨ Bj j p k = -1 := by
  unfold Bj
  rcases sg_pm (j.2.1 p) with h | h <;> rcases B0_pm (j.1 p) k with h' | h' <;> rw [h, h'] <;>
    norm_num

lemma Bj_gram (j : J) (p q : Fin 8) :
    ∑ k, Bj j p k * Bj j q k = if p = q then 12 else 0 := by
  have h : ∀ k, Bj j p k * Bj j q k =
      sg (j.2.1 p) * sg (j.2.1 q) * (B0 (j.1 p) k * B0 (j.1 q) k) := fun k => by
    unfold Bj; ring
  rw [sum_congr rfl fun k _ => h k, ← mul_sum, B0_gram]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl, if_pos rfl]
    rcases sg_pm (j.2.1 p) with h | h <;> rw [h] <;> norm_num
  · rw [if_neg hpq, if_neg (fun h => hpq (j.1.injective h)), mul_zero]

lemma sig_pm (i : Finset J × Fin 8) (k : KK) : sig i k = 1 ∨ sig i k = -1 := by
  rcases k with b | ⟨j, k⟩ | ⟨c, b⟩ <;> simp only [sig]
  · exact H_pm _ _
  · rcases ch_pm {j} i.1 with h | h <;> rcases Bj_pm j i.2 k with h' | h' <;> rw [h, h'] <;>
      norm_num
  · rcases ch_pm c.1 i.1 with h | h <;> rcases H_pm i.2 b with h' | h' <;> rw [h, h'] <;>
      norm_num

lemma UU_sig (e : Finset J) (q : Fin 8) (c : Finset J) (p : Fin 8) :
    UU (fun k => wd k * sig (e, q) k) c p = ch c e * if q = p then 24 else 0 := by
  by_cases h : 2 ≤ c.card
  · have := UU2 (fun k => wd k * sig (e, q) k) ⟨c, h⟩ p
    rw [this]
    have h1 : ∀ b, wd (.inr (.inr (⟨c, h⟩, b))) * sig (e, q) (.inr (.inr (⟨c, h⟩, b))) * H p b =
        ch c e * 3 * (H q b * H p b) := fun b => by simp only [sig, wd]; ring
    rw [sum_congr rfl fun b _ => h1 b, ← mul_sum, H_gram]
    split_ifs <;> ring
  · have : c.card = 0 ∨ c.card = 1 := by omega
    rcases this with h0 | h0
    · rw [card_eq_zero.mp h0, UU0, ch_empty]
      have h1 : ∀ b : Fin 7, wd (.inl b) * sig (e, q) (.inl b) * H p b.succ =
        3 * (H q b.succ * H p b.succ) := fun b => by simp only [sig, wd]; ring
      rw [sum_congr rfl fun b _ => h1 b, ← mul_sum]
      have h2 := H_gram q p
      rw [Fin.sum_univ_succ, H_zero, H_zero] at h2
      split_ifs at h2 ⊢ <;> linarith
    · obtain ⟨j, rfl⟩ := card_eq_one.mp h0
      rw [UU1]
      have h1 : ∀ k, wd (.inr (.inl (j, k))) * sig (e, q) (.inr (.inl (j, k))) * Bj j p k =
        ch {j} e * 2 * (Bj j q k * Bj j p k) := fun b => by simp only [sig, wd]; ring
      rw [sum_congr rfl fun b _ => h1 b, ← mul_sum, Bj_gram]
      split_ifs <;> ring

lemma gram (i i' : Finset J × Fin 8) (h : i ≠ i') : ∑ k, wd k * sig i k * sig i' k = -3 := by
  obtain ⟨e, q⟩ := i
  obtain ⟨e', p⟩ := i'
  rw [sum_id (fun k => wd k * sig (e, q) k) e' p]
  have h1 : ∀ c : Finset J, ch c e' * UU (fun k => wd k * sig (e, q) k) c p =
      ch c e' * ch c e * if q = p then 24 else 0 := fun c => by rw [UU_sig]; ring
  rw [sum_congr rfl fun c _ => h1 c, ← sum_mul, ch_orth]
  by_cases hq : q = p
  · have : ¬ e' = e := fun he => h (by rw [he, hq])
    rw [if_neg this]; norm_num
  · rw [if_neg hq]; norm_num

lemma card_C2 : (Fintype.card C2 : ℤ) = 2 ^ NJ - 1 - NJ := by
  have h := split_gen (ι := J) (fun _ => 1)
  rw [sum_const, sum_const, sum_const, card_univ, card_univ, card_univ, Fintype.card_finset, NJ_eq,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  linarith

lemma sum_wd : ∑ k, wd k = 24 * 2 ^ NJ - 3 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wd]
  rw [sum_const, sum_const, sum_const, card_univ, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_prod J (Fin 12), Fintype.card_prod C2 (Fin 8), Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, card_C2, NJ_eq]
  push_cast
  ring

lemma card_KK : Fintype.card KK ≤ 12 * 2 ^ NJ := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod J (Fin 12),
    Fintype.card_prod C2 (Fin 8), Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, NJ_eq]
  have h1 := card_C2
  have h2 : NJ < 2 ^ NJ := Nat.lt_two_pow_self
  have h3 : ((NJ : ℕ) : ℤ) < 2 ^ NJ := by exact_mod_cast h2
  zify
  linarith

lemma tight {α : Type} [Fintype α] (y s : α → ℤ) (w ε : ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (hε : ε = 1 ∨ ε = -1) (hy : ∀ k, |y k| ≤ w)
    (h : ∑ k, y k * s k = ε * (Fintype.card α * w)) (k : α) : y k = w * (ε * s k) := by
  have h1 : ∑ k, y k * s k * ε = ∑ _k : α, w := by
    rw [← sum_mul, h, sum_const, card_univ, nsmul_eq_mul]
    rcases hε with rfl | rfl <;> ring
  have h2 := (sum_eq_sum_iff_of_le (fun k _ => by
    have := abs_le.mp (hy k)
    rcases hs k with h | h <;> rcases hε with h' | h' <;> rw [h, h'] <;> linarith)).mp h1 k
      (mem_univ k)
  rcases hs k with h | h <;> rcases hε with h' | h' <;> rw [h, h'] at h2 ⊢ <;> linarith

lemma sys_UU (y : KK → ℤ) (hy : ∀ k, |y k| ≤ wd k ∧ y k % 2 = wd k % 2)
    (hs : ∀ i, -3 ≤ ∑ k, y k * sig i k) : Sys (UU y) := by
  have pos : ∀ p, ∀ e : Finset J, 0 ≤ ∑ c : Finset J, ch c e * UU y c p := fun p e => by
    have := hs (e, p)
    rw [sum_id] at this
    linarith
  have odd3 : ∀ z : ℤ, |z| ≤ 3 ∧ z % 2 = 3 % 2 → z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3 := fun z h => by
    obtain ⟨h1, h2⟩ := h
    have := abs_le.mp h1
    omega
  have even2 : ∀ z : ℤ, |z| ≤ 2 ∧ z % 2 = 2 % 2 → z = -2 ∨ z = 0 ∨ z = 2 := fun z h => by
    obtain ⟨h1, h2⟩ := h
    have := abs_le.mp h1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b p
    have h1 := quad_aux (fun c => UU y c p) (pos p) a b 1 1 (.inl rfl) (.inl rfl)
    have h2 := quad_aux (fun c => UU y c p) (pos p) a b (-1) (-1) (.inr rfl) (.inr rfl)
    rw [abs_le]
    constructor <;> linarith
  · intro a b p
    have h1 := quad_aux (fun c => UU y c p) (pos p) a b 1 (-1) (.inl rfl) (.inr rfl)
    have h2 := quad_aux (fun c => UU y c p) (pos p) a b (-1) 1 (.inr rfl) (.inl rfl)
    rw [abs_le]
    constructor <;> linarith
  · intro S e p
    exact posS_aux (fun c => UU y c p) (pos p) S e
  · refine ⟨Fin.cons 3 fun b => y (.inl b), rfl, ?_, ?_⟩
    · intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · right; right; right; rfl
      · rw [Fin.cons_succ]; exact odd3 _ (hy (.inl b))
    · intro p
      rw [UU0, Fin.sum_univ_succ (n := 7), Fin.cons_zero, H_zero]
      simp only [Fin.cons_succ]
      ring
  · intro c hc
    exact ⟨fun b => y (.inr (.inr (⟨c, hc⟩, b))), fun b => odd3 _ (hy (.inr (.inr (⟨c, hc⟩, b)))),
      fun p => UU2 y ⟨c, hc⟩ p⟩
  · intro j
    exact ⟨fun k => y (.inr (.inl (j, k))), fun k => even2 _ (hy (.inr (.inl (j, k)))),
      fun p => UU1 y j p⟩

lemma mult (U : Finset J → Fin 8 → ℤ) (hU : Sys U) (p : Fin 8) (h0 : U ∅ p = 24)
    (h1 : ∀ c, |U c p| = 24) : ∃ e : Finset J, ∀ c, U c p = 24 * ch c e := by
  have pm : ∀ c, U c p = 24 ∨ U c p = -24 := fun c => by
    have := h1 c
    rcases abs_cases (U c p) with h | h
    · left; linarith [h.1]
    · right; linarith [h.1]
  refine ⟨univ.filter fun j => U {j} p = -24, fun c => ?_⟩
  generalize he : (univ.filter fun j => U {j} p = -24) = e
  have hm : ∀ j, j ∈ e ↔ U {j} p = -24 := fun j => by
    rw [← he]; exact mem_filter_gen _ j
  have hsing : ∀ j, U {j} p = 24 * ch {j} e := fun j => by
    have : ch {j} e = if j ∈ e then -1 else 1 := by unfold ch; rw [prod_singleton]
    rw [this]
    by_cases hj : j ∈ e
    · rw [if_pos hj, (hm j).mp hj]; norm_num
    · rw [if_neg hj]
      rcases pm {j} with h | h
      · rw [h]; norm_num
      · exact absurd ((hm j).mpr h) hj
  induction c using Finset.induction_on with
  | empty => rw [h0, ch_empty]; norm_num
  | insert j c hj ih =>
    have hsd : insert j c = {j} ∆ c := by
      ext x
      rw [mem_symmDiff, mem_insert, mem_singleton]
      by_cases hx : x = j
      · subst hx; tauto
      · tauto
    rw [hsd, ch_sd]
    have q1 := abs_le.mp (hU.quadP {j} c p)
    have q2 := abs_le.mp (hU.quadM {j} c p)
    rw [h0, ih, hsing j] at q1 q2
    rcases pm ({j} ∆ c) with h | h <;> rw [h] at q1 q2 ⊢ <;>
      rcases ch_pm {j} e with h' | h' <;> rcases ch_pm c e with h'' | h'' <;>
      rw [h', h''] at q1 q2 ⊢ <;> first | (exfalso; linarith [q1.1, q1.2, q2.1, q2.2]) | norm_num

lemma final (y : KK → ℤ) (hy : ∀ k, |y k| ≤ wd k ∧ y k % 2 = wd k % 2) (e : Finset J) (p : Fin 8)
    (h : ∀ c, UU y c p = 24 * ch c e) (k : KK) : y k = wd k * sig (e, p) k := by
  rcases k with b | ⟨j, k⟩ | ⟨c, b⟩
  · have h1 := h ∅
    rw [UU0, ch_empty] at h1
    have := tight (fun b : Fin 7 => y (.inl b)) (fun b => H p b.succ) 3 1 (fun b => H_pm _ _)
      (.inl rfl) (fun b => (hy (.inl b)).1) (by rw [Fintype.card_fin]; push_cast; linarith) b
    simp only [wd, sig]
    rw [one_mul] at this
    exact this
  · have h1 := h {j}
    rw [UU1] at h1
    exact tight (fun k : Fin 12 => y (.inr (.inl (j, k)))) (fun k => Bj j p k) 2 (ch {j} e)
      (fun b => Bj_pm _ _ _) (ch_pm _ _) (fun k => (hy (.inr (.inl (j, k)))).1)
      (by rw [Fintype.card_fin]; push_cast; linarith) k
  · have h1 := h c.1
    rw [UU2] at h1
    exact tight (fun b : Fin 8 => y (.inr (.inr (c, b)))) (fun b => H p b) 3 (ch c.1 e)
      (fun b => H_pm _ _) (ch_pm _ _) (fun b => (hy (.inr (.inr (c, b)))).1)
      (by rw [Fintype.card_fin]; push_cast; linarith) b

theorem reduce (h : ∀ U : Finset J → Fin 8 → ℤ, Sys U → ∃ p0, U ∅ p0 = 24 ∧ ∀ c, |U c p0| = 24) :
    ¬ (type_of% @OMA.S_arxiv_2405_09134.main) := by
  have ht : ((12 * 2 ^ NJ : ℕ) : ℤ) = 12 * 2 ^ NJ := by push_cast; rfl
  have hp : (1:ℤ) ≤ 2 ^ NJ := two_pos
  have hc := card_KK
  have hsw := sum_wd
  have : DecidableEq (Finset J × Fin 8) := Classical.decEq _
  refine signsK (K := KK) (I := Finset J × Fin 8) (12 * 2 ^ NJ)
    (Fintype.card_pos_iff.mpr ⟨.inl 0⟩) hc wd sig ?_ sig_pm ?_ ?_ ?_ ?_ ?_
  · rintro (b | jk | cb) <;> simp only [wd] <;> norm_num
  · rw [ht, hsw]; linarith
  · intro i j hij; rw [ht, hsw, gram i j hij]; linarith
  · intro i j hij; rw [ht, hsw, gram i j hij]; linarith
  · rintro ⟨e, p⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin 8, p ≠ q := exists_ne p |>.imp fun _ h => h.symm
    refine ⟨(e, q), ?_⟩
    rw [ht, hsw, gram (e, p) (e, q) (fun h => hq (congrArg Prod.snd h))]; linarith
  · intro y hy hs
    have hs' : ∀ i, -3 ≤ ∑ k, y k * sig i k := fun i => by
      have := hs i
      rw [ht, hsw] at this
      linarith
    have sys := sys_UU y hy hs'
    obtain ⟨p, h0, h1⟩ := h (UU y) sys
    obtain ⟨e, he⟩ := mult (UU y) sys p h0 h1
    exact ⟨(e, p), final y hy e p he⟩

end OMA.CE

open OMA.S_arxiv_2405_09134 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_09134.main) := by
  refine OMA.CE.reduce fun U hU => ?_
  have key : ∃ p0, U ∅ p0 = 24 := by
    rcases OMA.CE.K3.sym U hU with h | ⟨U', hU', h⟩
    · exact h
    · have k := OMA.CE.K2.kill U' hU'
      rcases h with h | h | h | h | h
      exacts [absurd h k.1, absurd h k.2.1, absurd h k.2.2.1, absurd h k.2.2.2.1, absurd h k.2.2.2.2]
  obtain ⟨p0, h0⟩ := key
  exact ⟨p0, h0, OMA.CE.K3.fiber U hU p0 h0⟩
