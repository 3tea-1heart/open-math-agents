import OMAReductions.R_OeisA182510_conjecture1_R3
import Mathlib

-- Reduction OeisA182510.conjecture1.R3.H2.R2 of step OeisA182510.conjecture1.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA182510_conjecture1_R3_H2_R2

/-!
Binary carries and windows for OEIS A182510.

The residue list comes from R3 by @Interne52105110. The splitting of
signed XOR, finite orbit certificates, backward jumps and the sixteen
representatives follow @billylubanski's H2.R1, building on @marcusbuffett.
Here reversible jumps and a 768-term certificate handle whole clusters.
The dyadic transfer lemma controls each lift using three shift bits.

Both remaining estimates concern binary words. Row zero repeats
0,1,1,1,0,0. For each later row, the next entry uses the two preceding
entries, the index bit and a majority vote from the previous row.
The middle voter is complemented after adjustment by the index bit.
Below 2^(k+1), carry_model identifies the weighted vote total in row k
with the negative of the signed quotient a(n) / 2^(k+1).
Over six positions this total can change by at most two.

The first estimate samples three totals per scale. The second lifts
a list of low residues, stopping about one eighth of the levels early.
For the remaining candidates outside the central window it samples
the start of the preceding block in the same phase. The two estimates
give enough margin to cover the steps from each sample to a possible hit.
-/

open OeisA182510

def H1 : Prop :=
  let weight := fun (n : ℕ) => if n%6 < 2 then (1:ℤ) else if 3 ≤ n%6 ∧ n%6 < 5 then -1 else 0
  let bitAt := fun (k : ℕ) (x : ℤ) => x / 2^k % 2
  ∀ B : ℕ → ℕ → ℤ,
  let votes := fun (k i : ℕ) => if i < 2 then (0:ℤ) else
    if 2 ≤ B k (i-2) + B k i + (1 - (B k (i-1) + bitAt k i)%2) then 1 else 0
  let score := fun (k n : ℕ) => ∑ i ∈ Finset.range (n+1), weight (n-i) * votes k i
  (∀ i, B 0 i = ((i:ℤ)+1-weight i)%2) →
  (∀ k, B (k+1) 0 = 0 ∧ B (k+1) 1 = 0) →
  (∀ k i, B (k+1) (i+2) = (B (k+1) (i+1) + B (k+1) i +
      bitAt (k+1) (i+2) + votes k (i+2))%2) →
  ∀ k : ℕ, 15 ≤ k → ∀ p ∈ ([0,4,5] : List ℕ),
    2*2^((k-1)/4) < |score k (p+6*2^(k-2))|

def H2 : Prop :=
  let weight := fun (n : ℕ) => if n%6 < 2 then (1:ℤ) else if 3 ≤ n%6 ∧ n%6 < 5 then -1 else 0
  let bitAt := fun (k : ℕ) (x : ℤ) => x / 2^k % 2
  ∀ B : ℕ → ℕ → ℤ,
  let votes := fun (k i : ℕ) => if i < 2 then (0:ℤ) else
    if 2 ≤ B k (i-2) + B k i + (1 - (B k (i-1) + bitAt k i)%2) then 1 else 0
  let score := fun (k n : ℕ) => ∑ i ∈ Finset.range (n+1), weight (n-i) * votes k i
  (∀ i, B 0 i = ((i:ℤ)+1-weight i)%2) →
  (∀ k, B (k+1) 0 = 0 ∧ B (k+1) 1 = 0) →
  (∀ k i, B (k+1) (i+2) = (B (k+1) (i+1) + B (k+1) i +
      bitAt (k+1) (i+2) + votes k (i+2))%2) →
  let T := fun k : ℕ => 3*2^k
  let seeds : List ℕ := [0,36,33024,36851,49139,86003,98291,98302,99060,135155,147443,171300,184307,196595,196596,196606]
  let choices := fun (k r : ℕ) =>
    (if B k r = 0 then [r] else []) ++
    (if (B k r + B k (r%3+T k))%2=0 then [r+T k] else [])
  let pool := Nat.rec (motive := fun _ => List ℕ) seeds (fun s l => l.flatMap (choices (16+s)))
  ∀ k : ℕ, 15 ≤ k →
    let s := k+1-k/8-16
    ∀ r ∈ pool s, ∀ t < 2^(k/8),
      let n := r+T (16+s)*t
      let d : ℕ := 2^(k/8-1)
      2^k ≤ n → n < 2^(k+1) → (2:ℤ)^((k-1)/4) < |((n/6:ℕ):ℤ)-2^(k-2)| →
      4*(d:ℤ) ≤ |score k (n%6+6*((n/6/d-1)*d))|

/- Adapted from @billylubanski, OeisA182510.conjecture1.R3.H2.R1. -/
lemma splitBits (k : ℕ) (x y s t : ℤ)
    (hx : 0 ≤ x) (hX : x < 2^k) (hy : 0 ≤ y) (hY : y < 2^k) :
    Int.xor (x + 2^k * s) (y + 2^k * t) = Int.xor x y + 2^k * Int.xor s t := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero] at hX hY
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x y
    simp [show Int.xor 0 0 = 0 by decide]
  | succ k ih =>
    induction x using Int.bitCasesOn with
    | h b x =>
      induction y using Int.bitCasesOn with
      | h c y =>
        have lift (d : Bool) (u v : ℤ) :
            Int.bit d u + 2^(k+1) * v = Int.bit d (u + 2^k * v) := by
          simp only [Int.bit_val, pow_succ]
          ring
        rw [lift, lift, Int.lxor_bit, Int.lxor_bit]
        simp only [Int.bit_val, pow_succ] at hx hX hy hY
        have lu : 0 ≤ x ∧ x < 2^k := by cases b <;> simp at hx hX <;> omega
        have lv : 0 ≤ y ∧ y < 2^k := by cases c <;> simp at hy hY <;> omega
        rw [ih x y lu.1 lu.2 lv.1 lv.2]
        exact (lift _ _ _).symm

lemma xor_cancel (x y : ℤ) : Int.xor (Int.xor x y) y = x := by
  cases x <;> cases y <;> simp [Int.xor]

lemma unroll (n : ℕ) (v : ℤ) :
    (a n = Int.xor (a (n+1)) ((n:ℤ)+3-1) - Int.xor (a (n+1)+v) ((n:ℤ)+3) ↔ a (n+3) = v) := by
  let pull := fun b t v : ℤ => Int.xor b (t-1) - Int.xor (b+v) t
  have h1 : a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n := by rw [a]
  have h2 : Int.xor (a (n+2)) ((n:ℤ)+3) = a (n+1) + a (n+3) := by
    have eq (m : ℕ) : a (m+2) = Int.xor (a (m+1)) ((m:ℤ)+2) - a m := by rw [a]
    rw [show n+3=n+1+2 by omega,eq (n+1),show n+1+1=n+2 by omega]
    push_cast
    rw [show (n:ℤ)+1+2=n+3 by omega]
    omega
  have he : a n = pull (a (n+1)) ((n:ℤ)+3) (a (n+3)) := by
    unfold pull
    rw [← h2,xor_cancel,show (n:ℤ)+3-1=n+2 by omega];omega
  rw [he]
  unfold pull
  constructor
  · intro e
    have hh : Int.xor (a (n+1)+a (n+3)) ((n:ℤ)+3)=Int.xor (a (n+1)+v) ((n:ℤ)+3) := by omega
    have he' := congrArg (fun w => Int.xor w ((n:ℤ)+3)) hh
    simp only [xor_cancel] at he'; omega
  · intro e; rw [e]



/- The period table is adapted to eight bits from @billylubanski's five-bit proof. -/
lemma low256 (x y : ℤ) :
    Int.xor x y % 256 = Int.xor (x % 256) (y % 256) % 256 := by
  have h : Int.xor (x%256 + 256*(x/256)) (y%256 + 256*(y/256)) =
      Int.xor (x%256) (y%256) + 256 * Int.xor (x/256) (y/256) :=
    splitBits 8 _ _ _ _ (by omega) (by norm_num; omega) (by omega) (by norm_num; omega)
  rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at h
  rw [h]
  omega

/-- Two consecutive masks share all their high bits. The equal high parts cancel. -/
lemma pair_difference (b u t : ℤ)
    (hm : t%256 ≠ 0) (hlo : 0 ≤ b%256 + u) (hhi : b%256 + u < 256) :
    Int.xor b (t-1) - Int.xor (b+u) t =
      Int.xor (b%256) (t%256-1) - Int.xor (b%256+u) (t%256) := by
  have l := splitBits 8 (b%256) (t%256-1) (b/256) (t/256)
    (by omega) (by norm_num; omega) (by omega) (by norm_num; omega)
  have r := splitBits 8 (b%256+u) (t%256) (b/256) (t/256)
    hlo (by norm_num; omega) (by omega) (by norm_num; omega)
  norm_num only [show (2:ℤ)^8 = 256 by decide] at l r
  rw [show b%256+256*(b/256) = b by omega, show t%256-1+256*(t/256) = t-1 by omega] at l
  rw [show b%256+u+256*(b/256) = b+u by omega, Int.emod_add_mul_ediv] at r
  rw [l, r]
  omega

/-- Certified modulo-256 orbit. The index in the two masks is reduced modulo 256 too. -/
lemma phase_table (f : ℕ → ℤ)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ht : ∀ j : Fin 768,
      f ((j.val+2)%768) =
        (Int.xor (f ((j.val+1)%768)) (((j.val:ℤ)+2)%256) - f j.val)%256)
    (n : ℕ) : a n % 256 = f (n%768) := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0.symm
  | one => exact h1.symm
  | more n h h' =>
    have e := ht ⟨n%768, by omega⟩
    dsimp only at e
    rw [show (n%768+1)%768 = (n+1)%768 by omega,
        show (n%768+2)%768 = (n+2)%768 by omega,
        show ((↑(n%768):ℤ)+2)%256 = ((n:ℤ)+2)%256 by omega] at e
    rw [a, e]
    have s := low256 (a (n+1)) ((n:ℤ)+2)
    rw [h'] at s
    omega



set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2400 in
lemma clusters (n : ℕ) (hn : n%768=755) :
    ((a (n+0)) = 0 ↔ (a (n+12)) = 0) ∧
    ((a (n+12)) = 0 ↔ (a (n+24)) = 0) ∧
    ((a (n+24)) = 0 ↔ (a (n+36)) = 0) ∧
    ((a (n+1)) = 0 ↔ (a (n+7)) = 0) ∧
    ((a (n+7)) = 0 ↔ (a (n+10)) = (-1)) ∧
    ((a (n+13)) = 0 ↔ (a (n+19)) = 0) ∧
    ((a (n+37)) = 56 ↔ (a (n+49)) = 0) ∧
    ((a (n+49)) = 0 ↔ (a (n+55)) = 0) ∧
    ((a (n+55)) = 0 ↔ (a (n+61)) = 0) ∧
    ((a (n+61)) = 0 ↔ (a (n+67)) = 0) := by
  let lowAt := fun (n : ℕ) => ((513011229348492092705504755200494746473523491333574227341063628099444072010274921671310190066960851122196853859439494003824378901939796129385271252636387610697874990903537666858243887732101046945887529269929672989283867281709851968892895542664495172419888421220684961404935484631088363796749673892546203676099059451142194613513738076686214060422160479329113552949791788301592315588717379737489934704655700464884840577951317682358480961705582322613766388471339256166302491855561223605475026751594043308257963950278749669619343896330459929631867241636748780945434723167487280891899525170226038568046784831644612787327912014462970541456269020704605484808061237676720669469775287114395330546939738206229591369242865565939626541741097438028708783933763275322938211903932830726071868622196443931470779663632016602080274035859105561946370818095403828956532017048580782534811063404402525301369787323270386760641134112950700622597345479017861374873548133138339865202458998944821386297109998172002015535590805310528356494237317148134171027049159045002283167723776174344034346922521844541166549479057884936023261825746668060786250980918277243576057658691788591059614396049276998266088084246134902865665333299588876536384384655959467281656403033420060284263402352345322043112659325416384888080081888115333129954750201464004788607780515899175822454950542457233325481337273429365367928118397234337909333472481182904648837340921090020937637579774037204786699796134336872634244830348571998440572812676925057317593950520961543932138788295028220722449070875935075556252939570278271345491291702866976075466786072305981884762175915723438978041857628484384296335313773116455554746773155758034967052889376952998687635680083747201197071915696040440414383145436868043186529829360197637402202303738356942109158956910325932468030487157628862891381478329106018628909859072 / 256^n % 256 : ℕ) : ℤ)

  have low_orbit (n : ℕ) : a n%256 = lowAt (n%768) := by
    apply phase_table lowAt
    · unfold lowAt; decide +kernel
    · unfold lowAt; decide +kernel
    · unfold lowAt; decide +kernel

  let jumpTest := fun (r : ℕ) (u v : ℤ) =>
    let b := lowAt ((r+1)%768)
    let t := ((r:ℤ)+3)%256
    t ≠ 0 ∧ 0 ≤ b+v ∧ b+v < 256 ∧ Int.xor b (t-1) - Int.xor (b+v) t = u

  have jump_at (n r : ℕ) (u v : ℤ) (hr : n%768=r%768)
      (ht : jumpTest r u v) : (a n = u ↔ a (n+3)=v) := by
    have hb := low_orbit (n+1)
    rw [show (n+1)%768=(r+1)%768 by omega] at hb
    unfold jumpTest at ht
    dsimp only at ht
    rw [← hb,show ((r:ℤ)+3)%256=((n:ℤ)+3)%256 by omega] at ht
    have he := pair_difference (a (n+1)) v ((n:ℤ)+3) ht.1 ht.2.1 ht.2.2.1
    have he' : Int.xor (a (n+1)) ((n:ℤ)+3-1) - Int.xor (a (n+1)+v) ((n:ℤ)+3) = u := he.trans ht.2.2.2
    rw [← he']
    exact unroll n v
  have j (d : ℕ) (u v : ℤ) (h : jumpTest (755+d) u v) :
      ((a (n+d)) = u ↔ (a (n+d+3)) = v) :=
    jump_at _ _ _ _ (by omega) h
  have h0 := j 0 0 3 (by unfold jumpTest lowAt; decide +kernel)
  have h3 := j 3 3 (-2) (by unfold jumpTest lowAt; decide +kernel)
  have h6 := j 6 (-2) 1 (by unfold jumpTest lowAt; decide +kernel)
  have h9 := j 9 1 0 (by unfold jumpTest lowAt; decide +kernel)
  have h12 := j 12 0 3 (by unfold jumpTest lowAt; decide +kernel)
  have h15 := j 15 3 (-2) (by unfold jumpTest lowAt; decide +kernel)
  have h18 := j 18 (-2) 1 (by unfold jumpTest lowAt; decide +kernel)
  have h21 := j 21 1 0 (by unfold jumpTest lowAt; decide +kernel)
  have h24 := j 24 0 3 (by unfold jumpTest lowAt; decide +kernel)
  have h27 := j 27 3 (-2) (by unfold jumpTest lowAt; decide +kernel)
  have h30 := j 30 (-2) 1 (by unfold jumpTest lowAt; decide +kernel)
  have h33 := j 33 1 0 (by unfold jumpTest lowAt; decide +kernel)
  have h1 := j 1 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h4 := j 4 (-1) 0 (by unfold jumpTest lowAt; decide +kernel)
  have h7 := j 7 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h13 := j 13 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h16 := j 16 (-1) 0 (by unfold jumpTest lowAt; decide +kernel)
  have h37 := j 37 56 (-9) (by unfold jumpTest lowAt; decide +kernel)
  have h40 := j 40 (-9) (-8) (by unfold jumpTest lowAt; decide +kernel)
  have h43 := j 43 (-8) 7 (by unfold jumpTest lowAt; decide +kernel)
  have h46 := j 46 7 0 (by unfold jumpTest lowAt; decide +kernel)
  have h49 := j 49 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h52 := j 52 (-1) 0 (by unfold jumpTest lowAt; decide +kernel)
  have h55 := j 55 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h58 := j 58 (-1) 0 (by unfold jumpTest lowAt; decide +kernel)
  have h61 := j 61 0 (-1) (by unfold jumpTest lowAt; decide +kernel)
  have h64 := j 64 (-1) 0 (by unfold jumpTest lowAt; decide +kernel)
  exact ⟨(((h0.trans h3).trans h6).trans h9),
    (((h12.trans h15).trans h18).trans h21),
    (((h24.trans h27).trans h30).trans h33),
    (h1.trans h4),
    h7,
    (h13.trans h16),
    (((h37.trans h40).trans h43).trans h46),
    (h49.trans h52),
    (h55.trans h58),
    (h61.trans h64)⟩

lemma first_member :
    let input : List ℕ := [0, 6, 11, 23, 36, 42, 48, 54, 33024, 33030, 36851, 36863, 36875, 36887, 49139, 49151, 49163, 49175, 86003, 86015, 86027, 86039, 98291, 98302, 98303, 98315, 98327, 99060, 99066, 135155, 135167, 135179, 135191, 147443, 147455, 147467, 147479, 171300, 171306, 171312, 171318, 184307, 184319, 184331, 184343, 196595, 196596, 196602, 196606, 196607]
    let seeds : List ℕ := [0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606]
    ∀ n : ℕ, 55 ≤ n → n%196608 ∈ input → a n=0 →
    ∃ i : ℕ, 2^15 ≤ i ∧ i % 196608 ∈ seeds ∧ a i=0 := by
  intro input seeds n hn hr hz
  let leader := fun j : ℕ =>
    if j=1 ∨ j=7 then 1 else if j=11 then 11 else if j=13 ∨ j=19 then 13
    else if j≥49 then 49 else 0

  let offsets : List ℕ := [0,1,7,11,12,13,19,24,36,49,55,61,67]

  have choose_leader (b j : ℕ) (hb : b%768=755) (hj : j ∈ offsets)
      (hz : a (b+j)=0) : a (b+leader j)=0 := by
    obtain ⟨h0,h12,h24,h1,_,h13,_,h49,h55,h61⟩ := clusters b hb
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hz
    · exact hz
    · exact h1.mpr hz
    · exact hz
    · exact h0.mpr hz
    · exact hz
    · exact h13.mpr hz
    · exact h0.mpr (h12.mpr hz)
    · exact h0.mpr (h12.mpr (h24.mpr hz))
    · exact hz
    · exact h49.mpr hz
    · exact h49.mpr (h55.mpr hz)
    · exact h49.mpr (h55.mpr (h61.mpr hz))
  have hc : ∀ r ∈ input, let j := (r+13)%768
                         j ∈ offsets ∧ j ≤ 67 ∧ (r+196608+leader j-j)%196608 ∈ seeds := by
    unfold input offsets seeds leader
    decide +kernel
  have h := hc _ hr
  dsimp only at h
  rw [show (n%196608+13)%768=(n+13)%768 by omega] at h
  let j := (n+13)%768
  let b := n-j
  have hb : b%768=755 := by dsimp [b,j]; omega
  have he : b+j=n := by dsimp [b,j]; omega
  have hmem : (b+leader j)%196608 ∈ seeds := by
    rw [show (b+leader j)%196608=(n%196608+196608+leader j-j)%196608 by omega]
    exact h.2.2
  have hh : ∀ r ∈ seeds, r < 2^15 → r=0 ∨ r=36 := by unfold seeds;decide +kernel
  have hg : 2^15 ≤ b+leader j := by
    by_contra! ht
    rw [Nat.mod_eq_of_lt (by omega : b+leader j<196608)] at hmem
    have := hh _ hmem ht
    omega
  exact ⟨_,hg,hmem,choose_leader b j hb h.1 (by rw [he]; exact hz)⟩

lemma xor_parity (x y : ℤ) : Int.xor x y ≡ x+y [ZMOD 2] := by
  induction x using Int.bitCasesOn with
  | h b x =>
    induction y using Int.bitCasesOn with
    | h c y =>
      rw [Int.lxor_bit]
      unfold Int.ModEq
      cases b <;> cases c <;> simp [Int.bit_val]
      all_goals omega

lemma xor_carry (k : ℕ) (x y : ℤ) :
    Int.xor x y ≡ Int.xor (x%2^k) (y%2^k) + (x-x%2^k) + (y-y%2^k) [ZMOD 2^(k+1)] := by
  have hp : 0 < (2:ℤ)^k := by positivity
  have h := splitBits k (x%2^k) (y%2^k) (x/2^k) (y/2^k)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
  rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv] at h
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp (xor_parity (x/2^k) (y/2^k))
  apply Int.modEq_iff_dvd.mpr
  refine ⟨t,?_⟩
  rw [h,pow_succ]
  linear_combination 2^k * ht - Int.emod_add_mul_ediv x (2^k) - Int.emod_add_mul_ediv y (2^k)

lemma lift_pair {k : ℕ} {x y s t : ℤ} (hx : s ≡ x [ZMOD 2^k]) (hy : t ≡ y [ZMOD 2^k]) :
    Int.xor s t - Int.xor x y ≡ (s-x)+(t-y) [ZMOD 2^(k+1)] := by
  have h := (xor_carry k s t).sub (xor_carry k x y)
  unfold Int.ModEq at hx hy
  rw [hx,hy] at h
  exact h.trans (by ring_nf; exact Int.ModEq.refl _)


lemma a_rec (n : ℕ) : a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n := by rw [a]

set_option maxHeartbeats 1400000 in
lemma dyadic_transfer :
  let T := fun k : ℕ => 3*2^k
  let jump := fun k n : ℕ => a (n+T k) - a n
  (∀ k n, a (n+T k) ≡ a n [ZMOD 2^k]) ∧
    ∀ k n j, jump k (n+3*j) ≡ jump k n [ZMOD 2^(k+1)] := by
  intro T jump
  let Stable := fun k : ℕ => ∀ n : ℕ, a (n+T k) ≡ a n [ZMOD 2^k]
  have jump_step {k : ℕ} (hs : Stable k) (n : ℕ) :
      jump k (n+2) ≡ jump k (n+1) + (T k:ℤ) - jump k n [ZMOD 2^(k+1)] := by
    have he : ((n+T k:ℕ):ℤ)+2 ≡ (n:ℤ)+2 [ZMOD 2^k] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-3,?_⟩
      unfold T
      push_cast
      ring
    have hc := (lift_pair (hs (n+1)) he).sub_right (jump k n)
    unfold jump at hc ⊢
    rw [show n+2+T k = n+T k+2 by omega,a_rec (n+T k),a_rec n,
      show n+T k+1=n+1+T k by omega]
    push_cast at hc ⊢
    convert hc using 1 <;> ring

  have neg_shift {k : ℕ} (hs : Stable k) (n : ℕ) :
      jump k (n+3) ≡ jump k n [ZMOD 2^(k+1)] := by
    have h := jump_step hs (n+1)
    rw [show n+1+2=n+3 by omega,show n+1+1=n+2 by omega] at h
    refine h.trans ((((jump_step hs n).add_right _).sub_right _).trans ?_)
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (hs n).symm
    change jump k n = 2^k * z at hz
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z-3,?_⟩
    unfold T
    push_cast
    rw [hz,pow_succ]
    ring

  have lift_same {k : ℕ} (hs : Stable k) (n j : ℕ) :
      jump k (n+3*j) ≡ jump k n [ZMOD 2^(k+1)] := by
    induction j with
    | zero => exact Int.ModEq.refl _
    | succ j ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (neg_shift hs _).trans ih

  have stable (k : ℕ) : Stable k := by
    induction k with
    | zero => intro n; simp [Int.ModEq]
    | succ k ih =>
      intro n
      have h := lift_same ih n (2^k)
      have h' : jump k (n+T k) ≡ jump k n [ZMOD 2^(k+1)] := h
      obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (ih n).symm
      change jump k n = 2^k * z at hz
      have hd : jump k n + jump k n ≡ 0 [ZMOD 2^(k+1)] := by
        apply Int.modEq_zero_iff_dvd.mpr
        exact ⟨z,by rw [hz,pow_succ]; ring⟩
      have hh := (h'.add_right (jump k n)).trans hd
      have he : T (k+1) = T k + T k := by unfold T; rw [pow_succ]; ring
      unfold jump at hh
      rw [sub_add_sub_cancel] at hh
      rw [he,← add_assoc]
      simpa only [sub_add_cancel,zero_add] using hh.add_right (a n)
  exact ⟨stable,fun k => lift_same (stable k)⟩

lemma two_halves (n t : ℕ) (ht : 0 < t) :
    n%(t+t) = n%t ∨ n%(t+t) = n%t+t := by
  have h := Nat.mod_mod_of_dvd n (show t ∣ t+t from dvd_add (dvd_refl t) (dvd_refl t))
  have hq := Nat.mod_lt n (show 0 < t+t by omega)
  by_cases he : n%(t+t) < t
  · rw [Nat.mod_eq_of_lt he] at h; exact Or.inl h
  · rw [Nat.mod_eq_sub_mod (by omega : t ≤ n%(t+t)),Nat.mod_eq_of_lt (by omega)] at h
    right;omega

set_option maxHeartbeats 1400000 in
lemma pool_survival (B : ℕ → ℕ → ℤ) (hB : ∀ k n, B k n = a n/2^k%2) :
  let T := fun k : ℕ => 3*2^k
  let seeds : List ℕ := [0,36,33024,36851,49139,86003,98291,98302,99060,135155,147443,171300,184307,196595,196596,196606]
  let choices := fun (k r : ℕ) =>
    (if B k r = 0 then [r] else []) ++
    (if (B k r + B k (r%3+T k))%2=0 then [r+T k] else [])
  let pool := Nat.rec (motive := fun _ => List ℕ) seeds (fun s l => l.flatMap (choices (16+s)))
  ∀ (s n : ℕ), n%196608 ∈ seeds → a n=0 → n%T (16+s) ∈ pool s := by
  intro T seeds choices pool
  have hs : (∀ k n, a (n+T k) ≡ a n [ZMOD 2^k]) ∧
      ∀ k n j, (a (n+3*j+T k)-a (n+3*j)) ≡ (a (n+T k)-a n) [ZMOD 2^(k+1)] := dyadic_transfer
  have stable := hs.1
  have boundary_initial {k m : ℕ} (hm : T k ∣ m) (n : ℕ) :
      a (m+n) ≡ a n [ZMOD 2^k] := by
    obtain ⟨j,rfl⟩ := hm
    induction j with
    | zero => simp [Int.ModEq]
    | succ j ih =>
      rw [Nat.mul_succ,add_right_comm]
      exact (stable k _).trans ih

  have T_succ (k : ℕ) : T (k+1) = T k + T k := by
    unfold T; rw [pow_succ]; ring

  have word_shift {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
      B k (n+T k) = (B k n + B k (n%3+T k))%2 := by
    have h := hs.2 k (n%3) (n/3)
    rw [Nat.mod_add_div] at h
    obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp h.symm
    obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp (stable k (n%3)).symm
    rw [hx,pow_succ] at hy
    have hp : 0 < (2:ℤ)^k := by positivity
    have he : a (n+T k)=a n+2^k*(x+2*y) := by linear_combination hy
    have he' : a (n%3+T k)=a (n%3)+2^k*x := by omega
    have hg : 4 ≤ (2:ℤ)^k := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hk
    have hh : a (n%3)/2^k=0 := by
      have ha : 0 ≤ a (n%3) ∧ a (n%3) < 4 := by
        have ht : n%3 < 3 := by omega
        generalize n%3 = j at *
        interval_cases j <;> decide
      exact Int.ediv_eq_zero_of_lt ha.1 (by omega)
    rw [hB,hB,hB]
    rw [he,he',Int.add_mul_ediv_left _ _ hp.ne',Int.add_mul_ediv_left _ _ hp.ne',hh];omega

  intro s n hn hz
  induction s with
  | zero => exact hn
  | succ s ih =>
    let k := 16+s
    change n%T (k+1) ∈ (pool s).flatMap (choices k)
    have h := boundary_initial
      (show T (k+1) ∣ T (k+1)*(n/T (k+1)) from dvd_mul_right _ _) (n%T (k+1))
    rw [add_comm (T (k+1)*(n/T (k+1))),Nat.mod_add_div,hz] at h
    have hb : B k (n%T (k+1)) = 0 := by
      obtain ⟨y,hy⟩ := Int.modEq_zero_iff_dvd.mp h.symm
      rw [hB,hy,pow_succ,mul_assoc,Int.mul_ediv_cancel_left _ (by positivity)]
      omega
    apply List.mem_flatMap.mpr
    refine ⟨n%T k,ih,?_⟩
    rw [T_succ] at hb ⊢
    unfold choices
    rcases two_halves n (T k) (by unfold T;positivity) with h'|h'
    · rw [h'] at hb; rw [h',if_pos hb];simp
    · rw [h',word_shift (k:=k) (by unfold k;omega)] at hb
      rw [h',if_pos hb]; simp

lemma xor_right_zero (x : ℤ) : Int.xor x 0 = x := by
  cases x <;> simp [Int.xor]

lemma quotient_xor (k : ℕ) (x y : ℤ) :
    Int.xor x y / 2^k = Int.xor (x/2^k) (y/2^k) := by
  have hp : 0 < (2:ℤ)^k := by positivity
  have hv : 0 ≤ Int.xor (x%2^k) (y%2^k) ∧ Int.xor (x%2^k) (y%2^k) < (2:ℤ)^k := by
    have hx := Int.emod_nonneg x hp.ne'
    have hy := Int.emod_nonneg y hp.ne'
    have hx' := Int.emod_lt_of_pos x hp
    have hy' := Int.emod_lt_of_pos y hp
    generalize x%2^k = s at *
    generalize y%2^k = t at *
    obtain ⟨i,hi⟩ : ∃ i : ℕ, s=(i:ℤ) := ⟨s.toNat,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j : ℕ, t=(j:ℤ) := ⟨t.toNat,by omega⟩
    subst s t
    have he : Int.xor (i:ℤ) (j:ℤ) = ((i ^^^ j : ℕ):ℤ) := by simp [Int.xor]
    rw [he]
    refine ⟨by omega,?_⟩
    exact_mod_cast Nat.xor_lt_two_pow (show i < 2^k by exact_mod_cast hx')
      (show j < 2^k by exact_mod_cast hy')
  have h := splitBits k (x%2^k) (y%2^k) (x/2^k) (y/2^k)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
  rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv] at h
  rw [h,Int.add_mul_ediv_left _ _ hp.ne', Int.ediv_eq_zero_of_lt hv.1 hv.2,zero_add]


set_option maxHeartbeats 2800000 in
lemma carry_model :
  let weight := fun (n : ℕ) => if n%6 < 2 then (1:ℤ) else if 3 ≤ n%6 ∧ n%6 < 5 then -1 else 0
  let bitAt := fun (k : ℕ) (x : ℤ) => x / 2^k % 2
  let B := fun (k n : ℕ) => bitAt k (a n)
  let votes := fun (k i : ℕ) => if i < 2 then (0:ℤ) else
    if 2 ≤ B k (i-2) + B k i + (1 - (B k (i-1) + bitAt k i)%2) then 1 else 0
  let score := fun (k n : ℕ) => ∑ i ∈ Finset.range (n+1), weight (n-i) * votes k i
  (∀ i, B 0 i = ((i:ℤ)+1-weight i)%2) ∧
  (∀ k, B (k+1) 0 = 0 ∧ B (k+1) 1 = 0) ∧
  (∀ k i, B (k+1) (i+2) = (B (k+1) (i+1) + B (k+1) i +
      bitAt (k+1) (i+2) + votes k (i+2))%2) ∧
  (∀ k n : ℕ, n < 2^(k+1) → a n / 2^(k+1) = -score k n) ∧
  (∀ k n : ℕ, score k (n+3) + score k n = votes k (n+2) + votes k (n+3)) := by
  intro weight bitAt B votes score
  let vote := fun (u v w : ℤ) => if 2 ≤ u+w+(1-v) then (1:ℤ) else 0
  let codeBit := fun (k : ℕ) (z i : ℤ) => (z+bitAt k i)%2
  have topcarry (k : ℕ) (u w : ℤ) :
      (u+w)/2^(k+1) =
      u/2^(k+1) + w/2^(k+1) +
        vote (bitAt k u) (bitAt k (u+w)) (bitAt k w) := by
    have hp : 0 < (2:ℤ)^k := by positivity
    have hc : u/2^k + w/2^k ≤ (u+w)/2^k ∧ (u+w)/2^k ≤ u/2^k+w/2^k+1 := by
      have h1 := Int.emod_add_mul_ediv u (2^k)
      have h2 := Int.emod_add_mul_ediv w (2^k)
      have h3 := Int.emod_add_mul_ediv (u+w) (2^k)
      have hu := Int.emod_nonneg u hp.ne'
      have hw := Int.emod_nonneg w hp.ne'
      have hs := Int.emod_nonneg (u+w) hp.ne'
      have hu' := Int.emod_lt_of_pos u hp
      have hw' := Int.emod_lt_of_pos w hp
      have hs' := Int.emod_lt_of_pos (u+w) hp
      have h4 : (2:ℤ)^k*(u/2^k+w/2^k) < 2^k*((u+w)/2^k+1) := by
        rw [mul_add,mul_add,mul_one];omega
      have h5 : (2:ℤ)^k*((u+w)/2^k) < 2^k*(u/2^k+w/2^k+2) := by
        rw [mul_add,mul_add];omega
      have hv := lt_of_mul_lt_mul_left h4 hp.le
      have hw1 := lt_of_mul_lt_mul_left h5 hp.le
      omega
    rw [pow_succ,← Int.ediv_ediv_of_nonneg hp.le,← Int.ediv_ediv_of_nonneg hp.le,
      ← Int.ediv_ediv_of_nonneg hp.le]
    unfold vote bitAt
    split <;> omega

  have bit_xor (k : ℕ) (x y : ℤ) :
      bitAt k (Int.xor x y) = codeBit k (bitAt k x) y := by
    unfold codeBit bitAt
    rw [quotient_xor]
    have h := xor_parity (x/2^k) (y/2^k)
    unfold Int.ModEq at h
    omega

  have high_rec (k n : ℕ) :
      a (n+2)/2^(k+1) = Int.xor (a (n+1)/2^(k+1)) (((n:ℤ)+2)/2^(k+1)) -
          a n/2^(k+1) - votes k (n+2) := by
    have h := topcarry k (a n) (a (n+2))
    have e : a n + a (n+2) = Int.xor (a (n+1)) (n+2) := by rw [a_rec]; omega
    rw [e,bit_xor,quotient_xor] at h
    unfold votes B
    unfold vote codeBit at h
    rw [if_neg (by omega),show n+2-2=n by omega,show n+2-1=n+1 by omega]
    push_cast
    omega

  have weight_step (n : ℕ) : weight (n+2) = weight (n+1)-weight n := by
    unfold weight
    split_ifs <;> omega

  let response := fun (f : ℕ → ℤ) (n : ℕ) =>
    ∑ i ∈ Finset.range (n+1), weight (n-i) * f i

  have response_start (f : ℕ → ℤ) : response f 0 = f 0 ∧ response f 1 = f 0+f 1 := by
    unfold response
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    simp [weight]

  have response_rec (f : ℕ → ℤ) (n : ℕ) :
      response f (n+2) = response f (n+1)-response f n+f (n+2) := by
    unfold response
    rw [Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ (n:=n+1) (f:=fun i => weight (n+1-i) * f i)]
    rw [show n+2-(n+2)=0 by omega,show n+2-(n+1)=1 by omega,Nat.sub_self,
        show weight 1=1 by decide,show weight 0=1 by decide,one_mul,one_mul]
    rw [add_sub_right_comm _ (f (n+1)),← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show n+2-i=n-i+2 by omega,show n+1-i=n-i+1 by omega,weight_step]
    ring

  have bit_seed (n : ℕ) : B 0 n = ((n:ℤ)+1-weight n)%2 := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more i h h' =>
      have he := xor_parity (a (i+1)) (i+2)
      unfold Int.ModEq at he
      simp only [B,bitAt,pow_zero,Int.ediv_one] at h h' ⊢
      rw [a_rec,weight_step]
      push_cast at h h' ⊢
      omega

  have start (k : ℕ) : B (k+1) 0 = 0 ∧ B (k+1) 1 = 0 := by
    have hp : (1:ℤ) < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    simp [B,bitAt,a,Int.ediv_eq_zero_of_lt (by decide : (0:ℤ) ≤ 1) hp]
  have step (k i : ℕ) : B (k+1) (i+2) = (B (k+1) (i+1) + B (k+1) i +
      bitAt (k+1) (i+2) + votes k (i+2))%2 := by
    have h := xor_parity (a (i+1)/2^(k+1)) (((i:ℤ)+2)/2^(k+1))
    unfold Int.ModEq at h
    unfold B bitAt
    rw [high_rec]; omega
  refine ⟨bit_seed,start,step,?_,?_⟩
  · intro k n hn
    change a n/2^(k+1) = -response (votes k) n
    have hp : (1:ℤ) < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    induction n using Nat.twoStepInduction with
    | zero => rw [(response_start _).1];simp [a,votes]
    | one =>
      rw [(response_start _).2]
      simp [a,votes,Int.ediv_eq_zero_of_lt (by decide : (0:ℤ) ≤ 1) hp]
    | more i h h' =>
      have he : (i:ℤ)+2 < 2^(k+1) := by exact_mod_cast hn
      rw [high_rec,Int.ediv_eq_zero_of_lt (by omega) he,xor_right_zero,h (by omega),h' (by omega),
          response_rec]
      ring
  · intro k n
    change response (votes k) (n+3)+response (votes k) n = _
    have h := response_rec (votes k) (n+1)
    have h' := response_rec (votes k) n
    rw [show n+1+2=n+3 by omega,show n+1+1=n+2 by omega] at h
    omega

lemma gap_bound (score votes : ℕ → ℕ → ℤ)
    (vote_bounds : ∀ k i, 0 ≤ votes k i ∧ votes k i ≤ 1)
    (score_triple : ∀ k n, score k (n+3)+score k n = votes k (n+2)+votes k (n+3)) :
    ∀ k n : ℕ, score k n=0 → ∀ j : ℕ, |score k (n%6+6*j)| ≤ 2*|((n/6:ℕ):ℤ)-j| := by
  have score_block (k n : ℕ) : |score k (n+6)-score k n| ≤ 2 := by
    have h := score_triple k n
    have h' := score_triple k (n+3)
    rw [show n+3+3=n+6 by omega, show n+3+2=n+5 by omega] at h'
    have ha := vote_bounds k (n+2)
    have hb := vote_bounds k (n+3)
    have hc := vote_bounds k (n+5)
    have hd := vote_bounds k (n+6)
    rw [abs_le];omega

  have score_drift (k n d : ℕ) : |score k (n+6*d)-score k n| ≤ 2*(d:ℤ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h := score_block k (n+6*d)
      rw [Nat.mul_succ,← add_assoc]
      have hu := (abs_sub_le (score k (n+6*d+6)) (score k (n+6*d)) (score k n)).trans (add_le_add h ih)
      push_cast;omega
  intro k n hv j
  rcases le_total j (n/6) with h|h
  · have he := score_drift k (n%6+6*j) (n/6-j)
    rw [show n%6+6*j+6*(n/6-j)=n by omega,hv,zero_sub,abs_neg,Nat.cast_sub h] at he
    rw [abs_of_nonneg (show (0:ℤ)≤(n/6:ℕ)-j by omega)]
    exact he
  · have he := score_drift k n (j-n/6)
    rw [show n+6*(j-n/6)=n%6+6*j by omega,hv,sub_zero,Nat.cast_sub h] at he
    rw [abs_of_nonpos (show ((n/6:ℕ):ℤ)-j≤0 by omega),neg_sub]
    exact he

lemma check_distance (d j : ℕ) (hp : 0 < d) :
    (j/d-1)*d ≤ j ∧ j < (j/d-1)*d + 2*d := by
  have h := Nat.mod_add_div j d
  have hh := Nat.mod_lt j hp
  cases he : j / d with
  | zero => rw [he,mul_zero] at h; simp;omega
  | succ l =>
    rw [he,Nat.mul_succ,mul_comm d l] at h
    rw [Nat.succ_sub_one]; omega

lemma short_prefix (k n : ℕ) (hn : n < 2^(k+1)) :
    n/(3*2^(16+(k+1-k/8-16))) < 2^(k/8) := by
  let e := 16+(k+1-k/8-16)
  have hp : 0 < 3*2^e := by positivity
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have he : k+1 ≤ k/8+e := by unfold e; omega
  apply lt_of_lt_of_le hn
  have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) he
  rw [pow_add 2 (k/8) e] at hh
  exact hh.trans (by rw [show 2^(k/8)*(3*2^e)=3*(2^(k/8)*2^e) by ring];omega)

lemma in_band (n : ℕ) (hn : 2^15 ≤ n) :
    ∃ k : ℕ, 15 ≤ k ∧ 2^k ≤ n ∧ n < 2^(k+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨15,le_rfl,le_rfl,by decide⟩
  | succ n _ ih =>
    obtain ⟨k,hk,hl,hr⟩ := ih
    by_cases h : n+1 < 2^(k+1)
    · exact ⟨k,hk,by omega,h⟩
    · exact ⟨k+1,by omega,by omega,by rw [pow_succ _ (k+1)];omega⟩

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture1_R3.H2 := by
  intro hc he
  let input : List ℕ := [0, 6, 11, 23, 36, 42, 48, 54, 33024, 33030, 36851, 36863, 36875, 36887, 49139, 49151, 49163, 49175, 86003, 86015, 86027, 86039, 98291, 98302, 98303, 98315, 98327, 99060, 99066, 135155, 135167, 135179, 135191, 147443, 147455, 147467, 147479, 171300, 171306, 171312, 171318, 184307, 184319, 184331, 184343, 196595, 196596, 196602, 196606, 196607]
  change ∀ n : ℕ, 55 ≤ n → n % 196608 ∈ input → a n ≠ 0
  intro n hn hr hz
  let weight := fun (n : ℕ) => if n%6 < 2 then (1:ℤ) else if 3 ≤ n%6 ∧ n%6 < 5 then -1 else 0
  let bitAt := fun (k : ℕ) (x : ℤ) => x / 2^k % 2
  let B := fun (k n : ℕ) => bitAt k (a n)
  let votes := fun (k i : ℕ) => if i < 2 then (0:ℤ) else
    if 2 ≤ B k (i-2) + B k i + (1 - (B k (i-1) + bitAt k i)%2) then 1 else 0
  let score := fun (k n : ℕ) => ∑ i ∈ Finset.range (n+1), weight (n-i) * votes k i
  let T := fun k : ℕ => 3*2^k
  let seeds : List ℕ := [0,36,33024,36851,49139,86003,98291,98302,99060,135155,147443,171300,184307,196595,196596,196606]
  let choices := fun (k r : ℕ) =>
    (if B k r = 0 then [r] else []) ++
    (if (B k r + B k (r%3+T k))%2=0 then [r+T k] else [])
  let pool := Nat.rec (motive := fun _ => List ℕ) seeds (fun s l => l.flatMap (choices (16+s)))
  obtain ⟨i,hi,hi',ha⟩ := first_member n hn hr hz
  obtain ⟨k,hk,hl,hu⟩ := in_band i hi
  have hh : ∀ r ∈ seeds, r%6 ∈ ([0,4,5] : List ℕ) := by unfold seeds; decide +kernel
  have hp := hh _ hi'
  rw [show i%196608%6=i%6 by omega] at hp
  obtain ⟨hb,hs,ht,hq,hrec⟩ := carry_model
  have hvo (u j : ℕ) : 0 ≤ votes u j ∧ votes u j ≤ 1 := by
    unfold votes
    split_ifs <;> omega
  have hv : a i/2^(k+1) = -score k i := hq k i hu
  rw [ha,Int.zero_ediv] at hv
  have hd := gap_bound score votes hvo hrec k i (by omega)
  by_cases near : |((i/6:ℕ):ℤ)-(2:ℤ)^(k-2)| ≤ (2:ℤ)^((k-1)/4)
  · have hh : 2*(2:ℤ)^((k-1)/4) < |score k (i%6+6*2^(k-2))| := hc B hb hs ht k hk _ hp
    have h := hd (2^(k-2))
    push_cast at h near
    exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left near (by decide)))) hh
  · let s := k+1-k/8-16
    let d : ℕ := 2^(k/8-1)
    have hm : i%T (16+s) ∈ pool s := pool_survival B (fun _ _ => rfl) s i hi' ha
    have hP : i/T (16+s) < 2^(k/8) := short_prefix k i hu
    have hw := he B hb hs ht k hk _ hm _ hP
    rw [Nat.mod_add_div] at hw
    have hpi := check_distance d (i/6) (by unfold d; positivity)
    have h := hd ((i/6/d-1)*d)
    rw [abs_of_nonneg (by omega : (0:ℤ) ≤ (i/6:ℕ)-(((i/6/d-1)*d:ℕ):ℤ))] at h
    have hx : 4*(d:ℤ) ≤ |score k (i%6+6*((i/6/d-1)*d))| := hw hl hu (lt_of_not_ge near)
    omega

end OMA.R_OeisA182510_conjecture1_R3_H2_R2
