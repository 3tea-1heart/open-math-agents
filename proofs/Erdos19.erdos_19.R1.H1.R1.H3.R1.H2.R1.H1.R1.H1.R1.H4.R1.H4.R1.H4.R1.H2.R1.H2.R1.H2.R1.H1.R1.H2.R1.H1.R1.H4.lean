import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! At least three blocks pass through the free point. For every canonical list of the other blocks, a few labelings of the points by residues modulo 13 color all possible sets of blocks through the free point: a pair of points gets the sum of its labels, and each large block takes a color whose pairs at its points are already covered. The checker computes the colors itself, so only the labelings and the symmetry indices of rejected prefixes are stored. -/

namespace StarPairSearch

/- ### Evaluation helpers -/

def force {β : Type} (a : Nat) (k : Nat → β) : β := Nat.rec (k 0) (fun n _ => k (Nat.succ n)) a

theorem force_eq {β : Type} (a : Nat) (k : Nat → β) : force a k = k a := by cases a <;> rfl

def forceList {β : Type} (l : List Nat) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force a fun a' => ih fun as' => k (a' :: as')) l

theorem forceList_eq {β : Type} (l : List Nat) (k : List Nat → β) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    change force a (fun a' => forceList as fun as' => k (a' :: as')) = _
    rw [force_eq, ih]

def forceLists {β : Type} (l : List (List Nat)) : (List (List Nat) → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => forceList a fun a' => ih fun as' => k (a' :: as')) l

theorem forceLists_eq {β : Type} (l : List (List Nat)) (k : List (List Nat) → β) :
    forceLists l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    change forceList a (fun a' => forceLists as fun as' => k (a' :: as')) = _
    rw [forceList_eq, ih]

def pick {β : Type} (c : Bool) (a b : β) : β := Bool.rec b a c

theorem pick_eq {β : Type} (c : Bool) (a b : β) : pick c a b = if c then a else b := by
  cases c <;> rfl

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

def below (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun k ih => pick (f k) ih false) n

theorem below_spec (n : Nat) (f : Nat → Bool) (h : below n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    change pick (f n) (below n f) false = true at h
    rw [pick_eq] at h
    by_cases hf : f n = true
    · rw [if_pos hf] at h
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ih h k hk
      · exact hf
    · rw [if_neg hf] at h; cases h

/- ### Point masks -/

def thirteen : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

theorem mem_thirteen (i : Nat) : i ∈ thirteen ↔ i < 13 := by
  simp only [thirteen, List.mem_cons, List.not_mem_nil, or_false]; omega

def bit (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

theorem bit_eq (m i : Nat) : bit m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq ((m >>> i) % 2) 1 = _
  rw [Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, beq_iff, decide_eq_true_eq]

def pointsFrom (m : Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun i _ ih => pick (bit m i) (i :: ih) ih) l

def points (m : Nat) : List Nat := pointsFrom m thirteen

theorem pointsFrom_eq (m : Nat) (l : List Nat) : pointsFrom m l = l.filter (m.testBit ·) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change pick (bit m i) (i :: pointsFrom m l) (pointsFrom m l) = _
    rw [pick_eq, bit_eq, ih, List.filter_cons]

theorem mem_points (m i : Nat) : i ∈ points m ↔ i < 13 ∧ m.testBit i = true := by
  rw [points, pointsFrom_eq, List.mem_filter, mem_thirteen]

def near (i : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun b _ ih => pick (bit b i) (Nat.lor b ih) ih) l

theorem near_bit (i j : Nat) (l : List Nat) :
    (near i l).testBit j = true ↔ ∃ b ∈ l, b.testBit i = true ∧ b.testBit j = true := by
  induction l with
  | nil => simp [near]
  | cons b l ih =>
    change (pick (bit b i) (b ||| near i l) (near i l)).testBit j = true ↔ _
    rw [pick_eq, bit_eq]
    by_cases h : b.testBit i = true
    · rw [if_pos h, Nat.testBit_or, Bool.or_eq_true, ih]
      simp [h]
    · rw [if_neg h, ih]
      simp [h]

/- ### Labels and colors -/

def dig (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q (Nat.mul 4 i)) 16

def slot (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 13 i)) 8192

theorem slot_bit (T i c : Nat) (hc : c < 13) : (slot T i).testBit c = T.testBit (13*i+c) := by
  change ((T >>> (13*i)) % 2^13).testBit c = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hc, Bool.true_and]

def one (e : Nat) : Nat := Nat.pow 2 e

theorem one_bit (e n : Nat) : (one e).testBit n = decide (e = n) := Nat.testBit_two_pow

def image (q : Nat) (J : List Nat) : Nat := List.rec 0 (fun j _ ih => Nat.lor (one (dig q j)) ih) J

theorem image_bit (q : Nat) (J : List Nat) (c : Nat) :
    (image q J).testBit c = true ↔ ∃ j ∈ J, dig q j = c := by
  induction J with
  | nil => simp [image]
  | cons j J ih =>
    change (one (dig q j) ||| image q J).testBit c = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, one_bit]
    simp

def isPerm (q : Nat) : Bool := Nat.beq (image q thirteen) 8191

theorem isPerm_lt (q : Nat) (h : isPerm q = true) (i : Nat) (hi : i < 13) : dig q i < 13 := by
  by_contra hn
  have hb := (image_bit q thirteen (dig q i)).mpr ⟨i, (mem_thirteen i).mpr hi, rfl⟩
  have hl : 8191 < 2^(dig q i) :=
    lt_of_lt_of_le (by decide : 8191 < 2^13) (Nat.pow_le_pow_right (by decide) (not_lt.mp hn))
  rw [(beq_iff _ _).mp h, Nat.testBit_lt_two_pow hl] at hb
  cases hb

theorem isPerm_onto (q : Nat) (h : isPerm q = true) (c : Nat) (hc : c < 13) :
    ∃ i < 13, dig q i = c := by
  have hb : (8191 : Nat).testBit c = true := by
    change (2^13-1).testBit c = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hc]
  rw [← (beq_iff _ _).mp h, image_bit] at hb
  obtain ⟨i, hi, he⟩ := hb
  exact ⟨i, (mem_thirteen i).mp hi, he⟩

theorem turn_bit (T : Nat) (hT : T < 8191) (c : Nat) (hc : c < 13)
    (h : ((2*T) % 8191).testBit c = true) : T.testBit ((c+12) % 13) = true := by
  by_cases h4 : T < 4096
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    cases c with
    | zero => simp at h
    | succ c =>
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)] at h
      rwa [show (c+1+12) % 13 = c by omega]
  · obtain ⟨x, rfl⟩ : ∃ x, T = 2^12 + x := ⟨T - 4096, by omega⟩
    have hx : x < 2^12 := by omega
    cases c with
    | zero =>
      change (2^12+x).testBit 12 = true
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx, Bool.not_false]
    | succ c =>
      rw [Nat.testBit_succ, show (2*(2^12+x)) % 8191 / 2 = x by omega] at h
      rw [show (c+1+12) % 13 = c by omega, Nat.testBit_two_pow_add_gt (by omega)]
      exact h

theorem rotate_bit (a S c : Nat) (hc : c < 13) (h : ((2^a*S) % 8191).testBit c = true)
    (hS : S < 8192) : S.testBit ((c + 12*a) % 13) = true := by
  induction a generalizing c with
  | zero =>
    rw [pow_zero, one_mul] at h
    by_cases he : S = 8191
    · subst he; simp at h
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      rwa [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hc]
  | succ a ih =>
    have he : (2^(a+1)*S) % 8191 = (2*((2^a*S) % 8191)) % 8191 := by
      rw [pow_succ, Nat.mul_mod_mod]; congr 1; ring
    rw [he] at h
    have ht := turn_bit _ (Nat.mod_lt _ (by decide)) c hc h
    have hr := ih _ (Nat.mod_lt _ (by decide)) ht
    have hm : ((c+12) % 13 + 12*a) % 13 = (c + 12*(a+1)) % 13 := by omega
    rwa [hm] at hr

/-- Colors met at the point `i` when it is paired with the points of `J`. -/
def reach (q i : Nat) (J : List Nat) : Nat := Nat.mod (Nat.mul (one (dig q i)) (image q J)) 8191

theorem reach_lt (q i : Nat) (J : List Nat) : reach q i J < 2^13 :=
  lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem reach_bit (q i c : Nat) (J : List Nat) (_ : dig q i < 13) (hJ : ∀ j ∈ J, dig q j < 13)
    (hc : c < 13) (h : (reach q i J).testBit c = true) :
    ∃ j ∈ J, (dig q i + dig q j) % 13 = c := by
  have hS : image q J < 2^13 := by
    refine Nat.lt_pow_two_of_testBit _ fun n hn => ?_
    by_contra hb
    obtain ⟨j, hj, he⟩ := (image_bit q J n).mp (by simpa using hb)
    have := hJ j hj
    omega
  obtain ⟨j, hj, he⟩ := (image_bit q J _).mp (rotate_bit (dig q i) (image q J) c hc h hS)
  exact ⟨j, hj, by omega⟩

def table (q : Nat) (Js : List (List Nat)) : Nat → Nat :=
  List.rec (fun _ => 0) (fun J _ ih i =>
    Nat.lor (Nat.shiftLeft (reach q i J) (Nat.mul 13 i)) (ih (Nat.succ i))) Js

theorem table_bit (q : Nat) (Js : List (List Nat)) (s i c : Nat) (hc : c < 13)
    (h : (table q Js s).testBit (13*i+c) = true) :
    ∃ k J, i = s + k ∧ Js[k]? = some J ∧ (reach q i J).testBit c = true := by
  induction Js generalizing s with
  | nil => simp [table] at h
  | cons J Js ih =>
    change ((reach q s J) <<< (13*s) ||| table q Js (s+1)).testBit (13*i+c) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hge, hb⟩ := h
      have hlt : 13*i+c-13*s < 13 := by
        by_contra hn
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (reach_lt q s J)
          (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))] at hb
        cases hb
      obtain rfl : i = s := by omega
      exact ⟨0, J, rfl, rfl, by rwa [Nat.add_sub_cancel_left] at hb⟩
    · obtain ⟨k, J', hk, hJ, hb⟩ := ih (s+1) h
      exact ⟨k+1, J', by omega, by simpa using hJ, hb⟩

/- ### Coloring the fixed blocks -/

def free (R U i : Nat) : Nat := Nat.land (slot R i) (Nat.xor (slot U i) 8191)

theorem free_bit (R U i c : Nat) (hc : c < 13) (h : (free R U i).testBit c = true) :
    R.testBit (13*i+c) = true ∧ U.testBit (13*i+c) = false := by
  change (slot R i &&& (slot U i ^^^ (2^13-1))).testBit c = true at h
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hc,
    slot_bit _ _ _ hc, slot_bit _ _ _ hc] at h
  simpa using h

def room (R U : Nat) (b : List Nat) : Nat :=
  List.rec 8191 (fun i _ ih => Nat.land (free R U i) ih) b

theorem room_bit (R U c : Nat) (b : List Nat) (h : (room R U b).testBit c = true) :
    ∀ i ∈ b, (free R U i).testBit c = true := by
  induction b with
  | nil => simp
  | cons i b ih =>
    change (free R U i &&& room R U b).testBit c = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

theorem room_lt (R U : Nat) (b : List Nat) : room R U b < 8192 := by
  induction b with
  | nil => exact (by decide : 8191 < 8192)
  | cons i b ih => exact lt_of_le_of_lt Nat.and_le_right ih

def paint (c U : Nat) (b : List Nat) : Nat :=
  List.rec U (fun i _ ih => Nat.lor (Nat.shiftLeft c (Nat.mul 13 i)) ih) b

theorem paint_old (c U : Nat) (b : List Nat) (n : Nat) (h : U.testBit n = true) :
    (paint c U b).testBit n = true := by
  induction b with
  | nil => exact h
  | cons i b ih =>
    change (c <<< (13*i) ||| paint c U b).testBit n = true
    rw [Nat.testBit_or, ih, Bool.or_true]

theorem paint_new (t U : Nat) (b : List Nat) (i : Nat) (hi : i ∈ b) :
    (paint (2^t) U b).testBit (13*i+t) = true := by
  induction b with
  | nil => cases hi
  | cons j b ih =>
    change ((2^t) <<< (13*j) ||| paint (2^t) U b).testBit (13*i+t) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl | hi
    · left
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, Nat.testBit_two_pow_self]
      simp
    · exact Or.inr (ih hi)

theorem highest (a : Nat) (ha : a < 8192) (h0 : a ≠ 0) :
    Nat.log2 a < 13 ∧ a.testBit (Nat.log2 a) = true := by
  have h1 := Nat.log2_self_le h0
  have h2 : a < 2^(Nat.log2 a + 1) := Nat.lt_log2_self
  refine ⟨(Nat.log2_lt h0).mpr ha, ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have h3 : a / 2^(Nat.log2 a) = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · rw [pow_succ] at h2; omega
  rw [h3]

def greedy (R : Nat) (bs : List (List Nat)) : Nat → (Nat → Bool) → Bool :=
  List.rec (fun U k => k U) (fun b _ ih U k => force (room R U b) fun a =>
    pick (Nat.beq a 0) false
      (force (paint (one (Nat.log2 a)) U b) fun U' => ih U' k)) bs

theorem greedy_spec (R : Nat) (bs : List (List Nat)) (U : Nat) (k : Nat → Bool)
    (h : greedy R bs U k = true) :
    ∃ (V : Nat) (rs : List (List Nat × Nat)), k V = true ∧ rs.map Prod.fst = bs ∧
      (∀ n, U.testBit n = true → V.testBit n = true) ∧
      (∀ r ∈ rs, r.2 < 13 ∧ ∀ i ∈ r.1, R.testBit (13*i+r.2) = true ∧
        U.testBit (13*i+r.2) = false ∧ V.testBit (13*i+r.2) = true) ∧
      rs.Pairwise (fun r s => ∀ i ∈ r.1, i ∈ s.1 → r.2 ≠ s.2) := by
  induction bs generalizing U with
  | nil => exact ⟨U, [], h, rfl, fun _ h => h, by simp, List.Pairwise.nil⟩
  | cons b bs ih =>
    change force (room R U b) (fun a => pick (Nat.beq a 0) false
      (force (paint (one (Nat.log2 a)) U b) fun U' => greedy R bs U' k)) = true at h
    rw [force_eq, pick_eq, force_eq] at h
    by_cases h0 : room R U b = 0
    · simp [h0] at h
    · rw [if_neg (by simpa using h0)] at h
      obtain ⟨ht, hb⟩ := highest _ (room_lt R U b) h0
      change greedy R bs (paint (2^(Nat.log2 (room R U b))) U b) k = true at h
      generalize Nat.log2 (room R U b) = t at ht hb h
      obtain ⟨V, rs, hk, hm, hold, hrs, hp⟩ := ih _ h
      refine ⟨V, (b,t) :: rs, hk, by simp [hm], fun n hn => hold n (paint_old _ _ _ _ hn), ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨ht, fun i hi => ?_⟩
          obtain ⟨h1, h2⟩ := free_bit _ _ _ _ ht (room_bit _ _ _ _ hb i hi)
          exact ⟨h1, h2, hold _ (paint_new _ _ _ _ hi)⟩
        · obtain ⟨hl, hr⟩ := hrs r hr
          refine ⟨hl, fun i hi => ⟨(hr i hi).1, ?_, (hr i hi).2.2⟩⟩
          by_contra hn
          have := paint_old (2^t) U b _ (by simpa using hn)
          rw [(hr i hi).2.1] at this
          cases this
      · refine List.Pairwise.cons (fun s hs i hi his heq => ?_) hp
        have h1 := paint_new t U b i hi
        change t = s.2 at heq
        have h2 := ((hrs s hs).2 i his).2.1
        rw [← heq, h1] at h2
        cases h2

/- ### The two remaining blocks -/

def extraFrom (q R U x : Nat) (b : List Nat) : Nat :=
  List.rec 8191 (fun i _ ih => Nat.land (Nat.land
    (Nat.lor (slot R i) (Nat.mod (Nat.mul (one (dig q i)) x) 8191)) (Nat.xor (slot U i) 8191)) ih) b

def extra (q R U : Nat) (b : List Nat) : Nat := force (image q b) fun x => extraFrom q R U x b

theorem extra_bit (q R U c : Nat) (b : List Nat) (hc : c < 13)
    (h : (extra q R U b).testBit c = true) :
    ∀ i ∈ b, (R.testBit (13*i+c) = true ∨ (reach q i b).testBit c = true) ∧
      U.testBit (13*i+c) = false := by
  rw [extra, force_eq] at h
  have key : ∀ l : List Nat, (extraFrom q R U (image q b) l).testBit c = true →
      ∀ i ∈ l, (R.testBit (13*i+c) = true ∨ (reach q i b).testBit c = true) ∧
        U.testBit (13*i+c) = false := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro h
      change (((slot R j ||| reach q j b) &&& (slot U j ^^^ (2^13-1))) &&&
        extraFrom q R U (image q b) l).testBit c = true at h
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
        Nat.testBit_two_pow_sub_one, decide_eq_true hc, slot_bit _ _ _ hc, slot_bit _ _ _ hc,
        Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨h.1.1, by simpa using h.1.2⟩
      · exact ih h.2 i hi
  exact key b h

theorem extra_lt (q R U : Nat) (b : List Nat) : extra q R U b < 2^13 := by
  rw [extra, force_eq]
  generalize image q b = x
  induction b with
  | nil => exact (by decide : 8191 < 2^13)
  | cons i b ih => exact lt_of_le_of_lt Nat.and_le_right ih

def twoColors (a b : Nat) : Bool :=
  pick (Nat.beq a 0) false (pick (Nat.beq b 0) false
    (pick (Nat.beq a b) (pick (Nat.beq (Nat.land a (Nat.pred a)) 0) false true) true))

theorem twoColors_spec (a b : Nat) (ha : a < 2^13) (hb : b < 2^13) (h : twoColors a b = true) :
    ∃ c d, c < 13 ∧ d < 13 ∧ c ≠ d ∧ a.testBit c = true ∧ b.testBit d = true := by
  have pos : ∀ x < 2^13, x ≠ 0 → ∃ c < 13, x.testBit c = true := by
    intro x hx h0
    exact ⟨_, highest x hx h0⟩
  simp only [twoColors, pick_eq, beq_iff] at h
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  rw [if_neg ha0, if_neg hb0] at h
  obtain ⟨c, hc, hac⟩ := pos a ha ha0
  obtain ⟨d, hd, hbd⟩ := pos b hb hb0
  by_cases hcd : c = d
  · subst hcd
    by_contra hno
    push Not at hno
    have only : ∀ x < 2^13, x.testBit c = true → (∀ e < 13, e ≠ c → x.testBit e = false) →
        x = 2^c := by
      intro x hx hxc hall
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_two_pow]
      by_cases hn : c = n
      · subst hn; simp [hxc]
      · rw [decide_eq_false hn]
        by_cases hn' : n < 13
        · exact hall n hn' (Ne.symm hn)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
            (Nat.pow_le_pow_right (by decide) (not_lt.mp hn')))
    have ea : a = 2^c := only a ha hac fun e he hne => by
      simpa using fun hae => hno e c he hc hne hae hbd
    have eb : b = 2^c := only b hb hbd fun e he hne => by
      simpa using hno c e hc he (Ne.symm hne) hac
    subst ea eb
    have hz : Nat.land (2^c) (Nat.pred (2^c)) = 0 := by
      change 2^c &&& (2^c-1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
    rw [if_pos rfl, if_pos hz] at h
    cases h
  · exact ⟨c, d, hc, hd, hcd, hac, hbd⟩

end StarPairSearch

namespace StarPairSearch

/- ### The whole check for one prefix -/

def words (n : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => []) (fun _ ih p => Nat.mod p 17592186044416 :: ih (Nat.shiftRight p 44)) n

def prepare (Js bs : List (List Nat)) (ps : List Nat) :
    (List (Nat × Nat × Nat) → Bool) → Bool :=
  List.rec (fun k => k []) (fun p _ ih k => force (Nat.add (Nat.mul p 256) 16) fun q =>
    pick (isPerm q) (force (table q Js 0) fun R =>
      greedy R bs 0 fun U => ih fun rest => k ((q,R,U) :: rest)) false) ps

def Ready (Js bs : List (List Nat)) (t : Nat × Nat × Nat) : Prop :=
  isPerm t.1 = true ∧ t.2.1 = table t.1 Js 0 ∧ ∃ rs : List (List Nat × Nat),
    rs.map Prod.fst = bs ∧
    (∀ r ∈ rs, r.2 < 13 ∧ ∀ i ∈ r.1, t.2.1.testBit (13*i+r.2) = true ∧
      t.2.2.testBit (13*i+r.2) = true) ∧
    rs.Pairwise (fun r s => ∀ i ∈ r.1, i ∈ s.1 → r.2 ≠ s.2)

theorem prepare_spec (Js bs : List (List Nat)) (ps : List Nat)
    (k : List (Nat × Nat × Nat) → Bool) (h : prepare Js bs ps k = true) :
    ∃ pd, k pd = true ∧ ∀ t ∈ pd, Ready Js bs t := by
  induction ps generalizing k with
  | nil => exact ⟨[], h, by simp⟩
  | cons p ps ih =>
    change force (Nat.add (Nat.mul p 256) 16) (fun q => pick (isPerm q)
      (force (table q Js 0) fun R => greedy R bs 0 fun U =>
        prepare Js bs ps fun rest => k ((q,R,U) :: rest)) false) = true at h
    rw [force_eq] at h
    generalize Nat.add (Nat.mul p 256) 16 = q at h
    rw [pick_eq, force_eq] at h
    by_cases hq : isPerm q = true
    · rw [if_pos hq] at h
      obtain ⟨U, rs, hk, hm, _, hrs, hp⟩ := greedy_spec _ _ _ _ h
      obtain ⟨pd, hpd, hall⟩ := ih _ hk
      refine ⟨_, hpd, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hq, rfl, rs, hm, fun r hr =>
          ⟨(hrs r hr).1, fun i hi => ⟨((hrs r hr).2 i hi).1, ((hrs r hr).2 i hi).2.2⟩⟩, hp⟩
      · exact hall t ht
    · rw [if_neg hq] at h; cases h

def masks (pd : List (Nat × Nat × Nat)) (b : List Nat) : List Nat :=
  List.rec [] (fun t _ ih => extra t.1 t.2.1 t.2.2 b :: ih) pd

def someColors (l : List Nat) : List Nat → Bool :=
  List.rec (fun _ => false) (fun a _ ih r =>
    List.rec false (fun b bs _ => pick (twoColors a b) true (ih bs)) r) l

theorem someColors_spec (pd : List (Nat × Nat × Nat)) (b d : List Nat)
    (h : someColors (masks pd b) (masks pd d) = true) :
    ∃ t ∈ pd, twoColors (extra t.1 t.2.1 t.2.2 b) (extra t.1 t.2.1 t.2.2 d) = true := by
  induction pd with
  | nil => cases h
  | cons t pd ih =>
    change pick (twoColors (extra t.1 t.2.1 t.2.2 b) (extra t.1 t.2.1 t.2.2 d)) true
      (someColors (masks pd b) (masks pd d)) = true at h
    rw [pick_eq] at h
    by_cases ht : twoColors (extra t.1 t.2.1 t.2.2 b) (extra t.1 t.2.1 t.2.2 d) = true
    · exact ⟨t, List.mem_cons_self, ht⟩
    · rw [if_neg ht] at h
      obtain ⟨s, hs, hc⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, hc⟩

def rows (pd : List (Nat × Nat × Nat)) (hs : List Nat) :
    (List (Nat × List Nat) → Bool) → Bool :=
  List.rec (fun k => k []) (fun h _ ih k => forceList (points h) fun b =>
    forceList (masks pd b) fun r => ih fun rest => k ((h,r) :: rest)) hs

theorem rows_eq (pd : List (Nat × Nat × Nat)) (hs : List Nat)
    (k : List (Nat × List Nat) → Bool) :
    rows pd hs k = k (hs.map fun h => (h, masks pd (points h))) := by
  induction hs generalizing k with
  | nil => rfl
  | cons h hs ih =>
    change forceList (points h) (fun b => forceList (masks pd b) fun r =>
      rows pd hs fun rest => k ((h,r) :: rest)) = _
    rw [forceList_eq, forceList_eq, ih]
    rfl

def compat (a b : Nat) : Bool :=
  force (Nat.land a b) fun x => Nat.beq (Nat.land x (Nat.pred x)) 0

def against (x : Nat × List Nat) (l : List (Nat × List Nat)) : Bool :=
  List.rec true (fun y _ ih =>
    pick (compat x.1 y.1) (pick (someColors x.2 y.2) ih false) ih) l

def pairs (l : List (Nat × List Nat)) : Bool :=
  List.rec true (fun x xs ih => pick (against x xs) ih false) l

theorem against_spec (x : Nat × List Nat) (l : List (Nat × List Nat))
    (h : against x l = true) : ∀ y ∈ l, compat x.1 y.1 = true → someColors x.2 y.2 = true := by
  induction l with
  | nil => simp
  | cons z l ih =>
    change pick (compat x.1 z.1) (pick (someColors x.2 z.2) (against x l) false)
      (against x l) = true at h
    rw [pick_eq, pick_eq] at h
    intro y hy hc
    by_cases h1 : compat x.1 z.1 = true
    · rw [if_pos h1] at h
      by_cases h2 : someColors x.2 z.2 = true
      · rw [if_pos h2] at h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h2
        · exact ih h y hy hc
      · rw [if_neg h2] at h; cases h
    · rw [if_neg h1] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hc h1
      · exact ih h y hy hc

theorem pairs_spec (l : List (Nat × List Nat)) (h : pairs l = true) :
    l.Pairwise fun x y => compat x.1 y.1 = true → someColors x.2 y.2 = true := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    change pick (against x l) (pairs l) false = true at h
    rw [pick_eq] at h
    by_cases h1 : against x l = true
    · rw [if_pos h1] at h
      exact List.Pairwise.cons (against_spec x l h1) (ih h)
    · rw [if_neg h1] at h; cases h

def accept (base hs : List Nat) (n p : Nat) : Bool :=
  forceLists (base.map points) fun bs =>
    forceLists (thirteen.map fun i => points (near i base)) fun Js =>
      prepare Js bs (words n p) fun pd => rows pd hs pairs

/-- A labeling `q` and a coloring `cs` of the large blocks which leaves every pair its own color. -/
def Colored (q : Nat) (G : List Nat) (cs : List (Nat × Nat)) : Prop :=
  isPerm q = true ∧ cs.map Prod.fst = G ∧
  (∀ r ∈ cs, r.2 < 13 ∧ ∀ i ∈ points r.1, ∃ j < 13, (near i G).testBit j = true ∧
    (dig q i + dig q j) % 13 = r.2) ∧
  cs.Pairwise (fun r s => ∀ i ∈ points r.1, i ∈ points s.1 → r.2 ≠ s.2)

theorem pull (base : List Nat) (rs : List (List Nat × Nat)) (h : rs.map Prod.fst = base.map points) :
    ∃ cs : List (Nat × Nat), cs.map Prod.fst = base ∧ rs = cs.map fun r => (points r.1, r.2) := by
  induction base generalizing rs with
  | nil =>
    obtain rfl : rs = [] := by simpa using h
    exact ⟨[], rfl, rfl⟩
  | cons b base ih =>
    cases rs with
    | nil => cases h
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨cs, h1, h2⟩ := ih rs h.2
      refine ⟨(b, r.2) :: cs, by simp [h1], ?_⟩
      rw [List.map_cons, ← h2, ← h.1]

theorem near_mono (i j : Nat) (l m : List Nat) (hs : ∀ b ∈ l, b ∈ m)
    (h : (near i l).testBit j = true) : (near i m).testBit j = true := by
  obtain ⟨b, hb, h1⟩ := (near_bit i j l).mp h
  exact (near_bit i j m).mpr ⟨b, hs b hb, h1⟩

theorem table_near (q i c : Nat) (base : List Nat) (hq : isPerm q = true) (hc : c < 13)
    (h : (table q (thirteen.map fun i => points (near i base)) 0).testBit (13*i+c) = true) :
    ∃ j < 13, (near i base).testBit j = true ∧ (dig q i + dig q j) % 13 = c := by
  obtain ⟨k, J, hk, hJ, hb⟩ := table_bit _ _ _ _ _ hc h
  rw [Nat.zero_add] at hk
  subst hk
  rw [List.getElem?_map, Option.map_eq_some_iff] at hJ
  obtain ⟨a, ha, rfl⟩ := hJ
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp ha
  have hi : i < 13 := hl
  have hai : a = i := by
    rw [← he]
    have : ∀ (i : Nat) (h : i < thirteen.length), thirteen[i] = i := by decide
    exact this i hl
  subst hai
  obtain ⟨j, hj, hs⟩ := reach_bit q a c _ (isPerm_lt q hq a hi)
    (fun j hj => isPerm_lt q hq j ((mem_points _ _).mp hj).1) hc hb
  exact ⟨j, ((mem_points _ _).mp hj).1, ((mem_points _ _).mp hj).2, hs⟩

/-- A labeling which colors the fixed blocks extends to further blocks with distinct free colors. -/
theorem extend (base : List Nat) (t : Nat × Nat × Nat)
    (ht : Ready (thirteen.map fun i => points (near i base)) (base.map points) t)
    (es : List (Nat × Nat))
    (he : ∀ e ∈ es, e.2 < 13 ∧ (extra t.1 t.2.1 t.2.2 (points e.1)).testBit e.2 = true)
    (hd : es.Pairwise fun a b => a.2 ≠ b.2) :
    ∃ q cs, Colored q (base ++ es.map Prod.fst) cs := by
  obtain ⟨hq, hR, rs, hm, hrs, hpw⟩ := ht
  obtain ⟨cs, hcs, rfl⟩ := pull base rs hm
  have old : ∀ i e, e < 13 → t.2.1.testBit (13*i+e) = true →
      ∃ j < 13, (near i (base ++ es.map Prod.fst)).testBit j = true ∧
        (dig t.1 i + dig t.1 j) % 13 = e := by
    intro i e he hb
    rw [hR] at hb
    obtain ⟨j, hj, h1, h2⟩ := table_near _ _ _ _ hq he hb
    exact ⟨j, hj, near_mono i j base _ (fun b hb => List.mem_append_left _ hb) h1, h2⟩
  have new : ∀ m ∈ es.map Prod.fst, ∀ i ∈ points m, ∀ e < 13,
      (reach t.1 i (points m)).testBit e = true →
      ∃ j < 13, (near i (base ++ es.map Prod.fst)).testBit j = true ∧
        (dig t.1 i + dig t.1 j) % 13 = e := by
    intro m hmem i hi e he hb
    obtain ⟨j, hj, hs⟩ := reach_bit _ _ _ _ (isPerm_lt _ hq i ((mem_points _ _).mp hi).1)
      (fun j hj => isPerm_lt _ hq j ((mem_points _ _).mp hj).1) he hb
    exact ⟨j, ((mem_points _ _).mp hj).1, (near_bit _ _ _).mpr
      ⟨m, List.mem_append_right _ hmem, ((mem_points _ _).mp hi).2, ((mem_points _ _).mp hj).2⟩, hs⟩
  refine ⟨t.1, cs ++ es, hq, by rw [List.map_append, hcs], ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2⟩ := hrs _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact ⟨h1, fun i hi => old i _ h1 (h2 i hi).1⟩
    · obtain ⟨h13, hb⟩ := he r hr
      have hx := extra_bit _ _ _ _ _ h13 hb
      exact ⟨h13, fun i hi => (hx i hi).1.elim (old i r.2 h13)
        (new r.1 (List.mem_map_of_mem hr) i hi r.2 h13)⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mp hpw, hd.imp fun h _ _ _ => h, ?_⟩
    intro r hr s hs i hi his heq
    have hU := ((hrs _ (List.mem_map.mpr ⟨r, hr, rfl⟩)).2 i hi).2
    obtain ⟨h13, hb⟩ := he s hs
    have := (extra_bit _ _ _ _ _ h13 hb i his).2
    change r.2 = s.2 at heq
    rw [← heq, hU] at this
    cases this

theorem extend_two (base : List Nat) (pd : List (Nat × Nat × Nat))
    (hr : ∀ t ∈ pd, Ready (thirteen.map fun i => points (near i base)) (base.map points) t)
    (a b : Nat) (h : someColors (masks pd (points a)) (masks pd (points b)) = true) :
    ∃ q cs, Colored q (base ++ [a,b]) cs := by
  obtain ⟨t, ht, h2⟩ := someColors_spec _ _ _ h
  obtain ⟨c, d, hc13, hd13, hcd, hca, hdb⟩ := twoColors_spec _ _ (extra_lt ..) (extra_lt ..) h2
  exact extend base t (hr t ht) [(a,c),(b,d)] (by simp [hc13, hd13, hca, hdb]) (by simpa using hcd)

theorem accept_spec (base hs : List Nat) (n p : Nat) (h : accept base hs n p = true) :
    hs.Pairwise fun a b => compat a b = true → ∃ q cs, Colored q (base ++ [a,b]) cs := by
  rw [accept, forceLists_eq, forceLists_eq] at h
  obtain ⟨pd, hk, hr⟩ := prepare_spec _ _ _ _ h
  rw [rows_eq] at hk
  have hp := pairs_spec _ hk
  rw [List.pairwise_map] at hp
  exact hp.imp fun {a b} hab (hc : compat a b = true) => extend_two base pd hr a b (hab hc)

def cross (l m : List (Nat × List Nat)) : Bool :=
  List.rec true (fun x _ ih => pick (against x m) ih false) l

theorem cross_spec (l m : List (Nat × List Nat)) (h : cross l m = true) :
    ∀ x ∈ l, ∀ y ∈ m, compat x.1 y.1 = true → someColors x.2 y.2 = true := by
  induction l with
  | nil => simp
  | cons z l ih =>
    change pick (against z m) (cross l m) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact against_spec _ m h1
    · exact ih h x hx

/-- As `accept`, for one block from each of two lists. -/
def acceptCross (base ls hs : List Nat) (n p : Nat) : Bool :=
  forceLists (base.map points) fun bs =>
    forceLists (thirteen.map fun i => points (near i base)) fun Js =>
      prepare Js bs (words n p) fun pd => rows pd ls fun rl => rows pd hs fun rh => cross rl rh

theorem acceptCross_spec (base ls hs : List Nat) (n p : Nat)
    (h : acceptCross base ls hs n p = true) (a b : Nat) (ha : a ∈ ls) (hb : b ∈ hs)
    (hc : compat a b = true) : ∃ q cs, Colored q (base ++ [a,b]) cs := by
  rw [acceptCross, forceLists_eq, forceLists_eq] at h
  obtain ⟨pd, hk, hr⟩ := prepare_spec _ _ _ _ h
  rw [rows_eq, rows_eq] at hk
  exact extend_two base pd hr a b (cross_spec _ _ hk _ (List.mem_map_of_mem ha) _
    (List.mem_map_of_mem hb) hc)

/- ### Translation to packed certificates -/

def packed : List Nat → Nat
  | [] => 0
  | a :: l => a + 16 * packed l

theorem dig_packed (l : List Nat) (hl : ∀ x ∈ l, x < 16) (i : Nat) (hi : i < l.length) :
    dig (packed l) i = l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    cases i with
    | zero =>
      change ((a + 16 * packed l) >>> 0) % 16 = a
      rw [Nat.shiftRight_zero]; omega
    | succ i =>
      have h := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) i (by simpa using hi)
      change ((a + 16 * packed l) >>> (4*(i+1))) % 16 = l[i]'(by simpa using hi)
      rw [← h]
      change _ = ((packed l) >>> (4*i)) % 16
      rw [show 4*(i+1) = 4 + 4*i by ring, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]; omega

def digit (p i : Nat) : Nat := (p >>> (4*i)) % 16

def permOK (f g : Nat) : Bool :=
  (List.range 13).all fun i =>
    Nat.blt (digit f i) 13 && Nat.blt (digit g i) 13 &&
      (digit g (digit f i) == i) && (digit f (digit g i) == i)

def partner (f g c i : Nat) : Nat := digit g ((c + 13 - digit f i) % 13)

def colorRows (L : List Nat) (pack : Nat) : List (Nat × Nat) :=
  L.zipIdx.map fun (b,i) => (b,digit pack i)

def agree (A B : Nat × Nat) : Prop := A.1 = B.1 ∨ A.2 ≠ B.2 ∨ A.1 &&& B.1 = 0

def neighbors (i : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => if b.testBit i then b ||| neighbors i rest else neighbors i rest

def available (L : List Nat) (f g : Nat) (R : Nat × Nat) : Bool :=
  Nat.blt R.2 13 && (List.range 13).all fun i =>
    !R.1.testBit i || (partner f g R.2 i == i) ||
      (neighbors i L).testBit (partner f g R.2 i)

theorem neighbors_eq (i : Nat) (L : List Nat) : neighbors i L = near i L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change (if b.testBit i then b ||| neighbors i L else neighbors i L) =
      pick (bit b i) (b ||| near i L) (near i L)
    rw [pick_eq, bit_eq, ih]

theorem certificate (q : Nat) (G : List Nat) (cs : List (Nat × Nat)) (hG : ∀ m ∈ G, m < 8192)
    (h : Colored q G cs) : ∃ f g c, permOK f g = true ∧ (colorRows G c).Pairwise agree ∧
      (colorRows G c).all (available G f g) = true := by
  obtain ⟨hq, hm, hav, hpw⟩ := h
  have hlt := isPerm_lt q hq
  choose inv hinv hinv2 using fun c : Fin 13 => isPerm_onto q hq c.1 c.2
  let gl : List Nat := List.ofFn inv
  have hgl : ∀ x ∈ gl, x < 16 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    have := hinv i; omega
  have hg : ∀ (c : Nat) (hc : c < 13), dig (packed gl) c = inv ⟨c,hc⟩ := by
    intro c hc
    rw [dig_packed gl hgl c (by simpa [gl] using hc)]
    exact List.getElem_ofFn _
  have hinj : ∀ i < 13, ∀ j < 13, dig q i = dig q j → i = j := by
    let F : Fin 13 → Fin 13 := fun i => ⟨dig q i.1, hlt i.1 i.2⟩
    have hF : Function.Surjective F := fun c => ⟨⟨inv c, hinv c⟩, Fin.ext (hinv2 c)⟩
    intro i hi j hj he
    exact congrArg Fin.val
      ((Finite.injective_iff_surjective.mpr hF) (Fin.ext he : F ⟨i,hi⟩ = F ⟨j,hj⟩))
  have hgf : ∀ i < 13, dig (packed gl) (dig q i) = i := by
    intro i hi
    rw [hg _ (hlt i hi)]
    exact hinj _ (hinv _) _ hi (hinv2 _)
  let cl := cs.map Prod.snd
  have hcl : ∀ x ∈ cl, x < 16 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hav r hr).1; omega
  have hrows : colorRows G (packed cl) = cs := by
    subst hm
    apply List.ext_getElem
    · simp [colorRows]
    · intro i h1 h2
      have hd : digit (packed cl) i = cs[i].2 := by
        have : digit (packed cl) i = _ := dig_packed cl hcl i (by simpa [cl] using h2)
        simpa [cl] using this
      simp [colorRows, hd]
  refine ⟨q, packed gl, packed cl, ?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun i hi => ?_
    have hi := List.mem_range.mp hi
    have h1 : digit q i < 13 := hlt i hi
    have h2 : digit (packed gl) i < 13 := by
      change dig (packed gl) i < 13
      rw [hg i hi]; exact hinv _
    have h3 : digit (packed gl) (digit q i) = i := hgf i hi
    have h4 : digit q (digit (packed gl) i) = i := by
      change dig q (dig (packed gl) i) = i
      rw [hg i hi]; exact hinv2 ⟨i,hi⟩
    simp [h1, h2, h3, h4]
  · rw [hrows]
    refine hpw.imp_of_mem fun {r s} hr hs hrs => ?_
    by_cases hz : r.1 &&& s.1 = 0
    · exact Or.inr (Or.inr hz)
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hz
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      have hr8 : r.1 < 2^13 := hG _ (hm ▸ List.mem_map_of_mem hr)
      have hi13 : i < 13 := by
        by_contra hn
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr8
          (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))] at hi
        cases hi.1
      exact hrs i ((mem_points _ _).mpr ⟨hi13, hi.1⟩) ((mem_points _ _).mpr ⟨hi13, hi.2⟩)
  · rw [hrows]
    refine List.all_eq_true.mpr fun r hr => ?_
    obtain ⟨hc, ha⟩ := hav r hr
    refine Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr hc, List.all_eq_true.mpr fun i hi => ?_⟩
    have hi := List.mem_range.mp hi
    by_cases hb : r.1.testBit i = true
    · obtain ⟨j, hj, hn, hs⟩ := ha i ((mem_points _ _).mpr ⟨hi, hb⟩)
      have hp : partner q (packed gl) r.2 i = j := by
        change dig (packed gl) ((r.2 + 13 - dig q i) % 13) = j
        have h1 := hlt i hi
        have h2 := hlt j hj
        rw [show (r.2 + 13 - dig q i) % 13 = dig q j by omega]
        exact hgf j hj
      rw [hp, neighbors_eq, hn, Bool.or_true]
    · simp [hb]

end StarPairSearch

namespace StarPairSearch

def every (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun a _ ih => pick (f a) ih false) l

theorem every_eq (f : Nat → Bool) (l : List Nat) : every f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (every f l) false = _
    rw [pick_eq, ih, List.all_cons]
    cases f a <;> rfl

/- Several further blocks. Each labeling gives every block one fixed color; sets of labelings are
stored as bit masks, and the top bit records that the chosen blocks are pairwise compatible. -/

abbrev Plan := Nat × Nat × Nat

def value (t : Plan) (h : Nat) : Nat := extra t.1 t.2.1 t.2.2 (points h)

/-- One more than the highest free color, and zero if there is none. -/
def rank (a : Nat) : Nat := pick (Nat.beq a 0) 0 (Nat.succ (Nat.log2 a))

theorem rank_spec (a : Nat) (ha : a < 8192) (h : rank a ≠ 0) :
    rank a - 1 < 13 ∧ a.testBit (rank a - 1) = true := by
  rw [rank, pick_eq] at *
  by_cases h0 : a = 0
  · rw [if_pos ((beq_iff _ _).mpr h0)] at h; exact absurd rfl h
  · rw [if_neg (fun hx => h0 ((beq_iff _ _).mp hx))]
    exact highest a ha h0

def ranks (l : List Nat) : List Nat := List.rec [] (fun a _ ih => rank a :: ih) l

theorem ranks_eq (l : List Nat) : ranks l = l.map rank := by
  induction l with
  | nil => rfl
  | cons a l ih => change rank a :: ranks l = _; rw [ih]; rfl

theorem masks_eq (pd : List Plan) (h : Nat) : masks pd (points h) = pd.map (value · h) := by
  induction pd with
  | nil => rfl
  | cons t pd ih => change value t h :: masks pd (points h) = _; rw [ih]; rfl

def shade (pd : List Plan) (h p : Nat) : Nat := ((pd.map fun t => rank (value t h))[p]?).getD 0

def push (n : Nat) (b : Bool) : Nat := Nat.add (Nat.mul 2 n) (pick b 1 0)

theorem push_zero (n : Nat) (b : Bool) : (push n b).testBit 0 = b := by
  change (2*n + pick b 1 0).testBit 0 = b
  cases b
  · change (2*n+0).testBit 0 = false; simp
  · change (2*n+1).testBit 0 = true; simp

theorem push_succ (n p : Nat) (b : Bool) : (push n b).testBit (p+1) = n.testBit p := by
  change (2*n + pick b 1 0).testBit (p+1) = _
  rw [Nat.testBit_succ]
  congr 1
  cases b
  · change (2*n+0)/2 = n; omega
  · change (2*n+1)/2 = n; omega

theorem push_lt (n N : Nat) (b : Bool) (h : n < 2^N) : push n b < 2^(N+1) := by
  change 2*n + pick b 1 0 < _
  rw [pow_succ]
  cases b
  · change 2*n+0 < _; omega
  · change 2*n+1 < _; omega

def solo (r : List Nat) : Nat :=
  List.rec 1 (fun a _ ih => push ih (pick (Nat.beq a 0) false true)) r

def duo (r : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 1) (fun a _ ih s => List.rec 0 (fun b s _ =>
    push (ih s) (pick (Nat.beq a 0) false (pick (Nat.beq b 0) false (pick (Nat.beq a b) false true))))
      s) r

abbrev Row := Nat × List Nat

def joint (x y : Row) : Nat := pick (compat x.1 y.1) (duo x.2 y.2) 0

def rowOf (pd : List Plan) (h : Nat) : Row := (h, pd.map fun t => rank (value t h))

/-- The labelings which give distinct colors to all blocks of `l`. -/
def Nice (pd : List Plan) (p : Nat) (l : List Nat) : Prop :=
  (∀ h ∈ l, shade pd h p ≠ 0) ∧ l.Pairwise fun a b => shade pd a p ≠ shade pd b p

theorem solo_spec (pd : List Plan) (h : Nat) :
    (solo (rowOf pd h).2).testBit pd.length = true ∧ solo (rowOf pd h).2 < 2^(pd.length+1) ∧
    ∀ p < pd.length, (solo (rowOf pd h).2).testBit p = true → shade pd h p ≠ 0 := by
  induction pd with
  | nil =>
    exact ⟨by change Nat.testBit 1 0 = true; decide, by change 1 < 2^(0+1); decide,
      fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | cons t pd ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    change (push (solo (rowOf pd h).2) _).testBit (pd.length+1) = true ∧
      push (solo (rowOf pd h).2) _ < 2^(pd.length+1+1) ∧ _
    refine ⟨by rw [push_succ]; exact h1, push_lt _ _ _ h2, fun p hp hb => ?_⟩
    cases p with
    | zero =>
      change (push (solo (rowOf pd h).2) (pick (Nat.beq (rank (value t h)) 0) false true)).testBit 0
        = true at hb
      rw [push_zero, pick_eq] at hb
      intro h0
      change rank (value t h) = 0 at h0
      rw [if_pos ((beq_iff _ _).mpr h0)] at hb
      cases hb
    | succ p =>
      change (push (solo (rowOf pd h).2) _).testBit (p+1) = true at hb
      rw [push_succ] at hb
      have := h3 p (by simpa using hp) hb
      simpa [shade] using this

theorem duo_spec (pd : List Plan) (a b : Nat) :
    (duo (rowOf pd a).2 (rowOf pd b).2).testBit pd.length = true ∧
    ∀ p < pd.length, (duo (rowOf pd a).2 (rowOf pd b).2).testBit p = true →
      shade pd a p ≠ shade pd b p := by
  induction pd with
  | nil =>
    exact ⟨by change Nat.testBit 1 0 = true; decide, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | cons t pd ih =>
    obtain ⟨h1, h3⟩ := ih
    change (push (duo (rowOf pd a).2 (rowOf pd b).2) _).testBit (pd.length+1) = true ∧ _
    refine ⟨by rw [push_succ]; exact h1, fun p hp hx => ?_⟩
    cases p with
    | zero =>
      change (push (duo (rowOf pd a).2 (rowOf pd b).2) (pick (Nat.beq (rank (value t a)) 0) false
        (pick (Nat.beq (rank (value t b)) 0) false
          (pick (Nat.beq (rank (value t a)) (rank (value t b))) false true)))).testBit 0 = true at hx
      rw [push_zero, pick_eq, pick_eq, pick_eq] at hx
      intro h0
      change rank (value t a) = rank (value t b) at h0
      rw [if_pos ((beq_iff _ _).mpr h0)] at hx
      split_ifs at hx
    | succ p =>
      change (push (duo (rowOf pd a).2 (rowOf pd b).2) _).testBit (p+1) = true at hx
      rw [push_succ] at hx
      have := h3 p (by simpa using hp) hx
      simpa [shade] using this

def line (x : Row) (l : List Row) : List Nat := List.rec [] (fun y _ ih => joint x y :: ih) l

def triangle (l : List Row) : List (List Nat) := List.rec [] (fun x xs ih => line x xs :: ih) l

def singles (l : List Row) : List Nat := List.rec [] (fun x _ ih => solo x.2 :: ih) l

def meet (w : Nat) (r : List Nat) : List Nat → List Nat :=
  List.rec (fun _ => []) (fun e _ ih ws => List.rec [] (fun v ws _ =>
    Nat.land (Nat.land e w) v :: ih ws) ws) r

/-- Choose `k` blocks and then test each possible last block against the mask `F` of failure. -/
def choose (F k : Nat) : List (List Nat) → List Nat → Bool :=
  Nat.rec (fun _ W => every (fun w => pick (Nat.beq w F) false true) W) (fun _ ih T =>
    List.rec (fun _ => true) (fun r rs rest W => List.rec true (fun w ws _ =>
      pick (pick (Nat.beq w 0) true (forceList (meet w r ws) fun ws' => ih rs ws')) (rest ws) false)
        W) T) k

/-- The mask `w` describes the choice of the blocks `acc` followed by `h`. -/
def Tracks (pd : List Plan) (acc : List Nat) (h w : Nat) : Prop :=
  ((acc ++ [h]).Pairwise (fun a b => compat a b = true) → w.testBit pd.length = true) ∧
  w < 2^(pd.length+1) ∧ ∀ p < pd.length, w.testBit p = true → Nice pd p (acc ++ [h])

theorem pairwise_two {P : Nat → Nat → Prop} (acc : List Nat) (a b : Nat) :
    (acc ++ [a] ++ [b]).Pairwise P ↔
      (acc ++ [a]).Pairwise P ∧ (acc ++ [b]).Pairwise P ∧ P a b := by
  simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, -, h2⟩, -, h3⟩
    exact ⟨⟨h1, trivial, h2⟩, ⟨h1, trivial, fun x hx y hy => h3 x (Or.inl hx) y hy⟩,
      h3 a (Or.inr rfl) b rfl⟩
  · rintro ⟨⟨h1, -, h2⟩, ⟨-, -, h3⟩, h4⟩
    refine ⟨⟨h1, trivial, h2⟩, trivial, ?_⟩
    rintro x (hx | rfl) y rfl
    · exact h3 x hx y rfl
    · exact h4

theorem tracks_next (pd : List Plan) (acc : List Nat) (a b w v : Nat)
    (hw : Tracks pd acc a w) (hv : Tracks pd acc b v) :
    Tracks pd (acc ++ [a]) b (Nat.land (Nat.land (joint (rowOf pd a) (rowOf pd b)) w) v) := by
  obtain ⟨w1, w2, w3⟩ := hw
  obtain ⟨v1, v2, v3⟩ := hv
  refine ⟨fun hc => ?_, lt_of_le_of_lt Nat.and_le_right v2, fun p hp hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (pairwise_two acc a b).mp hc
    change ((joint (rowOf pd a) (rowOf pd b) &&& w) &&& v).testBit _ = true
    rw [Nat.testBit_and, Nat.testBit_and, w1 h1, v1 h2, joint, pick_eq]
    change ((if compat a b = true then _ else _ : Nat).testBit _ && true && true) = true
    rw [if_pos h3, (duo_spec pd a b).1]; rfl
  · change ((joint (rowOf pd a) (rowOf pd b) &&& w) &&& v).testBit p = true at hx
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    rw [joint, pick_eq] at h1
    split_ifs at h1 with hc
    · have hd := (duo_spec pd a b).2 p hp h1
      have ha := w3 p hp h2
      have hb := v3 p hp h3
      refine ⟨fun h hh => ?_, (pairwise_two acc a b).mpr ⟨ha.2, hb.2, hd⟩⟩
      rcases List.mem_append.mp hh with hh | hh
      · exact ha.1 h hh
      · exact hb.1 h (List.mem_append_right _ hh)
    · simp at h1

theorem meet_tracks (pd : List Plan) (acc : List Nat) (a w : Nat) (hs W : List Nat)
    (hw : Tracks pd acc a w) (hW : List.Forall₂ (Tracks pd acc) hs W) :
    List.Forall₂ (Tracks pd (acc ++ [a])) hs (meet w (line (rowOf pd a) (hs.map (rowOf pd))) W) := by
  induction hW with
  | nil => exact List.Forall₂.nil
  | cons hv _ ih => exact List.Forall₂.cons (tracks_next pd acc a _ w _ hw hv) ih

theorem tracks_final (pd : List Plan) (acc : List Nat) (h w : Nat) (ht : Tracks pd acc h w)
    (hc : (acc ++ [h]).Pairwise fun a b => compat a b = true) (hF : w ≠ 2^pd.length) :
    ∃ p < pd.length, Nice pd p (acc ++ [h]) := by
  obtain ⟨h1, h2, h3⟩ := ht
  by_contra hno
  push Not at hno
  apply hF
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_two_pow]
  rcases lt_trichotomy n pd.length with hn | rfl | hn
  · rw [decide_eq_false (by omega)]
    by_contra hb
    exact hno n hn (h3 n hn (by simpa using hb))
  · rw [h1 hc]; simp
  · rw [decide_eq_false (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hn))

theorem choose_spec (pd : List Plan) (k : Nat) (hs acc W : List Nat)
    (hW : List.Forall₂ (Tracks pd acc) hs W)
    (h : choose (2^pd.length) k (triangle (hs.map (rowOf pd))) W = true)
    (l : List Nat) (hl : l.length = k+1) (hsub : l.Sublist hs)
    (hc : (acc ++ l).Pairwise fun a b => compat a b = true) :
    ∃ p < pd.length, Nice pd p (acc ++ l) := by
  induction k generalizing hs acc W l with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    have ha := hsub.subset List.mem_cons_self
    clear hsub
    induction hW with
    | nil => cases ha
    | @cons b w hs W hw _ ih =>
      change pick (pick (Nat.beq w (2^pd.length)) false true)
        (every (fun w => pick (Nat.beq w (2^pd.length)) false true) W) false = true at h
      rw [pick_eq, pick_eq] at h
      by_cases h1 : Nat.beq w (2^pd.length) = true
      · rw [if_pos h1] at h
        cases h
      · rw [if_neg h1, if_pos rfl] at h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact tracks_final pd acc a w hw hc fun hx => h1 ((beq_iff _ _).mpr hx)
        · exact ih h ha
  | succ k ih =>
    induction hW with
    | nil => cases hsub; cases hl
    | @cons a w hs W hw hW ihs =>
      change pick (pick (Nat.beq w 0) true (forceList (meet w (line (rowOf pd a)
        (hs.map (rowOf pd))) W) fun ws' => choose (2^pd.length) k (triangle (hs.map (rowOf pd))) ws'))
          (choose (2^pd.length) (k+1) (triangle (hs.map (rowOf pd))) W) false = true at h
      rw [pick_eq, pick_eq, forceList_eq] at h
      by_cases h0 : Nat.beq w 0 = true
      · rw [if_pos h0, if_pos rfl] at h
        cases hsub with
        | cons _ hsub => exact ihs h hsub
        | @cons_cons l' _ _ hsub =>
          have hp : (acc ++ [a]).Pairwise fun a b => compat a b = true :=
            hc.sublist ((List.Sublist.cons_cons a (List.nil_sublist l')).append_left acc)
          have := hw.1 hp
          rw [(beq_iff _ _).mp h0] at this
          simp at this
      · rw [if_neg h0] at h
        split_ifs at h with h1
        cases hsub with
        | cons _ hsub => exact ihs h hsub
        | @cons_cons l' _ _ hsub =>
          have := ih hs (acc ++ [a]) _ (meet_tracks pd acc a w hs W hw hW) h1 l' (by simpa using hl)
            hsub (by simpa using hc)
          simpa using this

theorem singles_tracks (pd : List Plan) (hs : List Nat) :
    List.Forall₂ (Tracks pd []) hs (singles (hs.map (rowOf pd))) := by
  induction hs with
  | nil => exact List.Forall₂.nil
  | cons h hs ih =>
    obtain ⟨h1, h2, h3⟩ := solo_spec pd h
    refine List.Forall₂.cons ⟨fun _ => h1, h2, fun p hp hb => ⟨?_, List.pairwise_singleton _ _⟩⟩ ih
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h3 p hp hb

def rankRows (pd : List Plan) (hs : List Nat) : (List Row → Bool) → Bool :=
  List.rec (fun k => k []) (fun h _ ih k => forceList (points h) fun b =>
    forceList (masks pd b) fun m => forceList (ranks m) fun r => ih fun rest => k ((h,r) :: rest)) hs

theorem rankRows_eq (pd : List Plan) (hs : List Nat) (k : List Row → Bool) :
    rankRows pd hs k = k (hs.map (rowOf pd)) := by
  induction hs generalizing k with
  | nil => rfl
  | cons h hs ih =>
    change forceList (points h) (fun b => forceList (masks pd b) fun m => forceList (ranks m)
      fun r => rankRows pd hs fun rest => k ((h,r) :: rest)) = _
    rw [forceList_eq, forceList_eq, forceList_eq, ih, ranks_eq, masks_eq, List.map_map]
    rfl

/- The same search with every list of masks packed into one number in base `B`. -/

def pack (B : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.mul B ih) a) l

def packs (B : Nat) (T : List (List Nat)) : List Nat := List.rec [] (fun r _ ih => pack B r :: ih) T

def ones (B : Nat) (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.add (Nat.mul B ih) 1) l

def test (top low W : Nat) : Bool :=
  force (Nat.land W top) fun a => Nat.beq (Nat.land a (Nat.add (Nat.land W low) low)) a

def chooseP (B one top low k : Nat) : List Nat → Nat → Bool :=
  Nat.rec (fun _ W => test top low W) (fun _ ih T =>
    List.rec (fun _ => true) (fun r rs rest W => force (Nat.div W B) fun ws =>
      force (Nat.mod W B) fun w => pick (pick (Nat.beq w 0) true
        (force (Nat.land (Nat.land r (Nat.mul w one)) ws) fun ws' => ih rs ws')) (rest ws) false) T) k

theorem land_split (s a b x y : Nat) (ha : a < 2^s) (hb : b < 2^s) :
    (2^s*x + a) &&& (2^s*y + b) = 2^s*(x &&& y) + (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left ha)]
  split_ifs <;> rw [Nat.testBit_and]

theorem split_inj (B a b x y : Nat) (ha : a < B) (hb : b < B) :
    B*x + a = B*y + b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· % B) h
    have h2 := congrArg (· / B) h
    have hB : 0 < B := by omega
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    simp only [Nat.mul_add_div hB, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem ones_mul (B c a : Nat) (l : List Nat) : c * ones B (a :: l) = B * (c * ones B l) + c := by
  change c * (B * ones B l + 1) = _
  ring

theorem field_test (L w : Nat) (hw : w < 2^(L+1)) :
    (w &&& 2^L) &&& ((w &&& (2^L-1)) + (2^L-1)) = w &&& 2^L ↔ w ≠ 2^L := by
  have hp : 0 < 2^L := Nat.two_pow_pos L
  have hs : 2^(L+1) = 2^L*2 := pow_succ 2 L
  have hm : w &&& (2^L-1) = w % 2^L := Nat.and_two_pow_sub_one_eq_mod w L
  have hlt : w % 2^L < 2^L := Nat.mod_lt _ hp
  have key : ∀ x, x < 2^(L+1) → (x.testBit L = true ↔ 2^L ≤ x) := by
    intro x hx
    constructor
    · intro h
      by_contra hlt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt)] at h
      cases h
    · intro h
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx
  have hbit : ∀ z, ((w &&& 2^L) &&& z = w &&& 2^L) ↔ (w.testBit L = true → z.testBit L = true) := by
    intro z
    constructor
    · intro h hb
      have := congrArg (Nat.testBit · L) h
      simpa [Nat.testBit_and, hb] using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hn : L = n
      · subst hn
        cases hb : w.testBit L
        · simp
        · simp [h hb]
      · simp [hn]
  rw [hbit, hm, key w hw, key _ (by omega)]
  have h1 := Nat.div_add_mod w (2^L)
  constructor
  · rintro h rfl
    have := h le_rfl
    rw [Nat.mod_self] at this
    omega
  · intro hne hle
    have h3 : w % 2^L = w - 2^L := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    omega

theorem test_eq (L : Nat) (W l : List Nat) (hW : ∀ w ∈ W, w < 2^(L+1)) (hl : W.length ≤ l.length) :
    test (2^L * ones (2^(L+1)) l) ((2^L-1) * ones (2^(L+1)) l) (pack (2^(L+1)) W) =
      every (fun w => pick (Nat.beq w (2^L)) false true) W := by
  have hp : 0 < 2^L := Nat.two_pow_pos L
  have hs : 2^(L+1) = 2^L*2 := pow_succ 2 L
  rw [test, force_eq, Bool.eq_iff_iff, beq_iff]
  change ((pack (2^(L+1)) W &&& _) &&& ((pack (2^(L+1)) W &&& _) + _) = pack (2^(L+1)) W &&& _) ↔ _
  induction W generalizing l with
  | nil =>
    change ((0 &&& _) &&& _ = 0 &&& _) ↔ true = true
    simp
  | cons w W ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      have hw := hW w List.mem_cons_self
      have ih := ih l (fun x hx => hW x (List.mem_cons_of_mem _ hx)) (by simpa using hl)
      have h1 : w &&& (2^L-1) < 2^L := lt_of_le_of_lt Nat.and_le_right (by omega)
      have h2 : w &&& 2^L < 2^(L+1) := lt_of_le_of_lt Nat.and_le_left hw
      rw [ones_mul, ones_mul]
      change ((2^(L+1) * pack (2^(L+1)) W + w) &&& _) &&& (((2^(L+1) * pack (2^(L+1)) W + w) &&& _) + _) =
        (2^(L+1) * pack (2^(L+1)) W + w) &&& _ ↔
          pick (pick (Nat.beq w (2^L)) false true) (every _ W) false = true
      rw [land_split _ _ _ _ _ hw (by omega), land_split _ _ _ _ _ hw (by omega),
        show ∀ x y a b c : Nat, c*x + a + (c*y + b) = c*(x+y) + (a+b) from fun x y a b c => by ring,
        land_split _ _ _ _ _ h2 (by omega),
        split_inj _ _ _ _ _ (lt_of_le_of_lt Nat.and_le_left h2) h2, ih, field_test L w hw,
        pick_eq, pick_eq]
      by_cases h : w = 2^L
      · rw [if_pos ((beq_iff _ _).mpr h)]; simp [h]
      · rw [if_neg (fun hx => h ((beq_iff _ _).mp hx))]; simp [h]

theorem meet_pack (s w : Nat) (r W l : List Nat) (hw : w < 2^s) (hr : ∀ e ∈ r, e < 2^s)
    (hW : ∀ v ∈ W, v < 2^s) (hl : W.length ≤ l.length) :
    Nat.land (Nat.land (pack (2^s) r) (Nat.mul w (ones (2^s) l))) (pack (2^s) W) =
      pack (2^s) (meet w r W) := by
  change (pack (2^s) r &&& w * ones (2^s) l) &&& pack (2^s) W = _
  induction r generalizing W l with
  | nil => change (0 &&& _) &&& _ = 0; simp
  | cons e r ih =>
    cases W with
    | nil => change _ &&& 0 = 0; simp
    | cons v W =>
      cases l with
      | nil => simp at hl
      | cons a l =>
        have ih := ih W l (fun x hx => hr x (List.mem_cons_of_mem _ hx))
          (fun x hx => hW x (List.mem_cons_of_mem _ hx)) (by simpa using hl)
        rw [ones_mul]
        change (2^s * pack (2^s) r + e &&& _) &&& (2^s * pack (2^s) W + v) =
          2^s * pack (2^s) (meet w r W) + (e &&& w &&& v)
        rw [land_split _ _ _ _ _ (hr e List.mem_cons_self) hw,
          land_split _ _ _ _ _ (lt_of_le_of_lt Nat.and_le_right hw) (hW v List.mem_cons_self), ih]

theorem meet_lt (N w : Nat) (r W : List Nat) (hW : ∀ v ∈ W, v < N) : ∀ v ∈ meet w r W, v < N := by
  induction r generalizing W with
  | nil => intro v hv; cases hv
  | cons e r ih =>
    cases W with
    | nil => intro v hv; cases hv
    | cons u W =>
      intro v hv
      change v ∈ (Nat.land (Nat.land e w) u) :: meet w r W at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lt_of_le_of_lt Nat.and_le_right (hW u List.mem_cons_self)
      · exact ih W (fun x hx => hW x (List.mem_cons_of_mem _ hx)) v hv

theorem meet_length (w : Nat) (r W : List Nat) : (meet w r W).length ≤ W.length := by
  induction r generalizing W with
  | nil => exact Nat.zero_le _
  | cons e r ih =>
    cases W with
    | nil => exact Nat.zero_le _
    | cons u W => exact Nat.succ_le_succ (ih W)

theorem chooseP_zero (B one top low k : Nat) (T : List Nat) :
    chooseP B one top low (k+1) T 0 = true := by
  induction T with
  | nil => rfl
  | cons r T ih =>
    change force (0 / B) (fun ws => force (0 % B) fun w => pick (pick (Nat.beq w 0) true
      (force (Nat.land (Nat.land r (Nat.mul w one)) ws) fun ws' => chooseP B one top low k T ws'))
        (chooseP B one top low (k+1) T ws) false) = true
    rw [force_eq, force_eq, Nat.zero_div, Nat.zero_mod, ih]
    rfl

theorem chooseP_eq (L k : Nat) (l : List Nat) (T : List (List Nat)) (W : List Nat)
    (hT : ∀ r ∈ T, ∀ e ∈ r, e < 2^(L+1)) (hW : ∀ w ∈ W, w < 2^(L+1)) (hl : W.length ≤ l.length) :
    chooseP (2^(L+1)) (ones (2^(L+1)) l) (2^L * ones (2^(L+1)) l) ((2^L-1) * ones (2^(L+1)) l) k
      (packs (2^(L+1)) T) (pack (2^(L+1)) W) = choose (2^L) k T W := by
  induction k generalizing T W with
  | zero => exact test_eq L W l hW hl
  | succ k ih =>
    induction T generalizing W with
    | nil => rfl
    | cons r T iht =>
      cases W with
      | nil => exact chooseP_zero ..
      | cons w W =>
        have hw := hW w List.mem_cons_self
        have hW' : ∀ x ∈ W, x < 2^(L+1) := fun x hx => hW x (List.mem_cons_of_mem _ hx)
        have hT' : ∀ r ∈ T, ∀ e ∈ r, e < 2^(L+1) := fun x hx => hT x (List.mem_cons_of_mem _ hx)
        have hl' : W.length ≤ l.length := Nat.le_of_succ_le hl
        have h1 : Nat.div (pack (2^(L+1)) (w :: W)) (2^(L+1)) = pack (2^(L+1)) W := by
          change (2^(L+1) * pack (2^(L+1)) W + w) / 2^(L+1) = _
          rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hw, Nat.add_zero]
        have h2 : Nat.mod (pack (2^(L+1)) (w :: W)) (2^(L+1)) = w := by
          change (2^(L+1) * pack (2^(L+1)) W + w) % 2^(L+1) = _
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
        change force (Nat.div (pack (2^(L+1)) (w :: W)) (2^(L+1))) (fun ws =>
          force (Nat.mod (pack (2^(L+1)) (w :: W)) (2^(L+1))) fun w => pick (pick (Nat.beq w 0) true
            (force (Nat.land (Nat.land (pack (2^(L+1)) r) (Nat.mul w (ones (2^(L+1)) l))) ws)
              fun ws' => chooseP _ _ _ _ k (packs (2^(L+1)) T) ws'))
                (chooseP _ _ _ _ (k+1) (packs (2^(L+1)) T) ws) false) =
          pick (pick (Nat.beq w 0) true (forceList (meet w r W) fun ws' => choose (2^L) k T ws'))
            (choose (2^L) (k+1) T W) false
        rw [force_eq, force_eq, force_eq, forceList_eq, h1, h2,
          meet_pack (L+1) w r W l hw (hT r List.mem_cons_self) hW' hl',
          ih T _ hT' (meet_lt _ w r W hW') (le_trans (meet_length w r W) hl'), iht W hT' hW' hl']

theorem duo_lt (r s : List Nat) : duo r s < 2^(r.length+1) := by
  induction r generalizing s with
  | nil => change 1 < 2^(0+1); decide
  | cons a r ih =>
    cases s with
    | nil => exact Nat.two_pow_pos _
    | cons b s => exact push_lt _ _ _ (ih s)

theorem triangle_lt (N : Nat) (l : List Row) (hl : ∀ x ∈ l, x.2.length = N) :
    ∀ r ∈ triangle l, ∀ e ∈ r, e < 2^(N+1) := by
  induction l with
  | nil => intro r hr; cases hr
  | cons x l ih =>
    intro r hr
    change r ∈ line x l :: triangle l at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · clear hr ih
      have hx := hl x List.mem_cons_self
      clear hl
      induction l with
      | nil => intro e he; cases he
      | cons y l ih =>
        intro e he
        change e ∈ joint x y :: line x l at he
        rcases List.mem_cons.mp he with rfl | he
        · rw [joint, pick_eq]
          split_ifs
          · rw [← hx]; exact duo_lt _ _
          · exact Nat.two_pow_pos _
        · exact ih e he
    · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) r hr

/- Numbers with many zero low digits are slow to look up in the cache of the kernel. Therefore
the packed number is carried together with its remainder modulo a prime, which is never read. -/

def tag (a : Nat) : Nat :=
  Nat.add (Nat.mul 18446744073709551616 a) (Nat.mod a 2305843009213693951)

def bare (X : Nat) : Nat := Nat.div X 18446744073709551616

theorem bare_tag (a : Nat) : bare (tag a) = a := by
  change (18446744073709551616 * a + a % 2305843009213693951) / 18446744073709551616 = a
  omega

def chooseT (B one top low k : Nat) : List Nat → Nat → Bool :=
  Nat.rec (fun _ X => Nat.beq (Nat.land (Nat.land (bare X) top)
      (Nat.add (Nat.land (bare X) low) low)) (Nat.land (bare X) top)) (fun _ ih T =>
    List.rec (fun _ => true) (fun r rs rest X => force (Nat.mod (bare X) B) fun w =>
      pick (pick (Nat.beq w 0) true
        (force (tag (Nat.land (Nat.land r (Nat.mul w one)) (Nat.div (bare X) B)))
          fun X' => ih rs X')) (force (tag (Nat.div (bare X) B)) fun X' => rest X') false) T) k

theorem chooseT_eq (B one top low k : Nat) (T : List Nat) (X : Nat) :
    chooseT B one top low k T X = chooseP B one top low k T (bare X) := by
  induction k generalizing T X with
  | zero =>
    change _ = test top low (bare X)
    rw [test, force_eq]; rfl
  | succ k ih =>
    induction T generalizing X with
    | nil => rfl
    | cons r T iht =>
      change force (Nat.mod (bare X) B) (fun w => pick (pick (Nat.beq w 0) true
        (force (tag (Nat.land (Nat.land r (Nat.mul w one)) (Nat.div (bare X) B)))
          fun X' => chooseT B one top low k T X'))
            (force (tag (Nat.div (bare X) B)) fun X' => chooseT B one top low (k+1) T X') false) =
        force (Nat.div (bare X) B) (fun ws => force (Nat.mod (bare X) B) fun w =>
          pick (pick (Nat.beq w 0) true
            (force (Nat.land (Nat.land r (Nat.mul w one)) ws) fun ws' =>
              chooseP B one top low k T ws')) (chooseP B one top low (k+1) T ws) false)
      simp only [force_eq, ih, iht, bare_tag]

/-- As `accept`, for all sets of `k+1` pairwise compatible blocks from `hs`. -/
def acceptMany (k : Nat) (base hs : List Nat) (n p : Nat) : Bool :=
  forceLists (base.map points) fun bs =>
    forceLists (thirteen.map fun i => points (near i base)) fun Js =>
      prepare Js bs (words n p) fun pd => rankRows pd hs fun rs =>
        force pd.length fun L => force (2^(L+1)) fun B => force (ones B hs) fun one =>
          force (2^L * one) fun top => force ((2^L-1) * one) fun low =>
            forceList (packs B (triangle rs)) fun T => force (tag (pack B (singles rs))) fun X =>
              chooseT B one top low k T X

theorem forall₂_left {R : Nat → Nat → Prop} {l m : List Nat} (h : List.Forall₂ R l m) :
    ∀ w ∈ m, ∃ x, R x w := by
  induction h with
  | nil => intro w hw; cases hw
  | cons h _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, h⟩
    · exact ih w hw

theorem acceptMany_spec (k : Nat) (base hs : List Nat) (n p : Nat)
    (h : acceptMany k base hs n p = true) (l : List Nat) (hl : l.length = k+1)
    (hsub : l.Sublist hs) (hc : l.Pairwise fun a b => compat a b = true) :
    ∃ q cs, Colored q (base ++ l) cs := by
  rw [acceptMany, forceLists_eq, forceLists_eq] at h
  obtain ⟨pd, hk, hr⟩ := prepare_spec _ _ _ _ h
  rw [rankRows_eq, force_eq, force_eq, force_eq, force_eq, force_eq, forceList_eq, force_eq,
    chooseT_eq, bare_tag, chooseP_eq pd.length k hs _ _ (triangle_lt _ _ ?_) ?_ ?_] at hk
  rotate_left
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact List.length_map _
  · intro w hw
    obtain ⟨x, ht⟩ := forall₂_left (singles_tracks pd hs) w hw
    exact ht.2.1
  · exact (singles_tracks pd hs).length_eq.symm.le
  obtain ⟨p, hp, h1, h2⟩ := choose_spec pd k hs [] _ (singles_tracks pd hs) hk l hl hsub hc
  rw [List.nil_append] at h1 h2
  have hs : ∀ x, shade pd x p = rank (value pd[p] x) := by
    intro x
    simp [shade, hp]
  have he := extend base pd[p] (hr _ (List.getElem_mem hp))
    (l.map fun x => (x, rank (value pd[p] x) - 1)) ?_ ?_
  · rwa [List.map_map, show (Prod.fst ∘ fun x => (x, rank (value pd[p] x) - 1)) = id from rfl,
      List.map_id] at he
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact rank_spec _ (extra_lt ..) (hs x ▸ h1 x hx)
  · rw [List.pairwise_map]
    refine h2.imp_of_mem fun {a b} ha hb hab heq => hab ?_
    have ha := h1 a ha
    have hb := h1 b hb
    rw [hs] at ha hb ⊢
    rw [hs]
    change rank (value pd[p] a) - 1 = rank (value pd[p] b) - 1 at heq
    omega

end StarPairSearch


/- Connection with the pruned enumeration of the preceding reduction. -/

namespace StarPairSearch

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def start : List Nat := [2055,25,97,385,1537]

def highs : List Nat :=
  [4106, 4108, 4114, 4116, 4130, 4132, 4136, 4144, 4162, 4164, 4168, 4176, 4226, 4228, 4232, 4240,
    4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864,
    5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168]

def lows : List Nat := [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328]

def compatible (a b : Nat) : Bool :=
  let common := a &&& b
  (common &&& (common-1)) == 0

theorem compat_eq (a b : Nat) : compat a b = compatible a b := by
  rw [compat, force_eq, Bool.eq_iff_iff, beq_iff]
  change _ ↔ ((a &&& b) &&& ((a &&& b) - 1) == 0) = true
  rw [beq_iff_eq]
  rfl

def sieve (f : Nat → Bool) (l : List Nat) : List Nat :=
  List.rec [] (fun a _ ih => pick (f a) (a :: ih) ih) l

theorem sieve_eq (f : Nat → Bool) (l : List Nat) : sieve f l = l.filter f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (a :: sieve f l) (sieve f l) = _
    rw [pick_eq, ih, List.filter_cons]

theorem highs_sorted : highs.Pairwise (· < ·) := by decide +kernel

theorem highs_small : ∀ m ∈ highs, m < 8192 := by decide +kernel

theorem start_small : ∀ m ∈ start, m < 8192 := by decide +kernel

theorem of_sorted {P : Nat → Nat → Prop} (l : List Nat) (hP : l.Pairwise P)
    (hs : l.Pairwise (· < ·)) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : P a b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hP hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact hP.1 b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · have := hs.1 a ha'; omega
      · exact ih hP.2 hs.2 ha' hb

theorem available_transfer (nb : Nat → List Nat → Nat) (h0 : ∀ i, nb i [] = 0)
    (hs : ∀ i b L, nb i (b :: L) = if b.testBit i then b ||| nb i L else nb i L)
    {L : List Nat} {f g c : Nat} (h : (colorRows L c).all (available L f g) = true) :
    (colorRows L c).all (fun R => Nat.blt R.2 13 && (List.range 13).all fun i =>
      !R.1.testBit i || (partner f g R.2 i == i) ||
        (nb i L).testBit (partner f g R.2 i)) = true := by
  have he : ∀ i L, nb i L = neighbors i L := by
    intro i L
    induction L with
    | nil => exact h0 i
    | cons b L ih => rw [hs, ih]; rfl
  simp only [he]
  exact h

theorem small_of {l : List Nat} (h : every (fun a => Nat.blt a 8192) l = true) :
    ∀ m ∈ l, m < 8192 := by
  rw [every_eq, List.all_eq_true] at h
  exact fun m hm => Nat.blt_eq.mp (h m hm)

/-- A colored list in the format of the preceding reduction. -/
theorem packed_good (q : Nat) (G : List Nat) (cs : List (Nat × Nat)) (hG : ∀ m ∈ G, m < 8192)
    (hc : Colored q (start ++ G) cs) : ∃ f g c, permOK f g = true ∧
      (colorRows (start ++ G) c).Pairwise agree ∧
      (colorRows (start ++ G) c).all (available (start ++ G) f g) = true :=
  certificate q _ cs (fun m hm => (List.mem_append.mp hm).elim (start_small m) (hG m)) hc

def next (pool : List Nat) (m : Nat) : List Nat :=
  pool.filter fun b => Nat.blt m b && compatible m b

def nextFast (pool : List Nat) (m : Nat) : List Nat :=
  sieve (fun b => pick (Nat.blt m b) (compat m b) false) pool

theorem nextFast_eq (pool : List Nat) (m : Nat) : nextFast pool m = next pool m := by
  rw [nextFast, sieve_eq, next]
  congr 1
  funext b
  rw [pick_eq, compat_eq]
  cases Nat.blt m b <;> rfl

def increasing (l : List Nat) : Bool :=
  List.rec true (fun a l ih => pick (every (fun b => Nat.blt a b) l) ih false) l

theorem increasing_spec (l : List Nat) (h : increasing l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    change pick (every (fun b => Nat.blt a b) l) (increasing l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    rw [every_eq, List.all_eq_true] at h1
    exact List.Pairwise.cons (fun b hb => Nat.blt_eq.mp (h1 b hb)) (ih h)

theorem lows_sorted : lows.Pairwise (· < ·) := increasing_spec _ (by decide +kernel)

theorem lows_small : ∀ m ∈ lows, m < 8192 := small_of (by decide +kernel)

theorem remaining_sub (xs l : List Nat) : (xs.foldl next l).Sublist l := by
  induction xs generalizing l with
  | nil => exact List.Sublist.refl _
  | cons a xs ih => exact (ih _).trans List.filter_sublist

theorem pool_transfer {l : List Nat} (hl : l = lows) {xs : List Nat} {a : Nat}
    (ha : a ∈ xs.foldl next l) : a ∈ xs.foldl next lows := hl ▸ ha

/-- `hi+2` high blocks remain. -/
def leaf (hi : Nat) (xs _pool : List Nat) (n p : Nat) : Bool :=
  pick (every (fun a => Nat.blt a 8192) xs)
    (forceList (sieve (fun m => every (fun b => compat b m) xs) highs) fun hs =>
      acceptMany (hi+1) (start ++ xs) hs n p) false

/-- The enumeration of the preceding reduction lists compatible extensions in increasing order. -/
theorem grow_transfer (test : List Nat → Bool)
    (g : Nat → List Nat → List Nat → List (List Nat)) (h0 : ∀ i p, g 0 i p = [i])
    (hs : ∀ n i p, g (n+1) i p = p.flatMap fun x =>
      if test (i ++ [x]) then g n (i ++ [x]) (p.filter fun k => Nat.blt x k && compatible x k)
      else [])
    (n : Nat) (i p G : List Nat) (hp : p.Pairwise (· < ·)) (hG : G ∈ g n i p) :
    ∃ l, G = i ++ l ∧ l.length = n ∧ l.Sublist p ∧ l.Pairwise fun a b => compat a b = true := by
  induction n generalizing i p with
  | zero =>
    rw [h0] at hG
    exact ⟨[], by simpa using hG, rfl, List.nil_sublist _, List.Pairwise.nil⟩
  | succ n ih =>
    rw [hs] at hG
    obtain ⟨x, hx, hG⟩ := List.mem_flatMap.mp hG
    split_ifs at hG
    · obtain ⟨l, rfl, hl, hsub, hc⟩ := ih _ _ (hp.sublist List.filter_sublist) hG
      have hall : ∀ k ∈ l, Nat.blt x k = true ∧ compatible x k = true := fun k hk =>
        Bool.and_eq_true_iff.mp (List.mem_filter.mp (hsub.subset hk)).2
      refine ⟨x :: l, by simp, by simp [hl], ?_, List.Pairwise.cons (fun k hk => ?_) hc⟩
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
        refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
        refine List.Sublist.cons_cons x ?_
        have h1 : l.Sublist (s ++ x :: t) := hsub.trans List.filter_sublist
        rw [List.pairwise_append] at hp
        have h2 : l.filter (fun k => Nat.blt x k) = l :=
          List.filter_eq_self.mpr fun k hk => (hall k hk).1
        have h3 := h1.filter (fun k => Nat.blt x k)
        rw [h2, List.filter_append] at h3
        have h4 : s.filter (fun k => Nat.blt x k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk hlt
          have := hp.2.2 k hk x List.mem_cons_self
          have := Nat.blt_eq.mp hlt
          omega
        rw [h4, List.nil_append, List.filter_cons, if_neg (by simp [Nat.blt_eq])] at h3
        exact h3.trans List.filter_sublist
      · rw [compat_eq]; exact (hall k hk).2
    · cases hG

theorem leaf_spec (hi : Nat) (xs : List Nat) (n p : Nat)
    (h : leaf hi xs (xs.foldl next lows) n p = true) :
    Classical.choose mixed_path_spec 0 hi xs := by
  refine (Classical.choose_spec mixed_path_spec 0 hi xs).mpr ?_
  intro _ lo hlo G hG _
  have h1 := List.mem_singleton.mp hlo
  subst h1
  rw [leaf, pick_eq, forceList_eq] at h
  split_ifs at h with hsm
  rw [← E19StarZeroBridge12.E19StarInsideZeroPairCoverage.highRemaining_eq] at hG
  obtain ⟨l, hGl, hl, hsub, hc⟩ := grow_transfer _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ _ _ _
    (highs_sorted.sublist List.filter_sublist) hG
  have hsub' : l.Sublist (highs.filter fun m => lo.all fun b => Nat.blt b m && compatible b m) := hsub
  have hfit : l.Sublist (sieve (fun m => every (fun b => compat b m) lo) highs) := by
    rw [sieve_eq]
    have hall : l.filter (fun m => every (fun b => compat b m) lo) = l := by
      refine List.filter_eq_self.mpr fun m hm => ?_
      rw [every_eq, List.all_eq_true]
      intro k hk
      rw [compat_eq]
      exact (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (List.mem_filter.mp (hsub'.subset hm)).2 k hk)).2
    rw [← hall]
    exact (hsub'.trans List.filter_sublist).filter _
  obtain ⟨q, cs, hcol⟩ := acceptMany_spec _ _ _ _ _ h l hl hfit hc
  rw [List.append_assoc, ← hGl] at hcol
  have hsmall : ∀ m ∈ G, m < 8192 := by
    intro m hm
    rw [hGl] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact small_of hsm m hm
    · exact highs_small _ (List.mem_filter.mp (hsub'.subset hm)).1
  obtain ⟨f, g, c, h1, h2, h3⟩ := packed_good q G cs hsmall hcol
  refine Or.inr ⟨f, g, c, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩, ?_⟩
  · exact decide_eq_true h2
  · exact available_transfer _ (fun _ => rfl) (fun _ _ _ => rfl) h3


/- Search trees over the canonical prefixes. -/

def mapped {f : Nat → Nat} {l m : List Nat} (_ : l.map f = m) : Nat → Nat := f

/-- The packed symmetry with index `i`. -/
def codeAt : Nat → Nat := mapped E19StarZeroBridge12.E19StarInsideCodeIndex.sameCodes

def weight : List Nat → Nat
  | [] => 0
  | a :: xs => a * (8192 ^ xs.length) + weight xs

def relabel (code mask : Nat) : Nat :=
  (List.range 13).foldr (fun i s =>
    if mask.testBit i then (1 <<< ((code >>> (4*i)) % 16 % 13)) ||| s else s) 0

def skip (xs : List Nat) (i : Nat) : Bool :=
  Nat.blt i 2303 && Nat.blt
    (weight ((xs.map (relabel (codeAt i))).dedup.insertionSort (· ≤ ·))) (weight xs)

def relabelFrom (code mask : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun i _ ih => pick (bit mask i)
    (Nat.lor (one (Nat.mod (dig code i) 13)) ih) ih) l

theorem relabelFrom_eq (code mask : Nat) : relabelFrom code mask thirteen = relabel code mask := by
  have key : ∀ l : List Nat, relabelFrom code mask l = l.foldr (fun i s =>
      if mask.testBit i then (1 <<< ((code >>> (4*i)) % 16 % 13)) ||| s else s) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      change pick (bit mask i) (2^((code >>> (4*i)) % 16 % 13) ||| relabelFrom code mask l)
        (relabelFrom code mask l) = _
      rw [pick_eq, bit_eq, ih, List.foldr_cons, Nat.one_shiftLeft]
  exact key thirteen

def insert (a : Nat) (l : List Nat) : List Nat :=
  List.rec [a] (fun b l ih => pick (Nat.ble a b) (a :: b :: l) (b :: ih)) l

theorem insert_perm (a : Nat) (l : List Nat) : (insert a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    change (pick (Nat.ble a b) (a :: b :: l) (b :: insert a l)).Perm _
    rw [pick_eq]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap _ _ _)

def relabelSort (code : Nat) (xs : List Nat) : List Nat :=
  List.rec [] (fun m _ ih => force (relabelFrom code m thirteen) fun a => insert a ih) xs

theorem relabelSort_perm (code : Nat) (xs : List Nat) :
    (relabelSort code xs).Perm (xs.map (relabel code)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons m xs ih =>
    change (force (relabelFrom code m thirteen) fun a => insert a (relabelSort code xs)).Perm _
    rw [force_eq, relabelFrom_eq]
    exact (insert_perm _ _).trans (ih.cons _)

def total (l : List Nat) : Nat :=
  List.rec 0 (fun a l ih => Nat.add (Nat.mul a (Nat.pow 8192 l.length)) ih) l

theorem total_eq (l : List Nat) : total l = weight l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a * 8192 ^ l.length + total l = _
    rw [ih]; rfl

/-- The symmetry `i` maps `xs` to a smaller list. -/
def smaller (xs : List Nat) (i : Nat) : Bool :=
  pick (Nat.blt i 2303) (force (codeAt i) fun code => forceList (relabelSort code xs) fun l =>
    pick (increasing l) (Nat.blt (total l) (total xs)) false) false

theorem smaller_spec (xs : List Nat) (i : Nat) (h : smaller xs i = true) : skip xs i = true := by
  rw [smaller, pick_eq, force_eq, forceList_eq, pick_eq] at h
  split_ifs at h with h1 h2
  have hs := increasing_spec _ h2
  have hp := relabelSort_perm (codeAt i) xs
  have hnd : (xs.map (relabel (codeAt i))).Nodup :=
    hp.nodup_iff.mp (hs.imp fun h => Nat.ne_of_lt h)
  have he : (xs.map (relabel (codeAt i))).dedup.insertionSort (· ≤ ·) =
      relabelSort (codeAt i) xs := by
    rw [hnd.dedup]
    exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => Nat.le_antisymm)
      (List.pairwise_insertionSort _ _) (hs.imp Nat.le_of_lt)
      ((List.perm_insertionSort _ _).trans hp.symm)
  rw [skip, h1, he, ← total_eq, ← total_eq, h]
  rfl

def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

theorem zipAll_transfer (za : (Nat → Nat → Bool) → List Nat → List Nat → Bool)
    (h0 : ∀ f, za f [] [] = true)
    (hs : ∀ f a as b bs, za f (a :: as) (b :: bs) = (f a b && za f as bs))
    {f g : Nat → Nat → Bool} (hf : ∀ a b, f a b = g a b) {pool pool' steps : List Nat}
    (hp : pool = pool') (h : zipAll g pool' steps = true) : za f pool steps = true := by
  subst hp
  induction pool generalizing steps with
  | nil => cases steps with
    | nil => exact h0 f
    | cons b bs => cases h
  | cons a as ih => cases steps with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (show (g a b && zipAll g as bs) = true from h)
      rw [hs, hf, h1, ih h2]; rfl

theorem weight_transfer (w : List Nat → Nat) (h0 : w [] = 0)
    (hs : ∀ a xs, w (a :: xs) = a * (8192 ^ xs.length) + w xs) (l : List Nat) :
    w l = weight l := by
  induction l with
  | nil => exact h0
  | cons a l ih => rw [hs, ih]; rfl

theorem childCheck_transfer (w : List Nat → Nat) (h0 : w [] = 0)
    (hs : ∀ a xs, w (a :: xs) = a * (8192 ^ xs.length) + w xs) (xs sel : List Nat) (m code : Nat) :
    (if code = 0 then sel.contains m else (Nat.blt (code-1) 2303 && Nat.blt
      (w (((xs ++ [m]).map (relabel (codeAt (code-1)))).dedup.insertionSort (· ≤ ·)))
      (w (xs ++ [m])))) = if code = 0 then sel.contains m else skip (xs ++ [m]) (code-1) := by
  simp only [weight_transfer w h0 hs]
  rfl

def childCheck (xs selected : List Nat) (m code : Nat) : Bool :=
  if code = 0 then selected.contains m else skip (xs ++ [m]) (code-1)

/-- A leaf stores its labelings; a node stores one twelve-bit entry for each candidate. -/
inductive Tree where
  | done : Nat → Nat → Tree
  | node : Nat → List Tree → Tree

def stepsOf (pool : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun _ _ ih p => Nat.mod p 4096 :: ih (Nat.shiftRight p 12)) pool

def kids (pool : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun m _ ih p =>
    if Nat.mod p 4096 = 0 then m :: ih (Nat.shiftRight p 12) else ih (Nat.shiftRight p 12)) pool

def walk (f : Nat → Tree → Bool) (xs pool : List Nat) : Nat → List Tree → Bool :=
  List.rec (fun _ _ => true) (fun m _ ih p ts =>
    Nat.rec (List.rec false (fun t tr _ => pick (f m t) (ih (Nat.shiftRight p 12) tr) false) ts)
      (fun i _ => pick (smaller (xs ++ [m]) i) (ih (Nat.shiftRight p 12) ts) false)
      (Nat.mod p 4096)) pool

theorem walk_spec (f : Nat → Tree → Bool) (xs pool : List Nat) (p : Nat) (ts : List Tree)
    (h : walk f xs pool p ts = true) :
    (∀ m ∈ kids pool p, ∃ t, f m t = true) ∧ ∀ sel : List Nat, (∀ m ∈ kids pool p, m ∈ sel) →
      zipAll (childCheck xs sel) pool (stepsOf pool p) = true := by
  induction pool generalizing p ts with
  | nil => exact ⟨by simp [kids], fun _ _ => rfl⟩
  | cons m pool ih =>
    have hk : kids (m :: pool) p = if Nat.mod p 4096 = 0 then m :: kids pool (Nat.shiftRight p 12)
        else kids pool (Nat.shiftRight p 12) := rfl
    have hz : ∀ sel, zipAll (childCheck xs sel) (m :: pool) (stepsOf (m :: pool) p) =
        (childCheck xs sel m (Nat.mod p 4096) &&
          zipAll (childCheck xs sel) pool (stepsOf pool (Nat.shiftRight p 12))) := fun _ => rfl
    have hw : walk f xs (m :: pool) p ts = Nat.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) false
          (fun t tr _ => pick (f m t) (walk f xs pool (Nat.shiftRight p 12) tr) false) ts)
        (fun i _ => pick (smaller (xs ++ [m]) i) (walk f xs pool (Nat.shiftRight p 12) ts) false)
        (Nat.mod p 4096) := rfl
    rw [hw] at h
    rw [hk]
    simp only [hz]
    generalize Nat.mod p 4096 = s at h ⊢
    cases s with
    | zero =>
      cases ts with
      | nil => cases h
      | cons t tr =>
        change pick (f m t) (walk f xs pool (Nat.shiftRight p 12) tr) false = true at h
        rw [pick_eq] at h
        by_cases ht : f m t = true
        · rw [if_pos ht] at h
          obtain ⟨h1, h2⟩ := ih _ _ h
          rw [if_pos rfl]
          refine ⟨fun k hk => ?_, fun sel hs => ?_⟩
          · rcases List.mem_cons.mp hk with rfl | hk
            · exact ⟨t, ht⟩
            · exact h1 k hk
          · rw [h2 sel fun k hk => hs k (List.mem_cons_of_mem _ hk), Bool.and_true, childCheck,
              if_pos rfl]
            exact List.contains_iff_mem.mpr (hs m List.mem_cons_self)
        · rw [if_neg ht] at h; cases h
    | succ i =>
      change pick (smaller (xs ++ [m]) i) (walk f xs pool (Nat.shiftRight p 12) ts) false = true at h
      rw [pick_eq] at h
      by_cases ht : smaller (xs ++ [m]) i = true
      · rw [if_pos ht] at h
        obtain ⟨h1, h2⟩ := ih _ _ h
        rw [if_neg (Nat.succ_ne_zero i)]
        refine ⟨h1, fun sel hs => ?_⟩
        rw [h2 sel hs, Bool.and_true, childCheck, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
        exact smaller_spec _ _ ht
      · rw [if_neg ht] at h; cases h

def search (ok : Nat → List Nat → List Nat → Nat → Nat → Bool) (d : Nat) :
    List Nat → List Nat → Tree → Bool :=
  Nat.rec (fun xs pool t => Tree.casesOn t (fun n p => ok 0 xs pool n p) (fun _ _ => false))
    (fun r ih xs pool t => Tree.casesOn t (fun n p => ok (r+1) xs pool n p) (fun p ts =>
      walk (fun m t' => forceList (nextFast pool m) fun pool' =>
        forceList (xs ++ [m]) fun xs' => ih xs' pool' t') xs pool p ts)) d

/-- Every completion of `xs` by `d` further low blocks and `hi+2` high blocks is good. -/
def Done (hi d : Nat) (xs : List Nat) : Prop := Classical.choose mixed_path_spec d hi xs

theorem search_spec (hi : Nat) (ok : Nat → List Nat → List Nat → Nat → Nat → Bool)
    (hok : ∀ d xs n p, ok d xs (xs.foldl next lows) n p = true → Done hi d xs) (d : Nat)
    (xs : List Nat) (t : Tree) (h : search ok d xs (xs.foldl next lows) t = true) : Done hi d xs := by
  induction d generalizing xs t with
  | zero =>
    cases t with
    | done n p => exact hok 0 xs n p h
    | node p ts => cases h
  | succ d ih =>
    cases t with
    | done n p => exact hok (d+1) xs n p h
    | node p ts =>
      change walk (fun m t' => forceList (nextFast (xs.foldl next lows) m) fun pool' =>
        forceList (xs ++ [m]) fun xs' => search ok d xs' pool' t') xs (xs.foldl next lows) p ts
          = true at h
      obtain ⟨h1, h2⟩ := walk_spec _ _ _ _ _ h
      refine mixed_path_of_low_children d hi xs (kids (xs.foldl next lows) p)
        (stepsOf (xs.foldl next lows) p) (zipAll_transfer _ (fun _ => rfl)
          (fun _ _ _ _ _ => rfl) (childCheck_transfer _ rfl (fun _ _ => rfl) _ _) rfl
          (h2 _ fun _ h => h)) fun m hm => ?_
      obtain ⟨t', ht⟩ := h1 m hm
      rw [forceList_eq, forceList_eq, nextFast_eq] at ht
      apply ih _ t'
      rw [List.foldl_append]
      exact ht

def pickAt {α : Type} (l : List α) : Nat → Option α :=
  List.rec (fun _ => none) (fun a _ ih n => Nat.rec (some a) (fun m _ => ih m) n) l

theorem pickAt_mem {α : Type} (l : List α) (n : Nat) (a : α) (h : pickAt l n = some a) : a ∈ l := by
  induction l generalizing n with
  | nil => cases h
  | cons b l ih =>
    cases n with
    | zero => cases h; exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih n h)

def same (l : List Nat) : List Nat → Bool :=
  List.rec (fun m => List.rec true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec false (fun b m _ => pick (Nat.beq a b) (ih m) false) m) l

theorem same_eq (l m : List Nat) (h : same l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b m => cases h
  | cons a l ih => cases m with
    | nil => cases h
    | cons b m =>
      change pick (Nat.beq a b) (same l m) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h1
      rw [(beq_iff _ _).mp h1, ih m h]

abbrev Key := Nat × List Nat

/-- Accept a leaf by its labelings. -/
def known (hi d : Nat) (xs pool : List Nat) (n p : Nat) : Bool :=
  Nat.rec (leaf hi xs pool n p) (fun _ _ => false) d

theorem known_spec (hi d : Nat) (xs : List Nat) (n p : Nat)
    (h : known hi d xs (xs.foldl next lows) n p = true) : Done hi d xs := by
  cases d with
  | zero => exact leaf_spec hi xs n p h
  | succ d => cases h

/-- Accept a branch by its position in the list `cuts`. -/
def lookup (cuts : List (List Key)) (d : Nat) (xs _pool : List Nat) (n p : Nat) : Bool :=
  Option.rec false (fun g => Option.rec false
    (fun c => pick (Nat.beq c.1 d) (same c.2 xs) false) (pickAt g p)) (pickAt cuts n)

theorem lookup_spec (hi : Nat) (cuts : List (List Key))
    (hc : ∀ g ∈ cuts, ∀ c ∈ g, Done hi c.1 c.2) (d : Nat) (xs pool : List Nat) (n p : Nat)
    (h : lookup cuts d xs pool n p = true) : Done hi d xs := by
  unfold lookup at h
  cases hg : pickAt cuts n with
  | none => rw [hg] at h; cases h
  | some g =>
    rw [hg] at h
    change Option.rec (motive := fun _ => Bool) false
      (fun c => pick (Nat.beq c.1 d) (same c.2 xs) false) (pickAt g p) = true at h
    cases hk : pickAt g p with
    | none => rw [hk] at h; cases h
    | some c =>
      rw [hk] at h
      change pick (Nat.beq c.1 d) (same c.2 xs) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h1
      have hd := hc g (pickAt_mem _ _ _ hg) c (pickAt_mem _ _ _ hk)
      rwa [(beq_iff _ _).mp h1, same_eq _ _ h] at hd

theorem finish_by (hi : Nat) (ok : Nat → List Nat → List Nat → Nat → Nat → Bool)
    (hok : ∀ d xs n p, ok d xs (xs.foldl next lows) n p = true → Done hi d xs)
    (d : Nat) (xs : List Nat) (t : Tree)
    (h : forceList (xs.foldl nextFast lows) (fun pool => search ok d xs pool t) = true) :
    Done hi d xs := by
  rw [forceList_eq] at h
  have hf : nextFast = next := funext fun p => funext fun m => nextFast_eq p m
  rw [hf] at h
  exact search_spec hi _ hok d xs t h

theorem finish (hi : Nat) (cuts : List (List Key)) (hc : ∀ g ∈ cuts, ∀ c ∈ g, Done hi c.1 c.2)
    (d : Nat) (xs : List Nat) (t : Tree)
    (h : forceList (xs.foldl nextFast lows) (fun pool => search (lookup cuts) d xs pool t) = true) :
    Done hi d xs :=
  finish_by hi _ (fun d xs n p => lookup_spec hi cuts hc d xs _ n p) d xs t h

/-- Check several branches, each given by its depth, its prefix and its search tree. -/
def batch (hi : Nat) (l : List (Nat × List Nat × Tree)) : Bool :=
  List.rec true (fun c _ ih => pick (forceList (c.2.1.foldl nextFast lows) fun pool =>
    search (known hi) c.1 c.2.1 pool c.2.2) ih false) l

def keys (l : List (Nat × List Nat × Tree)) : List (Nat × List Nat) := l.map fun c => (c.1, c.2.1)

theorem batch_spec (hi : Nat) (l : List (Nat × List Nat × Tree)) (h : batch hi l = true) :
    ∀ c ∈ keys l, Done hi c.1 c.2 := by
  induction l with
  | nil => simp [keys]
  | cons a l ih =>
    change pick (forceList (a.2.1.foldl nextFast lows) fun pool =>
      search (known hi) a.1 a.2.1 pool a.2.2) (batch hi l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact finish_by hi _ (known_spec hi) _ _ _ h1
    · exact ih h c hc

end StarPairSearch

namespace StarPairSearch

def t1_0 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 76, 82], .done 9 0x53ca487692bb57a634c98296c34a528b79b6a35c78242a475c3b869976c5a2834b83a469cb25797c35286ba4ac8753b4692),
(0, [42, 52, 76, 146], .done 8 0x25ab987c6347b63254ca98976b425a3c872638a54b9c8456b2a9c37256c8b947a37c235a46b89265c74a3b98),
(0, [42, 52, 76, 208], .done 9 0x73ca564928b359ca8b7264c8b74a62593b95376c8a24956c38ab7422479bc856a3a5789462b3c946ca52387b849b652a7c3),
(0, [42, 52, 76, 642], .done 9 0x3c478ab9562ca2b36798547c24a96b5384bac6758239c792a56843bba49256c87329458367acb25c6a98473b485a7b36c92),
(0, [42, 52, 76, 644], .done 9 0xc4a2678b93575c43b9862a7a48b395c268a429653bc7c52387469ba8c6a7924b3539ac7648b258c745a6b93286bc7a93425),
(0, [42, 52, 76, 648], .done 8 0x427ba3c596827c689543ab8a2c697345bc5473b8269a823a97bc65436ba4798c25a7359682b4cb5a324678c9),
(0, [42, 52, 76, 656], .done 8 0x4928675bc3a6ba5274983c7526cb3948a395cb27864a56c3427a9b89623c54b87a85a63792bc48a7923c6b54),
(0, [42, 52, 76, 2128], .done 9 0x3cab84627957a92b8c65346b4c857a3299b857c24a362a8b6c359473c596ba8742c2b8a45679328a4c635b79ab63475928c),
(0, [42, 52, 76, 2184], .done 9 0xc3287695ab4285ca97b34679b8325ac642549b6a38c78ac2769345b3ac6b9284575ca73628b94938675ba24c3ac578b9462),
(0, [42, 52, 76, 2192], .done 9 0x5b243ca7689a5368c9427b79b6243c85a83a9c254b763ac58724b9648a596723cb9352c76a48b49a8c3b627525a78b49c36),
(0, [42, 52, 76, 2688], .done 9 0x7b2358a649c7c8b5a9624384672a93bc549abc236785928c4a53b762ba3c5867498a2b5437c6963b9842c7a57c9524a368b),
(0, [42, 52, 140, 146], .done 9 0x564ab79382c4c79a632b858c95ba24763b2a698435c7c27a4b5698393a45b768c29286c5a37b4c53b824796a68c2a743b59),
(0, [42, 52, 140, 194], .done 9 0x749c2a58b63c524983b76a8ca3792465b289a63cb574b7284593ac6b46a23c7859837ac56b24952cb4873a69c8a4962753b),
(0, [42, 52, 140, 208], .done 9 0xa76c3594b286b94ca53782934acb6728528c79465ba3284c67a593bab986c75243b7543c8a926b5824a3c97693a65c7482b),
(0, [42, 52, 140, 274], .done 8 0x25a79c8643bc65a4279b8335b487c96a2a486b2957c37a4c6258b39846a3b2c597823945a67bc7b62945ca38),
(0, [42, 52, 140, 322], .done 9 0x984b6c3a2574ba5798263c259ba3467c8487523b96acb56a2c497838a23c5b4679b53428a6c798a36b52c4798ba7695234c),
(0, [42, 52, 140, 324], .done 8 0x5c62a98374b35847c29b6aa6495b83c27a3968c5724b8a3675bc429b36952a748ca36c987b2455bc842a7963),
(0, [42, 52, 140, 328], .done 9 0xa4583c96b72345a6c9827bc3b25978a46823a6c5794bb75a926483c865a97b234c27c83965ba4375296cb4a848763ab5c92),
(0, [42, 52, 140, 336], .done 9 0x2b45863a97c3a5967b428c2394c7b8a654cb39a28675c37a82b9564687a439c5b2386cab4257939c76b48a2584697b5a2c3),
(0, [42, 52, 140, 530], .done 9 0xb7962a4385cc4a69857b2379b5c238a46b3478625a9c83b9a7c2654695abc237485a87b36924cc5498b27a63269457c8ba3),
(0, [42, 52, 140, 578], .done 9 0x7694c2b83a5528467cab39b58724c63a9a3c74b86952b932456c87ac25a3647b89875a63bc924a2764c3895b738524a9cb6),
(0, [42, 52, 140, 580], .done 9 0x48ab723956c5cb9823746a36cb24975a8254ca9638b784ca6329b57826ca379b54358b62ac47989a6c7b432545c6b3a8279),
(0, [42, 52, 140, 584], .done 8 0x926cb587a436253b784a9c47b8a952c36b748a62395c798b24a36c52698a374cb52bc54786a93c2438b59a76),
(0, [42, 52, 140, 592], .done 8 0x83cba926754a579482b6c3b7345a89c62a3b47986c258a576932bc4a942b637c582c4863b59a729574ca836b),
(0, [42, 52, 140, 642], .done 9 0x4253c967ba875c38b6294a786b9c5a32484a36cb75926c32a87b594cb9527364a84ba8793526c6958a74cb327a6b5c24398)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_0 : ∀ c ∈ keys t1_0, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_1 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 140, 656], .done 8 0x5843b2a9c678a69b732c545cb87a396423649c72b8a5c4357b26a984a83bc76952c3b846795a292748b6a53c),
(0, [42, 52, 140, 672], .done 8 0x7b5836249ac35cb7a9426847b359a6c287c3a695b42897c28456ba3c7b35a28694a7b35c42986b3768ca9524),
(0, [42, 52, 140, 704], .done 8 0x26543c87a9b76c9325a8b42c497a6b8352ac6938457b72b638a459cb825469a3c747a95c38b267a236b8954c),
(0, [42, 52, 140, 770], .done 8 0xba98726c45337c2894b56a6b4892c3a5752c3ba98746837c295ba648a932c64b758a3624c597bc7b53629a84),
(0, [42, 52, 140, 772], .done 10 0xa38c9b75246628479a3c5b4a8395bc7266cb2574938a38ba246975cb396582a7c46483792cab579a58cb6234756c94b283a82693ab457c),
(0, [42, 52, 140, 776], .done 9 0xb63924785ca4ac39b78562278963cb5a484c57b96a3258a624cb39764c238a795bc9582a43b766ca3458972b64b2ca83957),
(0, [42, 52, 140, 784], .done 9 0x93c2a8764b597b438ca526a7b52c86439b5364c87a29b5492a6837cb632a7895c4728a6b9543cb8694c5a327478cb356a29),
(0, [42, 52, 140, 800], .done 9 0x29b58463c7a9387c4a2b656a5b4397c28946b25c783a6c837b5294aab6932784c547b95c38a2624389a5bc67b5924867a3c),
(0, [42, 52, 140, 832], .done 8 0xa294b7635c8b37a426859cb5c3986a47236c2ab59847285694a7c3b729cb8a65437ba9286345c8a45379c62b),
(0, [42, 52, 140, 2120], .done 9 0x573c469a2b86752a8bc4937963c25b8a48563b7c2a9484973cb6a5238259c674ba827c953ba6434c7a2b9568296c4a835b7),
(0, [42, 52, 140, 2128], .done 8 0x57a23cb89648367a4c29b574c23659a8b8c596ab427374952ba8c63c6354b27a898963b4527ca8ba5637492c),
(0, [42, 52, 140, 2192], .done 9 0x283b67459ca8a52734b69c3ab7c249586257b493ac86c8294a53b768a67592c3b465b47a2389c94768b5ac32794823bac65),
(0, [42, 52, 140, 2208], .done 9 0xb438a7c2956b24369ac8578c95a37426b24a795c86b39825c36b4a74a9bc7325862c49a756b38b752468a39c57b34a869c2),
(0, [42, 52, 140, 2240], .done 9 0xa74b853692c93687524bca9b62c583a47c5387a9b2646abc98743259c235678ab4c6384a2b9756398a725c4b7c869ab2453),
(0, [42, 52, 140, 2312], .done 9 0x5cb2638479a936728bac453cab69285747bc5a43269834c5a28697bb4c536a782986a372c5b498432bc75a69856ac734b29),
(0, [42, 52, 140, 2320], .done 9 0x45c2a69b378b62493785ac3872465ac9bc354b72986a8a397bc2456384ba726c5928cb43759a6836a7b249c5a624bc59873),
(0, [42, 52, 140, 2336], .done 9 0x34c5876ab2975c4b96283a9b3852c647a2894b7ca35623bc749a658279b48ca653c8429b36a57b695348ac72c57b83a4296),
(0, [42, 52, 140, 2368], .done 8 0x54cb678932a27498bca3657a3c928b4652894a6c753b43a86792cb5736c5a4892ba8c32497b6583a67b249c5),
(0, [42, 52, 140, 2568], .done 9 0x824c5967a3ba42b639785cb5423a876c942b3c68759a5cb984263a7972c3a5b6843c8a94275b693c652874bac54b367982a),
(0, [42, 52, 140, 2576], .done 8 0x43789c625bac3964287ba595bc84a67329732c65b48a72b845639cab5a2964837c7936248ba5c57ab832496c),
(0, [42, 52, 140, 2592], .done 9 0xc73b5a249868b59276c4a3c9b7342a5687cb3589a462ac8792b643529483ba756c965c843b2a7c723b95a84629c36587ab4),
(0, [42, 52, 140, 2624], .done 9 0x5942c8376ba4c283b5796a4b7635c8a297cba968354254bc6a892732b4a3786c95a2943cb5687cb7942368a5cb896a35274),
(0, [42, 52, 140, 2688], .done 9 0xc6b3895427a4ab239c85767269b3c584aa485c3b796263b752a4c988395b46c27aa57b4c8693227c468a95b373c29586ba4),
(0, [42, 52, 140, 2816], .done 9 0x9824c567b3a534a72b8c96672a9b8345cacb96784253a8b24c63759a83c7b95642796c425b83aa4356b9782c37c2849a5b6),
(0, [42, 52, 194, 324], .done 9 0x25ac647b93872b6854a39c75b2c9486a3b9632a5748c2ac6357b8492349b6ca7587c24a9586b38a365742bc9a426c3b7985)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_1 : ∀ c ∈ keys t1_1, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_2 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 194, 328], .done 8 0x2ca43b679857c596b842a3c674b235a98ca7835962b45c6a873429b826a7cb459346bca87932529c584b376a),
(0, [42, 52, 194, 336], .done 9 0x3456b9a2c7826a4357bc892c894a5637b9a2c3765b48b64395c72a853786ab49c2257463b98ac2967c45b38a3a5c2b47869),
(0, [42, 52, 194, 580], .done 9 0x8372c56ba49642ab397c85682cb9a435728c695347abc3a54792b868c5b247a693a73c5498b265cba7423968245bc736a98),
(0, [42, 52, 194, 584], .done 8 0x75b6934c82a7c5924a86b38b32ca65749a85b2964c378a39467c25bc97a354b2687c5a38b46922a639754cb8),
(0, [42, 52, 194, 592], .done 9 0x739cb8a46252837a9c46b5ac78532b946a48c63b759224c536ba8976489ac5273ba39587cb2647cb365a8429a392867cb45),
(0, [42, 52, 194, 644], .done 10 0xba96247c3587c9a38b64257b298a356c42549a6c83b7842c73b9a654b78c236a95b24a9573c685b6842c3a79a87c93564b2b569a72384c),
(0, [42, 52, 194, 648], .done 8 0x48c2695b3a757a342c6b98c9837b4526a56387ac92b49ac5267b3488673c59b4a2c5427a6b3899b6c5342a87),
(0, [42, 52, 194, 656], .done 8 0x3cb9826a754394a25cb76845a9382c76b92768bc543a6a52b4c938787b254a93c64bca796582357264ac39b8),
(0, [42, 52, 194, 672], .done 9 0xc6834279ab58c39b746a52a8b96c253476ca8b239574978b23c65a473a569c48b27b42659a3c827c863b549a8ab9c234576),
(0, [42, 52, 194, 770], .done 8 0xb2a7394685c53b9682a4c7c5927a4836bb84295a3c67c2974a53b8698a2347cb562bc45736a983c86ab42957),
(0, [42, 52, 194, 772], .done 8 0x86b2547a39c348ac5962b7579b3c264a896c53b42a8786a4c23b975b7283a6945c29b6c7483a5832ba697c45),
(0, [42, 52, 194, 776], .done 8 0xc76b3829a54576b4c39a286c37ab2598468b325a7c495ca6387b4928cb97a34652648c2359ba74abc5768932),
(0, [42, 52, 194, 784], .done 8 0xb97a846c235729358cab649ca68342b57982b53c467a7c8b9436a528a39247b5c6ca9b682435797c254b83a6),
(0, [42, 52, 194, 800], .done 9 0xc9b5a627483c39568ba724b5a78269c3429357a4cb866cb94358a7258ab42c936724795c38b6a793248b6ca5297ab56c834),
(0, [42, 52, 194, 832], .done 9 0xa468c23975b8a59247b3c689a37256bc453a4287c9b6b542c8769a32985cb6374a8c697a3254b53b864a792c7b236a8954c),
(0, [42, 52, 194, 2128], .done 9 0x7a328549c6b2367c9548baca6b49527839678523ba4c3c485ab92672a84c69537b628a4cb759357b93ca6428843a6cb9752),
(0, [42, 52, 194, 2184], .done 9 0x2b6c98a53748267b4a593c82bca963574c6798324a5b2a79c65b34863584cb972aa56b928473cba94256c8738239547ba6c),
(0, [42, 52, 194, 2192], .done 8 0xc2853b9a74629843b67c5a826973bc54a2a9c453b8679762ca8b4352b4c365a8795724c3b9a682b4c987a356),
(0, [42, 52, 194, 2312], .done 9 0x695b34a2c87738562cb9a47683c9a245b67c4b235a98c824b953a677b5982c4a36c37b8452a9628a4c96357b279cb86345a),
(0, [42, 52, 194, 2320], .done 9 0xb29854c6a73425a3cb89674836ba59c72b839c7a42563cab6829754b5a6289c37482a69b4753ca367425bc988c9623a4b75),
(0, [42, 52, 194, 2336], .done 9 0x26a95c38b478495a6cb2732394a8b76c5ab76598c24337c6a5b2489c4b95823a7658c29b3a4679458a2376cb836a75cb294),
(0, [42, 52, 194, 2368], .done 9 0x56b2c47a983bc235984a76c97b8532a4643c2ba69758c34a5b629876bc2357a948258a3974c6bb72849ca35675946b3c82a),
(0, [42, 52, 194, 2568], .done 9 0x485a73926cb7b2685ca9432764c593ba8923c8a65b474a3b57829c68c9537ab264cb36a78529446bca872359b725489a3c6),
(0, [42, 52, 194, 2576], .done 8 0xb4836ca52978c2459ba76324b8c5a3967c47a85293b6b35ac498627b378495ac266b89ac3274538b27c65a94),
(0, [42, 52, 194, 2592], .done 8 0x6b2987a543cba783594c265847b2693ac7593b6a842c297ac4b8365c74b5962a83824b36a795cc83b745a269)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_2 : ∀ c ∈ keys t1_2, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_3 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 194, 2624], .done 9 0x754ab96c3285b7a29c634889ab63c724586b924a537c45c2376ab988a5b367c924b487a5c36299c37856ba2478243c965ab),
(0, [42, 52, 194, 2688], .done 8 0x47c269b58a3823a65b947c86b275394ac6c7a8245b937ba6238945c8769a235c4b2b5c4736a989a84376b52c),
(0, [42, 52, 194, 2816], .done 8 0x863a74b295c46589ca372b84a5bc369722973a4b6c583ac57826b944b7ca562389823b94756ac9ba386725c4),
(0, [42, 52, 200, 336], .done 9 0x576ac24b938ba58243c976a8359b764c2b2c9734a568b745c6923a879b5264c83a9a5387c264b6873bc54a298367b9ac452),
(0, [42, 52, 200, 592], .done 9 0x6b9c3a52784783694bca52a725863bc9469a5b4273c8a3987c246b537ca6b29584b8369c45a72245bc8693a7347862b9ac5),
(0, [42, 52, 200, 642], .done 9 0x35926c4b8a758bac7346929c768b435a2862c7b5943a8b6432c59a74b78c236a59782394b6a5c8a2c6b95473a675b9c3482),
(0, [42, 52, 200, 644], .done 8 0x7bc3249a6583a9c76428b59286c74ba35925b7ac6384b73a4c52968a3578c9b2645cb236a78492b4873c59a6),
(0, [42, 52, 200, 656], .done 8 0x38b427c9a5694c365872bac97ba482365694ca2573b8a879b3256c4a7453c98b26b825496a3c735b2a86c749),
(0, [42, 52, 200, 672], .done 8 0x83a7c65b942c32ba6845977c952a468b39365c2a7b84245938abc768ca397b64524b8a75c692394cb867253a),
(0, [42, 52, 200, 770], .done 9 0x7ab6894352c684c2379ab5945c3b7682a8ca532b47967cba642839564bca7983252965bc3a47829547a38c6b9b86ca72534),
(0, [42, 52, 200, 772], .done 8 0x7b9a834562c8c9b425367a8b6a957243c2789b3ac564b893a72654c94a57683cb235b6897c42a867acb93245),
(0, [42, 52, 200, 776], .done 8 0x5b8932764caabc73894256acb835926748a32b967c45b96a3c825748b2479635ca3b596748c2a5cb863a7942),
(0, [42, 52, 200, 784], .done 9 0x23574ac9b8646a9b352c875ca4b826379c857624a3b99274b8a3c658b6593a472c289c6a4357b8a5736249cb2ba7948653c),
(0, [42, 52, 200, 800], .done 8 0x8b6a7c2395458a723cb649c27b8635a943462b958c7ac86b97a53428a93c5627b489b437652ca479bc63a582),
(0, [42, 52, 200, 832], .done 9 0x376b5a84c9285673ba4c297524c839ba66c843b9275a5cb893a6472b94a6c327852489a3b675c3a24b875c697c8ba694532),
(0, [42, 52, 200, 2128], .done 9 0xb23a489657cacb324579682bc437896a5ba863479c2585c26a97b4334695c782ab6ca78943b526c9748a3b52925a67cb384),
(0, [42, 52, 200, 2192], .done 9 0xc3679452a8b3ab9286c5743572a9bc86492c48a5637b937824ca5b6b85946a2c37372b68459acb83457ac96273b2645c89a),
(0, [42, 52, 200, 2208], .done 9 0x7b28a9c53462b45386c97ab587342c9a6864a2b7593c453b8729ca6938a6425c7bb854c7623a9459b2387ca65b3a487c629),
(0, [42, 52, 200, 2312], .done 8 0x83a746c29b5b96c78a53248b7643925cab53a6c879247396a5cb842927a6c4b5839cb6742a538c57a3b96824),
(0, [42, 52, 200, 2320], .done 8 0x423c678a95bb538a7429c6729a48563cb7b928546ac3759c2b8643a796a548c23b8456ba7c9323ca57462b89),
(0, [42, 52, 200, 2336], .done 8 0x6472895abc3c53287964bab563872c4a93b5a286c749a7834c529b6674ba598c2342c3b786a9546b9c357a82),
(0, [42, 52, 200, 2368], .done 9 0x6c8a475b93274265b9ca382a84b6c9753b98563a2c74924ca57386b2b5c86a9743a68b5c42937936c4a2857b983a4652cb7),
(0, [42, 52, 200, 2568], .done 8 0xa26857b4c93cb927635a484a3857b9c2674625a8bc39ca4259b3867a6b524389c7369c284b57a6ca7953482b),
(0, [42, 52, 200, 2576], .done 9 0x7a4b852396c7b543826c9a2cb8a795436a54297c3b8686bc57349a2586973cba42a64b382c5976583b7ac429736b95248ca),
(0, [42, 52, 200, 2592], .done 9 0x2943c7b68a562854ac93b7394b7a58c26c43b92678a525a9483bc6775c3b68a92485c632b7a494378b9652ca8c7b39564a2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_3 : ∀ c ∈ keys t1_3, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_4 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 200, 2624], .done 9 0xa34957b8c623758426cba9b59c3a274862384cb59a677c489526ba364b9275c8a3a6b27594c8372958ba64c3974a5c283b6),
(0, [42, 52, 200, 2688], .done 8 0x57ab6982c3483c2a6b97454c72a593b68b5624a98c375a49786c3b25c8b3a796425286394ab7c54ba678239c),
(0, [42, 52, 200, 2816], .done 9 0x45ba92376c8b423869c5a7a4369872bc548a973c5b26926c758b3a492c86b5743ab594263c7a84538b9c7a629b386ac2574),
(0, [42, 52, 642, 772], .done 10 0xac68b295743b95a874c632927b5ac6384293ab54768c9b425c7638a79358c26ba424c6b89a75358c4ba629379ba86c7435278a52394bc6),
(0, [42, 52, 642, 776], .done 9 0x42cba9853766c79584a3b23752a8649bcc586ab29347b8a2c3954768c359ba6472c2573a468b98247536a9bc825c9b6374a),
(0, [42, 52, 642, 784], .done 9 0x5a74628c9b336c782954ba24586b79ac3934687a2bc524c83695ba7b835a46c2792cb934867a58a6342bc5973c64b8a9257),
(0, [42, 52, 642, 800], .done 9 0xc8ab947365273968b54ca2973bc856a42c635478ba92356489b2c7a9376ba5284c86c7b9342a57c495a286b385c2a394b76),
(0, [42, 52, 642, 832], .done 9 0x6c4b397a5288a54697b3c228a3b765c49b4756a9c8238a3c6b5724986239ba7c4576c4239a85ba9b56243c786bc5a423987),
(0, [42, 52, 642, 1282], .done 10 0x7b539a6842cb79a6c82345b682953a7c4b357a69482c65987ab24c3c735648a92bac936582b479cab6875423b7a96c83245632c7ab4958),
(0, [42, 52, 642, 1284], .done 9 0x4b73629a5c8c24ba3867958c6a529473b23974a8c6b57cb3985462a27b936c54a894b6c735a28a79b238c5462584a9b37c6),
(0, [42, 52, 642, 1288], .done 9 0xa7c8492365b9765b4c2a3843cb692a8753968ab7c4259c285b7a436b348c259a7697245b38ca69564cb2a8733749ba6258c),
(0, [42, 52, 642, 1296], .done 8 0xba6479235c8b8435a6c27964a79cb28352b65a9473c88273bc9a5468ac5b6742399527ca68b34839a765cb42),
(0, [42, 52, 642, 1312], .done 9 0xb568a734c292a7689cb435236a9c7b45845cab9387263b679542c8a326c59a4b785b843c796a2647293ab8c59c86a72543b),
(0, [42, 52, 642, 1344], .done 8 0x347589ac26bca428367b95c759638b24a97c854a3b26954ca276b38683c9b7a2459c7a4b6538285a462bc937),
(0, [42, 52, 642, 2120], .done 9 0xc875b9a32648b64a37925c7236ca594b82ca7945386b937658ba24cb69527a384cc2639857ab425cb8436a796a493872b5c),
(0, [42, 52, 642, 2128], .done 9 0x4ba5389c76295a7c24b6387c8a3625b497294a583bc69a27b8c5436a568c792b438ba6237495cb8a56932c47b749a56382c),
(0, [42, 52, 642, 2184], .done 7 0x523a48bc6792854c6a93b79b47c685a329286b5c743a42a6c387b952c5b947a386265437cba89),
(0, [42, 52, 642, 2192], .done 8 0x5842b936ca729a4cb5836726843b97ca596537cb482a465827b9ca345c6a93872bb6783a52c942849c657b3a),
(0, [42, 52, 642, 2208], .done 9 0xa87b24c5693654c9823b7a26b57483ac99253746c8ba7c8429a563b68bc237a549c34256a987b4acb5938726948576cb32a),
(0, [42, 52, 642, 2240], .done 9 0xc2a5b6438799b7c62345a867592a4b3c8c69482ab753b93286475ac64a5bc72839c3a62b8574984a69bc53729bc57236a84),
(0, [42, 52, 642, 2312], .done 8 0xcb4325a87694b3c52a967828c936547ba975ac42b386952483c7a6bbc985247a63289c36547babc5832a6497),
(0, [42, 52, 642, 2320], .done 8 0x7a8953246bc6972bc5384a97842a5cb36869b24a753cbc59823a4677c2ba6548392a85376c9b49734ca5b286),
(0, [42, 52, 642, 2336], .done 9 0x639cb27854a9a245b68c733c598724ab69a86352b7c4897ba6c5423c67ab853294c32ab758496254a638c9b72436cb985a7),
(0, [42, 52, 642, 2368], .done 8 0x243ac697b85c24b6397a5843857cb26a983a5b9762c429c47ba63582bca5937648ba425978c63cb9a3256478),
(0, [42, 52, 642, 2816], .done 9 0x37a5cb8492675bc49268a34538b2a9c7649638acb527286b5c9a743c396b28a457a249b56c837ac846b97325975a24cb386)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_4 : ∀ c ∈ keys t1_4, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_5 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 642, 3328], .done 9 0x2a37cb6498527698a3b54c98a7c6b32544359cb87a263ca9254b8675c327964ab8273b48c6a95976bc85342a754b9c23a68),
(0, [42, 52, 648, 784], .done 10 0x259cb3a748627986bc5a3427835bc69a43ac62784b59a6243c95b7869237ac5b845bac9726384823b479ac6575c6423ba893a2598c746b),
(0, [42, 52, 648, 800], .done 8 0x928a634b7c525947ca3b86357b42c689a86927ba35c428b3769c4a5b859642a3c78ca5b9743623ab248c6975),
(0, [42, 52, 648, 832], .done 9 0x58c39a64b72578cba263943749a2c5b68867942ba3c593c68ab7245b259a83c6748a592374bc69b6c7a52384975b23ca684),
(0, [42, 52, 648, 1288], .done 10 0x8b4c72956a39ba687524c379b8632ca5439c7a562b848b2397a564c29564a378bc5268a4b937cb5ca43698729a73c6245b87b58a4c9263),
(0, [42, 52, 648, 1296], .done 7 0x296438bca7536782cb9a458a79bc32546829ba5c4673256a84cb379c3684a79b52372c984a56b),
(0, [42, 52, 648, 1312], .done 8 0xa852b47396cc3975a4682b5c4ba7863923562c79a8b49345a286c7b6acb598327472c9a5b8634894b37652ca),
(0, [42, 52, 648, 1344], .done 8 0x96ba5843c27a7c48b932652a6754cb8393946a2b758c69a57243bc8b62895473ca76c4a5382b9ab728c95634),
(0, [42, 52, 648, 2120], .done 8 0x48c237a6b59c5b24a837698463b972ac542c95376ba8a5362b9748c3976ca48b2546bc78523a958a6b4c9372),
(0, [42, 52, 648, 2128], .done 8 0x8bac746925395c64b2738aab3c68952745248b93a6c7365ac7294b87ac2863b495b249687ac352b837a54c69),
(0, [42, 52, 648, 2192], .done 8 0xb63a5742c89527a36c94b883c6b9a725424b3c5a68793ab968472c597253a6b4c8b7a36c498252583a47bc96),
(0, [42, 52, 648, 2208], .done 9 0xb4a5938627ca6b785c42935ba9674328cc7945a283b6a872453c6b9362b4ca58979a4c35286b7762c3b84a5958b2c943a67),
(0, [42, 52, 648, 2240], .done 8 0xc54b9287a3694526783cab46b9a3c258786c47b95a32589a764bc23479c8352ba67b298ac34567b326ac9458),
(0, [42, 52, 648, 2312], .done 8 0xbc3a4928657c48725b9a36b98ca7623457a6485c23b972a569cb843b54a63278c9634a5289bc7274ac96b385),
(0, [42, 52, 648, 2320], .done 9 0xca79358b24674a69853cb23ac6849b7256795a24b8c389a6bc3274597a64b2583c89cb7a6324575cb489263a9823c56a4b7),
(0, [42, 52, 648, 2336], .done 9 0x7935a68c2b495c2b468a739b7c8a42563c5972b63a48523b7948ac6cb8294a536768a3c42759b93a658427cbb695a23c478),
(0, [42, 52, 648, 2368], .done 9 0xc294ab5867393bc68542a745287b39ca63a984cb762564cab579823746b9c853a2a495c76b832342879a6b5c378c942a56b),
(0, [42, 52, 648, 2816], .done 8 0x29c3785ba64753892bac642ab3956487ca298763c54b826ab95473c9b24675ac837b38c4a5296cb836297a54),
(0, [42, 52, 648, 3328], .done 8 0x437659bca28875c3ba62496a83c49752bbc4832759a639c5a7624b8c26ba935847573cab864928b5263a974c),
(0, [42, 52, 672, 832], .done 9 0x835a96b427ca385c2b9674927685abc437a845c236b94689acb75324b8369c257a83746c9b5a29356c87a24b623c8b49a57),
(0, [42, 52, 672, 1312], .done 8 0x5b83267a9c49a35b2687c4a23967b548c4593cba278689cb5a763429b678ca2345864237c5b9a82b9a53764c),
(0, [42, 52, 672, 1344], .done 8 0xc3248ba56977bc29a54836b87ca9524364b57a32c968973bc62458a27c86b5a39447b3a9c65828cb295743a6),
(0, [42, 52, 672, 2184], .done 9 0x798b36a4c5283659a7cb42943c6785ab2974a2c5b8366c5a27b893448ab6c5937262854ca7b399bc23567a84b6597a2384c),
(0, [42, 52, 672, 2240], .done 8 0x48c7a539b267c23954a8b6c7385a9b46273a5b8946c2ca683527b498395b7a46c276ac325984ba5497bc2683),
(0, [42, 52, 672, 2312], .done 8 0xc6a4732985b5b4269c873ab543a6c78927a48c9325b6362a85b947c79bc426385a965c384a2b74638759bac2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_5 : ∀ c ∈ keys t1_5, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_6 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 672, 2336], .done 9 0x9c28a36547ba367c89425b369c7a2b8457a4869c35b29a248b657c37492ac68b5386ca375492b9478c56b3a25842c9b3a67),
(0, [42, 52, 672, 2368], .done 9 0x38c54b9a26783b679452ca4a832579c6b82396ab754c67c4b59382a957ab6824c392c75834ab649bc3627a85c5743ab6829),
(0, [42, 52, 672, 2816], .done 9 0x2b95734c86a6573428bac97c6ab98435245a7b6c328924b56c3a879c7b83629a54a85b6942c37a796c534b82b89c3452a67),
(0, [42, 52, 672, 3328], .done 8 0xa6c3978425bbc8539746a25c689b74a32bc873a659424768cab9235a832c9b65748a42bc639577b694a8523c),
(0, [42, 52, 704, 1344], .done 9 0x923ab47586c73a524bc96873846ca592bc847a5b63296ba7592384c8ab46c53972b6c23a84795b3586947c2a7c5a249b683),
(0, [42, 52, 704, 2184], .done 9 0x45387ba2c96894a632c7b58c97a5b4362567ca8392b427849cb563a27c96b8345a8365a7c294b8b956a7234c269ba38457c),
(0, [42, 52, 704, 2208], .done 9 0xc4a92586b3774ba8293c65b2a76c59843b7a543c896223cb67a4985a2b6954c873c5a873b624927c69b8a453849732c6b5a),
(0, [42, 52, 704, 2312], .done 9 0xb79423ac58683b926a7c4564c2b5a89734b6c5873a2979b46358a2c68c4a2357b927943cb58a6724b59a86c357b2c39a684),
(0, [42, 52, 704, 2336], .done 9 0xb64a8392c75b972458c63ab2845a763c9b58a936c42739a45c7826b395c4ba78629a236c745b87b69c542a3885632a74bc9),
(0, [42, 52, 704, 2368], .done 8 0x9b2736845ac76c2943a85b947a382b5c6c7b239a48565c472ba893624569b873cab9386c5a724983b5c67a24),
(0, [42, 52, 704, 2816], .done 8 0xba829c6374543829cab76587bc4932a655a8234b697c7a934b85c2685a39c24b769743b528ca6428b6ca9357),
(0, [42, 52, 704, 3328], .done 8 0x7b8342c65a9245bc87936a3542986cb7a42379b56a8c9325cb674a8a3849b26c757596cb84a239c6784a25b3),
(0, [42, 52, 2184, 2320], .done 10 0x29734ac685bba392756c48b2a3c9564877b2c8a45396597a62c348b945287cb6a328c49a7356bba5c48697232ab6c847359278c9b6a354),
(0, [42, 52, 2184, 2336], .done 9 0x6ac827539b4a5632b7948cb2695a3c478a2c879b56348ba7569324c2b4c98537a62b849c673a5524a68bc379925c837a64b),
(0, [42, 52, 2184, 2368], .done 8 0x86b2c35479aa7b5c384296c642a89b57329635a74cb8a568b742c9328c496a357b4cb5762893a8bc6792345a),
(0, [42, 52, 2184, 2576], .done 9 0xb74928c365aa584b7c9623bc8934a562752ba4c689733bc59a2846732876c4b95a3c7645a2b8952a637c948bc68ba379254),
(0, [42, 52, 2184, 2592], .done 8 0xab3946872c5854c9ba26736738529ab4c853ab964c72832496b5ca756bc4a3927839274b68ca5782b5963ac4),
(0, [42, 52, 2184, 2624], .done 9 0x7cb9324a865a2796b5483c36c2a8b4957934685bc72a78cb495263a49ba5872c36752bc9368a4a859c32b67484bc7395a26),
(0, [42, 52, 2184, 2816], .done 9 0xac5942b683772c6834ab597259c486ba3a284b57c936c38b64925a749273b586ca926a837bc454578bac6923839572a6bc4),
(0, [42, 52, 2208, 2368], .done 9 0xb8596ca7423c24a798b3653749ca5b826ba728593c4642bc78a63598497a2bc635234cb76a958c6b4a59823764b9378a25c),
(0, [42, 52, 2208, 2624], .done 9 0x62a5943c7b8896a73b42c53ab2687459c2ab84c936577248b3a6c59485a76bc92354c76a3892b34c69b27a58b24c3a97568),
(0, [42, 52, 2208, 2816], .done 9 0xbc584293a7658b467ac92367234b5a98ca243c9b568793a5478c62b54ab96c38279b5823c647a5c2b7389a4697a6cb42835),
(0, [42, 52, 2240, 2816], .done 9 0x92c7a8346b558cb7a9263456a24b98c73c75b234698a8237a965b4ca46b2c85937b543a2c7869c89b364a2757b5a93846c2),
(0, [42, 52, 2688, 3328], .done 7 0xab52c4879637325c9b64a8b6c3549827a65a723bc498b723a5694c895bc4786a322bc8693a457),
(0, [42, 82, 140, 176], .done 9 0x58bca76439243cba982756c8a39264b575a68b43729c7c6329548ab5268739a4bc8536a2c4b798963a2b7c4597c8426ba35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_6 : ∀ c ∈ keys t1_6, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_7 : List (Nat × List Nat × Tree) := [
(0, [42, 82, 140, 276], .done 9 0xa69735482bc3759ac4b826ab9c487263579c52b6438a723649c5ba83249c875b6a7b384ca9256a86b354c297b76a289354c),
(0, [42, 82, 140, 292], .done 9 0xa45863c279bb5c28794a36792b83a645c825a9364b7c58b2c3794a67b59842a36cb97a3c8425692a57c648b3925ac78b643),
(0, [42, 82, 140, 304], .done 9 0x782c5b69a4325a4c637b8996857423cbab28a54697c3a39842c657bc482795a63b294c637a85b579268c3b4a8c7496a5b32),
(0, [42, 82, 140, 324], .done 8 0x2a8376945cb843695ca2b75b83a79c426a743b62895c6cb935487a227c4539a68ba329c4b76856cba7495832),
(0, [42, 82, 140, 328], .done 10 0x86573bc924a9c4863ba257279acb853649276ba4c8535b627a3c9843cb4957862aa47bc2563982754b89a63ca6385bc4729638c2b5497a),
(0, [42, 82, 140, 532], .done 9 0x3b7285a69c47b4ca592836ab4c9738265a849b53c26789326a7b4c597562cb384ab42a68957c387569b2c34aca4678b2935),
(0, [42, 82, 140, 548], .done 8 0x967c83a5b423a95b46278c97c4385a2b62cb68973a458254693acb73794c658b2a254c7ab8936b4a7628c935),
(0, [42, 82, 140, 560], .done 8 0x3652b78ac4963485bc297a7a2654cb3899724cb8a653267358a9b4c6a2c5b94837463acb8279586bc97a2435),
(0, [42, 82, 140, 580], .done 9 0x2947b3c856a5c687a2439b287a5c94b638b5924c63a7a39587c462bb278a54936c9268c75a34b7bc423965a84b6a2c87359),
(0, [42, 82, 140, 584], .done 9 0x62c34957ab873294b5ac684a673c2589b76c2a54938b8659b27a43c2b973456ac87b4869325ac96b8ca34527735a8694cb2),
(0, [42, 82, 140, 642], .done 9 0xb3a476925c865cb428a973863b452ac799c34ab6785257ab6942c3873a9c5486b28ca6952437bc72b385a964632cab48597),
(0, [42, 82, 140, 656], .done 9 0x6895b43c7a25c497a8b6323b5942768ca97a48b23c5657bac3864922b739456ac896a5c23b48787a6234b59c8632579b4ca),
(0, [42, 82, 140, 672], .done 9 0x3bca65827946c492783b5ab37a69c25842c4ab678395a87b43925c6b65c872493a8ab957342c67b84a5c396285a7b934c26),
(0, [42, 82, 140, 704], .done 8 0x3a9567248bc39482ba5c7694c576b823a527a43c986b73c28695a4b483b7c96a5247ac56b2398ba349c78526),
(0, [42, 82, 140, 770], .done 9 0xcb425973a68b754396c82a4ca652b378936c59b2a847b62783954ac25c89a47b36a8b67c2935497532c4ab866c83274a59b),
(0, [42, 82, 140, 772], .done 8 0x3968bc4257a2754c83a6b973b62c459a8c395a8b6472b65a34829c7526a8394cb73a4287569cba64c598372b),
(0, [42, 82, 140, 776], .done 9 0x6ba5387942cb35c48a96273294658c7ba63bc25a7498475abc3289625c8b74a9362c7498b53a65a487c3629bb64a3c89257),
(0, [42, 82, 140, 784], .done 9 0x2c3a4765b98984276c3ab58c39a527b4679836bc4a52bc2893754a63a46b97528c9635bc742a84cb3798526a58a763cb492),
(0, [42, 82, 140, 800], .done 9 0x42a83c9b756b8496c53a272394c8a67b57a3894c5b266c4b758932aa497328b6c52b3a74569c825a36c7b489483bca59672),
(0, [42, 82, 140, 832], .done 9 0xc798b25436a3b5c498726a38ba5946c724ca8259b376c8946327ab5924ac68573ba8b2c7359469645cba3827b849c3a7652),
(0, [42, 82, 140, 2208], .done 8 0xa738924cb5646a8cb3529786542ab73c998c24635a7b67842bc9a53a923b476c58896a7bc32458c36957b42a),
(0, [42, 82, 140, 2240], .done 8 0x7938b6a5c425684b9ac732364b82c975a796c5a482b33c9ba52874672638b459acb267389c54aa67895c432b),
(0, [42, 82, 140, 2320], .done 8 0x69c57a3b24864789b2c5a34258b376ca9c4287b96a53c7a9823b5469265a73b48ca497b68325c43ca67289b5),
(0, [42, 82, 140, 2336], .done 8 0x9ca4286b73564b572893ac286c53ba479297a8b3c64539a2bc764582b7a34596c87b42a938c5625a7c89463b),
(0, [42, 82, 140, 2368], .done 9 0x38965cb4a27c8a72495b639c6ba58274338a2b9564c79642bc3a857b92436a7c85b7a943c6258b68592c374aa579c6b3824)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_7 : ∀ c ∈ keys t1_7, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_8 : List (Nat × List Nat × Tree) := [
(0, [42, 82, 140, 2568], .done 9 0x8ba6235974c9ca546382b78a7423569bcb8276c459a392c87435b6a4bc89a637527b24a98356cac8423b695785a37bc6249),
(0, [42, 82, 140, 2576], .done 8 0x46a92783cb528473acb6959674a3cb2858c36a524b79b49a328c6759bc5863724a285b3749a6c93cb85746a2),
(0, [42, 82, 140, 2592], .done 9 0x624985a7cb3867ab5c294374a38b5c26926b39785ca4b325947c8a68c4623a5b97c34b7a5829648a9bc32657b834596ca27),
(0, [42, 82, 140, 2624], .done 9 0xc9a678253b42bc6a487953b62a789453cb97a5c842369a86354c72b248ca75b63937ac4958b26b659782a34c825963cb47a),
(0, [42, 82, 140, 2688], .done 9 0xb7394c6852aa8b273c96547c32854b9a6796a3b8524cc6425a9b378b8347c5a62994c5326ba8737284ac6b599734c586ba2),
(0, [42, 82, 140, 2816], .done 8 0x67c59a4b28372b69a534c8978a3c245b69b423a6578c25a6c84793b423a58bc976859b7a2c34627cb534986a),
(0, [42, 82, 176, 200], .done 8 0xc4859ab3267ba956c73428298456cb37a729c54ab68336257894bac97c583a2b462a49cb65387a7c38542b69),
(0, [42, 82, 176, 328], .done 8 0x27a4b68359cc2867345ba924c683795bab8673a459c2a376895c42bba4932c5786ba94235c87682a53694b7c),
(0, [42, 82, 176, 584], .done 9 0x8957ca2463b75c236b8a49978c23a5b64a97c568243bb74a2c58396b62893ca74586c43725b9a5b6a894723c254c638b9a7),
(0, [42, 82, 176, 642], .done 9 0x4a3978b526c6943c8ba725359a7c42b86c698a735b42574b3926ca875496832bca2c974ab63854ba6753928c48c3a2b5967),
(0, [42, 82, 176, 644], .done 8 0xc48b97a52635c86ba3974226539bc4a789342b876ac5b48759a36c293c5a2b7684c459827ab638ba7952346c),
(0, [42, 82, 176, 648], .done 8 0xba348c79625b47a6259c838ab7592c3466953a7bc4282c7354698ab9a8c5b7362464c2a5b79388b7965234ac),
(0, [42, 82, 176, 770], .done 8 0xc598ab263745c6748a392b957c2a8463b256378ac9b473a9428b56c964ba2385c724356c9ba8795b42ac8673),
(0, [42, 82, 176, 772], .done 10 0x9346b7c52a882a39b4675c74c25b98a36289c47b63a5b3c6582479a9b4a53768c2583a67b49c2587a46bc92329a745b6c839a2b657c843),
(0, [42, 82, 176, 776], .done 9 0x6a8753b4c929387c5b2a646a5843b729c8c6745293ab75b4239ac68c2a7b4386955b47398c6a26b4a578392c27384ca6b95),
(0, [42, 82, 176, 784], .done 8 0xb534c86927a75bac9248362a6b4853c7975b628c4a397b436c9852a9735c826ba49483675cb2a869b57c243a),
(0, [42, 82, 642, 776], .done 8 0x6b7a2c438599bc54276a83572b439c6a864a539cb27885a3b624c79c24693ab7859532b487ac6583cba24697),
(0, [42, 82, 642, 1282], .done 9 0xc97a4b5368278b3c4a56296384b952ac77c54a9386b22ac56348b977c368b459a22c487936ab59c234a86b7572b8639a45c),
(0, [42, 82, 642, 1284], .done 8 0x97b342c6a589ca54387b624a59cb836722598bca7346728a59b6c439453acb7862b3625a4978c8359a6c4b72),
(0, [42, 82, 642, 1288], .done 8 0xb5c2a78936426b439ca875a269c538b742358ba946c78a52934c7b6254ba9c63788247536a9bc452c9b6378a),
(0, [42, 82, 644, 776], .done 8 0xb467c38925ac453987a26b7b685294a3cb743c56928a7458ac3b269583a769cb4297c43586ba286a5934c7b2),
(0, [42, 82, 644, 1284], .done 9 0x68c59ba2473c524b39a87627b9456c83a2c3ab9746589a278b4365c478a9653cb2c876935a24b89a532c7b4657863a92cb4),
(0, [42, 82, 644, 1288], .done 8 0xb3c5967842a54c793b286a98b62743ac5c32a75b94865924ca8763b726438bac59759c426b38a8ba6752943c),
(0, [42, 82, 644, 3328], .done 8 0x72c6943b5a8c37b428596aab9872c6435263a9785c4b264958ba37c946a82b5c37b749c35268aba943c52687),
(0, [42, 82, 648, 784], .done 9 0x29476c3ba859ac53287b64a735bc89246279364b58acab7895243c676532c9a48b9a87cb62534b2a39c5746895c7a38b642)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_8 : ∀ c ∈ keys t1_8, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_9 : List (Nat × List Nat × Tree) := [
(0, [42, 82, 648, 800], .done 8 0xc374ba95862b36798a25c4a74cb295638c97a2b56438283c5476ab98675b94c23ac45a623b9879735acb4826),
(0, [42, 82, 648, 832], .done 8 0x8b29753c46a23c8564a9b74b75ca93826948ca5736b25a9b63827c479542638cba83a9b25764c96c58ba2437),
(0, [42, 82, 648, 1288], .done 9 0x2863c59a4b79c68b7345a2b5237a896c42697853ba4c9723c568ab47ba4c962385836a5bc2947236c84a975b28796c534ab),
(0, [42, 82, 648, 1296], .done 8 0x25b39874ca67c926a5438b2537bac984686c5327ab4924739b5c68a57c342a6b986ac2435879b9b687a34c25),
(0, [42, 82, 648, 1312], .done 8 0x48963c57ab282b965ca374423ab87569c82b356497ac8263597b4cab72354a96c892a75cb84638ca6537942b),
(0, [42, 82, 648, 1344], .done 8 0xa3b4267c8956325987a4cbb97ac246358a36748952cb57b32ac89645c89a64372b2c958b47a36b96c78a2345),
(0, [42, 84, 140, 176], .done 9 0xa723c5b6489936872cb4a5a76cb2849358369b7542cab2698c435a7b2946c57a38b26384597ac63c8ab5947294b8a5672c3),
(0, [42, 84, 140, 194], .done 9 0x698c3b24a57b34a625978c5c48b9a76236725ab49c83b46a8c7953286b9c42a37593a687c5b42b7942a6538c934a52687bc),
(0, [42, 84, 140, 274], .done 8 0x357cab9862479c53684b2a6483c29ba75975cb843a26b89523476ca48ba59c6372968a4753b2c9bc5428637a),
(0, [42, 84, 140, 292], .done 9 0xa86c253b749b7945a3c62886a35b742c95b48923ca76728bca49356284a63c579b73c96a84b52b74a263589c83679bc24a5),
(0, [42, 84, 140, 304], .done 9 0x23ba87c549634a598672cba67942b8c3586379bc524a3b76ac425898236957c4ba3c89245a7b67c24b8a56932b376a45c98),
(0, [42, 84, 140, 322], .done 8 0x28a76cb5349b8327ac6945b8529346ca77bc563a984247a8bc96352b4957a82c63b34a9587c62a8693cb2547),
(0, [42, 84, 140, 328], .done 9 0xbac546298375a96847b32cb3a628579c492a4bc3786554c9b38267aa45789c362bb7962a4835ca3246c9875b6a82b934c75),
(0, [42, 84, 140, 530], .done 8 0x7c9532a68b4254c3687b9a85a3792c4b67832c6a5b4964b3a2c85974ba836572c9b6584c3972a4876a3cb592),
(0, [42, 84, 140, 548], .done 9 0x27a9685bc43789326ca4b5826ca375b948356a29b7c426c5a78b9438a63b749c52c8247356ab9b92a36c78547359b684c2a),
(0, [42, 84, 140, 560], .done 9 0x584679c3a2b4ac3b576982a39b7864c2523475ca986b739c2b456a8c42b537a8969b5c7368a2483b976c5a427523c6a8b49),
(0, [42, 84, 140, 578], .done 9 0x72485b936aca48736925bcab32864c975a4896357bc247a863bc529ac879523b648a6c249b57379c53846ba28673bc492a5),
(0, [42, 84, 140, 584], .done 9 0x62a795cb8344263cb75a982b5347a9c6839c287b546a5b87a69c3429768c532ab4b4952876ac3c57928346ba68c2b973a54),
(0, [42, 84, 140, 642], .done 9 0x795a2c3b64857a3cb482962ac86b394575c846b273a973485b9c6a2375a4b98c2694786b53a2cc72b38a59462c953a86b47),
(0, [42, 84, 140, 656], .done 9 0xc396a7258b4ba23894c7658cb96342a57b86359c24a757b93c42a6835c278b946ab439827a65c7a832649bc5b58249673ca),
(0, [42, 84, 140, 672], .done 8 0x36428957cba2468bca7359928ab4c6735694b57c8a32b87c596234aa4786359b2c89cb7a364253926b478ca5),
(0, [42, 84, 140, 704], .done 9 0xa6784c239b58a5b36429c7376c4982ab595784a3cb2682a36957b4c29a73c846b57b23a64589cc7945a8b362729584cab63),
(0, [42, 84, 140, 770], .done 9 0xc9b6a735842b57a43289c65c982ab3746b59427c68a386c59b7432a9c8ba56724323c475a98b6927cb486a355b978ca4623),
(0, [42, 84, 140, 772], .done 9 0x6253479b8ca68249b7a5c346a879c2b3582635b94a7cb9365ac2874759248b3ac6c96a24783b534c57a26b98245c73a986b),
(0, [42, 84, 140, 776], .done 9 0xa58c4b27639792c54836ba8259a36cb744a5cb768329876c59b342a645b92ca873a73c58429b6b8c94325a679a52867c4b3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_9 : ∀ c ∈ keys t1_9, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_10 : List (Nat × List Nat × Tree) := [
(0, [42, 84, 140, 784], .done 9 0x3c48965a7b2253ab68c4797348b9a5c26938a47526cbb5326948a7c35762b498ca398267c5b4a423a9b76c8563952ba4c87),
(0, [42, 84, 140, 800], .done 9 0x37a964bc25895cb6472a834b72983ca56a283cb67954a49538b7c62836b9745ac29284a3c756b46bc53729a87c8ab659342),
(0, [42, 84, 140, 832], .done 9 0x349b7c52a86a74239c6b859835bc6742a6a849752bc32ac754b6893967b42538ca7a836c5b429495bca637288c795a4362b),
(0, [42, 84, 140, 2208], .done 8 0xa3c7864529b238ba45c697a74b5938c62a32b546978c583c7a294b68a5634b27c9749a63c85b234cb785926a),
(0, [42, 84, 140, 2240], .done 9 0xb5893c276a48c6a7542b394283bc9657a8b69a75c4232a634895b7c2c9b483a5677894c35a26bb76a435928c8b6a7954c23),
(0, [42, 84, 140, 2320], .done 10 0x8369b7ac4528359a624b7c234cb9758a662b9c4a573846b9c32a758563c2a748b92457cb693a8cab7362485996a7c54b8322a735c49b68),
(0, [42, 84, 140, 2336], .done 9 0x4a27358cb69b68924a57c33a457c2869b9a245b87c639287a4cb5364c576983b2a9825a374cb6b8a5c367492672c5983b4a),
(0, [42, 84, 140, 2368], .done 9 0xc427a695b3868a453bc92793a8bc6742592b348a67c53562cb7a4985a79482cb366c49a57382b739c548ab626287cba3945),
(0, [42, 84, 140, 2568], .done 9 0x94357a82cb6279ac58463b65ac2b849736a847295b3c6752ba8c43993687ca45b2b2a354c6897b27c85a36499685c3a24b7),
(0, [42, 84, 140, 2576], .done 8 0x93246c587ab86a9574b2c329a4c63b875648a2c379b593c6ab58472976ca5238b437b468c529a795a2c86b34),
(0, [42, 84, 140, 2592], .done 9 0x67ba83945c26b798354ac298c4a75236b83596ba724c7b96245c8a3c84a267953bb768342ca953627b4a589c982c675ab43),
(0, [42, 84, 140, 2624], .done 8 0x38ba4c692579c258ab7643273854a9c6b9658bca243779ac85326b47296b84c5a349b35268c7a782bc536a94),
(0, [42, 84, 140, 2688], .done 8 0x357c62b849a463cb9a587242b59a68c373759c8b42a69823745c6ab978546ca2b37945bc328a68a24576c9b3),
(0, [42, 84, 140, 2816], .done 7 0xc236a54897b42ab95637c85b73c89a46275b649c283a72b69c453a849a36cb872586245c3a7b9),
(0, [42, 84, 176, 200], .done 8 0x843a65279cb9758c4a2b369c768b5a43296c3475b2a896b2845ac37342bc75986a756b28a39c4a8b7c952634),
(0, [42, 84, 176, 328], .done 8 0xc2945ab8673936a54827cb726b459a38c82a659c7b438ab457639c223486bc9a5796cb3a57428237a4c8659b),
(0, [42, 84, 176, 584], .done 8 0x6947c2ab538b382456c79a54b96a2c8377385b94a6c2c4352b689a7b26c3a4957895687ac243ba3875c94b62),
(0, [42, 84, 176, 642], .done 8 0xca2579638b458a4cb632975647c89a2b38379c56b4a2c7b65a482935b3a628974c4b359ac278696235ba4c78),
(0, [42, 84, 176, 648], .done 8 0x239b4a67c85a5b7984c362743c68a5b29624589a7b3c6482acb79358a693745cb2947c563ba829c8ba572346),
(0, [42, 84, 176, 770], .done 8 0x23b479c8a563a549b8627c7c62b8935a49247c53a86bb654a78932c6847a5bc23993cb862a4759638b5ca247),
(0, [42, 84, 176, 776], .done 8 0x86a4c27395b4b827c396a5896b432c7a58c7924653aba4c379862b52ba7c498563b9876a342c583a56947cb2),
(0, [42, 84, 176, 784], .done 8 0x86b4c59273a3a289c4576bb7893ca62548c95a637b422843a9c675b6b594372a8c96c253a84b7825b964a73c),
(0, [42, 84, 176, 2184], .done 9 0x4527b8c36a976c3489b25a457b38c2a969b32c56847a7892ba546c3b6258439ac7b245a867c93675a2349c8b8c67a439b52),
(0, [42, 84, 176, 2312], .done 8 0x752c46a8b3953ba78649c273956ba482c82a64b579c3b23a65c9487a3b9c86274583562ca9b47a9765243cb8),
(0, [42, 84, 176, 2320], .done 9 0xcb79423586a2b5374a6c98ca437b85692284c6573a9b48bc53a9762c43ab789652c9b37a45826564a328b7c99368bc5a274)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_10 : ∀ c ∈ keys t1_10, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_11 : List (Nat × List Nat × Tree) := [
(0, [42, 84, 176, 2568], .done 8 0x3b7c84562a934c8962b5a79c83765ba423b679a42c58c8a5423b9767486293cab53a5c764b289a89c75b6432),
(0, [42, 84, 176, 2576], .done 9 0x5b73a986c24c42958b6a37439abc7285672c9b85a364a4b895c7362a96b324857c9a23c65847b2cb86a49357852c9b3467a),
(0, [42, 84, 176, 2688], .done 8 0x926735ba4c8257ab68c934c436982b57a248ca9673b5b74a52c63988ab5967423c7a9c586243b7c654893a2b),
(0, [42, 84, 176, 2816], .done 8 0xa4b5698273c47a3c9568b23c725698a4b9a5746c3b8242ca5938b769235c7684ba3ca498725b6284c97ba653),
(0, [42, 84, 642, 776], .done 9 0xa2974c36b85478b5c32a692a6c573489b28c7a43659b58b93ca74262c3ab9475868ab79623c54b7862a9435c8abc2436597),
(0, [42, 84, 642, 784], .done 8 0x6972a3bc5484c25b8967a3829ba6c457323498657cab9c435a8627b5287ba9463c5c4a6b2837994cb685a273),
(0, [42, 84, 642, 1284], .done 8 0xca37628459b86b47a2c9539c53276b48a574a2b98c36b7c56984a32a56b24c7983b4a637c8592938c675a4b2),
(0, [42, 84, 642, 1288], .done 8 0x8b237a5964c96b742c3a585873429bca62937654acb8257b38c49a65a249b3678cb7a954c63288a24b7369c5),
(0, [42, 84, 642, 1296], .done 10 0x7245b69ca38c842a597b3679a482c36b59a5b687c423589c2ba4376a245973b86c92a64753b8ccb5a24976838ab693c2745a784356b92c),
(0, [42, 84, 642, 2184], .done 9 0x85b24c3967a4752ca63b982436cb985a785a497b623c289cb54376a7ab398426c542b9ca3657827948a63cb5ab6345c8972),
(0, [42, 84, 642, 2192], .done 9 0xa7246b3895cc58296a7b34b34a876c25967c859243ab2a489b5c7633795c64b28abc9534a6872c9a473b2685a923657bc48),
(0, [42, 84, 642, 2312], .done 10 0x3c2975a48b69ac4258637b8765b9a32c46483592bca7675cab294833756a94b82c872956ac4b3c8b96a372459bc45a37628b93a6548c27),
(0, [42, 84, 642, 2320], .done 8 0x53b4689ca277a63b25489c8c654a7293b82396a54b7cc5a47b29683869ba24573c8b3c427a569764c23b8a95),
(0, [42, 84, 642, 3328], .done 9 0x2943bc8a7569c685324ba734297acb68598a6c53b742b357286a94cbc3a962548797a54bc2836c9a562b43788c429ba5736),
(0, [42, 84, 648, 784], .done 8 0x4a3cb52698757b9843ca268c6a957432b9c43765ba82469b3c87a25b8524c37a96a92bc6435788cb9724a563),
(0, [42, 84, 648, 800], .done 10 0x9a52c3b78469723ca6b584b542637a8c9a495b63287cb5784a9c623a568b7c4293852a47cb639ab263948c758a7b249c65383a9745b6c2),
(0, [42, 84, 648, 832], .done 9 0x852c3697b4a54b928a63c7c53b7a24986c4276a3985bb43a52768c9c74b53a29862748c69a3b594c52a86b737b54a98623c),
(0, [42, 84, 648, 1288], .done 9 0xb372958a46c83b256479ac234857b9ca68367ca9254bba7c59384263459cba62878a724b653c92698a347cb59c4b76a2835),
(0, [42, 84, 648, 1296], .done 9 0xc2ab47396588259b6734ac756ba82c4396879b4a23c5256c397ab842cab735648927c968ba5433cb698452a7572b4a3c698),
(0, [42, 84, 648, 1312], .done 9 0xb563a489c27649735a2bc86a9573824bc4b769ca2835837a9bc526485a3b9c476278b49c5a26336ac872945b7c64358b9a2),
(0, [42, 84, 648, 1344], .done 9 0x856ba924c73c6a7b28354996c3854ba27a63b42c9857c852763ba495789a32c4b68ca92b64573b9628c4375a2c639485ba7),
(0, [42, 84, 648, 2192], .done 8 0x792654ab83c56a9cb274837259bca38467b4983ac526857269a3bc4276b834a95c687ba2435c94593a827b6c),
(0, [42, 84, 648, 2208], .done 8 0x3b96a42758c4738abc659234a5b96872c7549bac283675b3986c4a26b897a2435cac69b25438779bc58346a2),
(0, [42, 84, 648, 2240], .done 8 0xa35b96c7482c53b7a892649263745ba8c4c79a23685b96cb58a2437a43b7c5689258a3697c42b4796bc52a38),
(0, [42, 84, 648, 2312], .done 9 0xa5b938c6247248bc6a97537395b2c4a68468b957c23ac385b726a942b5c486a9733a5cb7642898a6c793254b82a63957b4c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_11 : ∀ c ∈ keys t1_11, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_12 : List (Nat × List Nat × Tree) := [
(0, [42, 84, 648, 2320], .done 9 0xba867c294533a68947bc524b8725ca693c5978236ab49476ab5283c839ba25467c9342ca5687bc942a5b36785468a9bc327),
(0, [42, 84, 648, 2336], .done 8 0x3ab5728c4694687a95bc32cb287a346597598b34c6a249c3a67258b8769c245b3a69b2a7c5834a5687c2b934),
(0, [42, 84, 648, 2368], .done 8 0xc4b79823a56c4827ab9365b4983c27a65c923a67458b27984c65ba3587a24c39b6a3972c6b485ab7859c6243),
(0, [42, 84, 648, 2816], .done 8 0x48b5269ca73c87269b45a35a39b42876c8c572b3469a58a7934b2c6395cab62784742c86b3a59a264b53c798),
(0, [42, 84, 648, 3328], .done 8 0x57ba3c82694472ca6b539863895bc427a3976b548ca2324b7a6c589b65a9432c7897c5b8236a4273b4869ca5),
(0, [42, 84, 2184, 2336], .done 8 0xb4963a8c27536c5a4728b9639bc854a72b25ac6473983867c52a4b9c68b23a5794b5a7628c43923c54786a9b),
(0, [42, 84, 2184, 2368], .done 8 0x47c68b32a958b3695724cac5387ab9426ca854279b639567ba8c423b532984a76c95836ca24b778594a623cb),
(0, [42, 84, 2184, 2576], .done 8 0x8c7a23b9546ca3b2769854ac769b48253962458c7ba385cb79a24367459cb368a245ba83c297684a295bc763),
(0, [42, 84, 2184, 2592], .done 9 0xc37a9542b8654a79c832b6abc69753248b2954a87c6393a42c6b5873b5a94c862735c6249a8b762c45a7398b4735a8cb926),
(0, [42, 84, 2184, 2624], .done 9 0x7c259368ba49a4b83c2756cb93256478aa72b386954c8ca35b2467942ac675b398c39752a48b6b7692ca35487a428b693c5),
(0, [42, 84, 2184, 2816], .done 8 0x9267a45b83c294ac58637b4632b9ac875a7928c5b43625b6c87a943c927a8463b54ab83c527697c38596a4b2),
(0, [42, 140, 176, 194], .done 9 0x29c576b8a34c7385a269b4bc45876a39258bc2639a477584ba326c96a85c9432b792a5837b6c48c657ab9342254c987ba36),
(0, [42, 140, 176, 322], .done 9 0x973cb42685a529b78a4c36ac897362b547c6b489a352c57b43a96283bc68a24579a283956b7c47b5ac92483685a32bc7946),
(0, [42, 140, 176, 328], .done 9 0xc73a6b2598472bc9a56843b9c546a2378945286cb37aa638549b2c773c64895ba28ac637429b53b426c7598a7359cb824a6),
(0, [42, 140, 176, 336], .done 8 0x425ac3697b88c632a7954ba4c967852b335b2794c86ab79345a6c28254c6a398b7b4253ac687927c4a6938b5),
(0, [42, 140, 176, 530], .done 9 0x7326a8c9b45287645a3cb9278496bac53587ab49632c267ac59483b83a7c6b9425a53987b264c529b68a743c8a3427bc659),
(0, [42, 140, 176, 548], .done 9 0x72b396ca854c96a2458b73b73a964825c36c2ab98547a387956cb248632a7c5b94b2753694ac8a85cb3426978639bc24a75),
(0, [42, 140, 176, 578], .done 9 0x3748b25c9a689b23745c6a7c8b94362a525ca384697bb54387a29c68a6cb942537b2693745ac8b9546372ca82347c8a965b),
(0, [42, 140, 176, 580], .done 9 0x7c2895ab634a7b342c6598b345a98762c952a8bc367497b25638ca45c8493b7a62275c6948ab3b62394a58c748b569ca273),
(0, [42, 140, 176, 584], .done 8 0x9ba62384c576923b547a8ca8567b324c95b863a2479c2794b6c8a53b2a579348c685ac2b64739b9634287ac5),
(0, [42, 140, 176, 592], .done 8 0x7b369582a4c975a24c63b8257ac8436b96c5a487329b863b547c92ac278b34a659c8325a47b96c53b7a24968),
(0, [42, 140, 176, 704], .done 9 0x7394658a2cbb56c842a37926c7834b9a58ca36795b423529ca847b6c8b47a62539352b68479caa8693b724c58c3a596427b),
(0, [42, 140, 176, 832], .done 9 0x54ab683c7299a7b3286c548ab4c59732697c2385a4b626c93b745a83c548a6279b4c3658b9a7226c493857ab7a23b86459c),
(0, [42, 140, 176, 2240], .done 9 0x23b87a6495c5bc3498267a584b67c29a3b254c936a78b73a8c42695c84a596b3725ab469c7283a7b3c562489264c9b8a753),
(0, [42, 140, 176, 2368], .done 9 0x3269a578bc4958a374b26c6b389572a4ca5c678b249357bca3426986348592cab7c92b78346a585b9c763a24589b7ac3426)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_12 : ∀ c ∈ keys t1_12, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_13 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 176, 2568], .done 9 0x2473b8c695a35cb769284a97a85263bc4623895b4a7c73c42a8b965b25c3649a785294b3c7a68b63a94258c7b65a4c93827),
(0, [42, 140, 176, 2576], .done 8 0xb5a469c327839874bc62a542ca8b3576946ca57b3928283b7659a4c7ca5b862394b294367ac858374659a2cb),
(0, [42, 140, 176, 2592], .done 8 0x37b4a58c29639764bc285a862475bc93a8c72a49356bb9543a782c6375acb48926a34c6587b92b63a28c4597),
(0, [42, 140, 176, 2624], .done 10 0x6a7b8c923547a3bc6924859485a623bc75364bca2798925b7834a6c38649acb7528a326bc9754c3925a6b748632c597a84ba6794c2b538),
(0, [42, 140, 194, 304], .done 8 0x82367a954cb4c5a83b296793746acb825b6a324958c7293a5684b7c57c2463ab988a6374cb592a784b5923c6),
(0, [42, 140, 194, 530], .done 9 0x753b9a4c28692678b354ca5b647a3289c7624a5c398b79ca38b65247ca592486b382a69bc4573b348967a25c8a9b65c2743),
(0, [42, 140, 194, 532], .done 8 0xb7a9638452c75ba943682cb39a52876c49b76a2c4358c4827b39a5684956cb273ac3827b45a96b3a5849627c),
(0, [42, 140, 194, 548], .done 9 0x4527cb369a85763cb2984a86a72439cb5b84c326a5978c9574236abb9587a2c364c3b9247a8653924c5ab678276a8b49c53),
(0, [42, 140, 194, 560], .done 9 0x57a923b8c6447c23956a8b8965acb4327962c54a78b35b9386ac7423c54a876b2986c7349b5a28ca734b95628a935b247c6),
(0, [42, 140, 194, 584], .done 10 0xc673b548a2929c74865a3b8ab7639c5246c2b4895a73c3b978a5264839b74c6a526cb7389425a25c4a9b3687a42c6b3987527c48ba5693),
(0, [42, 140, 194, 592], .done 9 0x78b4532c6a99374c2a86b5b69a23c875486cb974253ac53274968ba9a785c243b67b5964c283ac27a5b496387983b6a5c42),
(0, [42, 140, 194, 656], .done 10 0xa82b946c73558b92674ca324c8a365b974632a9bc875c8a547639b26c792b5384a2b948a5673c6823a5bc79497bc85342a67abc9426835),
(0, [42, 140, 194, 784], .done 9 0x2693ab4c785759c8b32a648b96532ac47a6c7845392b28bc365794a798ac325b647c8ba23594625bc46879a36c7249a835b),
(0, [42, 140, 194, 2568], .done 9 0xc23ab597684c37a8952b46289463a7c5b2394c5a7b68287bc6549a39c3a64b528792ac43768b5658a237c9b434a5c2879b6),
(0, [42, 140, 194, 2576], .done 8 0xc64287a9b537394bc652a8987cb435a26c948b6a723597854bc62a3932b5a7468c45b8c376a9297c2534ab86),
(0, [42, 140, 194, 2592], .done 8 0x783b549ac6246acb32879584c5a32b79695b324786ca8c79a65423b27c453b896a5768ac243b976c329458ab),
(0, [42, 140, 208, 304], .done 9 0x69584b723ca392bc6748a562ba798354c469735a8c2b763c92a548b8a5cb9372645ca6892437b7b4c9a83652a943685cb27),
(0, [42, 140, 208, 322], .done 8 0x3b5ac967482974ab5823c66ca7832b5942c796a3b845645b297ac8397c54823ab69758ba3c42696b53428ca7),
(0, [42, 140, 208, 324], .done 8 0xb4a528967c37b9c54328a672594a83cb657934a62bc86ba7945c3287b59c34a26839c75b6248ab86a49253c7),
(0, [42, 140, 208, 328], .done 9 0x4a869b3752c846b29573ca945cb32876a93a785c264b8695a2b473cc3587264a9ba3c7b65942892a58674cb364cb923857a),
(0, [42, 140, 208, 530], .done 9 0xa753c4928b65247cba3869b7a5c98423648536acb792c8a4735296b762bc3459a8a359c4b86724c28a93657b8a5439b27c6),
(0, [42, 140, 208, 532], .done 9 0x2b379684ca5743869ac52bb4a628937c55236a74b8c979b52436ca88396b27a5c4a8b4632c97593ab687c4255a9b68c3724),
(0, [42, 140, 208, 548], .done 9 0xb625a78493ca64978c5b32c2384a59b76b376592ac842a7c98b53645cab89376248a32c756b9473ba546c29836a85429bc7),
(0, [42, 140, 208, 560], .done 8 0xa276954b83c6a4c952387b7526b8a93c4c75389462ba8a6c3b75492974acb852362bc694853a782397b45a6c),
(0, [42, 140, 208, 578], .done 8 0x9476ba38c25862ca7b354925c4a7869b37c2b368495a7a4b85632c9b754269a3c88a7934bc5267b839462a5c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_13 : ∀ c ∈ keys t1_13, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_14 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 208, 580], .done 8 0x76c524ab3899b748a25c369c76854ab3229ab8c64573a48c769b2359a52c34786b3965b427a8cc43b5a28697),
(0, [42, 140, 208, 584], .done 9 0x68b549a3c27b34c587a962b23954ac768798bc4a2536649b852c3a76c73a82b945a64c3958b278c52a93764bc57a3b98462),
(0, [42, 140, 208, 642], .done 8 0x7c6b8352a498c953624a7ba74832b9c567a5c48326b94b289763ca54792ca8b5368a6c2b7539479b34685c2a),
(0, [42, 140, 208, 672], .done 9 0x427935a68bc95a324c86b72b6c95834a7b4a53c276892ac463b5897279ac6843b572483ac6b956859273b4ca8297ac45b63),
(0, [42, 140, 208, 770], .done 8 0x2ac87645b393a5946b827c2c59634a7b8785923ca46b6853c24ab7975b638429ca938672ba54c935b847ca62),
(0, [42, 140, 208, 772], .done 9 0x3b7a652984cb89c745a6234ba853c2697b7a6523948cb58326a74c97cb836a9245a4b83c9726593a28c64b75c29b45a7836),
(0, [42, 140, 208, 776], .done 9 0x627a95bc84382a6c9b75434bca876259339b675ca2849c4a3b762852456c97a3b88c59b6a37427359b6482acc963b8a4572),
(0, [42, 140, 208, 784], .done 8 0xa2637859bc486974c32a5b9467c5382ba34659a287cbb345687ac295739a64cb289742ac385b67395c28b6a4),
(0, [42, 140, 208, 800], .done 8 0x86b72495ca38a379bc5246436927ca85b3b7649c258a7259a68b3c43abc58462795b3a892467c74286ab3c95),
(0, [42, 140, 208, 832], .done 8 0x82b467935ac4b8279ac53637b4826a95c52a3c746b98b83472c6a59c2a569843b736ca7b492857584296b3ca),
(0, [42, 140, 208, 2208], .done 8 0x758369a2bc49b86c5273a438a425b9c67ca4b36795827b953682ac492b5a4c6783c43ba68529756247ac89b3),
(0, [42, 140, 208, 2336], .done 8 0xb95c74a2638c683ba24759896abc37245965b842c3a7ab7845c29368c957a6234bc24ba536897a9c8765b423),
(0, [42, 140, 208, 2368], .done 8 0xc849b75a623bc623a847956a4879325bc849523bc76a37c6842b9a53cb4598762ab84a26953c774bc9a83625),
(0, [42, 140, 208, 2568], .done 8 0xa5389724bc689b4c63527a7c6a948b532734c85ab9629376845acb286a379bc245ab768c29354237a94cb568),
(0, [42, 140, 208, 2576], .done 8 0xa72c49653b85834267acb92c5684a39b7b7346a98c25647c835b2a9b94578a36c28576c2b493aa8c57b43269),
(0, [42, 140, 208, 2592], .done 8 0x76329854cabc93b7a5286426ba895c743bc259437a682674c893ab58263b75c9a4795a3b6482c58a6b347c92),
(0, [42, 140, 208, 2624], .done 9 0xa73862b945c62795438bca79bc23465a88c6b9524a37b9284a673c57284b63c9a5765a8b942c3729568ac43bbc893425a67),
(0, [42, 140, 208, 2688], .done 9 0x39476258acbb643875a92c8a739425c6b93c85b2467ab85237c64a997c43a582b6854cab93726a93c5b274867b86c245a93),
(0, [42, 140, 208, 2816], .done 9 0x3c7852ba6497b924c356a827c4ab5936895723468bca67ab45c82936749ba5c8328967bca324529438bc657ab869452a3c7),
(0, [42, 140, 322, 530], .done 9 0x5c39b87246a2b6c743859aa37462c589b8c75a39b642c7b8a5432697a3cb865249b4c75a938269ba438527c636c2945a8b7),
(0, [42, 140, 322, 532], .done 9 0xa7496b3825c8c24596a73bca789452b638c6ab94357224ac93856b7b96ca754328986c35247ab8a6324cb7598ca69b57342),
(0, [42, 140, 322, 548], .done 9 0x3a48b7c5296692b7c35a4848ba695c723cb427a38569a724b93c6583b7a59c26849c7468a523b8a96c5b3742b92374c56a8),
(0, [42, 140, 322, 560], .done 8 0x63ca5b42879b67c938a2452a9cb364857c89b3a57426a486b7c5392b328a64975c9b76c82a435928534b6c7a),
(0, [42, 140, 322, 580], .done 10 0x895ca7b2436794acb2358624735b6c98a8ca7659324b357c248ab9686a4c9b273524a7c93568b9c4a3b765829864c5ab7234b82a95736c),
(0, [42, 140, 322, 584], .done 9 0x73869a54b2c37962c845ab98a52bc74634ba86972c35725936b8ca4469a758c3b264278c95a3ba26b38549c77c24639ab85)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_14 : ∀ c ∈ keys t1_14, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_15 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 322, 592], .done 9 0xc768a5243b99634c578ba2c5327a8b9645a76c9b42839b76382a4c54ab9362857c4678ba239c5276c5b9a483c3824769a5b),
(0, [42, 140, 322, 642], .done 9 0xb46c23875a9293478a56cb9623857c4ba694a538b2c74853b2ca796c9548b32a76736ba8c2945974a85c32b62ca97b46385),
(0, [42, 140, 322, 656], .done 8 0x275469ba83c6bc93a2847583b9c25764a83956ac2b47c8b963a5742b6482395c7a83a5467b9c24ba3827695c),
(0, [42, 140, 322, 672], .done 9 0xa5864c3b29763897a45b2c2cb3485679ac942b5837a6b43a876295c293ac674b85b9ca8572634b6324895ac794c285ba673),
(0, [42, 140, 322, 704], .done 9 0x793568cb2a4972a65c38b46a5793bc842974a32b8c654287b9a536ca2673c89b548c5627a394bc2b4937a8567385b4ca962),
(0, [42, 140, 322, 772], .done 9 0xca867395b2483756ba924c84b97c63a5225c89ba467329ab3c75864c4269ba758337cb985a46256c97b42a387c59a63284b),
(0, [42, 140, 322, 776], .done 9 0x48c79653b2a6ac3754829ba862b7934c549b38765ca25427b39c8a685a3426cb797ac9324b865a83c59426b75b64897ca32),
(0, [42, 140, 322, 784], .done 8 0x5274ca8b963925a4bc7863b5346c78a296a2573bc98493bc2a76485953c647a8b28c69547b3a227bc965843a),
(0, [42, 140, 322, 800], .done 8 0x58b439ca6724c38657b92a2c56b843a795cb638297a448b5c3a26978973c2b465a4cb39a627852c5b6348a79),
(0, [42, 140, 322, 2568], .done 8 0x7294ba5c3869a47c68523b789a5324c6b8a74bc632592b3649a75c8a879bc32645839567cb24a8c79a56234b),
(0, [42, 140, 322, 2576], .done 9 0x987435c62ab38a2b59c764965ca74283bb73c596842a7b96c82345a8b953624a7cc94b6a852378375a62b9c47ac2b863549),
(0, [42, 140, 322, 2592], .done 8 0x28534a7b96c5872a9b643c976a45b32c8ca92534b786328794ca56b976c4ba3258c34b7a98526a9b24c38765),
(0, [42, 140, 322, 2624], .done 9 0xc836b4275a92b4a9c86375385a9bc6274b7963ac84256a2c9b854378acb3742659c34b9a876529ca5736b24875c2386b49a),
(0, [42, 140, 322, 2688], .done 9 0x7b269438c5a942ab7865c3724639bc5a8b36785492ac5c784a9b632927a34b865c34c79ba85263a425c67b988324a56c7b9),
(0, [42, 140, 322, 2816], .done 8 0xa43c7865b29326c5a48b97a8cb5497362b768c35a4295487b63ac92273abc8945653cb847296a5c29683ba47),
(0, [42, 140, 328, 530], .done 9 0x3a2b786945cc4a6798532bb37a69845c28b425396c7a7984a5bc326b8a64c35927b869ac3457279a853cb2467b69245ca38),
(0, [42, 140, 328, 548], .done 9 0x4367b952ca8a87c4952b367b849a6325c63b2798c4a54938ac7652ba8496c52b37b46952c37a826cba7854937354c9b68a2),
(0, [42, 140, 328, 560], .done 9 0x6428593acb7b837562c4a926c548937ab254c839b6a73a86957b42cba8249357c623895c4a7b69a6c358b7248379a5b4c62),
(0, [42, 140, 328, 578], .done 9 0x3b745862ac9793845bc62a3642ac879b59bc738624a575b6c9a23849376c582a4b9248c5b367a97a2c3548b6265c7b349a8),
(0, [42, 140, 328, 580], .done 9 0xb6a8c479352ba94723c5867b695a4283c39c647b8a52b693782c5a48a2cb753946359c648b27a6ca2b9358746c498a7253b),
(0, [42, 140, 328, 592], .done 9 0x8c9ab264573a65c4b87392c89a267b453b7495ac2638c4596328ba7c942875b36ac73b86952a478a5462c93b8ca7365294b),
(0, [42, 140, 328, 672], .done 9 0xa8974b5326c478b392ac65492b38a657c23985b7a4c6259a8c4b3768275bca6943362b7a48c959a67485c3b25c8946b3a72),
(0, [42, 140, 328, 704], .done 8 0x4259c63ba877ba65c4928379b83c4526ac5b93a784627b68a24395c34ba9c27685b3789c6a5243b649a275c8),
(0, [42, 140, 328, 2568], .done 9 0x953c476a8b23a94628bc75936c58a74b28b7324ca65974ba38c6295385a2cb946748b7c653a9283b7924ac5685c673b924a),
(0, [42, 140, 328, 2576], .done 8 0x25486c73ba9b278a345c9682a6bc79354b2537c6a849285c47369ba8b269534a7c3a682459c7b83a59b6724c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_15 : ∀ c ∈ keys t1_15, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_16 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 328, 2592], .done 9 0xc5689b742a346a32c79b852683ab7954cabc75823649a27bc53496847b86c92a35954a7862cb38957a4236cb85cb69a7342),
(0, [42, 140, 328, 2624], .done 9 0x7cb89356a4248a32c96b5797864c23ab5c94b38257a6972cb56a843729ab86c453c56243a978b4567a8b3c922c549a8b736),
(0, [42, 140, 336, 530], .done 9 0x38c4b29675a94b6c7a283527a6c8459b382a37956bc48479a5bc62327cb469583ac27934ba5682b458a376c98a2b5c36794),
(0, [42, 140, 336, 548], .done 8 0x76a48952cb3c274b3a58966bc2953a8477b4238659ac8c36b4597a27b85a429c3696837ca24b59c248b57a63),
(0, [42, 140, 336, 560], .done 9 0x4865b3ac27976483a2c5b996a7b3c84259a428c37b657395264acb8928ba6c75433872ca6b5944b38756ac292c489ba7635),
(0, [42, 140, 336, 578], .done 8 0x76c5a28b9346458abc3279a62c8b493573725ba496c8a83459c6b27985abc6732423478ca9b656b527a3489c),
(0, [42, 140, 336, 580], .done 8 0x97cb28354a67bc23456a9825896ca437b8a3c94b67258295bc367a4267438a9cb5893257cb6a47a48bc65392),
(0, [42, 140, 336, 584], .done 8 0x54ac968b7322b683495ca75c86472b93aa96bc853427b896a4c375275b3ac624895734a6bc92873b6c982a45),
(0, [42, 140, 336, 672], .done 8 0xc3749b5a268a4c795832b682763c95ab49b674a85c328273b945a6c8a792b36c5429563c874ba8ba4527396c),
(0, [42, 140, 336, 704], .done 8 0x5b92c87a34673a59482cb673b2a58c69475b8a6c24393a956427b8c78425a3c69babc624573898a23569b7c4),
(0, [42, 140, 336, 2208], .done 8 0xb29c7568a433a24bc9867572693bc4a5897384b5a2c698a43b726c54a3967b258c6384ab25c978cb93267a45),
(0, [42, 140, 336, 2568], .done 8 0xa4b39c76258c426a93785bb72ca8693458c2b96a4375b76294a538c3c65b82a49752b83a7469c97835c24ab6),
(0, [42, 140, 336, 2576], .done 8 0x8963b2ca74553b648ac7297a49c683b25847a2635b9c5c9b487a36252b9ac476837ac3b8652497b683245a9c),
(0, [42, 140, 336, 2592], .done 8 0x3945a8bc726ca245937b8675b84263ac97ac459b6382346bc2985a7bc5942387a62bac683754923a748c956b),
(0, [42, 140, 336, 2624], .done 9 0x637b5a9248c8c3267ba45968b74c253a992537ac86b4b5a4c97832647362acb598cba54836927a42985637bcc46258a793b),
(0, [42, 140, 530, 584], .done 9 0xb8a5943627cc48b7a5236945bc6378a299b67c53248a4782a9b6c358a75bc369249752c68b34a64a3798c2b5b5a84c93726),
(0, [42, 140, 530, 672], .done 9 0x39ba72465c85678b9ca42395a83c67b4254a3c782b967a6b38c5249c35ab27469897a3b452c86573cab492683748a5b92c6),
(0, [42, 140, 530, 704], .done 9 0x729436b5ca82a6b958c47382956a73cb483c7564a9b28ab4c2367952854a3c976b5b736a8429c24598acb6378ca462b9753),
(0, [42, 140, 530, 776], .done 8 0x4859c236ba796258a47c3b3c724659b8ac5b63428a7925ab67c4893975acb42836a9684c2375b29c8b64573a),
(0, [42, 140, 530, 800], .done 8 0x8326c9ab745a526487b93ca832b5c79648239b765a4c8a942673c5b2a9c4b653878675bca49234359bca8276),
(0, [42, 140, 530, 832], .done 9 0xcb956a384278324957ac6bb4a3c6827957c362549b8a86a753bc42997c532b8a64c57482a9b635746a92cb3882a3bc56794),
(0, [42, 140, 530, 1072], .done 9 0x75acb2493866953b47a2c83859cab467239647ac2b852835b97a64c5a9b78243c6b73569a482c8a5426793cb39a5c64872b),
(0, [42, 140, 530, 1090], .done 9 0x73245a986cb9a3c7682b5494a78c2365b6b354298a7c9834b75a2c67b8459362ac736584ba29c9786c5b2a34974a23b5c86),
(0, [42, 140, 530, 1092], .done 8 0xc42b698a753635ba748c928a63cb9724529368acb5477824a569bc39283c7ab4658a5269c437b7984c2ba356),
(0, [42, 140, 530, 1096], .done 9 0xc95b6874a234378926abc528c574a3b695b273a4869c9742a63bc85c28653b4a7993468ca27b586bc79432a5b37a6c89524)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_16 : ∀ c ∈ keys t1_16, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_17 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 530, 1104], .done 9 0x9a35c27b48668a4972c53b685ba743c298257bc3a496c489a3267b5a83269c54b74ac2756398b7b83c29a4562584c69ab37),
(0, [42, 140, 530, 1168], .done 9 0x69bc5843a278cb9236a574a36795248cbb4986c7a253872c69b435a24357a6c8b99c3465a728bc29b4a635788a6c2354b79),
(0, [42, 140, 530, 1184], .done 9 0x46927acb385c879ba4356264ac892537ba8764539b2c93648ba57c23759b4ca2866974b2c3a58b567342a8c9375894ca2b6),
(0, [42, 140, 530, 1216], .done 8 0x387b2c5a964736ab82c594859a426c3b7934a687cb259386c5a274b839b2574c6ab5847c3a26992c48b5a763),
(0, [42, 140, 530, 1282], .done 10 0x76243a5c9b896a5c2873b426bc9a487532c36594a7b8c968a5432b72ca4789b536c6985a3b2745c36a74b8927b6534a928c2935c8476ba),
(0, [42, 140, 530, 1284], .done 9 0x82549c76ab33578c4b96a2352674ca9b8954b7a683c23849c756ba292c75386a4bc7a5243698b3649c78b5a2a8675bc3924),
(0, [42, 140, 530, 1288], .done 8 0x253468c9ba7839ab7546c2284ac96573b7b42569c3a88a9b6542c37c9375482a6bba2895346c72a8cb594637),
(0, [42, 140, 530, 1296], .done 8 0x278b954a6c38249a56c7b3c8a7594623b97436abc258c39b8a256474682acb7935489267ca35b7c59a62b483),
(0, [42, 140, 530, 1312], .done 9 0xa92458cb3766348ab2c59789c463a52b7b93ac67842573a5849c2b64ca6b37859294cb375286a29ab36478c54b3857c962a),
(0, [42, 140, 530, 1344], .done 8 0x9ca42b57863724b8a9356c248b95a736c7ca9235b4867b6584c293a8b249c6a35797a2b543c866b4972a583c),
(0, [42, 140, 530, 2208], .done 8 0x659b23ca87456bc4a78293748b63c9a524923ba6c5782c84965ba37849276a53cb9483ab675c23759a4b268c),
(0, [42, 140, 530, 2240], .done 9 0x59b346c8a72a56b437892c2bc598a74368ac59b623477c8a945b623c84b76329a5935c7b42a686b2349857acb6843c5a972),
(0, [42, 140, 530, 2336], .done 9 0x8bc573496a2b852497c36a59ab82c347683cba957642c835a72496b365ac984b2734ba2c68597b487359c6a2896c5a24b73),
(0, [42, 140, 530, 2368], .done 9 0xb8534967ca2869b4c2a3758943a256cb79728ac3b6547ac294b8356684ba753c299a234c685b78573b46a29cc53286b497a),
(0, [42, 140, 530, 2688], .done 8 0x47b529a6c38c8539246ba7728a36c594b78b54c3926a2b48a365c79c5384a7b269a7b2596c3489753c4b826a),
(0, [42, 140, 530, 2816], .done 9 0x56a9c42b783a37524b698c79b4c52638a9a34875b62c9b25ca86374a358c9746b2c52a637948b45cb8a379264578a3c2b96),
(0, [42, 140, 530, 3136], .done 9 0xb27953864acc6527a4b398b45982a76c3bc67425a893295b36c74a889a673c2b45925834c7b6a8c54976a23bbc6987542a3),
(0, [42, 140, 530, 3200], .done 9 0x4c9578b6a3285c4ab937267634258bac9a35b6748c92c9687a243b5a2b3957c4687cb59a234684a2367b958c9ca735684b2),
(0, [42, 140, 530, 3328], .done 9 0x4c63a95827bc624a5897b32749a6b38c556ac28b4397947ca6532b853ac968b4729b67c58342a759ca4b823653ac689b274),
(0, [42, 140, 548, 642], .done 9 0x4c65a32987b893c2a54b7686bc9a24753ab79c548263587624a3cb9b75c48a62932bc7a6954838ca3647925bc9a45b76238),
(0, [42, 140, 548, 656], .done 9 0xbc5986a3427c6584b9723a92a4386bc759c7a46385b23978b4a26c586cb397425a79b32486ca5a7328469b5c8a95b763c24),
(0, [42, 140, 548, 770], .done 10 0xa4b632c7985a32685947bc627acb958342647a359c8b8a5bc67423964c3892a5b77b2638459acca9b32576845ab423876c9a78c9b64352),
(0, [42, 140, 548, 776], .done 8 0x9648bca3257a92c856734b86749ba3c52b39576482ac5ba42687c933b9872c65a46497ba8c2353a78b2c5649),
(0, [42, 140, 548, 784], .done 7 0x69a5c34827ba76c829345b72b3a48965cc925876ab4358abc64732983c275a69b48a5b963274c),
(0, [42, 140, 548, 832], .done 8 0x73862a5c94ba69bc875243b4673a82c599325c4876ab3a72b49865c79c2a3864b58c952a64b73a84c327569b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_17 : ∀ c ∈ keys t1_17, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_18 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 548, 1282], .done 9 0xb348c679a52528673cba9429b837c654a685a372c49ba79284b365c572c6a4b39886c2ba74953b542a8967c357893abc426),
(0, [42, 140, 548, 1284], .done 9 0x46c8a572b39b4c83a276599ac6854b2377b62a89435c783b4a95c26b396c8547a247b863ca529359a72cb6488ac49362b75),
(0, [42, 140, 548, 1288], .done 8 0xb7236a8c5494b932c76a58973c6a528b42b498a67c538273cba69548cb9a5237466b297a3485ca6c35948b27),
(0, [42, 140, 548, 1296], .done 9 0xa92738b5c64b52948a67c3b967a34c25875b2ac864395ca637b9482b576c83a4292684793bc5a9347b68ca25b76a5c43928),
(0, [42, 140, 548, 2208], .done 9 0x7486c9a52b39c25b84367a4562ac378b96a9428b735c234968ab5c793a5cb6847292c7836b5a4ac49357268b69ab5823c47),
(0, [42, 140, 548, 2240], .done 9 0xcb725984a36a824c975b362c5b69a3847ba9628357c447acb96352894a83b765c27a952463bc88ca9365724ba6c35b87429),
(0, [42, 140, 548, 2336], .done 9 0x94358ba27c66b894ca72355bc2937a4687526983acb4a6b4538c97286a57923cb4bc24953a8678cb9a635742ab87594c326),
(0, [42, 140, 548, 2368], .done 9 0x34cab2795863ba27946c5827859c346bab56ca394278b5942a3768c7bc2863a4958c572b9463a4b385ca7926859762cba43),
(0, [42, 140, 548, 2688], .done 8 0x9ac3756482b56394b87ac2c54a37268b997a462cb385a5843c6b927bc59237648ab7456c89a235b6387a429c),
(0, [42, 140, 548, 2816], .done 8 0xac56784293bc64a289b35762c3498a7b52b5c6a8349793852ab67c49c34687a5b2a9c75b2846337b5984ac26),
(0, [42, 140, 548, 3328], .done 8 0x28a9b3c457628cb46957a329a3b8456c7865b2a9473c236cb548a978b62a794c359a38467c5b2ba4c7859326),
(0, [42, 140, 560, 578], .done 9 0x784b2536ca9c5a7b3289647c54269a83b234c8ba97562b6a897345c72c345b68a92ac65798b4389a632b4c758b9c6542a37),
(0, [42, 140, 560, 580], .done 9 0x93578c6b42a6a23b58c497257a98cb4363a9524c687b96b8a45c7328a7596c342b463b9ac8572b86352a74c983796cb524a),
(0, [42, 140, 560, 584], .done 9 0x92c64a83b7554832ba7c964c3267a985b396cb247a8587635924acb53b94ac82678637a495cb234bca5276898ca59623b47),
(0, [42, 140, 560, 704], .done 8 0xb43c865a729c754b826a93b5897a62c434ab8672c539b7593a6c428a4387c926b57c9a68452b3869abc23745),
(0, [42, 140, 560, 770], .done 8 0xb3a825497c6279a48b635cb527864a3c99b732ac5864964acb273858c35a6b974224cb7368a9537a54bc8926),
(0, [42, 140, 560, 772], .done 9 0xb3a5486c9727394a8b52c6a4c3b892675b586243c97ac72b3695a483a85b624c79b569284a3c7a36b798c54239b45a2876c),
(0, [42, 140, 560, 776], .done 9 0x38a24c69b574a752c3b869782ca9b3654b97a36482c59324a67c58bb63ca7954288974263a5bcb2875963ac4469bca38572),
(0, [42, 140, 560, 832], .done 8 0x825abc436795c67982a43b8b5a639472c9354678ca2b475bc9a2836a6978253c4b837bc95a6249745a8c32b6),
(0, [42, 140, 560, 1090], .done 8 0x9b7268a543c6b924c8a573c2763b4a85986acb297543b67c59a348283b954c627a5b83947c26a6ac243b5798),
(0, [42, 140, 560, 1092], .done 8 0x427a9538c6bc9a425b6837c8a5297b346896ac724b3582653ab794cb259c3764a8572964a8c3b23b9c4657a8),
(0, [42, 140, 560, 1096], .done 9 0x9a527638c4b9a37562c8b473cb489a562597a42368cb8476ab9325c8ab26347c59278abc46395276945c8ab368c3a7b5429),
(0, [42, 140, 560, 1104], .done 8 0xb3758ac9462647ab38592c564b893ca27b6a834592c7b63c58a279457436a829cb263c98457ab6a83bc95247),
(0, [42, 140, 560, 1168], .done 10 0x75689b3c2a42a94bc638572bc6379584ab5a286c47938932b574c6a7936ca48b2585ac23749b62763b5ca89425386c4a9b727489ac56b3),
(0, [42, 140, 560, 1184], .done 8 0x29c4a35786bc5427a368b9c76ab8249538b2a673954c9ac253746b883b794c5a628457a369bc2a32b78659c4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_18 : ∀ c ∈ keys t1_18, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_19 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 560, 1216], .done 9 0xc9385267ab436c98a27b45b7489536a2c864b2a73c958ca3576429b26a745c983b6a385b4792c3c9b487625a98a2bc74356),
(0, [42, 140, 560, 1282], .done 9 0xcb82347a569394c2b7658a56728bc93a487b9c3625a472b65a8349c5ca794862b386529bc437a3c925a64b879685b4c23a7),
(0, [42, 140, 560, 1284], .done 9 0x8a74b362c9568b2437a5c9276549ac8b3a65329b4c7883769bc42a59368cb57a42b634a52978c7c95a82346ba849c7632b5),
(0, [42, 140, 560, 1288], .done 9 0x6742ac9853b72835c69a4b39cb26a84756c7a294358bc846b3752a936ba847c29573945b26ca88b65943c72a46c32ba8975),
(0, [42, 140, 560, 1296], .done 9 0x768245a39bc23489b56ca786973ac254b529cb6a4387863b975c24a56ca372b48946a7cb289355a4278c396b927c356b48a),
(0, [42, 140, 560, 1312], .done 8 0x53869a472bca69b4c32875ab8c72435968a73c26549b35a827b46c973426a9b58c36842cba5973b596c2748a),
(0, [42, 140, 560, 1344], .done 9 0x376b5a98c248b4379c25a69c285b34a7626c7958a43b935a4cb876262ac3b584797526c498b3a9735c628ab4c68ba754239),
(0, [42, 140, 560, 2208], .done 9 0x8357c64ab927962a5cb834c5a4762b389753bc28649ab7c298a345682b56a94c7376b8c2493a58ca7692354b7b95362c4a8),
(0, [42, 140, 560, 2240], .done 9 0x482b9a6357c836ca9754b28b63a4975c27b59a632c48845b3926a7c9486cb5a7328523cb79a46927a586b43c8496b723ac5),
(0, [42, 140, 560, 2336], .done 9 0x976a4b52c3885c27ba643928c69475ba32536c8ab4799a86475b2c38bc6437295a3acb8749265a832657b4c98963bc7542a),
(0, [42, 140, 560, 2368], .done 9 0x87624bc3a598297a4c5b63a5947238c6b59bc3a48726ac537b8964275ac328b46953ba7c4896287a5b2946c32b45a786c93),
(0, [42, 140, 560, 2624], .done 8 0x4c7b3a28695a42c67389b5a4b9c78623585ab6397c426c59a287b348632acb4975c87b5a34269b6c328a5497),
(0, [42, 140, 560, 2688], .done 9 0xc32689b4a7572a4cb5986348cb32a9576935c6b8a247427cb95836a8cb259746a38ca9562374b92a83bc6574a8c475b2639),
(0, [42, 140, 560, 2816], .done 8 0xa785cb923468c2a597364b85697cb3a42846972a5b3c9a2835b7c463b952748a6c5287364ba9c948b7653c2a),
(0, [42, 140, 560, 3088], .done 8 0x7389c25ba64a64389c25b727c8a3649b5b53c7a896243a75c6b928428a76c4395b294c7b3658a58726a439bc),
(0, [42, 140, 560, 3136], .done 9 0x57a39b4c286b6495a378c27ba5489623cc9375284ab6c9823b76a54598726c4a3b4c2758a936bc64a7b8532972c36895ba4),
(0, [42, 140, 560, 3200], .done 9 0x84739bc256a5789b326ac42b63a5c7948a4236b97c8557436a892cb7b9a3842c568463a5297bca4c97536b289b4ac538672),
(0, [42, 140, 560, 3328], .done 8 0xa2365cb94876ca8957234b8c5b7a2469326b754a398c637acb85492439a756c82bb4698a52c733b8297c64a5),
(0, [42, 140, 578, 672], .done 9 0xa87356cb429934b7a5c68274a9c326b852573cb648a9937256cb8a4a6358b4c9272985a43b67c8a24357b6c994a2683b5c7),
(0, [42, 140, 578, 772], .done 10 0x27ba35c89462b7a984c536b5c7468932a6b94875a23c9268a57b34c2a3b5c98476a8b64297c3564a79c2583b82a6bc39754935b6ca8472),
(0, [42, 140, 578, 776], .done 10 0x8ca7436529bca2b7943865b8a693245c7b452a3879c668234c95a7bc53972648bab948a5263c7c943b75826a958a4b2c7638a6c75b2349),
(0, [42, 140, 578, 784], .done 9 0x4a79c65b28367ba584c2934859ca73b26863b59427cab27a98563c4c429685a3b7672b83c4a95a7956b42c382965384ab7c),
(0, [42, 140, 578, 800], .done 9 0xb6a25834c97274983c5a6b2736b9c5a84895ba7263c4832456a79bc2495c6a73b863bc297a845453cb967a82c3b75a49862),
(0, [42, 140, 578, 1096], .done 9 0x7b928534a6c5b862ca7943c67489a52b3b65932478ca2c4a9b567388cb75a49362967c4a83b52c97a8b45236c87b26453a9),
(0, [42, 140, 578, 1104], .done 9 0xc3b76942a852489cb5763a73c459a286b273894ba65c46839b5ca2776ac492358b8a362b7c59497a52384cb65378ac2469b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_19 : ∀ c ∈ keys t1_19, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_20 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 578, 1184], .done 8 0xa853b2c4967c89ba7456326ba7493528c398672b4ca573485cb69a2259463bc8a72b57c84936a37c5b29a486),
(0, [42, 140, 578, 1216], .done 8 0x93b75a4268c5462c938a7b8c6a9527b4393bc24a675873c49ab685293ca427b685879a25bc6348a36754c2b9),
(0, [42, 140, 578, 1282], .done 9 0xa8b439765c24725368ab9c975acb42836b347a58296c89724cb6a537ba5243c69829c4637b58a9586b473c2a85c467a29b3),
(0, [42, 140, 578, 1284], .done 9 0x9385bac67425872a3cb4967348a9b6c52c5ba3842796b73a846259c5c9b863274a67a5c23849bc9b2365a7488325c49b67a),
(0, [42, 140, 578, 1288], .done 10 0x7ca384b59262ca938564b75a89bc62743c7a92b548633827496a5bc75482cb693aa4263879c5b8237564c9ba68b754a32c92637b8a495c),
(0, [42, 140, 578, 1296], .done 9 0xa648b725c39624ac798b539c7648b3a25728c4ba5369c4598b7263aa358b2c97648c6a25b94738a65274c9b38ab295c6743),
(0, [42, 140, 578, 1312], .done 9 0x6843ac2b957ac35794862b4a86bc75239b358769ca24867a2c95b4329837a6bc45c3597462a8b3ac7264598b825679ab3c4),
(0, [42, 140, 578, 1344], .done 7 0x295b8c3647a9765b3c8a24a7c48236b59a326b7984c5258b6a34c978a972c43b658cb9a653742),
(0, [42, 140, 578, 2688], .done 8 0x98c5b2347a6a87524c3b69b972358ac64b378ac95462247a9b53c6872b89a43c657ca5243896b8c5b29a3746),
(0, [42, 140, 578, 2816], .done 9 0xa2986c347b526943b8ac75c34b72958a63a824c65b977538c49ab62b298a5674c3b269c57a438a63c5948b2783a42c76b95),
(0, [42, 140, 578, 3088], .done 8 0xbc86475932a9a4825c36b7ca728b96453943ba5827c6c6a74b95283b83a256c479c64a7859b3287b9c25a346),
(0, [42, 140, 578, 3200], .done 9 0xbc28635497a2ac6485b7399538426acb7b9635a4827ca2b534986c7548763bc29a2a65b89c4377a8b32c5469bc9843256a7),
(0, [42, 140, 578, 3328], .done 9 0x67a92548c3bc2a539748b6b4c6735298ac63ab754829965ac72384b249c8ba76352538b7c4a96ca794b6283586bca937542),
(0, [42, 140, 580, 672], .done 9 0x3ac7982645b3b6275849ac6459382cba74b5938a627cb736a4928c58367a4c59b2395a2478c6b5b3c9748a628c75349ba62),
(0, [42, 140, 580, 770], .done 9 0x56b43ca2987c97a42b65387a8432b9c56759c2836ba49486c5ab732b26a7c845939b38675c4a2729638a5c4b39c6752a4b8),
(0, [42, 140, 580, 776], .done 9 0x82a3967b5c48a746c329b5297463b58acc85236497ab79c245683ba8c74a69523b756348b29ca837ac6b925484965a23bc7),
(0, [42, 140, 580, 784], .done 8 0x8692cb7a345a8b23497c6547b39a2c658b5834267ac96b45c3a92879ba8c523647869a2bc43756ba435c8297),
(0, [42, 140, 580, 800], .done 9 0x63b9824ac7529546c8a37b593a26b487c25c8a36947ba89764b3c5275862ab3c49648bc29a37584c2b7a96538a6b247c953),
(0, [42, 140, 580, 1096], .done 9 0x45c8962b3a7ba3254c9786976c384b25a39675c24ba8a3482c5796b4c859ab376292a546c738b642b8395ca7837ba4926c5),
(0, [42, 140, 580, 1104], .done 9 0xb842735c9a6362b8745c9a2897653ac4b9628345acb7b295a38c467a28c679b4538c97b256a433659b427a8c8a5b3962c47),
(0, [42, 140, 580, 1184], .done 9 0x976b4a23c588c64395a72b23749bca65868b923a74c59cb427536a882bc6753a49b62a935748c84b7925ca63574b963a8c2),
(0, [42, 140, 580, 1216], .done 8 0x4693ab7285c372bc9458a68a72b94365cb6987c2354a97834a6c52b8c5469372abac632b875946925b7ac438),
(0, [42, 140, 580, 1282], .done 9 0x7b32ca4859678bac56924364529bca8736825c39ba7447596a2b3c8ca9437682b57362a98b5c48924c7ba63597cb24538a6),
(0, [42, 140, 580, 1288], .done 9 0x4ac6853297b4b265a38c794835ca96b27354b9a276c84ab3c7596287b253ca984649258abc6738cb972a36454ab9273856c),
(0, [42, 140, 580, 1296], .done 8 0xa63c48b7295c3b549a76287b85c923a4675ab96c38248a327c4b9658c75b29a346b6437582c9a8ab36c97542)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_20 : ∀ c ∈ keys t1_20, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_21 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 580, 1312], .done 9 0x2935a8c746ba23978c5b464ba52c97386a23b8c796544925b3768ca92c68a547b38ca7956324b9842765acb3a5b74c82693),
(0, [42, 140, 580, 1344], .done 9 0x57c23b4986a64c72538ab936a9c24b5875a3c249768bb5ac6743982a63c5b874922758a396bc46bc87a349527bc9a586234),
(0, [42, 140, 580, 2208], .done 9 0x39bc48756a2743ac2b8569a7624c389b5295648c73ab3c4a2756b98c73b4a298562ac97386b54a459672bc38b6a9453c782),
(0, [42, 140, 580, 2336], .done 8 0xb95a4c87362648c9b73a25658379c2ab43a26c94857b4672b3c9a85627a59b384c78bc629354a6753cb2a894),
(0, [42, 140, 580, 2368], .done 9 0x36cb82a47953c4b267598a925a674b38c52c36497ba8c92ba4375687829ba5c63437659b84ac2524acb68973328749c56ba),
(0, [42, 140, 580, 2816], .done 9 0xa637854b29c9b8563c7a422a4bc975638b358c67249a75bc468392a9473c5ab682a48329b6c7576ba8943c258c79b42a635),
(0, [42, 140, 580, 3080], .done 10 0xb2ca38479569478a35b6c23a6924b758cc64258a793b8bc624a3957398ab426c75b3a8649527c96357482cba467235b9a8c5c7489ab632),
(0, [42, 140, 580, 3088], .done 9 0x96bc53248a757a4b9823c624358cb6a975c96a74283b39c4a25876bc8b279a43562567ac3b849897a63c2b45873462bc59a),
(0, [42, 140, 580, 3200], .done 9 0x7c835a462b9275b943a6c8935ab82476c34b69572a8c6a5982b4c37458a9bc73268c24735a69b4b3952a867c754cb68392a),
(0, [42, 140, 580, 3328], .done 9 0x967a5c4832bc5a27b693849b3a845c76227a63854b9c9b86254a37c7a84c2365b929846b7ac53925ca43786b75bca693824),
(0, [42, 140, 584, 672], .done 9 0xb4587963ac225c674ab983b94a5c86327b92386457ca57c3b9426a8b78c9a523464b8359c672a5c264a8739b97386ca25b4),
(0, [42, 140, 584, 784], .done 8 0x4a58937b26c7b46c5a239882397ca6b54b92c43857a69742c5a83b6a39b276548ca3c4276985bc2369b85a74),
(0, [42, 140, 584, 800], .done 8 0xb827439a5c68a59b2376c49385cb4a762837459ba62cb943675a2c87854ca2396b75368bc24a9c572b6a9384),
(0, [42, 140, 584, 1104], .done 9 0x65ba783c294c49267a58b3294a367cb85846b97ca352b637a489c527cb6a54893258c7942b3a68b3264579ca75264a83cb9),
(0, [42, 140, 584, 1184], .done 9 0x986b2a437c5b45928a736c9753cba46288cb95763a24832b4c7a6953652ca49b784635a8cb7296b387294a5c25497b6a83c),
(0, [42, 140, 584, 1216], .done 9 0x3a59b68427c7c49b3a268568b735c2a4927358cba946b2a569783c48236795b4cac5a72b89463c4263b985a7a3976c482b5),
(0, [42, 140, 584, 1288], .done 9 0xca92b8543764b73a86529c73a8bc6294583296b57a4c2b54a3c9768249836c5a7b287c95a643ba3976cb54284782a3cb695),
(0, [42, 140, 584, 1296], .done 8 0x8a2b3964c75a827b6934c5793b2486ca5453b29c78a67c94b826a536489ba7532cb563a2874c96893ba4c725),
(0, [42, 140, 584, 1312], .done 7 0xab3254976c8239b74c68a5cb489576a2332c5b94a687753ac6928b46c2549a378b7942a8c6b35),
(0, [42, 140, 584, 1344], .done 8 0x6c94a72583b49832b765ca43765892cabb69384a52c7a3c4b7526895367ac2948b2abc67548935c986237a4b),
(0, [42, 140, 584, 2240], .done 9 0x3b28c5749a69347ba2c685a7849c23b56256b9a8c473b7943c8a56296a43c5b827925c7a483b69765a823c4bb23a59c6487),
(0, [42, 140, 584, 2368], .done 8 0x367ab95248c7c4982a536bb683a72594c9268b5c7a43a567c4b983248bc96a35277cb586a39422abc6837549),
(0, [42, 140, 584, 2576], .done 9 0x43ba2958c76297ac4368b5b9276385ac4b26345a798c6849ab25c73c2863795ba4c43728a5b96ac3876924b5853ca6b2749),
(0, [42, 140, 584, 2688], .done 9 0x46c79b328a5ca2584369b72795683bca457c34a98b265476293a8cbb79c583a462a249867bc53c75a4b683298a59247c6b3),
(0, [42, 140, 584, 2816], .done 9 0x2a8c35b7946cb3a24795686ca54872b3996348b57ac248c35a9276b86975423cba924a53c768bb534986a27cac8562937b4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_21 : ∀ c ∈ keys t1_21, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_22 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 584, 3088], .done 8 0xb9862c537a4753acb428695a934687b2c7acb946283564bc8a9275374c92b5a8636385972cab4942a6c5b387),
(0, [42, 140, 584, 3136], .done 9 0x6b9538724ca2b346a589c7b748a5923c6965b28c734a258a63bc49794835ab67c26b948a32c57829b3a5764c72693845bac),
(0, [42, 140, 584, 3200], .done 9 0x5b4298763ca3c4679a852bb6c238a9457657c8923ba49a437b825c6469bca3287584236c5b79ac97a4328b65b789ac36542),
(0, [42, 140, 584, 3328], .done 9 0x3ba5c8764926b3a729485cba8c3495726734925c68ab94c652783ba6cab2973854c8632ba57492379ab485c6b59283a647c),
(0, [42, 140, 592, 672], .done 8 0x864795a32bc9ab7268c5432549b7a38c6738b94a5c267c3246a958b28a47359c6b9c43a57268ba678b2c3459),
(0, [42, 140, 592, 800], .done 8 0xc5872ba936435ab47c6289b2539864ac7938a76c24b547a2b359c68c5632b987a48c65a49b732a64c592b387),
(0, [42, 140, 592, 1184], .done 9 0x62a79b35c48a35267c498b75b394c826a57a6c3249b897284b5ca368ca396b574248a5b629c37b85a7c6234997bc8354a26),
(0, [42, 140, 592, 1216], .done 9 0xc924b3578a6378b4695ca2c729386b54a5b39c7a6824925476b8ca33a84cb57926825469a3bc7c79542b386a8ac35b24976),
(0, [42, 140, 592, 1296], .done 9 0x25c47ab6893753c46b8a2958a9743c2b642ab79835c64578ac239b6479a635c2b869c2ba437583a648927bc525a38c749b6),
(0, [42, 140, 592, 1312], .done 8 0x2458b36c7a986a23cb794542c65ab73988c35a6b97429cb3485a2767c2654a98b3928ba4c673582c59a74b63),
(0, [42, 140, 592, 1344], .done 9 0x4b76a259c83796c38425ba24a6357bc898759a3b6c247b9345a68c2692a537b8c48236759ab4c8ab96324c75c723b48956a),
(0, [42, 140, 592, 2208], .done 8 0x8a9bc6327459b4a2c8357626378c9ba45a389c672b455ac798642b3963ba452c788934b5c672a8a395b267c4),
(0, [42, 140, 592, 2240], .done 9 0x9bc2834a67542a3b79c56889732456bac63b74ca52987c8b36a59429bc8a4536723ac27b9564858247a9bc363a576bc8429),
(0, [42, 140, 592, 2336], .done 9 0x9b85427a63c2b7ac5364986472b9a5c8327ac49685b3c6398a72b548c962a7354b73bc59a4862c4367829b5ab896324ca57),
(0, [42, 140, 592, 2368], .done 9 0x23cb7496a85ab87942365c62b574a9c83943c2a586b796bc8a23574845c236a7b9465b9a38c27364bc572a8983b5a69c742),
(0, [42, 140, 592, 2688], .done 9 0x5629ac4b8378c9425a376b7b58246c39a53c968247ab5297864ca3b84763b5ca2934b7c9826a56c4952a783b6835c294b7a),
(0, [42, 140, 592, 2816], .done 9 0xc348b957a6285b9c23a746a378c92546ba3875269cb4a38c4b796528ba4629753c7b8645239ca758a92b6c34c927b835a46),
(0, [42, 140, 592, 3088], .done 8 0xa2765b943c8423ab9578c6c2a784b35964675a8cb2938b6354a279c37482bc6a594a3956b827c29834c75a6b),
(0, [42, 140, 592, 3136], .done 7 0x3562b9c748a64258c3b9a7b5a362c7489b65243c8a79b895432a7c69bc74a836525ba4297836c),
(0, [42, 140, 592, 3200], .done 7 0x932c64a7b859c78524a63b362c59b4a87ab95324867c89bca76342582c479a6b53a24c63b8597),
(0, [42, 140, 592, 3328], .done 8 0x78a3b5246c9934725c6b8ab7c82569a439c6b745a8328c7b394a5628ca5976234bac45897b3267b628a95c43),
(0, [42, 140, 672, 832], .done 8 0x9c4853ba267938725ba46c89a4b5c7326a97b52c483624b963875ca7b5824a9c635ab2436c8798c29a53764b),
(0, [42, 140, 672, 1216], .done 8 0x3579abc8426754b289ac63c7b9385a2464a35b9c6782b62c85a7349a7c8b5426394839a2bc56797482bc35a6),
(0, [42, 140, 672, 1344], .done 8 0x73bc6a84952b6c3487259a7532b9468ca3b876249c5a8932bc74a56c728b6953a472c9a584b636b3c9a42857),
(0, [42, 140, 672, 2368], .done 9 0x94b7ac53268b9a7623c8542c8365ab974b5932ca648783c5a69b7425c78a6b4329a4953bc786252ba9c36487a8b24c79653)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_22 : ∀ c ∈ keys t1_22, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_23 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 672, 2568], .done 9 0xa92c637b548c94b76358a2a78b956c3249a8b625c74327a456c98b3a34c8965b279286a75c4b3896b32c4a7579ba46852c3),
(0, [42, 140, 672, 2576], .done 8 0xb56a84372c942756ba3c984b7835a2c69345a6cb8729c825b397a46c75a2634b899b35a486c7245389276abc),
(0, [42, 140, 672, 2624], .done 8 0xa7b2398c6547536b4c9a823c62597ab8494836b72ac5c6584ba7329c68247a5b39925a643b78cb8ac5936427),
(0, [42, 140, 672, 3080], .done 8 0x354298ca6b73b5a4826c979a68b52c743b9a4782c3655a72b94836c732458c96ab92a746c583b8cb7349a562),
(0, [42, 140, 672, 3088], .done 8 0x95c6a834b72cb9472a635882a769b354c4279c358a6b8c7b45396a2289573cb4a6a782c49b3656a8bc325947),
(0, [42, 140, 672, 3136], .done 8 0xa7b43c58296b46ac9583272c48765b93a749a625c3b845a38629bc763b925c48a7846ac3b9752756cba38249),
(0, [42, 140, 704, 800], .done 8 0xb38976c245a938b572a46c3865a7c924bc537a4b9862a892c367b548263954c7ba4cba29673856c497583a2b),
(0, [42, 140, 704, 1312], .done 9 0x9cab786453262ba4587c9393c87264a5b9473258ba6c7c49865a2b3b375482a96c7b456c329a8a8b459c362754b9a36782c),
(0, [42, 140, 704, 1344], .done 9 0x78a942c3b568a362475b9c526acb9748343cb5927a86562abc43789b56384a72c9936a58c274b92a58c746b33689b45ac27),
(0, [42, 140, 704, 2368], .done 9 0x89c432b756a96b582c734a85a4c3b79263a846c5b79242c378a596b254ac9683b7a7948c32b56a975c8234b628a4bc59367),
(0, [42, 140, 704, 2576], .done 9 0x394675c2ab8847b935ac628274a5b936c968ac2534b7ab457986c23927a34685bccb532a6894758c492ab736b289637ac54),
(0, [42, 140, 704, 2816], .done 9 0x57b2c39846a79a3cb5862446a25c78b939c248b67a358a75b32469c47ac6235b9845bc3a78962cb4538a6927b9784c2a563),
(0, [42, 140, 704, 3080], .done 8 0x4985a2cb637436c75b9a823b647ca85298b9563a724c25ca48973b6a4c8963b5729682bc53a47935286bc4a7),
(0, [42, 140, 704, 3088], .done 8 0xb39a4587c62b9832c657a47b42836c5a996c873524ba5c4b29a63788cb7936524ab7a3248569c7b8324a965c),
(0, [42, 140, 704, 3136], .done 8 0x2a3bc547986245c36ba987286354a9cb789542abc637b7246359ac872c93a4b8659b6ca574832439abc28576),
(0, [42, 140, 704, 3328], .done 8 0x248ca39b675469ba85c723754a9c82b3676c92ab4835bc726a84593ba348c725967926ca483b5746ab8329c5),
(0, [42, 140, 832, 2576], .done 9 0x9746bc2385aca2673548b983b654a79c287a342596cb57b936ac8247c8536a924b4bac68729357b24c38965a8a257936bc4),
(0, [42, 140, 832, 3080], .done 8 0x872cb53a6946c298543b7aba7835c264985b93a24c767a35c8b6249a294bc68573c5b237869a48b5a692374c),
(0, [42, 140, 832, 3088], .done 9 0xa9265c4837b8c27a34956b3bc6754892a46a9bc75328c984b27536a75c28a6b9349a6cb274835b2a749568c3bc8293654a7),
(0, [42, 140, 832, 3136], .done 9 0x8c37b62a4952a4cb978365c6428395ba797634cab5828c93256a74b8a5b794236cb825347a6c9857a62bc9438624593a7bc),
(0, [42, 140, 2368, 2576], .done 9 0x2ba64c375988367594cab23bc5629847a8a954b7326c7a64589c2b3c5b327a4896639b854c7a238274cb6a5928b39745a6c),
(0, [42, 140, 2576, 3136], .done 9 0x879234ba65c9ba7c536482b64287a39c5ac35782946b26b5948c73a842c9b6a357b4963c825a77a6c945382b78c624953ab),
(0, [42, 140, 2624, 3328], .done 8 0x792c5a8b4635278c364ba957a386b4c92c2b3479685a5c398764ba27a2c9486b359846a73b52c72c9845a36b),
(0, [42, 146, 200, 304], .done 9 0x8ba394672c589a6372c4b5c52ba3974868279635cb4a36ba584c92779c2b6a3845295b4a3876cac8963b542794836bc725a),
(0, [42, 146, 200, 322], .done 9 0x98ba46c7253b54923ca876254a86b793c234cb8697a52c48379a6b5c6b298a7534526a9b47c382b9864357ac27c495836ba)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_23 : ∀ c ∈ keys t1_23, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_24 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 200, 324], .done 7 0x25c78b349a62ac846395b727ca3b96485529b68ac7437c3658b294a2ca4b935678b2895a4c376),
(0, [42, 146, 200, 336], .done 8 0x8a6c5b7392436ba4859c27b263c97a458827a9bc6453b4c359287a6526a87b934cc79436b852a82639ab754c),
(0, [42, 146, 200, 560], .done 9 0x3a95b82674c96b2c47a5385ab3427c98634a5c69b72835a9c648b27294c65387ba7c89645a2b35a4368c927b2ba4763c589),
(0, [42, 146, 200, 578], .done 9 0x6b72c895a34792c453b86a2b954783ac6b6a37c458296823ba74c5924a3c56b98724ba38c6957975bc64a3285c69a32874b),
(0, [42, 146, 200, 580], .done 8 0x9b324a587c6925a76cb348256a8934cb795c6a83472b7c482963a5bc496a73b285cab259687348a2c9b57346),
(0, [42, 146, 200, 592], .done 8 0x924a67bc58326487ac5b932a84976b5c3c9b3746258ac5a9b382674862bac9374529c75b8643a92678b43a5c),
(0, [42, 146, 200, 672], .done 9 0x9452c36b7a86284a7bc953cb98423675a3976cab4285c9647b352a85842a6cb3979658c34b2a77548ca6392b863259b4a7c),
(0, [42, 146, 200, 770], .done 8 0x46bc93a782525b8c9a7436c4a7b62938567983452bca823a56b794c69b7452c3a82583a94c6b72cb5a394687),
(0, [42, 146, 200, 772], .done 9 0xa594bc32876a267483b95c4cb976a8523b9634725ca889235cb46a758c4279ba36294c8563a7b3528c6ba7499c435ba7862),
(0, [42, 146, 200, 776], .done 9 0xb65743c829a7b836a4529cc24b8697a5397c2a438b6543b95a2c67882937b5a64cb9a368572c427c53986ab45b874236c9a),
(0, [42, 146, 200, 784], .done 8 0x8abc736254986b2397c54a7bc42a5639892b54768ac3b42c8567a3997bc5a8423627c896354ab837b926c54a),
(0, [42, 146, 200, 800], .done 9 0x8a32b69457cc25ab4689734957683c2ba5743a269cb854b87296c3a57a4263b9c82794c3658ba7359c682a4bb286357a9c4),
(0, [42, 146, 200, 832], .done 9 0x954278cb63ac72b36895a4765948a32cb863742b9c5ac82637b54a9ab8325c796493654b27a8c47bc3295a68978c254ba36),
(0, [42, 146, 322, 560], .done 9 0x73869a54cb292c65a37b84867a9b542c3c2b97486a5352c748b3a6984965c372ba9a7b25436c827b39c4658ab4a5287c639),
(0, [42, 146, 322, 592], .done 9 0x238ac4b7956294c3b7586a87463b5ac295b7a924836cc285a4937b6c8524a6379b73948b256ac35476ca92b8963542b8ca7),
(0, [42, 146, 324, 560], .done 8 0xba85c347296857b93a46c25b7a36284c984a2b97c5634367a8295bca596c72b843a64bc7258932b7943c6a58),
(0, [42, 146, 324, 584], .done 8 0x37a86c529b46ca78493b5248c3a59762bb67a983c2542c4ab9365785c4a289b763682c95ab374a86bc375294),
(0, [42, 146, 324, 592], .done 10 0x56bc8723a946297cba83455a47629c8b3a75c32b94689587b362a4cb37a6c285948a9652c437b67b5283a9c44c3b9a582765b6792834ca),
(0, [42, 146, 324, 672], .done 9 0xc8432ba9756743658ab2c9725a9c836b48c52a674b93c2a38745b96cb596a47238a23c486795bb7263a8459c27b5846c93a),
(0, [42, 146, 324, 704], .done 9 0x642ca389b577c6b9583a2425b783a9c4678695a4bc238a76532c4b9c24b53867a9235c8ba9764972ab8c534696c538a2b47),
(0, [42, 146, 328, 560], .done 9 0x52b64a983c7962c7a4b385c8732465ba995746c823ab734c6598a2b79c38b4562aa67953c42b8246c379a8b56a253cb9478),
(0, [42, 146, 328, 578], .done 9 0x3a2b479685c83592b4ac6794c7826ab53b758a694c32684b2c73a598a5b7394c2635874962cba724956cba838a96c354b72),
(0, [42, 146, 328, 580], .done 8 0x9683247b5caa3b89256c748ca7652934b276c3a5498b83a65b4c79228b536749ac8ca6b924573c94b53867a2),
(0, [42, 146, 328, 592], .done 9 0x7a2b8c39654a392c758b645348629c7ab973528cab467c59638b4a23ab6584729c75c98a2b63468b974ac5239ba8274365c),
(0, [42, 146, 328, 648], .done 9 0x967b845c32a68273ab4c59426ab53789c36957284cabc597826ba347b6982453ac8acb24367595a87362b9c42b897a543c6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_24 : ∀ c ∈ keys t1_24, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_25 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 328, 672], .done 9 0xc7b548936a28972c5b63a49a8346cb527b49ac658723735c2649ab8c5a38b26794b8493ca5672983576cba24c57b28a9364),
(0, [42, 146, 328, 704], .done 8 0x478ab269c533a4bc6729852a598cb6734826c3b9a75483cba6729456a5c2738b948ba6923745c3ac248b9765),
(0, [42, 146, 328, 770], .done 9 0x64b59a32c7825498b7a63c27c985b643a2a943b7586c2947bc65a3828b74a5c369938b672ac547c845a2396b2ca9b536487),
(0, [42, 146, 328, 772], .done 9 0x4769cb58a3268a592b4c37a9b68724c35792b8ca5346a59632c478b683b74ac5298a734259cb63cb472956a8265b9c34a78),
(0, [42, 146, 328, 784], .done 8 0x58b42c36a97732965c4ab88a59b73c426ca87534b26968352c7ba4936248975bac752b86ca34986594273cba),
(0, [42, 146, 328, 800], .done 8 0xa6325bc874998c7a3b6452a493b6527c8827593a64cb54abc672983827943b6a5c7c63852a49b2c583794ba6),
(0, [42, 146, 560, 580], .done 9 0x4579cb826a3379ca5846b2938bc26a4758c2695734ab6c97a35b4824b9a263857cab9578c23469756243ca8b5786b9a4c32),
(0, [42, 146, 560, 584], .done 9 0x9b8524c3a76acb89427653c6a954378b2972c385ba467a8432c6b5997b6a83254c23a64785c9b2ac865379b49487a5bc623),
(0, [42, 146, 560, 648], .done 8 0x5367b294ac83527b46ca89ac3895b267497c65a2b834c75a362948b27a8c5936b482596c73b4a6acb2537948),
(0, [42, 146, 560, 704], .done 8 0xc4b3527689a25b9a3478c63ab4782659c27b94c8635a85c632b947a73c4a5982b664ab89732c52a48c5963b7),
(0, [42, 146, 560, 770], .done 9 0x746bac95832ac76b8953248356a79b4c225369ac48b76ab5482793c72a984b635c4cb3765298a8ba4736529c96a24bc5837),
(0, [42, 146, 560, 772], .done 9 0xb43c57a682934a598cb6277649a5832bc8259a3b476c4723b8c96a57254ab698c382957ab436c8a95b72c4367c428b65a93),
(0, [42, 146, 560, 776], .done 8 0xb2548ca679348ba6759c3254ac397862b357c4b26a895c4a38b6279754a63cb2898234579ba6c2875cb3a964),
(0, [42, 146, 560, 832], .done 8 0x8c697ba45329a5c82763b42547b83a6c979c6a2483b585bca394276968ac5b32478ca267b94537a84c3b6259),
(0, [42, 146, 560, 1092], .done 8 0x426c59a7b38976a8bc2435386cb2954a7867324ca9b5829b6ac573486b924c735a964ab238c755a3687b429c),
(0, [42, 146, 560, 1096], .done 8 0x37ca2659b849bca3742658b63a98452c7b73645c29a8682574ca3b996a3c458b2735b9274ac68b6a82534c79),
(0, [42, 146, 560, 1104], .done 9 0x6a9b458c3276ba5437928c764c83925ab49ca7852b638c2a745936b2ab96c34758cb24798a35672a96b84c53b95ac632784),
(0, [42, 146, 560, 1160], .done 8 0x689ab24c3752496b853c7a9c4b8a263752a7643b589c97c8a6325b4ca8b794362596854bc2a3794cb85a3672),
(0, [42, 146, 560, 1184], .done 8 0x4b59a27368c95487a6b32c49857632cabc9a5247b36885b632a7c494c367259a8bb7594836ca2c28b35764a9),
(0, [42, 146, 560, 1216], .done 9 0x9b43a62578cc92ab847635b75a926c3482a68c45b3793524b7ca86969c2a34758ba754b238c968c2b965473a862b3c7945a),
(0, [42, 146, 560, 1282], .done 9 0x7538946b2cac37a459b28682c3b674a9587a2b96c5349283a5c6b7482a965c4b73b8a36549c728ba46c95372a62b834c579),
(0, [42, 146, 560, 1284], .done 8 0x4b9a768c325a9782534c6b527a3b4896c82695743bca2c5ab674398a36748c92b57b48329ac563648c5b297a),
(0, [42, 146, 560, 1288], .done 9 0xc7a54682b3974953c862ab7a5c238b469967ca235b48c7b3824965a534726ac8b938a27659c4b7c6b293584ac8a6357b429),
(0, [42, 146, 560, 1296], .done 9 0x9ac6584b372b86ca752439b89653a2c74783c6b425a993b85a764c2a6b472985c3278b9a36c542398a746c5b5972a43c68b),
(0, [42, 146, 560, 1312], .done 10 0x9783c45ab26b8a34752c69275849cb63a684253ca7b945369a82bc739b248c675a8a95bc643278c96543b7a274bc8a93625c73596284ab)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_25 : ∀ c ∈ keys t1_25, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_26 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 560, 1344], .done 8 0x5cab73469289276c48ba53675298b34cac67845a329b4a286395c7b75cab24683983b26c5497a7cb894a3562),
(0, [42, 146, 578, 776], .done 9 0x84a52c7b96382c576349ba83b27ac9654952c6834b7aa634c52897b269a375b48c9b67ca43825354927ac8b64587ac93b26),
(0, [42, 146, 578, 784], .done 8 0x29376b48ca565a7839c2b429837a6c45b2ac58349b678ca93254b767ca2845693b829c65a4b73b293c746a58),
(0, [42, 146, 578, 1282], .done 9 0x63a475829bc952347a86bc6453ab29c8796485cb3a2757c3a6b92484a6538bc729b43ac678529938ab4657c283a694527bc),
(0, [42, 146, 578, 1284], .done 8 0xc8a724395b69352647a8cb895b3642ac78b756492a3c34b827c56a994562ac87b3869b7ac2345594b68c37a2),
(0, [42, 146, 578, 1288], .done 9 0x2a74c9836b5925cab764835c26473a89ba7c95b83246b89a62c54379a746b358c2256b948ca37ba58c394276c7a485b6923),
(0, [42, 146, 578, 1296], .done 8 0x8623abc4795c5936b2487a64ac73b9285c534b87962a92abc673845c9a5b7264382cb68934a754ba5936728c),
(0, [42, 146, 580, 672], .done 9 0x94856a2c7b3c7b3594682a8a34b5792c6c45a2b798362b74639a85c435abc92876862ca374b9595c874ab236937c5ba8462),
(0, [42, 146, 580, 776], .done 9 0x57c9a324b867c942583a6b2c5394a87b6684375bc9a2a5c8729b364b7342a8965c85796ca2b438a5b7c93246b5783a26c49),
(0, [42, 146, 580, 784], .done 8 0x9a25cb846733a4957c826bab9562c73847c38b624a95c976a3b425875a86342bc95a269b3748c5b7a423c689),
(0, [42, 146, 580, 800], .done 10 0xc56842793ab72985a3c64b537cab92486743c92a85b69b5c238746a7b648a9235c85a923764cb25486c9b3a7b53498c72a67c89a56b423),
(0, [42, 146, 580, 1096], .done 8 0x3ac627b98546829b35c7a47645b8a2c398acb92573465a87693b42c583c429b6a7c9b84a765329247685ab3c),
(0, [42, 146, 580, 1104], .done 9 0xb9a543c82767a63945cb28b9485ac632782593ac67b4256c839ba47ba36975248c4a3b652897c7a594283b6c7c326584a9b),
(0, [42, 146, 580, 1184], .done 9 0x325964cab878a3924c6b5778542abc9365a6387b429cb723a68495c935a8b2c674c47a59283b69768c3ab25482754a63b9c),
(0, [42, 146, 580, 1216], .done 8 0x9c5ab42738635ab48c726985b73c246a95c392ba647897c23865ba4c2839457ab679836b5a2c47b25843c9a6),
(0, [42, 146, 580, 1284], .done 9 0xc53987ab4622c984a735b692a8b53467c485237ca69b7c2483a9b569cb283745a69745ca3b6829324acb786596c542873ab),
(0, [42, 146, 580, 1288], .done 9 0xbc8654a9237c48325b6a97743629cba8568b9372ac4586539bac42794263857acb2c8354a97b6962a5c4b387296c38754ab),
(0, [42, 146, 580, 1296], .done 9 0x563cba294872573c849b6a9356847a2bc5b69a32847c982b5c37a46c83694a5b728c659473a2bb63c8752a94c9a482b3567),
(0, [42, 146, 580, 1312], .done 9 0xa9685bc4723ab2849735c67b84c2395a639c7a84b6524b9ac756832397256ab84c839bc674a256a7b95324c887246a59bc3),
(0, [42, 146, 580, 1344], .done 10 0xb4c86a975327ba89435c62a8674c5b3299c742b5a8633562cab748989cb365724a2869c43a75b9abc3476285a72438cb956ba3548c2967),
(0, [42, 146, 580, 3328], .done 9 0xa594862b7c3b739a46852ccb5a4379826b5a423c69879235c68a74b37842ab95c6749c83b62a539c64b58a27765823ac49b),
(0, [42, 146, 584, 672], .done 8 0x6b53c27894aa824593cb76284679a35cb68b759324ca8279a6cb5438c9b74a6352942a6753c8b3562c7b4a89),
(0, [42, 146, 584, 784], .done 8 0x5ab6c39728464c37b259a8b896c453a275c7a3b92864a39584c726b263c54897ab248b3ac67598923567c4ba),
(0, [42, 146, 584, 800], .done 8 0x5b69c2387a495473acb68286375cb924a56b7429ac38b7563ac4928274ac56b9838a95bc37246c9b3687524a),
(0, [42, 146, 584, 1104], .done 8 0x3a48b92c6759a32865b74cb63c852a479a395762cb84ac68b9547235ba3684279cb45a8267c39357948cb2a6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_26 : ∀ c ∈ keys t1_26, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_27 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 584, 1184], .done 8 0x27ab486c95347cb298a653c234596b7a854689a73c2b964a83c25b736c74b9a82529ba3875c64574236ba9c8),
(0, [42, 146, 584, 1216], .done 8 0xb493a6c2875762c8345a9b8397bca265486739b5c24acb85246a793829573a6cb42a956738cb4394b68a72c5),
(0, [42, 146, 584, 1288], .done 8 0xb3c9527a84687a2564b9c3835c642a9b77865392c4ab897bc4a32562756c93a8b48239645a7bc7b4865329ac),
(0, [42, 146, 584, 1296], .done 9 0xba32c4596787a4c6b23895cb6729358a4a8942c6375b473b95ac62847ca9583b265b946237c8ac542b8a9763c4b28936a57),
(0, [42, 146, 584, 1312], .done 8 0x97b3ca5862423687ac4b95b63c284597a275ca93864b8a345927cb635c2b97a48697b284c35a6b928a6357c4),
(0, [42, 146, 584, 1344], .done 8 0x7c52893a64b5896abc243727893ac5b64463c579a8b27b6584239ac8347ca9b652c4589b6a327b923a6857c4),
(0, [42, 146, 592, 672], .done 9 0x7469b85a2c3b95a6c73248984b65ca2736c3a742589bb9ac546382783a76cb459297c58a42b368b392a5764c7c4983b6a52),
(0, [42, 146, 592, 776], .done 9 0xab724c683594c6b527398ab692435ac78935a674bc82b5498a36c72c2954b376a8798acb2364583b96754a2c7c5b84a6932),
(0, [42, 146, 592, 800], .done 9 0x7843c2a5b6982b5c6a497395a8c2b7346947ca358b6256c42ba93874687392bac5a63859bc247b65c43972a89a526738cb4),
(0, [42, 146, 592, 1184], .done 9 0xb76358ac49227b8c53a694695a234c7b8c7954b3682a96532c4ba8789235476bca9ba8c753624392c67b4a85ba6c7589324),
(0, [42, 146, 592, 1216], .done 9 0xa532c6b7984b5967ac82348c39a52764bc9b8354a6728abc2496375c47a8b296357984ca6b23586a59b234c7a8c46b53279),
(0, [42, 146, 592, 1288], .done 8 0xa3496bc7285584a3b629c77ba96c53428978b5c432a6b6c728a39456839a5b24c758349bac6277c6b25a8943),
(0, [42, 146, 592, 1312], .done 9 0x7624a59b3c874653cab2897c9462a538bb3c628957a45b89637a24c25974ca83b69b7ca538264a9c6825b43768b97a534c2),
(0, [42, 146, 592, 1344], .done 9 0x97cb2a38456c43ab7829655ca4783b69236c5a8b42974c753a9628bb9c73648a2557c492a36b894c6325ab87b9342a567c8),
(0, [42, 146, 672, 832], .done 8 0x269bc437a85b84295c63a747539ca2b86258936cba47c8792a3564b8ac5b793426c2548763ab9583649bc2a7),
(0, [42, 146, 672, 1216], .done 8 0x7268b45ac93b9ac526374834ba7c92685a73b826c4598c93a6b4572b2c6538a79459687a34cb258b93ca6427),
(0, [42, 146, 672, 1344], .done 9 0x5a278b6394c8b2563497ca6cba78359422c574983ab64a7652b8c39c9237b8564a786945ba3c2b4c35a672898c2a579b346),
(0, [42, 146, 704, 800], .done 8 0xc75a928b6347895c4b63a2b4a5c6327896c4953b728a86b974c523a8a257c93b468674ab9c3258a23547b6c9),
(0, [42, 146, 704, 1312], .done 9 0x9b6874a3c522cb6953a487a27b439586cca6b32859748259b4a637c257b438ac968a453bc276928c7ba46593978b534ac26),
(0, [42, 146, 704, 1344], .done 9 0x832745cba6973482a65c9b8b374c562a996a54832bc797b5ca428363a26b84975ca6c7483592b57a2364b9c88a67235c4b9),
(0, [42, 148, 200, 304], .done 7 0x9723a85bc46852c74a39b6a3697c42b8576c53248ab98572cba3946674c53a829b45b3c982a76),
(0, [42, 148, 200, 336], .done 8 0xb7a5248693c8c4623b795a3a8c24b9765975ca6483b2942c5b6873a682ab74c5394ac3b958762c7a498b6532),
(0, [42, 148, 200, 560], .done 9 0xac4835b27965b8924a637c83a4675c2b9267a8c49b532b47358ac96a842675bc395c4a39b6728486cab5379294568c73b2a),
(0, [42, 148, 200, 580], .done 9 0x6248b953a7cb93a4576c82859bc364a27a65b8492c3752b3986a74c4cb5397628a362ba548c97c63b7825a4997c824536ba),
(0, [42, 148, 200, 592], .done 9 0x6958a374cb2732498bca56c973265b48ab9264c38a7535b47c82a69964a385c2b782c46957ba3b6347ac852973c2948a65b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_27 : ∀ c ∈ keys t1_27, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_28 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 200, 672], .done 8 0xc953478ba264a723968b5c837b956c24a5846c792ab374389a6cb52756b38a29c457bac364982837b6c459a2),
(0, [42, 148, 200, 770], .done 8 0x96a47c53b287c849b3652a5c6a43872b978c362a945b29c4ab37658296573cb84a2847cb3a956b9a34c87526),
(0, [42, 148, 200, 776], .done 8 0xa68b59423c7c47b3269a85a67b2c83459725a689cb437395ba846c264c35b2a987924a5678bc356423cab798),
(0, [42, 148, 200, 784], .done 8 0x2367cb8495a34278b6c95a2345cb897a6b49652a7c83b83a5c7924697cb625843ab2c8953a476823b95647ca),
(0, [42, 148, 200, 800], .done 9 0x79b5634ac822a76c95b83437ca6495b289284a6b375c24bc7a856393ac6b2847959c4a3b587267249c86ba3593bc72864a5),
(0, [42, 148, 200, 832], .done 8 0x59a7b32c4868c673a945b2a68742c9b53b9a524c63785a36827c49b48ab9c265739ac354682b726895c7a43b),
(0, [42, 148, 200, 2368], .done 8 0x98b5c76243ac9783b62a548b6a957243c2759c86a3b4896a3257b4c8397452ac6b87396b524ca483ab957c26),
(0, [42, 148, 200, 2624], .done 9 0xc5374a9b8627a8bc356429435bc67298a76a4c32985b4b39a57628ca76943b8c52896cb7a4235c438956b2a7972a65438bc),
(0, [42, 148, 200, 2816], .done 8 0xac87526b93423cb5a49867732b6a5489cc6a84b9257339cab2574864c36789b52a8479cba5236926ca4385b7),
(0, [42, 148, 328, 560], .done 9 0x3872cb45a699c78436a5b28392c6b475a93a2857cb64c32b5768a94bc45986a732a36c298475bb724953c6a8359b78c264a),
(0, [42, 148, 328, 580], .done 9 0x65974a3c2b88657a23c94b7ab895324c637942cba586b86a597c342978b2ac5436682c5934ba783562b97ac48c9a376452b),
(0, [42, 148, 328, 592], .done 9 0x5c87249b63a76325ab84c97b943652a8c92c758a64b33542c7b98a68925bac37468ab23576c948c5296b7a43a38c6b79452),
(0, [42, 148, 328, 648], .done 9 0x3c95b84a726359c4a26b7839bac624785832ba679c54578c2ab9346b698c32a4752986c3475ba7b95a8436c2729c384ba65),
(0, [42, 148, 328, 672], .done 9 0xa4b976c2385c7984a3b2659238475a6bc3bc78a245697c854a29b638c79a5b426397b82c3a546a74b6c953828572bca3946),
(0, [42, 148, 328, 704], .done 8 0x479a68c32b54acb5973826728345ba96c273c54b986a3ac2984756bc2ab8365749a7354cb8926642c5938ba7),
(0, [42, 148, 328, 770], .done 9 0x8c3b27649a5395a84c726b6b5a2c48793a3b95c26784587a9b3c426a4679583b2c46ca2578b9385b269a347c239564b87ca),
(0, [42, 148, 328, 784], .done 8 0xca24873b569c492a8635b736592cb748a9c8b5724a3685c39b2746a275b3ca9864352bc746a89b6a38249c57),
(0, [42, 148, 328, 800], .done 8 0xc89623a475b3c7a8b56492b894356c2a775642983cba24579bc386ac859364ba7229c46875b3a785ac92643b),
(0, [42, 148, 328, 2624], .done 8 0xb768a39524cca9546238b78632c74ab5927ac854639b384ba25679c7c5a64b283993cba56827425cb68374a9),
(0, [42, 148, 328, 2816], .done 9 0x27653a84cb9768359cb24a83b7496ac2558697342abc8536c427b9a3a2c5947b68a279b5c3468c3b428a57695bc3a796482),
(0, [42, 148, 560, 584], .done 9 0x7a2695c384b37b9682a45c2ac8659b374374852cab96b485a6273c9bc73529a846a6342bc9587b543287c6a94ac3b876952),
(0, [42, 148, 560, 648], .done 8 0x29367bc4a85534ab89267c73945ca86b295a37468cb25c28a46937b92a4876b53cb859432ca7638a9625c47b),
(0, [42, 148, 560, 704], .done 8 0x729654ab83c8a7532c94b66289c7b3a54964a5c3b28783a6297c5b4b8524693ac7274c95b836aa36b842975c),
(0, [42, 148, 560, 770], .done 9 0x4a7862bc953249ac867b3593c6754a8b242a659b83c7b7489523ca6a735492bc866a43b27958ca4679583b2c5248793b6ac),
(0, [42, 148, 560, 776], .done 9 0x9623bca74584356a2b879c97a5cb8432696c58432ab77c249536ba88c76a534b92978534cb62a6b83a97245c8bc6439572a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_28 : ∀ c ∈ keys t1_28, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_29 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 560, 832], .done 9 0x6b7a25c4938687495ac3b2978b56c342a83762594bacac35687b924758bac93462b7365a942c857bc8a62934c57a26849b3),
(0, [42, 148, 560, 1096], .done 8 0x5c67a8b4392b46958723ac9c26875b3a47c4583ba962a3957c2b864527a86bc3497b62a98354cb6a32849c57),
(0, [42, 148, 560, 1104], .done 9 0x68c5a27943b26938a54b7c94c65823b7aa62b8435c97647538ac2b995486b7ca23b63a2c594875c6389ab742b642a835c97),
(0, [42, 148, 560, 1160], .done 9 0x236c7a8459b782ac53b469765a8b23c49297a4c6583bc3a58749b62c2638a7b9457924b38a6c5357c68ba2947c23865a49b),
(0, [42, 148, 560, 1184], .done 8 0x2973c658ab4927c648b53a8a39b754c269c678b43a523a69b42857cb63284a5c979b4a53827c6584b7a923c6),
(0, [42, 148, 560, 1216], .done 9 0x6924cb7a358268479a5bc382a39b5c764b6895347ca226b38957a4c6823b57a9c4b698a452c37974b2563c8a96352a4bc87),
(0, [42, 148, 560, 1282], .done 9 0x38ac479b5628a264593bc724ca6983b57473928c6a5b5cb32647a898acb2394576892463cb5a76cb85973a246c2375ba984),
(0, [42, 148, 560, 1288], .done 8 0x34a82cb9657ab976c852439785b42c63ac9726a34b58c398b542a67a38c6b75492925c673b48ab5674c382a9),
(0, [42, 148, 560, 1296], .done 9 0x274ca865b937c4a239865b389c2ba76548a547923bc6b47ac65928375c28ab3469a824c5b6379296cb58437a785a96432cb),
(0, [42, 148, 560, 1312], .done 8 0x4a9b37c25868a65392cb742a863c7b59472834c9ab65b423a685c799253a7684bc267a5489c3b7b5a24639c8),
(0, [42, 148, 560, 1344], .done 9 0xca543286b9747a83569cb27b5c9642a388ac7952b4368ca2946357b583476cb2a95b4c72a836983bc76954a2b953c62a748),
(0, [42, 148, 560, 2368], .done 9 0xc52394a68b7a67b8c435294b958267ca347c9835ab269a6c8257b4385b6c47a3923b845c762a98325a697b4c75b69ca4832),
(0, [42, 148, 560, 2816], .done 7 0x6529a8437bc63894ca7b25b6c47a5298334c82b7695a9235ca6b487276849cb3a5b28c95374a6),
(0, [42, 148, 560, 3328], .done 9 0xc94a5b8672363582ac49b79267a584cb372469ab385c58b2643ac9787c34ab69257b86a245c935c6398ab742a694b2785c3),
(0, [42, 148, 580, 776], .done 9 0xab397c6842594b578a36c247625a38b9ca86c254973b8463b7ca592c82ba3957462574a389c6b769a83b24c56b73c8a2945),
(0, [42, 148, 580, 784], .done 9 0x5a478c2b93668cba973425c2b34679a583476a2c85b9369b5ca2487b3c26489a572c68b79a3547546bc9283a39c58276ba4),
(0, [42, 148, 580, 1282], .done 9 0x4962c7ab83579b468c3a2525a649c83b7b4673ca9285b87a453926c295467cba83a62c3479b586ca74b985327bc9a346528),
(0, [42, 148, 580, 1288], .done 9 0xac64b29783536c8a9542b7853a96b4c27394bc65728ac763895a24ba8b794c36528c76a93254b923c765a84b837a56b29c4),
(0, [42, 148, 580, 1296], .done 9 0x857b69a342c86735294bcaab972c653486b32c58a947b39546a28c759ac42736b83a92c56748b7b8c32a549683256abc947),
(0, [42, 148, 580, 3328], .done 9 0xac4987532b6652748c3ab97894ab326c5c3a57b89462a62b485937c8c6934725ab4ac3b976852582c74a3b69c4b273a5896),
(0, [42, 148, 584, 672], .done 9 0x97c34ab58264ba972c85366297abc853457a8b9263c4b832ca645973a28c746b9539c5a478b262c54ab793688239475b6ac),
(0, [42, 148, 584, 784], .done 9 0x937568a4bc23b68ca5974292c38a756b4c9453627ba8a26784b5c93459b8372ac685ac4b927637583b49c62ab923476c5a8),
(0, [42, 148, 584, 800], .done 8 0x5a9b734826c429cab67358729cba48536b6c2a7358492b73496a85c86a5bc23947c536a729b84c98b7a34256),
(0, [42, 148, 584, 1104], .done 9 0x85a427bc3966c94a75b8329c5867b4a329a6c7852b43acb2346589757ab42839c675a8bc249366a27bc5389496a5423bc87),
(0, [42, 148, 584, 1184], .done 9 0x4368bc52a973c59647a28bb76c9a43528c97a345b826b25c8769a4379b82c3a5647c948b5a632a5693c84b27248c539b76a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_29 : ∀ c ∈ keys t1_29, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_30 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 584, 1216], .done 8 0x78c2543a69b5ca6b9738249a648b572c3738a596bc4294c756a8b238c6a7b4395236a274bc589a62784b5c93),
(0, [42, 148, 584, 1288], .done 9 0x49c327ba65886b3542ac9782b597a364c83927ac6b547528496bc3a2348b69ac758a56b29437c8236cba9754a93cb548627),
(0, [42, 148, 584, 1296], .done 8 0x897cba56243793ab42c8567ca594638b2b2857a6c9438ca2593674b78ba92c64359c24785a63b27386c45a9b),
(0, [42, 148, 584, 1312], .done 9 0x3ab895c2476246359b8c7a39acb748625a8c736b259486a7b3542c982c4a7659b3c245b3867a97259abc684325a7984cb36),
(0, [42, 148, 584, 1344], .done 9 0x89ca6754b23b8a47c593627942c836b5a82793cb465a7c8a9542b6373289a65c4b79b583624ca2c3b74965a82c3b495a786),
(0, [42, 148, 584, 2816], .done 8 0x92a3c6b8574b43c7a59286735a498b26cc426a53879b39ab475862cc653b8a427974c95b2a36875ca98b3642),
(0, [42, 148, 584, 3328], .done 8 0x742a3c89b65792c584a36b98b43ca25767c489563ab2756b38a29c4a3567b984c28374b96ac2585cb632794a),
(0, [42, 148, 592, 672], .done 8 0x8c35697b24a5c3b4796a28cb29a6743587354ca682b95c6a872439b28953b47ca673945a2c68b397a64b8c25),
(0, [42, 148, 592, 776], .done 8 0x43a9bc862757c62b854a935b2c974836a68954ca73b2249a63c7b853564bac7829a95b4c63728b342a659c87),
(0, [42, 148, 592, 800], .done 8 0x9865c423a7b4ca2579638b948256a37cb39cb754862a4b5a28679c329634c57ba84753abc928653ca926847b),
(0, [42, 148, 592, 1184], .done 8 0x28b43a9567c7b3c249a6589a8325c7b64798c23a64b5628c7ba3945256c3a749b87a83b6c29457b8ca324596),
(0, [42, 148, 592, 1216], .done 8 0xb7c52384a96b67548a32c9269ba73584c473ab2c6958895ca4732b6728b5496ca3b48c576932a83a26b5497c),
(0, [42, 148, 592, 1288], .done 9 0xc74296b53a8c947b832a6529c543a768b8a527b639c48a2b3957c46c97ab68524375c9a8632b47968c342b5a8392754c6ba),
(0, [42, 148, 592, 1312], .done 8 0xb425789c63a8c926473a5bb56ca327984b584362ca792a873c5649bba4289573c6a62b8459c737568bc4392a),
(0, [42, 148, 592, 1344], .done 8 0x864a7bc3925b8c57624a397b9a2584c3669327ac45b8857ba3429c635c62879ba43528b946c7a5a78c34269b),
(0, [42, 148, 592, 2368], .done 9 0x489b56237ac8537c2b49a679b652a34c83b5687492cab76ac4892538b3457c62a9ba429376c5825c6743b9a87b9a856243c),
(0, [42, 148, 592, 2816], .done 8 0x367824b9c5a69ca8b23745c876b2543a983a259b764c4c72a39685b4bac63582795ac9643827b87c5429b3a6),
(0, [42, 148, 592, 3328], .done 8 0x5b26ca487938c694a7352b832c9a54b768c723465ba9395c87b26a42976a3cb54873c294b68a576b83425ca9),
(0, [42, 148, 672, 832], .done 8 0x83956ab4c7268b7294ca35784b6932a5c5487ca269b33a7298b546c7ba4896523c9438a75c62b7b58a963c24),
(0, [42, 148, 672, 1216], .done 8 0x9327c5ab684b79263a584c7548a26b93c268c5b37a4975b68ac34294b3ca26758985b2a79463c57b6c34a928),
(0, [42, 148, 672, 1344], .done 9 0x8b2435a9c767265b48a93cc7b43a89265736b9c28a5497c8536b2a4a436cb75892c923a56874b86b47c9523ab32c58a4697),
(0, [42, 148, 704, 800], .done 8 0x2483975c6ba68b4395a2c756c24a739b848acb3259677956ab8423c8a39cb74526b46c5382a7979b6c32485a),
(0, [42, 148, 704, 1312], .done 8 0x9ab658432c72c859a4b37628c7a34956bba49823c6755426ac9b738c2a635849b772a6b48395cb382479c56a),
(0, [42, 148, 704, 1344], .done 9 0x348b2a96c574b7c3895a625c47b982a63c24a75b89638a597b3264c5b3a279846c248cb65397a352b8946c7ab4395628a7c),
(0, [42, 176, 200, 336], .done 8 0x4c86b79325a278a34cb695c92436b57a8b8a364c2579826a95b734c7236594ba8c823647cb95ab7693a45c28)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_30 : ∀ c ∈ keys t1_30, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_31 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 200, 592], .done 8 0x29b67a53c485b9647a8c237584c2ab63943b256c97a88a32c594b76243bc689a57b852493c6a78693b74c52a),
(0, [42, 176, 200, 642], .done 9 0xa38bc457692369827a5b4c86b47592ca34ab35972c866895c3b72a4b9275836ac494c82b5a36784937c5ab629743c582ab6),
(0, [42, 176, 200, 644], .done 9 0xba42c587369524ac978b36c74a953b8627c95a483b623b95624ca78c32b4679a58582a743c9b67b83c9a542692c5746b83a),
(0, [42, 176, 200, 770], .done 9 0x24c68739ab57b36a95248cc359864a72bc5b9824736a86c247b953ac3b45672a986853b79ac24573ca4269b858426a9bc37),
(0, [42, 176, 200, 772], .done 8 0x8cb962574a3c78936245ab46389a57c2bb4263a87c597c68ba9254348ba73c95624cb38a927658c397b456a2),
(0, [42, 176, 200, 776], .done 9 0x486c925b3a796a5c342b788524a7639bc7932b486ac5c5a36782b948acb7326954b42863c5a79296c8b3754a8c63957a4b2),
(0, [42, 176, 200, 784], .done 8 0x458792acb369b4ca3652784a83c96725b738a95c46b238647abc2959b58674ca2386379542bca473ab9c2568),
(0, [42, 176, 328, 592], .done 8 0x9568ba74c23b45876a9c23735a928c64b826a957c4b383a7b954c62b649a723c58642ca53978bb93657a4c28),
(0, [42, 176, 328, 642], .done 9 0x4a8726c5b39369548a2bc725384c9ba765a97284b36c487c3a6529b83796acb45225738b49ac696384b5c2a7249837bc65a),
(0, [42, 176, 328, 644], .done 8 0x24c8a59b637b9243a876c5397c6458ba279c3b56284a792c35864ba9c67245b38a9a4b23c6578b6495328c7a),
(0, [42, 176, 328, 648], .done 9 0x8b9a54c6273c5b274986a32648ba9c375395c67284ba83b7456c92a7ab3486c92573956abc8428a365974cb275c2a84b369),
(0, [42, 176, 328, 704], .done 9 0x395267b8c4a8c742539a6b4c589372a6b3b9574a628c3b245a78c6925794ba386c792b6c84a35b5364ac28793b4297a5c68),
(0, [42, 176, 336, 584], .done 8 0xbc95763248a92a4578b63c3c4b582976a2a9c8365b748379ca56b42974b28ca536863bc47529a3524897cab6),
(0, [42, 176, 336, 642], .done 9 0x729654a83cbcb9a6872543826a3597b4c24b6c358a97a476cb592839cb834275a623a748c659b8ca39476b52b258a73c946),
(0, [42, 176, 336, 644], .done 8 0x5a286743bc9957acb62438c2b384a9576c79b832465a7359a684cb29286c4735ba3ca56428b799c7a8b43652),
(0, [42, 176, 336, 648], .done 8 0x4c68537b92a3a4968725cb627b8395a4c8c76594b3a28a573b24c966c83925b74a6b7a239485c96482b5ac37),
(0, [42, 176, 336, 704], .done 8 0xcb5296a78348c3a75b492694567c8a2b35a2c643897b3c7964b825a857abc2493645ab962c3787b3628a945c),
(0, [42, 176, 336, 770], .done 8 0xab635c7928486b2a794c357c954a68b328c759a6234bcba7592643825836c79ba4593c247a6b8a9c325b6478),
(0, [42, 176, 336, 772], .done 8 0x927a48c3b568ab249c7536c34785b9a62c543829ba769684a5c32b7789624ac53b64cb3758a2936c2489b5a7),
(0, [42, 176, 336, 776], .done 8 0x5347829b6ac29ab4c683757b6352498acc74b5382a6948c7ba36952a3b8792465c53748a96c2b35ba28497c6),
(0, [42, 176, 336, 800], .done 9 0xa6893472bc525867ba943c36b47c8a295b8a5943c72693a865c72b45b6293a487c8a5b793c426b263a794c58752b8463ac9),
(0, [42, 176, 584, 642], .done 8 0x2a538bc6749a39b82567c459c2a34b786367b48c92a58a6c2b9374586c43275b9a5b298467a3c42b3a956c78),
(0, [42, 176, 584, 644], .done 9 0xab4285367c93c956427b8a978bc3425a6c347a586b92b43687c2a5979c6428b3a589c2b73a65479bc32a468583b574926ca),
(0, [42, 176, 584, 770], .done 9 0x7c965832b4a574683b9c2a2497c86b53acb2486a5379647ab92c8352947a368b5c78c326459ab3b785c2a469972b835ac64),
(0, [42, 176, 584, 772], .done 9 0x9324b768ca5532a7bc96848a3c6974b255b897a634c282b56a4379c574b36a29c8c938b45a76286c5a2b437946ca28935b7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_31 : ∀ c ∈ keys t1_31, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_32 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 584, 784], .done 9 0x763a492c85b46ba7293c85a685b392c47964ac583b27bc54a387962758ab243c69953abc28476286375a94cba37bc428596),
(0, [42, 176, 584, 800], .done 9 0xc63572a94b879b4ac386257a5849326bca685924c3b7b84a7c635928a347bc592697c52843ba673b865a49c2827b93456ac),
(0, [42, 176, 584, 1282], .done 8 0x9b64c5a28737a2638bc549a384b2c7956834ba695c72236c948b5a78397a45c6b223847a59bc676c2b8a9453),
(0, [42, 176, 584, 1284], .done 8 0x93a2875c6b4247a35b6c89284c63a97b5b6a738c25495ca4728b9635b8c4792a63a6c748925b33c5a6b92487),
(0, [42, 176, 584, 1288], .done 8 0xc569284a7b3943285ca6b7b8c37a6254979548b263ca36b748ca9258b5962743ac245bc78a369c5a372b9864),
(0, [42, 176, 584, 1296], .done 9 0x5986b3ca47248c3b592a768abc934275649b8273c6a523c694b78a52a36c85b7495b9ca784263ac73895624b7c6b28a5493),
(0, [42, 176, 592, 642], .done 9 0xa34c9758b264523a978cb6a7b5c9632482a63bc845978374a65bc92c4796328a5b879423b56ca5793cab4628a79583b2c46),
(0, [42, 176, 592, 644], .done 8 0x4ac6937b582c4528a397b6c53b8a96247a5963c2b487b73ac2495687386952a4cbab76c5423892ab64857c39),
(0, [42, 176, 592, 648], .done 8 0x93746c5ab8286795b3c42ac527a9638b49a5378b26c46b73a82594ca632b59c8476c237a8549ba96c84b2537),
(0, [42, 176, 592, 770], .done 8 0x47a2c835b6985b4796ca232a4c7586b9372645a9c83b3a6b459827c542b9c68a73c94a7b53862268b39547ac),
(0, [42, 176, 592, 772], .done 8 0x4b5a89376c25ab9823c764a83c4257b6929c48376a5b796ba58324cb83a6c59247b54a632c8798ac236b4975),
(0, [42, 176, 592, 776], .done 8 0xc5293b8a476b259c643a78a9b423c6578a63824bc5972a35c847b69c72b38956a48ca29b43765395cb7486a2),
(0, [42, 176, 592, 800], .done 9 0x9c65b384a72b58c392467aabc254738969b8ac53627457ba934c628c92b37865a472869cba453c4368ba52977249a6583bc),
(0, [42, 176, 592, 1154], .done 8 0xc2874b5a639c756ba498232b7a549c368b82c3a69547b3957a62c84ca7852639b496a45b327c893846ca27b5),
(0, [42, 176, 592, 1156], .done 9 0x29c7a435b685386492ab7c74a83b65c2975c2896b43a7c8b9654a239c43768b52ac968a32b74525c6389ab475c36a9847b2),
(0, [42, 176, 592, 1160], .done 9 0x852c947a6b38327b9a65c4c37485b9a6235429b78ca6574a96bc3287256398ab4c43c6b9728a584bc975a632a9356cb2487),
(0, [42, 176, 592, 1216], .done 8 0x7c29648a53b59b237c6a48976ab48325c8642a793bc56452c937b8a694ab73c528368a2594b7c94c652b738a),
(0, [42, 176, 592, 1282], .done 9 0x7c59823b64a9c24685ab73725a46b398ca86b7c25439967c83ab542974a382b5c63b679542a8c867ab924c35a46b78952c3),
(0, [42, 176, 592, 1284], .done 9 0x2a785346b9c847b6a9325c84b2973c6a5c76a832b594ba38679c4253ac4865b792275bc63a89448c3ba759624bc657a8923),
(0, [42, 176, 592, 1288], .done 8 0xc5839ba42765397c4ba8625ca4b9723687c843b9a56227b856439ca359b4872ac64c873926a5bb3a67859c24),
(0, [42, 176, 592, 1296], .done 9 0x9b356a827c48a43267b5c937624ab985c7c964283a5b9b5c3a248678a2b4c3579627839c65ba465793b4c2a84356c892a7b),
(0, [42, 176, 592, 1312], .done 9 0x78932c465ab8593ca2b4768a4c953b72682a96c54b733cab57492687623c8a945b94c7b52836a72c9a68b4532638597ab4c),
(0, [42, 176, 592, 1344], .done 9 0xc59b324876a2ac9685b3746489753c2bac42863a75b936bc24859a7b68732c5a9475b3ca4682972b86435ca9928467b3a5c),
(0, [42, 176, 642, 776], .done 9 0x8c9a7b32654c6547a2b8397254ca98b632839a67b5c482a764bc9539458c76b23a283a9b5c67484a3bc7569258634abc927),
(0, [42, 176, 642, 784], .done 9 0x3542c87ba9635ac9b428765b4267c893ac32869b7a45b932746ac5893a5867cb24b649a85c37286a7c43259b586243ba9c7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_32 : ∀ c ∈ keys t1_32, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_33 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 642, 800], .done 9 0x8295c6b4a7374cba38962569c4a2b78358ab975342c694a6c5278b3b96c8327a4548ac52b69376423c5b798a8c9ba574236),
(0, [42, 176, 642, 832], .done 9 0x27c436ab895b648ac573296a23c8549b7ca792846b35756bc89432a2c7a4398b65768c2b94a535a847cb3629829b5c7463a),
(0, [42, 176, 642, 1216], .done 8 0xa7532bc496836ca5b984278b7695a432c2749c583b6a7b6328a954c27b94683c5a46cb9a85372794326ac8b5),
(0, [42, 176, 642, 1288], .done 9 0x78693bca4526b7a234589cb97c65432a83942c8ba576549bca27368397c2b8465a354cb72689a825b6c749a38697a423bc5),
(0, [42, 176, 642, 1296], .done 9 0x95247a6b83c894a26c753bc45b2869a3753ca49b67288a24c37596bc426a98b57389b723c546a83c724b9a566cba9283754),
(0, [42, 176, 642, 1312], .done 9 0x87539b4ca26c957a6283b498475c6b2a3235c867a94b9742a5cb3862754698bac3938cb2764a58624a793bc5c72a86594b3),
(0, [42, 176, 642, 1344], .done 9 0x5462a8c937b84a39567cb2b758a93c6425b9c623748a827a46c5b93c43562b987a8b297a4365cb36987c2a5428bc63574a9),
(0, [42, 176, 644, 776], .done 9 0xc5369a7b2845b396c4872a72b8539a64c8c29576a43b79c385462ba426c57a9b38c2a596483b78a63c5274b98a93267cb45),
(0, [42, 176, 644, 784], .done 8 0x2ac8536794bc284793ba65b263549a7c898c52734ab62cb39a548768a6c74359b28ab7695c423a3842769b5c),
(0, [42, 176, 644, 800], .done 9 0xb937ca8426582ca39b4675c9264a7b538642c39b758a527ac4389b679564b82a3c7a38945b62ca754c638b298a9bc524736),
(0, [42, 176, 644, 832], .done 8 0x4b2578ca396694bc8a2537249b56c7a38a25c37b986472b843a965c835b62a497cb842567c3a9a73568b24c9),
(0, [42, 176, 644, 1216], .done 8 0x249358b67cac5837249b6a5679ba42c3836245a7bc98c37a24589b6ac2975b643885ca3924b764b95a23867c),
(0, [42, 176, 644, 1288], .done 9 0x45a8296cb7368c234a597b38ac657b42997cba482356cba589362477a59284b36c29a73bc4568a37bc469852b9a3246c857),
(0, [42, 176, 644, 1296], .done 8 0xb47689a5c32359c8b6427a7ab4352c869a64c2875b934b395a2876c457b23c6a9823589a4c76b7b59c2864a3),
(0, [42, 176, 644, 1312], .done 9 0x7ac9b8253647bc59a64832574c2936ba8a3c48275b9693a84657bc22c84b3956a76c7b9583a2429c86b7534a8ba2796354c),
(0, [42, 176, 644, 1344], .done 8 0x86a7c92534b7985c6ab234b53c7642a89b876c3425a9b6893c475a2b52894c73a66825c9a7b345b273a9846c),
(0, [42, 176, 648, 784], .done 8 0x647ac283b59b3a2c678594957b6c8234a36c97a4b825cab23597648a63c2b48957b97a6c52348b4a368257c9),
(0, [42, 176, 648, 800], .done 9 0x4263c857ba96c457a2938ba4768592cb32a84975cb639568ba74c23b648523ca793c8ba25974648cb59a2637837ab594c62),
(0, [42, 176, 648, 832], .done 8 0x8c3956742ab64b932a5c78837c5a6b429935b68c7a428c97b6a423585397abc2468396b5a7c42c563b97a284),
(0, [42, 176, 648, 1216], .done 8 0x8c7b95a436269abc352874973ac58b426a7b39c548268a9257b34c647cba259638b2c65a473988acb2574369),
(0, [42, 176, 648, 1282], .done 9 0xb629c8543a795bc2a746838a24c65b379674c539ba2836842a9cb7597c2856b43ac79528346ab7c3685294ab83b692574ac),
(0, [42, 176, 648, 1284], .done 8 0x836abc924755643c92b7a87254c69a8b3c9236b74a58b7a8324569cc563b278a9465b9a74c328978c3a6452b),
(0, [42, 176, 648, 1288], .done 9 0x3c9465b827a65423acb8973759c2a8b4636bc2495a878c4259637ab93a5cb768248c9534726ab364b297ac8545cb36a8729),
(0, [42, 176, 648, 1296], .done 8 0x846c92b537aba5478392c6c7259a3486b247ca5b38698a36574b9c263ba8795c4283947ca6b52a823654c97b),
(0, [42, 176, 648, 1312], .done 9 0x653b97ac2487a38695c24b835ab974c6259ba72c3486397bca286452957c48b63a867294abc354bc35a729686ca4739852b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_33 : ∀ c ∈ keys t1_33, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_34 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 648, 1344], .done 9 0xb32574968ac358c7b942a67258ca469b39b6a78c4325b8a32756c4983a2695b7c4a6c97b842533576cb4892a26a9743c58b),
(0, [42, 176, 704, 770], .done 9 0x2b357c649a82965c3ba478ac683b479259642b5ac38792a46cb378558a742b93c6b962875c3a4a8c4392b75686a32c94b75),
(0, [42, 176, 704, 772], .done 9 0x5bca42796835cb64a3987234627a9bc85c9a6b374258952cb34876a782a495c63b946c2a385b7946c53b728a85a7b924c36),
(0, [42, 176, 704, 776], .done 8 0x89b724356ca7b5c3a29486b45a736c82996c24b85a37b534ca67289752c8349ab6859abc732466459bc8327a),
(0, [42, 176, 704, 784], .done 8 0x4a8573c962b4c587963a2b853ca2947b6ab954732c867c8b9463a522c49635b87a7c84695ab32576ab3429c8),
(0, [42, 176, 704, 800], .done 8 0x86a5c293b4735c64789b2ab49c8562a73a3958762c4bc97a2856b348ca369b7542865739bc42a85a729b4c36),
(0, [42, 176, 704, 1282], .done 9 0x68327c5ab49a8793b2c5645b62983a47c462379acb85897b45c2a363a675942c8b94bc86a23575b87ca43962b478a3c6259),
(0, [42, 176, 704, 1284], .done 9 0x9b53a486c725b48c976a23c4673a5298b24a67c5b83939cb765a4287b4c62953a85b89a72c36497486b5c23aa635c2b9847),
(0, [42, 176, 704, 1288], .done 8 0xb8946a327c55869a7c4b323ab46798c258623b7a49c582ca9675b433a79b45862c248cb6593a775243a68cb9),
(0, [42, 176, 704, 1296], .done 8 0xb2349c87a563c2a768459b9abc67243587924c6a83b585ca26b79434b7659a823cb254a98c376589c234b6a7),
(0, [42, 176, 704, 1312], .done 8 0xa84357c9b264a9372cb68573c69a845b25742693cab82374ac89b569276ab8453c569374ac2b87b52a69c483),
(0, [42, 176, 704, 1344], .done 8 0xc873924a56b2746ab8395c2654b8739ca975c2ba4836725946a83bc852ac94b7364b59c32876a94726bca583),
(0, [42, 176, 770, 1344], .done 8 0x94657c28ab3968ba5c2347b79c4385a262965a374cb88593cba4276724b6358a9c8ca356b497282b95674ca3),
(0, [42, 176, 772, 1344], .done 9 0xa587469b2c3528a647c3b96849a23c7b58259473c6ba8a7c5b9243654ab376982cc538679b24a5b3a47829c68ac5497b236),
(0, [42, 176, 776, 1296], .done 8 0x683c7ab524985397ba4c265ba786c39247b4985c23a648965ab32c79a8c6523b7482b6ca947533b7429c65a8),
(0, [42, 176, 776, 1312], .done 8 0x8b74956a23cc4563928ab78c263a7495b5893cba64272763b84a95c824c63759ba89cb527436a72635a8b94c),
(0, [42, 176, 776, 1344], .done 8 0x52ac847b6932579ac648b395b78346ac246a283bc9573a75896c24b398c42ba7567523648acb9c62b378a459),
(0, [42, 176, 784, 1312], .done 8 0x3572b4869ca759c24b68a37385ca2649ba6294c5387b8a7b2c35964752648b3ac97b9c6a425388a97364c5b2),
(0, [42, 176, 784, 1344], .done 7 0x7a38256b4c95b34c72896a739b8c46a5273a984c526ba37cb428596abc467582939c87ab65432),
(0, [42, 176, 800, 1344], .done 9 0x6c357ab9482b239547ac68cb67832a95435782ac9b4696a45c8b3278397b2546ca7c9a854b63273c5a69248b7b35689a4c2),
(0, [42, 208, 642, 1288], .done 9 0x2a5873c4b69c3794826a5b94c8a567b2396b4372a58cc235647ab98b2c69a753485278439b6ac89a67bc25437c286b5a493),
(0, [42, 208, 642, 1296], .done 8 0x6acb87942358a4b379256ca7492863b5c7423c6a98b55a62873cb943798b2c4a565b847236ca98349cb7a562),
(0, [42, 208, 644, 1288], .done 8 0xb2947a3568c6c9248a573b2476ba8c935857bc3a2946a5b29c78463c428a573b693c69425a78b83cb96a2745),
(0, [42, 208, 644, 1296], .done 8 0x3ba52c6978489b2c47a365793b4c268a54bca6539782b95c687a34258b4a93c627c934ba825676acb4952837),
(0, [42, 208, 648, 784], .done 8 0x736bc84a95272b5a68493c7bc428956a3a4867529cb368bc43a75922b4398c57a6947b5ca8632a64cb298537)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_34 : ∀ c ∈ keys t1_34, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_35 : List (Nat × List Nat × Tree) := [
(0, [42, 208, 648, 800], .done 8 0x35ac62874b99a872c536b48754a39b2c6825b6c97a4386c7954b32a96438bc72a53a652b9847c2647a98cb35),
(0, [42, 208, 648, 832], .done 9 0x87a4c3269b59c4a586273b5a67c832b94792cb346a853562487c9baab72598c643ab849c23756b968c734a253c687295b4a),
(0, [42, 208, 648, 1184], .done 8 0x7b83a945c269b354a7c68227653b8ac9479b84a23c6524356b987ca86a47539c2b57b9a4c3268c5b73628a94),
(0, [42, 208, 648, 1288], .done 8 0x8b72a395c467c6a9854b3237b2a89564c296c5b3874a5a72869b3c47b2c348a596b76495a83c23cb8276459a),
(0, [42, 208, 648, 1296], .done 8 0x34726bc958ab9a32c475869c8b342756a6b9824357ca94678cb2a539743a85c2b68379ba645c2583b4962ac7),
(0, [42, 208, 648, 1312], .done 8 0x7ba83c245966cb87a54932937a6b2c8549758ab32c4636c827ba4952963c8a57b4526ac3b9478ab42c538796),
(0, [42, 208, 648, 1344], .done 8 0x3cb2495786a2b8573c49a6cb5a78632947682c3a954b9ba6825c4732453c8b6a97c5b923a7684a7b254c9386),
(0, [42, 208, 776, 1296], .done 8 0xb27ac9365489425a67c8b375c6a94283bc7983526a4b26a94837bc58279ba645c3b56a8437c29c2a364b5798),
(0, [42, 208, 776, 1312], .done 9 0x63bac89574258ba7c3264976c84523a9b4a8b769253c2ab5483c7698c745a9362b3a42b97685c8cb57634a9293ab86c2745),
(0, [42, 208, 776, 1344], .done 9 0x5b64c89a7234b593628a7c3a9285c647bb934c2a6875962cb4a3758a84cb723659c582a79b3644b7258963cab92a53c6478),
(0, [42, 208, 784, 1344], .done 8 0x6bc7a53928458423ca9b67234c9a7586b8a45c379b264c58b92637a2845cb7a69379ac82436b5a6c4b253987),
(0, [42, 648, 784, 1168], .done 9 0x43275ca986b7cb8a295643273b8645a9ca7b32548c96a459b8762c374a6c2385b95b4c8a9762368b539ca742c65a287b394),
(0, [42, 648, 784, 1184], .done 9 0x9ac7258b346a3856479bc259643c78ba2964238cb5a77324a59c68ba96c5348b27b26c43597a85a946b3827c489ca752b63),
(0, [42, 648, 784, 1216], .done 9 0x352a9847cb6b2596c43a789c57a3b84628c6b9a3275442379a85b6cb254c3a7896796482cba359a523cb8674a36429c7b85),
(0, [42, 648, 784, 1288], .done 8 0x63458ac9b7247693c8b2a59462ca5b38778b4c3295a6975a8cb432624a359bc867964258c3ab7358ca742b96),
(0, [42, 648, 784, 1312], .done 9 0x9453628b7ca8b4723ac956972658c3ba47c5b9864a2375862c3a4b96b254a8397c8a762cb43592b5c473896a7684c23a59b),
(0, [42, 648, 784, 1344], .done 8 0x478ab952c365284a96c73bc926837b45a796bac43825c293b6a457897bc2485a364ba3287695cb452ca69873),
(0, [42, 648, 800, 1184], .done 8 0x3865b2c7a49725a6c948b3249783b65ca839bc574a62a925c46b78352637ac9b4875c4a286b397235948a6bc),
(0, [42, 648, 800, 1216], .done 9 0x783496a5cb28c72ba469354387bca2965579bac682347b23845a69c83bc65749a28c6ab9347528347ac96b52b256c47a938),
(0, [42, 648, 832, 1216], .done 8 0xb692735a4c83a9462b8c757c24a83569b67c35ab298494863ca25b74ab93578c26c286735ab49a8c2b694537),
(0, [42, 648, 832, 1288], .done 8 0xcb867a952436897543cab25a72896bc3486574c392ba79846a2c3b54953a8cb72685cb7932a466c83a79425b),
(0, [42, 648, 832, 1296], .done 8 0xc82367a5b499528a463cb77c5a24689b39367bc58a2458436a9b2c735b9c427a863687ab5924c6c49287a35b),
(0, [42, 656, 832, 1216], .done 8 0xc25b7a4689358764a2bc399c57b436a826b457238a9ca645c2b39878c7593b64a27b382645a9cc23658b74a9),
(0, [168, 208, 304, 328], .done 8 0xb96ac724358a349b76582c68745b3c2a9a6482c9b35764b539782caa684529cb379a8573c62b49a5b867c324),
(0, [168, 208, 304, 584], .done 7 0x83cb457a96289bc752436a85c234b976a5c6a924837b7c268a9453bb8356a24c7935428b7a9c6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_35 : ∀ c ∈ keys t1_35, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t1_36 : List (Nat × List Nat × Tree) := [
(0, [168, 208, 560, 584], .done 8 0xa7342bc56983ab2498675c3a5c987264b935c687ab427ac386492b576ac345892bb53a4c2798675b3c6482a9),
(0, [168, 208, 560, 776], .done 8 0x35b47892ca636274a98cb58569b2a4c737b946258ca37c8b645a923357c9b4268a2ba948c67533627489bca5),
(0, [168, 208, 560, 1096], .done 8 0xc27b3954a68c498a5b2673cb4728965a3b9726c53a84b83a9c62547c3592b867a4a65983c42b79a375286cb4),
(0, [168, 208, 560, 1288], .done 9 0xc5738b4296a4a57829b63c8359c4b6a7264895c327ab3b27a5489c6a73cb28459623764c9b8a556742b9a3c86b954872a3c),
(0, [168, 208, 560, 1296], .done 8 0xbca96725843365ca8b249795476b82ac34b5a76392c8826ab59347c8637b4c592a7b68c9a42537bc983245a6),
(0, [168, 208, 776, 1296], .done 8 0x64b29a7c8357398a4256cbb5367a29c845a4367928bc36427cb9a8575a346bc8299a5b7c682345b63a29874c),
(0, [168, 208, 776, 1312], .done 8 0xb8945ac6372b579283ac6446bc5397a287b94a5c82366a9854c723b479ac2538b6ca3572896b445cb287a936),
(0, [168, 208, 776, 1344], .done 9 0xa4b732658c936592c7a48b357c68429ba7c835b496a25cb87349a62a45987cb623836c975ba4262874395abcc9b3845276a),
(0, [168, 336, 560, 704], .done 8 0xb3a5c478692b963c5427a8a462c5978b3b85ca6492373c794b6582a7b63925a48c7c4a683b9524b8625c397a),
(0, [168, 336, 560, 1096], .done 10 0x9a836c2b574579ac24b368c83467b9a526b5a283749c34b97568c2aa5c796283b4736a452c89b4a6593782cb245398c6ab79a67532bc84),
(0, [168, 336, 560, 1168], .done 9 0x65b7c3a829493a45c87b627b5a4689c23c462b3798a563298cb57a492a45c67b83b6573a42c8986542739cba945268c7b3a),
(0, [168, 336, 560, 1216], .done 8 0x4c59276a83bc3b86925a74583a67942cb4b5a76c329882a59367b4cb3896a25c748c573b946a2273a8c659b4),
(0, [168, 560, 704, 776], .done 8 0x6c9574328aba742b59c3865c3724a986b9a87b3625c464c25397a8b82b57c46a9347c63b25a9883947ba5c62),
(0, [168, 560, 704, 1288], .done 8 0x72a35964cb8392b6ca84754689273ca5b6c34827a95b358b7c6a9247ac2986b43536497b2c8a5645927bc83a),
(0, [168, 560, 832, 1288], .done 9 0x832bc6579a42654397cba8237486ca59b67b28a95c343b56c72849a3a98476c2b5c3b57a968246c83a97425b8a397cb5246)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p1_36 : ∀ c ∈ keys t1_36, Done 1 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def cuts1 : List (List Key) := [keys t1_0, keys t1_1, keys t1_2, keys t1_3, keys t1_4, keys t1_5, keys t1_6, keys t1_7, keys t1_8, keys t1_9, keys t1_10, keys t1_11, keys t1_12, keys t1_13, keys t1_14, keys t1_15, keys t1_16, keys t1_17, keys t1_18, keys t1_19, keys t1_20, keys t1_21, keys t1_22, keys t1_23, keys t1_24, keys t1_25, keys t1_26, keys t1_27, keys t1_28, keys t1_29, keys t1_30, keys t1_31, keys t1_32, keys t1_33, keys t1_34, keys t1_35, keys t1_36]

theorem cuts1_done : ∀ g ∈ cuts1, ∀ c ∈ g, Done 1 c.1 c.2 := by
  simp only [cuts1, List.forall_mem_cons]
  exact ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, p1_8, p1_9, p1_10, p1_11, p1_12, p1_13, p1_14, p1_15, p1_16, p1_17, p1_18, p1_19, p1_20, p1_21, p1_22, p1_23, p1_24, p1_25, p1_26, p1_27, p1_28, p1_29, p1_30, p1_31, p1_32, p1_33, p1_34, p1_35, p1_36, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem complete1 : Done 1 4 [] := finish _ cuts1 cuts1_done _ _
  (.node 0x4008002008001008004020002010001010002004001004002060001020001002001180002004001004004004002008001008008008001002002002001008008008001001008008002004001004004004002060001020020020001002002002001010010010001001010010001002002002001004004004001001004004001002002002001000060060001001020020001001002002001001300000 [.node 0x4008008008008008004180010010010010004004004004060060180180180060180004004004004004004008008008008008008008008008008008008008008008004004004004004004060060000000000000010010010010010010010010010004004004004004004004004004000060060060000060000000000000000060000 [.node 0x4008008008008008004000010010010010004004004004000000301000301000004004004004004004008008008008008008008008008008008008004004004004004004000000301000301000010010010010010010004004004004004004301000301000301000301000 [.node 0x4008008008008008004000010010010010004004004004060060000000000004004004004004004008008008008008008008008008004004004004004004060060000000000000010010010004004004000060000000 [.done 0 0, .done 0 1, .done 0 2, .done 0 3, .done 0 4, .done 0 5, .done 0 6, .done 0 7, .done 0 8, .done 0 9, .done 0 10], .node 0x8008008008008008000000000000000000000000000000000000000000000008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000000000 [.done 0 11, .done 0 12, .done 0 13, .done 0 14, .done 0 15, .done 0 16, .done 0 17, .done 0 18, .done 0 19, .done 0 20, .done 0 21, .done 0 22, .done 0 23, .done 0 24, .done 1 0, .done 1 1, .done 1 2, .done 1 3, .done 1 4, .done 1 5, .done 1 6, .done 1 7, .done 1 8, .done 1 9, .done 1 10, .done 1 11, .done 1 12, .done 1 13, .done 1 14, .done 1 15, .done 1 16, .done 1 17, .done 1 18, .done 1 19, .done 1 20, .done 1 21, .done 1 22, .done 1 23], .node 0x80080080080080080000000000000000000000000000002420000000001e0008008008008008008008008008008008008008008008000000000000000000000000000000000000000010010000000000004004 [.done 1 24, .done 2 0, .done 2 1, .done 2 2, .done 2 3, .done 2 4, .done 2 5, .done 2 6, .done 2 7, .done 2 8, .done 2 9, .done 2 10, .done 2 11, .done 2 12, .done 2 13, .done 2 14, .done 2 15, .done 2 16, .done 2 17, .done 2 18, .done 2 19, .done 2 20, .done 2 21, .done 2 22, .done 2 23, .done 2 24, .done 3 0, .done 3 1, .done 3 2], .node 0x8008008008008008000000000000000000000000000000000000000008008008008008008008008008008008008008008008000000000000000000000000000000000010010010010000004004004004 [.done 3 3, .done 3 4, .done 3 5, .done 3 6, .done 3 7, .done 3 8, .done 3 9, .done 3 10, .done 3 11, .done 3 12, .done 3 13, .done 3 14, .done 3 15, .done 3 16, .done 3 17, .done 3 18, .done 3 19, .done 3 20, .done 3 21, .done 3 22, .done 3 23, .done 3 24, .done 4 0, .done 4 1, .done 4 2], .node 0x10010010010010000010010010010000000000000000000000000000000000000000000000000010010010010010008008008008008008000000000000000 [.done 4 3, .done 4 4, .done 4 5, .done 4 6, .done 4 7, .done 4 8, .done 4 9, .done 4 10, .done 4 11, .done 4 12, .done 4 13, .done 4 14, .done 4 15, .done 4 16, .done 4 17, .done 4 18, .done 4 19, .done 4 20, .done 4 21, .done 4 22, .done 4 23, .done 4 24, .done 5 0], .node 0x1001001001001000001001001000000000000000000000000000000000000000000c00c010010010008008008008008008008008000000000004004 [.done 5 1, .done 5 2, .done 5 3, .done 5 4, .done 5 5, .done 5 6, .done 5 7, .done 5 8, .done 5 9, .done 5 10, .done 5 11, .done 5 12, .done 5 13, .done 5 14, .done 5 15, .done 5 16, .done 5 17, .done 5 18], .node 0x100100100100100000100100100000003010000003010003011e000000000c00c00c00c010008008008008008008008008008008000004004004004 [.done 5 19, .done 5 20, .done 5 21, .done 5 22, .done 5 23, .done 5 24, .done 6 0, .done 6 1, .done 6 2, .done 6 3], .node 0x100100100100100000100100100000003010000003010003011e000000c00c00c00c00c008008008008008008008008008008008004004004004004 [.done 6 4, .done 6 5, .done 6 6, .done 6 7, .done 6 8, .done 6 9, .done 6 10, .done 6 11], .node 0x40080080080041e00100100040041e01e0 [], .node 0x8008008008000000000000000000000 [.done 6 12, .done 6 13, .done 6 14, .done 6 15, .done 6 16, .done 6 17, .done 6 18], .node 0x8008008008000000010010000004004 [.done 6 19, .done 6 20, .done 6 21], .node 0x8008008008000010010010004004004 [.done 6 22], .node 0x8008008008 [.done 6 23]], .node 0x4008003008003008004180003010003010003004003004003060003180003180003004003004004004003008003008008008003003008008003008003004003004004004003060003000000000003003010010003010003003004004003004003003000060003000 [.node 0x8008008008008008000000000000000000000000000620000000620180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000 [.done 6 24, .done 7 0, .done 7 1, .done 7 2, .done 7 3, .done 7 4, .done 7 5, .done 7 6, .done 7 7, .done 7 8, .done 7 9, .done 7 10, .done 7 11, .done 7 12, .done 7 13, .done 7 14, .done 7 15, .done 7 16, .done 7 17, .done 7 18, .done 7 19, .done 7 20, .done 7 21, .done 7 22, .done 7 23, .done 7 24, .done 8 0, .done 8 1, .done 8 2, .done 8 3, .done 8 4, .done 8 5], .node 0x8008008008008008180180063063180180063063180180063180180008008008008008008008008008008008008008008008063063000000000000063000000000000013010010010000007004004004000003 [.done 8 6, .done 8 7, .done 8 8, .done 8 9, .done 8 10, .done 8 11, .done 8 12, .done 8 13, .done 8 14, .done 8 15], .node 0x180010003010003010180003010003010003060003180003060003180003180003060003000000000003010003010010003003008008003008003060003000100 [.done 8 16, .done 8 17, .done 8 18, .done 8 19], .node 0x1000301000301070000301000301000306000318000306000318000318000306000300000000c003010003010008003003008008003008003060003000004 [.done 8 20, .done 8 21, .done 8 22, .done 8 23], .node 0x18001001001001001018001001001018018018018018018018018018000000000000000c00c010010010008008008008008008008008000000000004004 [.done 8 24, .done 9 0, .done 9 1, .done 9 2, .done 9 3, .done 9 4, .done 9 5]], .node 0x4008008008008008004000010010010010004004004004060060303000060180004004004004004004008008008008008008008008008008008008004004004004004004060060303000303000010010010010010010004004004004004004060060000060303000 [.node 0x8008008008008008000000000000000000000000000620000000620180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000000021 [.done 9 6, .done 9 7, .done 9 8, .done 9 9, .done 9 10, .done 9 11, .done 9 12, .done 9 13, .done 9 14, .done 9 15, .done 9 16, .done 9 17, .done 9 18, .done 9 19, .done 9 20, .done 9 21, .done 9 22, .done 9 23, .done 9 24, .done 10 0, .done 10 1, .done 10 2, .done 10 3, .done 10 4, .done 10 5, .done 10 6, .done 10 7, .done 10 8, .done 10 9, .done 10 10, .done 10 11, .done 10 12, .done 10 13], .node 0x8008008008008008000000363363000000363363000000363000180008008008008008008008008008008008008008008008363363000000363000363000363000000070010010010000064004004004000060 [.done 10 14, .done 10 15, .done 10 16, .done 10 17, .done 10 18, .done 10 19, .done 10 20, .done 10 21, .done 10 22, .done 10 23, .done 10 24, .done 11 0, .done 11 1, .done 11 2, .done 11 3], .node 0x10010010010010280010010010010060060000000060060000000060180060060000000000100010010010010010008008008008008008060060000000100 [.done 11 4, .done 11 5, .done 11 6, .done 11 7, .done 11 8, .done 11 9, .done 11 10, .done 11 11, .done 11 12, .done 11 13], .node 0x1001001001001000001001001000000000000000000000018018000000000000000c00c010010010008008008008008008008008000000000004004 [.done 11 14, .done 11 15, .done 11 16, .done 11 17, .done 11 18, .done 11 19, .done 11 20, .done 11 21, .done 11 22, .done 11 23, .done 11 24, .done 12 0, .done 12 1, .done 12 2, .done 12 3, .done 12 4], .node 0x80080080080000000000000000004a0 [.done 12 5, .done 12 6, .done 12 7, .done 12 8, .done 12 9, .done 12 10], .node 0x580008008008008 []], .node 0x8008008008008008320320000000000000000320320320000000320180180180008008008008008008008008008008008008008008008008008008000320320320320320000000320320000000000000000000320000000000320000320320320025000000000021 [.node 0x8008008008008008320320000000000000000320320320000180180008008008008008008008008008008008008008008008000320320320320320000320000000000000000320000000000320000320320025000 [.done 12 11, .done 12 12, .done 12 13, .done 12 14, .done 12 15, .done 12 16, .done 12 17, .done 12 18, .done 12 19, .done 12 20, .done 12 21, .done 12 22, .done 12 23, .done 12 24, .done 13 0, .done 13 1, .done 13 2, .done 13 3], .node 0x80080080080080080e20e20e20000000000e20e26200e20e26201801801800080080080080080080080080080080080080080080080e20e20000e20e20e20e20000000000e20000000000000e20e20c20000c2320025 [.done 13 4, .done 13 5, .done 13 6, .done 13 7, .done 13 8, .done 13 9, .done 13 10, .done 13 11, .done 13 12, .done 13 13, .done 13 14, .done 13 15], .node 0x8008008008008008000000000000000000000000620620000180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000320320025 [.done 13 16, .done 13 17, .done 13 18, .done 13 19, .done 13 20, .done 13 21, .done 13 22, .done 13 23, .done 13 24, .done 14 0, .done 14 1, .done 14 2, .done 14 3, .done 14 4, .done 14 5, .done 14 6, .done 14 7, .done 14 8, .done 14 9, .done 14 10, .done 14 11, .done 14 12, .done 14 13, .done 14 14, .done 14 15, .done 14 16, .done 14 17, .done 14 18], .node 0x80080080080080080000000000000000001e46201842461e0620180180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000 [.done 14 19, .done 14 20, .done 14 21, .done 14 22, .done 14 23, .done 14 24, .done 15 0, .done 15 1, .done 15 2, .done 15 3, .done 15 4, .done 15 5, .done 15 6, .done 15 7, .done 15 8, .done 15 9, .done 15 10, .done 15 11, .done 15 12, .done 15 13, .done 15 14], .node 0x80080080080080083203200000000000001e43206821e0320180180008008008008008008008008008008008008008008008320320320320000000320320000000000000000320000 [.done 15 15, .done 15 16, .done 15 17, .done 15 18, .done 15 19, .done 15 20, .done 15 21, .done 15 22, .done 15 23, .done 15 24, .done 16 0, .done 16 1], .node 0x80080080080080083203200000000000001e4184682000320180180008008008008008008008008008008008008008008008320320320320000000320320000000000000000320000 [.done 16 2, .done 16 3, .done 16 4, .done 16 5, .done 16 6, .done 16 7, .done 16 8, .done 16 9, .done 16 10, .done 16 11, .done 16 12, .done 16 13, .done 16 14], .node 0x1f81b11980000002131f01900000006206200000006201801801800000000000000000000000000001080000000000000000780310000000000b5000000000093070 [.done 16 15, .done 16 16, .done 16 17, .done 16 18, .done 16 19, .done 16 20, .done 16 21, .done 16 22, .done 16 23, .done 16 24, .done 17 0, .done 17 1, .done 17 2, .done 17 3, .done 17 4, .done 17 5, .done 17 6, .done 17 7, .done 17 8, .done 17 9, .done 17 10, .done 17 11, .done 17 12, .done 17 13, .done 17 14, .done 17 15, .done 17 16, .done 17 17, .done 17 18], .node 0x70070070070070000000070070070000000620620000000620180070180070070000000000000070070070070070070070070070008008000000000000070000000070070070 [.done 17 19, .done 17 20, .done 17 21, .done 17 22, .done 17 23, .done 17 24, .done 18 0, .done 18 1, .done 18 2, .done 18 3, .done 18 4, .done 18 5, .done 18 6, .done 18 7, .done 18 8, .done 18 9, .done 18 10], .node 0x1f8000198000000000190000000620620000000620180180000000000000000000000000000328000000000000008008008000000000000000320000000000 [.done 18 11, .done 18 12, .done 18 13, .done 18 14, .done 18 15, .done 18 16, .done 18 17, .done 18 18, .done 18 19, .done 18 20, .done 18 21, .done 18 22, .done 18 23, .done 18 24, .done 19 0, .done 19 1, .done 19 2, .done 19 3, .done 19 4, .done 19 5, .done 19 6, .done 19 7, .done 19 8, .done 19 9, .done 19 10, .done 19 11, .done 19 12, .done 19 13, .done 19 14, .done 19 15, .done 19 16, .done 19 17], .node 0x2521f80001980000001f02731902b61e46206202b21e06201801801800000000000000000000000003283280000000d2008008008008000000000000000320 [.done 19 18, .done 19 19, .done 19 20, .done 19 21, .done 19 22, .done 19 23, .done 19 24, .done 20 0, .done 20 1, .done 20 2, .done 20 3, .done 20 4, .done 20 5, .done 20 6, .done 20 7, .done 20 8, .done 20 9, .done 20 10, .done 20 11, .done 20 12], .node 0x6d26d20000000008826d28137d2000000620620862000620180180180000000000000328000000000328328000000008008008008008000000000000000320102 [.done 20 13, .done 20 14, .done 20 15, .done 20 16, .done 20 17, .done 20 18, .done 20 19, .done 20 20, .done 20 21, .done 20 22, .done 20 23, .done 20 24, .done 21 0, .done 21 1, .done 21 2, .done 21 3, .done 21 4, .done 21 5, .done 21 6, .done 21 7, .done 21 8, .done 21 9], .node 0x1f80001980000001f00000001e46206200001e0620180180000000000000328328000000328328000008008008008008008000000320320000320320 [.done 21 10, .done 21 11, .done 21 12, .done 21 13, .done 21 14, .done 21 15, .done 21 16, .done 21 17, .done 21 18, .done 21 19, .done 21 20, .done 21 21, .done 21 22, .done 21 23, .done 21 24, .done 22 0, .done 22 1, .done 22 2, .done 22 3], .node 0x1f80001980000001f0190000000620620000000620180180000000000328328328000000328328008008008008008008008000320320320000320 [.done 22 4, .done 22 5, .done 22 6, .done 22 7, .done 22 8, .done 22 9, .done 22 10, .done 22 11, .done 22 12, .done 22 13, .done 22 14, .done 22 15, .done 22 16, .done 22 17, .done 22 18, .done 22 19, .done 22 20], .node 0x320320000558000000320000000000000320320320862320180180180000320320320320320000008008008008008008008008008008000320320320320 [.done 22 21, .done 22 22, .done 22 23, .done 22 24, .done 23 0, .done 23 1, .done 23 2, .done 23 3, .done 23 4, .done 23 5], .node 0x88a0005580000000001f00006420005446206201e0620180180180000000328328328328008008008008008008008008008008008000320320320320 [.done 23 6, .done 23 7, .done 23 8, .done 23 9, .done 23 10, .done 23 11, .done 23 12, .done 23 13, .done 23 14, .done 23 15], .node 0x3203200001fc0000003201f40001941e43201846821e0320180180180008008008008008008008008008008008008008008008008008 [.done 23 16, .done 23 17, .done 23 18, .done 23 19], .node 0x80080080081e01e01e01901e01e0184 [], .node 0x80080080086821f06821901e4320184 [], .node 0x80080080083201f0000190 [.done 23 20], .node 0x190190190190190 [], .node 0x3203200001f8008 [.done 23 21], .node 0x1f01f01f0008008 [], .node 0x328008008008 [.done 23 22]], .node 0x8008008008008008021021180180021180180021021021180180021180180180008008008008008008008008008008008008008008008008008008000021021021021021000000021021000000000000000070021010021000000000021021021004000083060 [.node 0x80080080080080081801801801801801801801801801801801801800080080080080080080080080080080080080080080080000000000000000000000a1000000000000070041010000000000000021021004 [.done 23 23, .done 23 24, .done 24 0, .done 24 1, .done 24 2, .done 24 3, .done 24 4, .done 24 5, .done 24 6, .done 24 7, .done 24 8, .done 24 9, .done 24 10, .done 24 11, .done 24 12], .node 0x80080080080080080210210640640211800210210210830c60211800641800080080080080080080080080080080080080080080080210210210210830c6021021000064064000064021010 [.done 24 13, .done 24 14], .node 0x80080080080080080210217261f0021190021021021180180021180180180008008008008008008008008008008008008008008008021021021021000000021021000000136000070021010 [.done 24 15, .done 24 16, .done 24 17, .done 24 18, .done 24 19], .node 0x80080080080080081801801801801801801801801801801801801800080080080080080080080080080080080080080080080000000000000000000000a1000000000000070041010 [.done 24 20, .done 24 21, .done 24 22, .done 24 23, .done 24 24, .done 25 0, .done 25 1, .done 25 2, .done 25 3, .done 25 4, .done 25 5], .node 0x180180180180180180180180180180180180180180180180180180180000000000000000000000000000029000000000078008008008000000000000000000021000000070 [.done 25 6, .done 25 7, .done 25 8, .done 25 9, .done 25 10, .done 25 11, .done 25 12, .done 25 13, .done 25 14, .done 25 15, .done 25 16, .done 25 17, .done 25 18, .done 25 19, .done 25 20, .done 25 21, .done 25 22, .done 25 23, .done 25 24, .done 26 0], .node 0x1800700700700700701801800700700701801801801801801801801800701800700700000000000000700700290290700700700080080080080d60000000d6070021021 [.done 26 1, .done 26 2, .done 26 3, .done 26 4, .done 26 5, .done 26 6], .node 0x1a96d21881881887561a1180180180180180180180180180180180180180000000000000000029000000029029000000008008008008008000000000021000021 [.done 26 7, .done 26 8, .done 26 9, .done 26 10, .done 26 11, .done 26 12, .done 26 13, .done 26 14, .done 26 15, .done 26 16, .done 26 17, .done 26 18, .done 26 19, .done 26 20], .node 0x180180180180180180180180180180180180180180180180180180180000000000000029029000000029029000008008008008008008000000021021000021 [.done 26 21, .done 26 22, .done 26 23, .done 26 24, .done 27 0, .done 27 1, .done 27 2, .done 27 3, .done 27 4, .done 27 5], .node 0x180180180180180180180180180180180180180180180180180180180000000029000029029000000029029008008008008008008008000000021021000021021 [.done 27 6, .done 27 7, .done 27 8, .done 27 9, .done 27 10, .done 27 11, .done 27 12, .done 27 13], .node 0x21021180180021180021180021180180021021021180021180180180000021021021021021000008008008008008008008008008008000021021021021 [.done 27 14, .done 27 15, .done 27 16], .node 0x180180180180180180180180180180180180180180180180180180180000000029029029029008008008008008008008008008008008000021021021021 [.done 27 17, .done 27 18, .done 27 19], .node 0x21021180180021180021180021180021021021180180021180180180008008008008008008008008008008008008008008008008008 []], .node 0x80080080080080083213210001f03211900001e43211846831e0180180180180008008008008008008008008008008008008008008008008008008000321321321321321000000321101000000000070000070010010321000321064321064004004000060 [.node 0x80080080080080080006a10001f06411900001e46211841e01801800080080080080080080080080080080080080080080080000000000003a1000000101000000070000070010010000383064000064004004 [.done 27 20, .done 27 21, .done 27 22, .done 27 23, .done 27 24, .done 28 0, .done 28 1, .done 28 2, .done 28 3, .done 28 4, .done 28 5, .done 28 6, .done 28 7, .done 28 8], .node 0x80080080080080080006a10001f06411901e41841e01e01801801800080080080080080080080080080080080080080080080000003a1000000000000101000000070000070010010 [.done 28 9, .done 28 10, .done 28 11, .done 28 12, .done 28 13, .done 28 14, .done 28 15, .done 28 16, .done 28 17, .done 28 18, .done 28 19], .node 0x6a91f81f81981980006a11f01900001e46211846831e01801801800000000000003a90000000000001090000000780780080080080000003a1000000000101000070070 [.done 28 20, .done 28 21, .done 28 22, .done 28 23, .done 28 24, .done 29 0, .done 29 1, .done 29 2, .done 29 3, .done 29 4, .done 29 5, .done 29 6, .done 29 7, .done 29 8, .done 29 9, .done 29 10, .done 29 11, .done 29 12, .done 29 13], .node 0x700700700700707566a10700700707361e46211846831e01801800701800700700000003290000700700700700700700080080080080083d6000000107070321101 [.done 29 14, .done 29 15, .done 29 16, .done 29 17, .done 29 18, .done 29 19], .node 0x6a91f81f81981980006a11f01901e41e46211841e01e0180180180000000000000329329000000329109000008008008008008008000000321321000101 [.done 29 20, .done 29 21, .done 29 22, .done 29 23, .done 29 24, .done 30 0, .done 30 1, .done 30 2, .done 30 3, .done 30 4, .done 30 5, .done 30 6], .node 0x6a91f81f81981980006a11f01900001e46211846831e0180180180000000329000329329000000329109008008008008008008008000000321321000321101 [.done 30 7, .done 30 8, .done 30 9, .done 30 10, .done 30 11, .done 30 12, .done 30 13, .done 30 14, .done 30 15, .done 30 16, .done 30 17], .node 0x32132155a1f83211983211f03211905461e43211841e018018018018000032132132132110d000008008008008008008008008008008000321321321105 [.done 30 18, .done 30 19, .done 30 20], .node 0x88f6a955a1f86491986a31f06411905461e46211841e018018018018000000032932932910f008008008008008008008008008008008000321321321107 [.done 30 21, .done 30 22, .done 30 23], .node 0x3213211fc1f83211983211f01941901e41841841e01e0180180180180008008008008008008008008008008008008008008008008008 [], .node 0x80080080081e41e4190190 [], .node 0x1f01f0008008008 []], .node 0x8008008008008008180180180180180180180180180180180180180180008008008008008008008008008008008008008008008008008008000000000000000000000000000000000000070070010010010010000000064064004004004004000060060 [.node 0x8008008008008008180180060060180180060060180180180008008008008008008008008008008008008008008008060060000000000000000000000060060010010010010000060060004004004004 [.done 30 24, .done 31 0, .done 31 1, .done 31 2, .done 31 3, .done 31 4, .done 31 5, .done 31 6], .node 0x8008008008008008064180064064180180064064180180180008008008008008008008008008008008008008008008064064064064000000000000000064064010010010010 [.done 31 7, .done 31 8, .done 31 9, .done 31 10, .done 31 11], .node 0x8008008008008008180180180180180180180180180180180008008008008008008008008008008008008008008008000000000000000000000000000070070010010010010 [.done 31 12, .done 31 13, .done 31 14, .done 31 15, .done 31 16, .done 31 17, .done 31 18, .done 31 19, .done 31 20], .node 0x180070070070070070180180070070180180180180180180180070070000000000000070070070070070008008008008008008000000000000000000 [.done 31 21, .done 31 22, .done 31 23, .done 31 24, .done 32 0, .done 32 1, .done 32 2, .done 32 3, .done 32 4, .done 32 5], .node 0x180180180180180180180180180180180180180180180180180000000000000000000000000000000008008008008008008008000000000000000000000 [.done 32 6, .done 32 7, .done 32 8, .done 32 9, .done 32 10, .done 32 11, .done 32 12, .done 32 13, .done 32 14, .done 32 15, .done 32 16, .done 32 17, .done 32 18, .done 32 19, .done 32 20, .done 32 21, .done 32 22], .node 0x180180180180180180180180180180180180180180180180180180180000000000000100100000110100008008008008008008008008000000000000100 [.done 32 23, .done 32 24, .done 33 0, .done 33 1, .done 33 2, .done 33 3, .done 33 4, .done 33 5, .done 33 6], .node 0x70070018818818818870018018018018018018018018018018018018000000000000040010c000410008008008008008008008008008000000000000104 [.done 33 7, .done 33 8, .done 33 9, .done 33 10, .done 33 11, .done 33 12, .done 33 13, .done 33 14, .done 33 15], .node 0x180180180180180180180180180180180180180180180180180000000000000000000000008008008008008008008008008008000000000404104 [.done 33 16, .done 33 17, .done 33 18, .done 33 19, .done 33 20, .done 33 21, .done 33 22, .done 33 23, .done 33 24, .done 34 0], .node 0x180180180180180180180180180180180180180180180180180000000000000000000008008008008008008008008008008008000000000000000 [.done 34 1, .done 34 2, .done 34 3, .done 34 4, .done 34 5, .done 34 6, .done 34 7, .done 34 8, .done 34 9, .done 34 10, .done 34 11], .node 0x180180180180180180180180180180180180180180180180180180180000174115114104008008008008008008008008008008008008 [.done 34 12], .node 0x704188188188188188180180180180180180180180180180180180180000474415414008008008008008008008008008008008008008 [.done 34 13], .node 0x180180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.done 34 14, .done 34 15, .done 34 16], .node 0x180180180180180180180180180180180180180180180180180000000008008008008008008008008008008008008008008008 [.done 34 17, .done 34 18], .node 0x180180180180180180180180180180180180180180180180180000008008008008008008008008008008008008008008008008 [.done 34 19], .node 0x180180180180180180180180180180180180180180180180180008008008008008008008008008008008008008008008008008 []], .node 0x8008008008008008180180060060180180060060180180060180060180008008008008008008008008008008008008008008008008008008060060000000000000060000000000010010010010010010010010004004004004004004004004 [.node 0x180180060060180180180060060180180060060180180060180060180060060000000100100060100100008008008008008008008008060060101100100 [.done 34 20, .done 34 21], .node 0x70070006006018818870006006018018006006018018006018006018006006000000040010c060400008008008008008008008008008060060401400104 [.done 34 22, .done 34 23], .node 0x18018018018018018018018018018018018018018018018018000000000000040c10c000008008008008008008008008008008000000000404104 [.done 34 24, .done 35 0, .done 35 1, .done 35 2, .done 35 3, .done 35 4, .done 35 5, .done 35 6], .node 0x180180060060180180180060060180180060060180180060180060180060060105104104008008008008008008008008008008008008 [], .node 0x704188060060188188180060060180180060060180180060180060180060060405404008008008008008008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.done 35 7, .done 35 8, .done 35 9], .node 0x180180180180180180180180180180180180180180180180180000068008008008008008008008008008008008008008008008 [.done 35 10]], .node 0x100010010010010010100010010010010060060180100060060180180180060180060060100100100100010010010010010008008008008008008008008008060060100100100 [], .node 0x40001001001001001040001001001001006006018018006006018018018006018006006040040040000c010010010010008008008008008008008008008008060060400400004 [], .node 0x18001001001001001018001001001018018018018018018018018018018000000000000000c00c010010010008008008008008008008008008008008000000000004004 [.node 0x18018018018018018018018018018018018018018018018018000000000000c00c000000000008008008008008008008008008008008 [.done 35 11, .done 35 12, .done 35 13, .done 35 14, .done 35 15, .done 35 16], .node 0x6418006406418018006418006406406418018018018006418006406406400c00c000000010008008008008008008008008008008008 [.done 35 17, .done 35 18], .node 0x18018018018018018018018018018018018018018018018018007c00000000c00c000010010008008008008008008008008008008008 [.done 35 19, .done 35 20, .done 35 21], .node 0xc00c00c00c18001001001000c00c00c180180180180180180 [], .node 0x10010010010180010010010180180180180180180180180180 [], .node 0x1001001001018001001001006c06c06c18018018018006c180 [], .node 0x10010010010180010010010180180180180180180180180180 []], .node 0x18001001001001001018001001001018018018018018018018018018018000006c00000c00c00c010010008008008008008008008008008008008008000064004004004 [.node 0x6418006406418018006418006406406418018018018006418006406400c00c00c000010008008008008008008008008008008008008 [.done 35 22], .node 0xc00c00c00c18001001001000c00c00c180180180180180180 [], .node 0x1001001001018001001001006c06c06c18018018018006c180 []]], .node 0x8008008008008008020020060060180180060020020020060020180060180008008008008008008008008008008008008008008008008008008008008008060020020020020020060020020020000060012012000010010010010010010000060006006020004004004004004004000002002 [.node 0x8008003008003008180180003060003180003060003180003180003008003008008008008008003003003008008008003003008008003060003000044044040040003003003000010010003003010010003003003000004004003003004004 [.node 0x8008008008008008020020063063180180063020180008008008008008008008008008008008008008008008063020020020020020000012012010010010010010010000003003 [.done 35 23, .done 35 24], .node 0x18018006306318018018018006318006306318018018006306300000004c04c04804800000b00b008008008008008008063000044044040040000003003 [.done 36 0, .done 36 1, .done 36 2, .done 36 3, .done 36 4], .node 0x180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.done 36 5, .done 36 6, .done 36 7]], .node 0x7008007008007008007020007060007180007007060020007180007007007007008008008008007007007008008008007007008008007007007007060020020020007007007000010010007007010010 [.node 0x6718006706718018006718006718006706718018018006706702f02f00000002802800000f00f008008008008008008067027027000020020011007007 [.done 36 8, .done 36 9, .done 36 10, .done 36 11]], .node 0x18001101101101101118018001101118018018018018018001118000000001108804c04c011011011011011011011011008008008008008008000080035035000020020011011011 [.node 0x18001101101101101118001118018018018018001118012212201100004c04c011011011011011011011008008008008008008000035035 [.done 36 12, .done 36 13], .node 0x1801801801801801801801801801801801801801801800d509500004c04c126011011011011011011011008008008008008008 [.done 36 14], .node 0x110110110110f514c0110110e81800e80e8180011180 [], .node 0x11011011011180180011011180180180180180011180 []], .node 0x180013013013013013180180013013060060180180060180013180013060013028028028013013013013008008008008008008008008008008060020020020020020 []]]) (by decide +kernel)

def t2_0 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 76], .done 17 0xc62ba839745b8972ac3465b6a2498753c73a6498b5c2b75a498263c25893b476acb369582c7a44a93c278b65b859243a6c78c5a9b23746b852946c3a78c694a2357bc53b748269a796c54832bab749a56382c3a76c52b984475b8ac3926),
(0, [42, 52, 140], .done 18 0x36c5b2478a92b48a3c697586c23ab75497829b3456ca427cb938a655b46a3c87292bc57436a98b78a264539c9367c482ab5b7a6529843c3924675ac8b859723acb469a68c725b34854a2b639c7b3496a2758c823a4c9675bc48ab37925635bc764892a),
(0, [42, 52, 194], .done 18 0xa867549cb32389b5c764a293675ac28b426793ba4c587a485329b6cc34b58769a2a349687cb2527ac496b3857948b523c6a297ac4b38659c235a684b78c324ab5967b3a7695c824284935a67bc825b3749a6c859ba7426c3c8792ba43563b649827c5a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_0 : ∀ c ∈ keys t2_0, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_1 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 200], .done 18 0x4a3876c2b952a3b854679c6c7a835924b7286bc3594a64235b9ac87b76a439c258a4b7692583c8925367b4caa3672985c4ba62385b49c76c85a247b398a73c5429b67286b45a9c33627bc49a8597a524cb836946c5a28b732a98c6543b725843abc796),
(0, [42, 52, 642], .done 18 0x837b54296cab8357a624c9293a478b56cc297a45368b2859c6a473b2458a93bc679c8b76a54322b84c5637a95b3a748962c8567a423bc99cb786a542334ba65c2789c8463b7a25963ba8c59742972458c36ba93685ba27c4a326978c54bb954a367c28),
(0, [42, 52, 648], .done 18 0x293674cb8a537b269c5a8486c2b43975a94c576832bac7a4928b3655b8263479caa8635c49b27c57a348b2697954b6c382a9c8674b32a52ab584639c72a68b5c974396a37cb4528ab928c7563486a739b2c45872356cb49a8c6a592473b2b8c974a356)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_1 : ∀ c ∈ keys t2_1, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_2 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 672], .done 17 0x32ca7846b5992685cb47a392687ca45b339b4a86c2752a98635bc749b7683425ca352678cab943587b24ac9652a49b68c73b742953ac684675bc923a8b7439a2586c73485b9ac62a8957b42c63839b75a62c458bc6a3947257b2ac43968),
(0, [42, 52, 704], .done 18 0x369cb84a2759a32c867b457a386294bc57c3b5684a9229ca748653b29ab5736c84823675b94ac5984b6ac327b6547c3982a75b28649c3aa8654cb372997c8a53462bba7c5832694a492687b53c7c945a386b293678a4bc25729abc845638c365a94b72),
(0, [42, 52, 2120], .done 17 0x6ba4859372c3c49a572b8697cb8a253464657832cb9a7395b268ca4b65482c739a54b2c3789a67c5923846ab259876cba4386a3c297b4527c894b365a46723a89cb53567cab248997a4c32b5862a8c9465b37a5846b3297c8c975624a3b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_2 : ∀ c ∈ keys t2_2, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_3 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 2184], .done 17 0x96328b74c5ab7698c32a45346c5a2b9788369b2a74c553ba2c4798664bc8395a2757c264a39b8423b75a6c89a2769b4c85396cb87a5423bc78a5429638a63975cb428a965b7234cc8b73625a499ac78425b638396725bac448a3c265b97),
(0, [42, 52, 2208], .done 16 0x45b72a89c36b725943ac6858b34629ca7ab9624c7385b9c4a536872342b78c659ab76934ac25892c75a8364b86793c5b42ab394a68c57227bc849a65342c675b9a388a73cb9652448b359a26c7bc592834a76478a359b2c6),
(0, [42, 52, 2240], .done 16 0x89b263a4c758a3294c5b67a4893b2657c97c264385ba8a7269cb43587592abc36457a3b8c964264ca8329b574c673ba8259a796382bc45c8a37469b523b7c946852ab642a93c857974c5a2b38682657b394ac2b47c536a98)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_3 : ∀ c ∈ keys t2_3, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_4 : List (Nat × List Nat × Tree) := [
(0, [42, 52, 2688], .done 17 0x7ca345826b97934ac6b85253ba87649c22673945bac8a745c3b92867a8b49c623545389b67ac296a8347cb2538c75a26b9484365b2ca7927c468953ab249768c53ab85372ca4b96cba379246588263b9a754cc7534b2968a269b48c53a7),
(0, [42, 82, 140], .done 18 0x295c763b48a4c67b85239ab83c46a75922398c4ab765b2a75c9684357cb98263a47b83c49a52624958abc637c5b3469872a26974ab83c5a49285637bcbc3687259a4826a5934c7b7bc3825a4964b3a7568c2983c6249b57a29745b36c8a7c32845a96b),
(0, [42, 82, 176], .done 18 0x2597cb48a36b457a368c299742a3b58c6689527b3ca4846c9ba75329c38a546b726952b7a34c87923cb5a46848ac37695b22c4973ab56886bc952437a8b596a437c28ac6379b542293856cb7a4b9673c82a54c942a763b582749c863b5a96c54a82b37)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_4 : ∀ c ∈ keys t2_4, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_5 : List (Nat × List Nat × Tree) := [
(0, [42, 82, 642], .done 19 0xb34ca7985262b4573a896ccb475a392688432c56a9b72c8479ba6359a86b5472c3b6a39c52487236c95b74a88934b7a26c58924a75c6b35c634a8792bb952c63a8748c5423a976b268c493b7a59432c57b68a94c532b786a2b734a985c67c94a5386b27ba9843265c),
(0, [42, 82, 644], .done 19 0x3968c7b45a2c897243a65bca287b54639b6a37c25894524bc3a7986b4a273c689529c6487a3b589a3c2467b59628ba34c756872bc3549aa2b48c657938ac6329754b29c86b5437a2c8b937a4569ca4685b3273c8b7259a46c978a34b56283a9527b46c293b6875c4a),
(0, [42, 82, 648], .done 18 0x3a75b8c6924b56c289347ac26759a4b832a638b7549c724b3659a8c25497a368bc58294b673ac269a5c74b835a86b94273c2a38c64795b8297cba645342bc39a8576968b2ca7435965cba43287b82453c7a6984637a25b9c6b89a75342c89a3b6427c5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_5 : ∀ c ∈ keys t2_5, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_6 : List (Nat × List Nat × Tree) := [
(0, [42, 84, 140], .done 16 0x367a94bc582b53649a287c45abc26738953c76ab94825268a79b43c62b75a9843c26985b3a74c3672ba5c4897a85c2364b964c29ba5837a478b62935c79a5628bc345bc4a736289463a29b8c75756b48c293a3c5a64789b2),
(0, [42, 84, 176], .done 19 0xc7b3a9284657c8a96b45325c846792b3ab72546ca39838c25674b9a93b852746ac97c53ba48266c2b975a34875c236b8a494627398bac5c96475b2a38a89b45c7362c478a329b5637c2958a4b6278354a9c6bb945a382c769ca8726543b8c592a6374b85bca794236),
(0, [42, 84, 642], .done 17 0x5b62a47c93856c94b38a272a378b5c964c4a579863b229b7a4638c5c5437b2869a83b467a9c52354b268a7c97ba9845c236823ca675b94374ba958c26379a4b58c2626c53a9b478574a93bc6282c57a436b988a67b49c325c8a7243965b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_6 : ∀ c ∈ keys t2_6, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_7 : List (Nat × List Nat × Tree) := [
(0, [42, 84, 648], .done 17 0x689b43ca75252ba867439c7b9438526acb752946ca385ab264c93877a9638425bc47ba39c8562a83954c7b622cb8593a746c4827ab93652a48b37965cb842a5673c986cb79a3245ca4b237968583cb4a729658c6a953274b86bc795a342),
(0, [42, 84, 2184], .done 17 0x729483b6a5c59a3c682b47694823b5c7a29ba63c587458cb743a2695268a9bc74383956a24b7c593c7a4628ba63b842c957bc983426a758b96a52734c7638245cab96bc25983a7484b7a69c523ac7685932b434ac596728b72ba368594c),
(0, [42, 84, 2688], .done 16 0x836cb5947a25a46879c2b3b74c32a56987583b6492ac59a3c26b748825b69a37c4a3792c6b485a9678352c4b5248a79cb3675b694c283aa73c849b2658ca7954b3265a86742b3c95863b9ac427836a59b724c92c54a3786b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_7 : ∀ c ∈ keys t2_7, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_8 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 176], .done 18 0x5c78b34926a84695bac237978ac534b269cb785a6432b6a4283c59758742a9bc36b645932c87a492cb53678a4a7c865932b4b536ac2789627b5a43c899725c683b4a5b697384a2cb6a7239c48597c5682a3b4b6589c374a2823a695b7c4b9a548673c2),
(0, [42, 140, 194], .done 17 0x56bc98742a325836a47cb925637c8b4a9b56a28947c36935247abc85a36b49c82747b3a965c28c84a269753b975328b4ca68ca356479b23748956bca2a6b35c928475724cb93a68bac3574968285c6249b3a72849637ac5b5a4273c896b),
(0, [42, 140, 208], .done 17 0x869b3c4a275589243ac6b775983b624ca7263584b9cab2845937a6cc3b287a94568ca9b573246249a36c85b7a83b24675c9846ca3b7952839ac275b64cb425679a3852489367abc8236a954b7c4ba957c36823c597b4862a36b2c95a487)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_8 : ∀ c ∈ keys t2_8, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_9 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 322], .done 18 0xb5c963a74822c589a6347b36c945ba2876b8572ac493983c746ba524b8327c6a9584b9c36a25797a83c246b5c43b7a95826856a427b3c93572bac9486257a3c698b429c673a48b54ba9827635c5b6a837c49278493526cab2c493b657a8897a23c6b45),
(0, [42, 140, 328], .done 18 0x938247a6cb58269bca47534b82653c79a6297a58cb4376ba325c4897b859c6243a9724853acb66b43792c85a79c36b4258aa6842cb9357b65932c748a6c7b524938a48ac7356b9253c79ab428685239b6c74a85329b6c74a9648bc5a237925ac6387b4),
(0, [42, 140, 336], .done 18 0xc89b2a53647728ac34b5698c79256b4a3b67a3c485294c3b597628ab4762598c3a5783b2c9a46b85376ca4927b5642c98a3c7b45382a692963c8475ba97245ca38b6b26843c97a57394abc68529c32a64b785254c9ab8736c682a4579b3acb26348579)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_9 : ∀ c ∈ keys t2_9, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_10 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 530], .done 18 0x723a4859b6c82943a5c7b6497b5836ca2c325b78a946354a7bc862924a9c35b6877ba9234c5862586c94ab73259b846ca377358a69cb42748b6a9c32525a49c7b3865cba74893627acb324986546cb3a5892786a39b24c75b85946c32a727c9a35468b),
(0, [42, 140, 548], .done 18 0x45a3c6b728927b5369c4a8c97a2b6435884952abc637839bc26a7547b9a8432c565a96b273c8447c2a3b5968a635c49b7829bc78653a24469a3872cb5a37c629584b897bc364a252967c843b5aa86c9542b37c42b38a57962563c47ba98b6537849c2a),
(0, [42, 140, 560], .done 17 0xb95387426ca65487a23bc9b6a74c29853379c25846ab3782c5a6b9439bc27648a5684a5b32c973c57649ba822abc63845973a2bc78946537ba5948c2627c9a3648b585a7cb9324672b4689c5a38a9742c536b75ab96c382439782bc64a5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_10 : ∀ c ∈ keys t2_10, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_11 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 578], .done 18 0x23475ba9c86bca367459826723a45b8c9735b948a26ca2483bc576997a3c8246b58a2c63b4759b498a5726c34ab8c3275963a78249c56bc7964a83b2597a2c54b3868c3569a4b727a8b32c946594a86c7235b7c45386b29a258497a3b6c8ca4652397b),
(0, [42, 140, 580], .done 18 0x824ac9b5736b5637c8249a9642a5cb3877c4295638ba7c235684a9b38495a26c7b9752834acb68a9746523cb259463c8ab7689b4a7c235a89576c243b8b639524a7c83a4c726b953b245c7698a928ba476c355b7863924cab75a6c2849357a4892bc36),
(0, [42, 140, 584], .done 17 0x3945a2867bc3b49782c65a26483b7ac956b7a329485c9b5687c234a798a63cb24557b6ca4239872c96a8b5432893c4ab765c5b236a9784b593a6872c45b89a7624c39a287c534b6827b6ca3954b6a549378c25746a392bc88a63cb42759)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_11 : ∀ c ∈ keys t2_11, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_12 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 592], .done 17 0xb2c8539746a867ac29534b7954c2b3a86a59b2c674838c69a47235ba4798b2365cab4c59837267c8b64a59235c4b37a2968c67a3849b25ac84b3526799a54876b32c8ca734b956226738c9ba45273bc586a94974a835c2b68375246c9ba),
(0, [42, 140, 672], .done 16 0x5cb239a6478a83769b24c5ac42679583bb63c572849ac37a58249b67c269a8b453628c5b4a97349b738c625a75cba89624392c7a4685b32bc69a457389374ca8652b8ca7596324b92c768a45b3b6a234958c7769c3a8b425),
(0, [42, 140, 704], .done 17 0xab7958246c3475a39b8c6282a795c6b34b6527984a3c9724835acb66a4957b283c849725bc36a82947cb6a53293648bca7529a738c645b9ca7324b6855742a69bc382cb873549a628c4637a95b8c75a96423b972a534bc8673c24a598b6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_12 : ∀ c ∈ keys t2_12, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_13 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 832], .done 16 0x8263947ab5c5ab3794286cc75a6b294833a6b254798c2b748ac6359465bc7a3298a639b572c4872589bc346a93c2b64a8757c26b849a53c54b367982a865973bca2497c5ab24836b5a328976c47c8ba59463223cb84659a7),
(0, [42, 140, 2208], .done 17 0xbc987a365425978c342b6ab6c27894a358b597a246c383942ab6c57542b7ac8396526ab9c348783569ba724c49a8c6b372589b7c6a532447382ac5b962a94b6835c792b874c6a35b9a348276c537b4ac629858639457cb2a9bc726385a4),
(0, [42, 140, 2240], .done 16 0x9c58237ba46362cab48975c47a586923b3c4859a6b278c59367a24b2c4a9735b8629365ca487b29c5a37648b2394cb657a8a823654c7b98c3a569724b4a3b872596cb76a5c4832942b397a5c68b7234985a6c84592abc637)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_13 : ∀ c ∈ keys t2_13, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_14 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 2368], .done 18 0xc794b83a5622ac5849b637bc8254796a393876cb4a52523c6897ba437ca94856b258426a9bc37c538b27946a856b9732c4a465278ca39b9b32845c67a975cab2483646cb5978a23672abc958348ba6795432c8c592ab467382379b6c54a729c456ba83),
(0, [42, 140, 2568], .done 17 0x372bac8564947ab832659cc49b52863a79b5ac63274883692b54a7c2549c8a763bc58b467932a83a6bc95742a584b6923c75a4769c8b323978425cab6ac8592637b4798a5423cb6973a2568c4b429abc3857689cb637a245974c8b5a236),
(0, [42, 140, 2576], .done 17 0x89276a345bcb8c2673a9459a34c5826b757bac94836246ca573b928ac54893b762978435c2ab68c9256a734b32764ac5b9826b3597a84c38ca6742b9598a5bc324762b45a7c6893b94a67253c8298c6b47a35a684b9c3527c67a4b59283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_14 : ∀ c ∈ keys t2_14, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_15 : List (Nat × List Nat × Tree) := [
(0, [42, 140, 2592], .done 17 0x8c7634b9a5285749a63b2c853cb9a4726927cab548633a7284b659c75bac2968347348c69ab52a46295738bc8b579624a3c845267a9cb3c47ab38529697bca28654372649c8b5a3c7b8953246a8b59a63724c25a368cb94784592abc637),
(0, [42, 140, 2624], .done 17 0x927b8c6435a78ba94c5326925c863b7a48bc6742395a9678bc2a34576859c234ba4ca56928b736784593b2ca8596cb24a374265cab3798b2a364c7598724583a9c6b278cab49653954a7682cb389a3c275b645c26379b84a9b23c8675a4),
(0, [42, 146, 200], .done 17 0xb395a682c7457b4a6c2893274a658b9c32ba7384965c5b2c34687a99c768b43a5226cb7a84593284ca93567bc5972364b8ac8b396475a245bc79a238682b7a6935c49685c3ab2478c6a24597b382a35697b4c2a8c63547b987cba652943)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_15 : ∀ c ∈ keys t2_15, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_16 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 322], .done 18 0x29487c3b56a9274a6b835c2b495763ca8965b82ac4379642583ab7c6c72385a94b2b7a48635c92ba46c975388632ac74b952a47c536b898a9bc32457629a38b6574cc53297864ba9a5c86b273468a72b35c4986b937a24c5b36a7c59284836a9b5724c),
(0, [42, 146, 324], .done 19 0xc84a365729b5b64273a8c9a297bc683542ca97384b5675c294b836a25c648a7b392583bac64978769bc235a47ac58342b69b69734a852c45967a2c3b85872a34bc96c89563a4b72b648c593a278a2b34596c77b9482a653c7b4986a532c89a3245c7b69653ca248b7),
(0, [42, 146, 328], .done 17 0x5a974368bc28524cb76a39b57a26938c4258cb3497a693c85ab6472586b3a9c427b568c749a238a9324b57c65a46983c72b9b4c862375a7263ab9584cb4a759826c3974c385ab26cb5829a4367438569ca27b8c3ab6945729523476bca8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_16 : ∀ c ∈ keys t2_16, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_17 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 560], .done 17 0xa352864cb79ac4b32568798a4c35b27968b6c973245a7b9532ca468c47b83a56922a45c863b79259ac647b832468395bac78c759ab43623ac798642b5938ba45c76285697ba4c238ca3796452b2368cb54a978c5924637ab278b49a65c3),
(0, [42, 146, 578], .done 19 0x8427a956cb3b93a426c875785463c92ab73c95a426b886b273ca49527a45b968c38c64a37925b8b23a45679c925a7684b3c279cb83a56485b46a7c2396b4a287593cb6523a8479cc58b346279a2b3657c94a88593bca72462ac549386b7264798a3c5b83246a75b9c),
(0, [42, 146, 580], .done 17 0x756c2b9438ac984a352b67b8379a546c285962c37b4a94c5872a6b3b8a534c69722cab4736598926c48537ab86a794c32b5c9a73b256488a2c9b67345a38b67c4925974c835ab2694c5372b68a9ca54b378628a75236c4b9ba3459c7286)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_17 : ∀ c ∈ keys t2_17, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_18 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 584], .done 18 0xa9b24c837568396547acb2472a3b9586c9672ba5843c796a2385bc4829536a7c4b729c485ab63c429a58b367a63b92c48575b3947ac86254a9673c82b5ca3876249b8a957b46c328624c5739ba28639b47ca559bc3a724868c9b74a6352c7ab8532469),
(0, [42, 146, 592], .done 19 0x5c834a9726bb475328ac96a465c398b7282376a5b94cc6a745b2389a9b268c3745b5843ac279625c84a37b9643765ba298c2a98c6b5347a4b58367c92b7284935c6ab345786c92a52b439a768c4cb3789625a573bac42968829a34b675c7b9c42a56386c27a54938b),
(0, [42, 146, 672], .done 18 0x542b389ac67c2b7a39564897248bc53a62c4a6b893572894753ca6bb5263c8974a975bc38a2467ca563948b22594b38ac76974c8b6523a8a96b75c4238c24956a37b83c274a69b58c9354a67b2c8437ba562983956ca724b2ca7b38964529c5638b74a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_18 : ∀ c ∈ keys t2_18, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_19 : List (Nat × List Nat × Tree) := [
(0, [42, 146, 704], .done 17 0x2c89657a43b72c4356ba98297b683ac453ac2469b785948c5673a2bb37c9825a647384a59c2b6973c5a2b48629c65b8437a2c3648a9b5769ba3c257482c749a365b87b8326459acb8523ac4697c826b537a49283a79cb5468295346c7ba),
(0, [42, 146, 832], .done 16 0x7569832cab45b4c692387a7c6ab89453265a7932c8b486235b47c9a73bca5842962754c68b9a38a395cb72466c254a9873bc382b795a4658639b2c4a796c54327ab8c4a28b796358c39b75a46257b9ca63428285936a4c7b),
(0, [42, 148, 200], .done 17 0x67b9254c83a726a59cb8436895b743a2c8623c475b9a924ac738b65c47958362ab9c78a643b259abc43526787b236a5984c36a592cb487378c594a2b685a3792cb4626b594738acc92b584736a8279a563bc44bc35987a26642c5938ba7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_19 : ∀ c ∈ keys t2_19, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_20 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 328], .done 17 0xab23687945c63ba9825c744a6c739b25848a59c76b32c9584b3a276ab8c769342542bc758369a6ca4793852b9a243758cb6684b532c7a93b6427c59a8978c654b2a353489b62ac78a23c7b45698a24576b9c3372b95ca48698bc2a56437),
(0, [42, 148, 560], .done 17 0x38b24a6c975bc487a59632629ba48573c38942c76b5ab342a69857c3962c5784ba5b42687a93cc97b36854a264a78c93b2548b3ca579269b7a86c2435829563a4b7c7c85a6924b35a7c342698bb9a53482c6782a53694b7cb36c875249a),
(0, [42, 148, 580], .done 18 0x4c2a9b5637857b6a89342c8a392b74c65bc283a9564746bca952783b4376c825a9749a386cb2587592463bca64b92ca58377ba694325c85b9642a7c8392c768435ba86593ab724c34c7b2a5698a3687bc492582a69354b7c3ac5948726bb47c5a82693)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_20 : ∀ c ∈ keys t2_20, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_21 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 584], .done 19 0xc75ba3649822463bc75a98372ab45689c89a57b3624c369b5ca2487c478a326b9586cb3a945729a2c5847b367b84c59a23698cb2a65437a79638b245cc4827ba936572549a6b83c7c98b4356a29c7a53486b28293a654b7c263c5a498b78ca6b95734257a9b43c628),
(0, [42, 148, 592], .done 17 0x7b596342a8cb643ac2859723478b5c9a6c9237ab4658a5b27896c34a56872c49b39b4382c756a973ca5b84624b839ac576257b493ac628a479c86b23596a5c42b3872c745ba936823c6598ba478b2c63547a9c63b4a8957297523ca48b6),
(0, [42, 148, 672], .done 16 0x869a32b7c458a95742c6b3956c73a84b242cb7936a58b84c3259a67643cb75298a2c869b35a4774268bc3a598c9523746ab29a3c64b8758692a743cb52a63957bc845936ba7842c8b6a597324c3965ab7248c6c52b3987a4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_21 : ∀ c ∈ keys t2_21, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_22 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 704], .done 18 0xc82b957364a849675cba327c26948ba538a39542c7b6327a5cb9468c792a685b4325764a38cb9b47836c2a59735a286b4c9b5483a276c98a9b24736c57623ba485c98b2c349675a2b53c7a986479c4568b23a7c8b9a546328b5a639427ca64c85b3927),
(0, [42, 148, 832], .done 19 0x63749a5cb28c47623859ab4b9a28c657347b96ac3582b57693c2a8482ca49b67537ba6359c8243b268749c5a2c564379ba86c732549ab82b37c9654a88a36254c7b92c593b7a84627cb8a5936429cb365487a87956243bcab36a278459c7b5ac68429394c76853ab2),
(0, [42, 148, 2368], .done 16 0x57bc9a836243bc9287546a387c692a4b59c7856a342ba3925c7b864b79534a8c6289c23475b6a7bc9a38542686a3c9b4725a2954cb6837674bc23859a3c467b25a898c6a594273b38c672a549b7ca9548263ba93cb256847)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_22 : ∀ c ∈ keys t2_22, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_23 : List (Nat × List Nat × Tree) := [
(0, [42, 148, 2624], .done 17 0xba946385c72a7b394c2586b863ac479523c9b56a748224758ca936b9268c7534ba267394a8cb57ca849526b34bc39785a627c9a268345b963c845ba2772549a6b83c7584b6329ca7bc98543a62836759a2bc498c635a742b85b9672ca34),
(0, [42, 176, 200], .done 17 0x9847ab5c236c54a7b389628ca75634b92b8a723c564982a7b4c6395c9b7a3256488a59436b7c2c3a579268b4b6249387ac58c5a962374b94852bc637a93768b5ca24b8367a54c2958423cb96a794678b52c3a853ab97c4262536798acb4),
(0, [42, 176, 328], .done 17 0x48ab3725c96347c28ba569c9423786ab5827ac69b5433b86c94275a3c4b728956a36587c2ab494b873c6259a964c582b3a7b894235a6c75ca7643829b29364c578ba39c57a28b463548ac79b26b2637ac45985b7a843629c6ca7948235b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_23 : ∀ c ∈ keys t2_23, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_24 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 336], .done 18 0x465bc92873a4385ac6792bb45a3986c27752384cb96a954ac67b823a9c735246b825863ca4b79853abc74926792bca648358a3674bc9255c9ba34768296c5a24b387852ba794c36c942a57b638a24cb65987339a52b8746c2ac49853b67b87a3542c69),
(0, [42, 176, 584], .done 18 0x5389c72ba642b586ac97439a832c7b546a48579c26b324c83b965a7c39768a5b42b62c873a4955b2387496ca8bc7345629ac43b8276a957596382cab4792c584b63a36b27c8459a867ab9423c537b94ac2586382b7c564a9b973a542c68274c638b9a5),
(0, [42, 176, 592], .done 16 0x2b4389c75a6276b49538cab2635c47a98c4a327b98657893c2465ab74b86a325c985a7bc349262856c73b9a424a3958cb67642c89a7b35c53b7a962843648279cab59a5283c6b74b76a4c892538463b7c5a92a64c38b2597)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_24 : ∀ c ∈ keys t2_24, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_25 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 642], .done 17 0xba3c478529647ab59c2386768324c9a5bc2a79b8354648ab7c3926586a97423cb5987c43b5a268364a7c5b92c7b85246a3989c624a37b58473659bc2a9a8c67b5243584239bc6a74c7852a936b2c549a38b768c73945ba6269b34572ac8),
(0, [42, 176, 644], .done 18 0xa42b3c9857685a396b72c4278463b5a9c8a37b26c54974cb8a9263585b9c2347a693856ac4b72b496ca5278397a5bc82346b76923a548c92768b5ca432a36957bc8434bc982756a8c5a36b497292875643bac8539cba47265ab9264837c5b2437c896a),
(0, [42, 176, 648], .done 17 0x5278ba4639c94268ba57c3763829c5a4b87b524a9c63b52849c3a76a57248c3b96b64c375982a9a32cb8567482a63957b4c832b65a497c48a356b2c978c596ab734276ca245983b8647ca9b235a8624cb57398c7a5634b92a876c5b3249)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_25 : ∀ c ∈ keys t2_25, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_26 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 704], .done 18 0x543b69a28c7736c954a8b2c725b4a68938a6c7239b544653829cba72354a9c678bc97b26453a8a38cb54796292a84b567c3ab2478c39563a5c967248b254689cb3a7945283c6b7a793b84c62a5a64c35b29873a9762cb485697435ac2b842bc9a38576),
(0, [42, 176, 770], .done 18 0xb24a5376c9847ab29836c597b4a52c836684cab9732546abc23897584c753b629aca492856b37876352cb94a8b2c746539a82a6bc94573ca463b87925264a73cb8958632cba457993a68b7542c85b47623ac98cb65a9473284a6cb975324b387926a5c),
(0, [42, 176, 772], .done 19 0xa28365479cb452c7b39a866b435a9872c2584a6bc739859bca247363b2984c756a5c42367a8b96ba725c498376c2853a49b5bca46782938b736c452a935c278b649a75b26a9c83493854267cab479a28b53c65834b6ac9273462b8ca7592867a3cb5498567b9ac423)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_26 : ∀ c ∈ keys t2_26, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_27 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 776], .done 18 0x6b59347c2a89437b25c86a94385a672cb4c638b7925a5b4c723968a5ab96782c34367895ca24b3b498276a5c72cb6985a43c6b32a85794c482a79b36593685b472ca7384295ac6b852a39c4b76352cb4678a99b8672a543cb45c3268a79c57b8236a94),
(0, [42, 176, 784], .done 18 0x7ac324b856973842cba956a34c956728b9c7683ab52474832bca569378a52b96c4827b94635ac963547ca2b836b472c5a98ba34c582796435c69ba2787348a9c625b79cb628543aa478956bc239742a3c85b6354bc76829ac3b75a29684b56387a2c49),
(0, [42, 176, 800], .done 19 0xb68a5294c372758b3c6a943a486bc7259725b946a83c2965c73ba4884a63957c2b9a7b582c6434a82c97635b836cb5a49728536a7c4b29584a62b93c785a9b724c369264b58ac739235a74b68c8c9b736542a945c238b67aa63c9284b578c954763a2b823a79b56c4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_27 : ∀ c ∈ keys t2_27, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_28 : List (Nat × List Nat × Tree) := [
(0, [42, 176, 832], .done 18 0xb389c762a545b76982ac43b843ac756923948c57b62aa3975b6248c2bc746a3958b684c9723a52c795b4836a6ab2354798c9a7c586b432928a467c53b968a24c35b727c5b36a89457a4bc269382a59c648b375ab9683c72473bc84a592696c5a42b387),
(0, [42, 208, 642], .done 17 0xa3c49278b562495a8bc63723b56c9748a96a37582b4c945c2387b6ab7a35248c9689a35c24b768254b739a6c3528c749ba629c6ab843753a48c2b96753c25ba8746964ca2b7395828b59a3647c5c9b4a37682a8927bc4536529c43a678b),
(0, [42, 208, 644], .done 18 0xc236ab9847584239b6ac578397b4526ca4678a3cb29596ca425b38729c86b5437a83cb96a5724c45a3b68297c9ab36742589bc5743268a453a782c96b7c62948b5a34b7a286c9533b675ac92486b942583a7ca3c26b875948c9657a342b97832b5ac46)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_28 : ∀ c ∈ keys t2_28, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_29 : List (Nat × List Nat × Tree) := [
(0, [42, 208, 648], .done 18 0x649b78ac23553b9672ac84257a984bc36582a649bc37a86c725b43926ba983754c467958bc32a4892c7b53a647b9a82c3568b6a593274c758b2c364a97b92845ac63b835724a6c97496ba83c252b9356a4c782547ba8c9368697342c5ba6ba7495382c),
(0, [42, 208, 770], .done 19 0xc32b87695a446798cb5a23234cab986759cab247635895423a678cbb98736c25a4b53a6c487295c39ba476822c48637a95b8642c3b975ab4a639c72857923c56b48a94a2cb65387a6953872c4b582bca3946797cb42385a68ca4239675b85a249bc736c754b628a93),
(0, [42, 208, 772], .done 18 0x4a7c583b296245b96873ca7596ba84c23473ac28596b29a863cb745c8a4276359b8a632b57c495cb93a68472749b68a2c3589c53426ba7a86c7b539245a2637849bc7ca842365b928463ac795b6bc98523a7496a53478cb2648cab73952259673ba84c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_29 : ∀ c ∈ keys t2_29, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_30 : List (Nat × List Nat × Tree) := [
(0, [42, 208, 776], .done 16 0x853a7b2c946b4879c5a6236b943578a2c2546c983ab7a8924cb65375a78639b24c6c78523a49ba9c8765b423936ca457b828b593624a7c724b83659acb96c75a3248589ba4723c682a36975bc4b8c6243a759792684ac3b5),
(0, [42, 208, 784], .done 16 0x4563278c9ba97425acb3867c562384a9bc9b6a3284755874ab9632cb69c45a73286ba5943728c683572cba4954b96872c3a4c539a2876b86597342bca52369a7b84ca56b29c748379b2ca4386569c435ab278a645b238c97),
(0, [42, 648, 784], .done 18 0x6b59c2a437864c398257ab25c6a4873b968b45a723c99623b4c58a7ab4c7295836bc4238a569797c2358b4a6ac4b62857933687cb2a49587964523bca6b523a7948cb96c3a25874a934b5c7268b948a3276c5c9273a85b4662c95ba437885792ca3b46)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_30 : ∀ c ∈ keys t2_30, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_31 : List (Nat × List Nat × Tree) := [
(0, [42, 648, 800], .done 19 0xc478b2a9365a765c9324b84695a382cb78ac547369b2b96ca347528c4928736ab55b36427ac8942c635b8a97b485a7629c37524bc8693a8429a7b6c538cb795a3642826c3b95a742c7a348659b9624cb83a57c7a58b3246946ba5892c3757693a2c4b88c396ab4572),
(0, [42, 648, 832], .done 17 0x7938c2a5b649235b6c7a4873a648c52b9862495bc73ab82c43965a78b39a56247c92abc5678434b69238a75c58c96432ab764b7c23859a342b8956ac7b86275a3c49a6784c9523b279ba38c5649ba25c37864823a47b695c274863b59ac),
(0, [42, 648, 1288], .done 18 0x384b7a62c59c4b38a97652b9346ca7528c4623ba589747ac69b352838569c27b4ab7a56c348294b679c8a5237286ab95c4383b297a6c542847a3c659b586a9b423c78c2b395a746785a4c9623bb42ca3576898579bc32a46367c8459b2a7293b6458ac)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_31 : ∀ c ∈ keys t2_31, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_32 : List (Nat × List Nat × Tree) := [
(0, [42, 648, 1296], .done 18 0x846ac3725b9a854326c7b98ab57c36924a476c29583b7b29a65483cc9a78b352466b23a74859c458c2a639b7b89345a7c268639cab72452548a3b76c952a3b98746c26b38954a7c25ab638c4797c94a5b6832267a98c43b55ca7824b9632ab9375c864),
(0, [42, 648, 1312], .done 17 0x43a58276b9c6b579a8423c8a976534cb228a79b3c54647ac36b2598a78423b59c6835269b7a4c762438a5c9b7c54962a8b3398c4b726a586c2a49b73596c578234ba5c639a2847bb943756ca28854a2c739b69467bc8352aa4927c5b638),
(0, [42, 648, 1344], .done 17 0x93684a72c5b43cb2957a864c79826b53a96254c38ab773ca9b85462583b96ac427c7b8593a264584ac93b2678cb73a956427b5ca984236a7b259c3486572c6a934b88b96325a74c7394b8a5c2682b479563ac856b7ac2943a785c943b26)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_32 : ∀ c ∈ keys t2_32, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_33 : List (Nat × List Nat × Tree) := [
(0, [42, 656, 832], .done 18 0xc75a23968b4c43528b96a7587cba94236937c5a6b284649c27a5b83a472539bc689c748b6a532b46c7a5928382b659a734cc572983ba64382ac7b6459b974c235a68463ca9b27857ac234586b986a97b5423c97c32458ab6973b5268ca494675acb832),
(0, [42, 656, 1296], .done 17 0x4c768b5392a7c935a486b28c59a63724b7c658a39b4296c3245ba874953cba827697254acb386758b3962ac49624c35ba87c6b7983a24596c53824ab7c45ab729683536a9b47c82b2a4c659378764a9c5283b86cba723945968b5c43a27),
(0, [42, 656, 1344], .done 17 0x963c74a2b585b673c9248a68a54372bc97456c823ab95a76823c49b768acb459235b6a249837c295b48c637a8457369cb2a2b8745c6a934b76a92538c9ac5b864237954b73a28c69a357c4b2865b42a368c79a24c9586b737b694a235c8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_33 : ∀ c ∈ keys t2_33, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_34 : List (Nat × List Nat × Tree) := [
(0, [168, 208, 304], .done 16 0x3cb4679528a8c769ba54326b8735a249c68745ab23c958b9c247a366498b25a3c76ca5739284b92a5b48367c6ba7548392c6c7a539482b7359864ca2b8273459ba6c246c5ba398772385b6a49c3642b89ca75a784c29b536),
(0, [168, 208, 560], .done 17 0xab48c5372968b475963a2c6452bc3879a2b9a74835c6756bc42a389253acb46789ca432685b79523697b84ac5ca764892b382397b45a6c7a243b968c5837495cba6236b97a48c258b9637245ca93a567cb84236472bc9a85c92473b685a),
(0, [168, 208, 776], .done 17 0xc43582967ab8ac2349b6758936bc4725a6ca7542938b42537a6cb98a6975c4283bab4983c72569b345268c7a75cb329a68435427b9c8a66c874395ab237b4c259a6836742a9cb85b95a7c36824793ba624c857b846ac592373829c5a46b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_34 : ∀ c ∈ keys t2_34, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_35 : List (Nat × List Nat × Tree) := [
(0, [168, 336, 560], .done 17 0x57349c6b2a8a7b654c2938ca69857b23463592ac87b47b364259ac857c3b92a486c5298ba4673293b7c48a6596425a83bc77c689243b5a6b7a839452c4539cba8276572b4639ac87362a5c984b8234596ab7c6c97254a38bab59c342876),
(0, [168, 560, 704], .done 17 0x2b947a865c37a86245b93c5c932a7468bc5297ba3684859b3ca47268ab5742c639c8b2a53647935492c8ab763527489abc67362a89c54bb68c9425a37a6b24c359878c746ab5392b925c7436a83648ba927c558b2c9346a79a5726cb384),
(0, [168, 560, 832], .done 18 0x3b2c746859acb635279a8464235b798ca4b89ac6275397345a2cb86b4638c9257a8ac62b349756b947a2538c824369a7b5c7b5432a98c679c62438ba575a863bc249825b936a47c3548729abc656b9a73c4284859cab2637726b9483a5ca384576b29c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_35 : ∀ c ∈ keys t2_35, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t2_36 : List (Nat × List Nat × Tree) := [
(0, [168, 560, 1312], .done 17 0x94c7b52863ac769b5a23846438b9c725a82b6593a74c3564b2a8c79ab896c7524383b597a4c62b83c64527a9759c248ab3635c8b92a476b6954823ac77532b486ca982c65a749b3b659ac2348748356c79ba247a9cb5263875423ba8c69),
(0, [168, 560, 1344], .done 19 0x84976c5b32aa3745cb869248763a9c5b27934ca62b58ab7984c62535b9a283647c362b4789ca57b82c9a46537236495a8bc7568c423ba969cb854372a738b4629a5cc92867a53b4a39756b284ca7b358c42963672ac4b89573a6c9b845284c5a72b693687495b3ca2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2_36 : ∀ c ∈ keys t2_36, Done 2 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def cuts2 : List (List Key) := [keys t2_0, keys t2_1, keys t2_2, keys t2_3, keys t2_4, keys t2_5, keys t2_6, keys t2_7, keys t2_8, keys t2_9, keys t2_10, keys t2_11, keys t2_12, keys t2_13, keys t2_14, keys t2_15, keys t2_16, keys t2_17, keys t2_18, keys t2_19, keys t2_20, keys t2_21, keys t2_22, keys t2_23, keys t2_24, keys t2_25, keys t2_26, keys t2_27, keys t2_28, keys t2_29, keys t2_30, keys t2_31, keys t2_32, keys t2_33, keys t2_34, keys t2_35, keys t2_36]

theorem cuts2_done : ∀ g ∈ cuts2, ∀ c ∈ g, Done 2 c.1 c.2 := by
  simp only [cuts2, List.forall_mem_cons]
  exact ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_6, p2_7, p2_8, p2_9, p2_10, p2_11, p2_12, p2_13, p2_14, p2_15, p2_16, p2_17, p2_18, p2_19, p2_20, p2_21, p2_22, p2_23, p2_24, p2_25, p2_26, p2_27, p2_28, p2_29, p2_30, p2_31, p2_32, p2_33, p2_34, p2_35, p2_36, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem complete2 : Done 2 3 [] := finish _ cuts2 cuts2_done _ _
  (.node 0x4008002008001008004020002010001010002004001004002060001020001002001180002004001004004004002008001008008008001002002002001008008008001001008008002004001004004004002060001020020020001002002002001010010010001001010010001002002002001004004004001001004004001002002002001000060060001001020020001001002002001001300000 [.node 0x4008008008008008004180010010010010004004004004060060180180180060180004004004004004004008008008008008008008008008008008008008008008004004004004004004060060000000000000010010010010010010010010010004004004004004004004004004000060060060000060000000000000000060000 [.node 0x4008008008008008004000010010010010004004004004000000301000301000004004004004004004008008008008008008008008008008008008004004004004004004000000301000301000010010010010010010004004004004004004301000301000301000301000 [.done 0 0, .done 0 1, .done 0 2, .done 1 0, .done 1 1, .done 1 2, .done 2 0, .done 2 1, .done 2 2, .done 3 0, .done 3 1, .done 3 2, .done 4 0], .node 0x4008003008003008004180003010003010003004003004003060003180003180003004003004004004003008003008008008003003008008003008003004003004004004003060003000000000003003010010003010003003004004003004003003000060003000 [.done 4 1, .done 4 2, .done 5 0, .done 5 1, .done 5 2], .node 0x4008008008008008004000010010010010004004004004060060303000060180004004004004004004008008008008008008008008008008008008004004004004004004060060303000303000010010010010010010004004004004004004060060000060303000 [.done 6 0, .done 6 1, .done 6 2, .done 7 0, .done 7 1, .done 7 2], .node 0x8008008008008008320320000000000000000320320320000000320180180180008008008008008008008008008008008008008008008008008008000320320320320320000000320320000000000000000000320000000000320000320320320025000000000021 [.done 8 0, .done 8 1, .done 8 2, .done 9 0, .done 9 1, .done 9 2, .done 10 0, .done 10 1, .done 10 2, .done 11 0, .done 11 1, .done 11 2, .done 12 0, .done 12 1, .done 12 2, .done 13 0, .done 13 1, .done 13 2, .done 14 0, .done 14 1, .done 14 2, .done 15 0, .done 15 1], .node 0x8008008008008008021021180180021180180021021021180180021180180180008008008008008008008008008008008008008008008008008008000021021021021021000000021021000000000000000070021010021000000000021021021004000083060 [.done 15 2, .done 16 0, .done 16 1, .done 16 2, .done 17 0, .done 17 1, .done 17 2, .done 18 0, .done 18 1, .done 18 2, .done 19 0, .done 19 1], .node 0x80080080080080083213210001f03211900001e43211846831e0180180180180008008008008008008008008008008008008008008008008008008000321321321321321000000321101000000000070000070010010321000321064321064004004000060 [.done 19 2, .done 20 0, .done 20 1, .done 20 2, .done 21 0, .done 21 1, .done 21 2, .done 22 0, .done 22 1, .done 22 2, .done 23 0], .node 0x8008008008008008180180180180180180180180180180180180180180008008008008008008008008008008008008008008008008008008000000000000000000000000000000000000070070010010010010000000064064004004004004000060060 [.done 23 1, .done 23 2, .done 24 0, .done 24 1, .done 24 2, .done 25 0, .done 25 1, .done 25 2, .done 26 0, .done 26 1, .done 26 2, .done 27 0, .done 27 1, .done 27 2, .done 28 0], .node 0x8008008008008008180180060060180180060060180180060180060180008008008008008008008008008008008008008008008008008008060060000000000000060000000000010010010010010010010010004004004004004004004004 [.done 28 1, .done 28 2, .done 29 0, .done 29 1, .done 29 2, .done 30 0, .done 30 1], .node 0x100010010010010010100010010010010060060180100060060180180180060180060060100100100100010010010010010008008008008008008008008008060060100100100 [], .node 0x40001001001001001040001001001001006006018018006006018018018006018006006040040040000c010010010010008008008008008008008008008008060060400400004 [], .node 0x18001001001001001018001001001018018018018018018018018018018000000000000000c00c010010010008008008008008008008008008008008000000000004004 [.done 30 2, .done 31 0, .done 31 1, .done 31 2, .done 32 0, .done 32 1, .done 32 2], .node 0x18001001001001001018001001001018018018018018018018018018018000006c00000c00c00c010010008008008008008008008008008008008008000064004004004 [.done 33 0, .done 33 1, .done 33 2]], .node 0x8008008008008008020020060060180180060020020020060020180060180008008008008008008008008008008008008008008008008008008008008008060020020020020020060020020020000060012012000010010010010010010000060006006020004004004004004004000002002 [.node 0x8008003008003008180180003060003180003060003180003180003008003008008008008008003003003008008008003003008008003060003000044044040040003003003000010010003003010010003003003000004004003003004004 [.done 34 0, .done 34 1, .done 34 2], .node 0x7008007008007008007020007060007180007007060020007180007007007007008008008008007007007008008008007007008008007007007007060020020020007007007000010010007007010010 [.done 35 0], .node 0x18001101101101101118018001101118018018018018018001118000000001108804c04c011011011011011011011011008008008008008008000080035035000020020011011011 [.done 35 1, .done 35 2, .done 36 0, .done 36 1], .node 0x180013013013013013180180013013060060180180060180013180013060013028028028013013013013008008008008008008008008008008060020020020020020 []]]) (by decide +kernel)

def t3_0 : List (Nat × List Nat × Tree) := [
(0, [42, 52], .done 30 0xc798653a24bb742593a6c88564b972a3c479b8532ac67c3a59846b227b365849ac362ab498c75947865a3cb2b7543a6928c9b687423a5c839b56a724c985c3b2467a9286c75b43ab56a2384c977c8349265abab9823c6574852c7694ba36458239acb7574a6329cb82b47c536a986ca4957283b5ab3487692c57b3a6429c885c23ab49767c36a5948b239b46c72a85627b3894a5c8c6932547ab86b293a7c4594c52a8637b),
(0, [42, 82], .done 31 0x2936584c7bab2a759c634828573ac469b79b83c62a542c735894ab697c5a283b469342c687a5bc9265a47b382c359a8b4762b5863794ac85a6b97c4233a829c7645bb7593ac86428236b97a45c859b36c724a2b49c6357a88abc79253646ba4328759c82a3957b46c6c4b7a9583294253cb786a3b5c498726a8463a7529bc835a694c7b28c593a7b4628295a3b764c847a36529bc9a8b2564c736589a7c3b243b94c57862a8a5923c4b76),
(0, [42, 84], .done 29 0x397c4856ba2689bc4257a34bc379a85267b649583ac2687325cba499324a8c756b5ba347c862937ba49c258638b467c5a92c6873a9524bacb679524387bc42685a93235c7486a9b8a39b264c75b85367c4a9248a9b563c279273c5684ba82693a54b7c26b8953a74c82a69534b7c3576cab24898ca6593274b8a2397c5b6482963a54b7c2c98b5a43766bc2a79583436c72b5948a945a6738cb2863a2cb4975)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_0 : ∀ c ∈ keys t3_0, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t3_1 : List (Nat × List Nat × Tree) := [
(0, [42, 140], .done 29 0x46c95ba27389cb57a648329467a8bc253275983bca648a3625bc7942c8b356a74975cb84692a38b63795a24c7cb862a59432c839465ba727c4958a6b346a23b9c8574582a9b7c638a6c3924b75c932b6a57485b427ac89638a362c94b75a46295837bc978ab64325c8c3a692457b589c4a2b736726348b59ac7c83b6a59423a7894c526ba48c976b2358b5a693274c975acb248367c964538ab28536c2b794a),
(0, [42, 146], .done 31 0xa5b7c298346c68a25b497336b4987c2a52b98736a54c275b48a9c63ba8954236c7283a597c6b4285b7a3649c39c745862ba278935cb4a6759c8a2b634254a739cb8672b63584a9c256ca9748b39386cb5a4728ca364b97529c8a52743b682bc94a67538b953624a7c7b4983a562c8b5924637ac869723ac4b5852c9ba73467b8a964235c859b24a37c68a95b73c4268c6a24b97538c3624957ab8c3ab4967528c956324a7b8a362c57b49),
(0, [42, 148], .done 31 0x73a6b82945cb4967a53c82395c46b827a796845cb23a79586a42c3b724538b69ac86a39524b7c962a4b735c8589b7a3c42628356ca974ba37825cb469b936875ac24c6b73824a593a9b46c27856a827b4395cc98523b4a76c879a4b23568c3a652479b8a69c54273b7c26b845a93396478cab52573c4ab2968257983cba4696c32a584b7836a5972bc487965423bca8a96752c4b37a5c32486b9925374c86ba52a3bc47689869bac24735)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_1 : ∀ c ∈ keys t3_1, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t3_2 : List (Nat × List Nat × Tree) := [
(0, [42, 176], .done 29 0x2bc6a597843584a39bc6274b52a8976c38c593a2764b5b7a2c369848579acb324648763ac9b52963c8b245a79a625c783b4c5b73692a84c5a378b92648c96a35427b8ca793b45624b35a96827c574a36bc92846cba2389752683b7549ac58a3b6429c724c5639b87a98625b34c7a2c89634ab5782a695b734c9486c753a2b9a5283cb6749a5c8326b749642a3c85b75734b6ac928b73a6c824597239548b6ac),
(0, [42, 208], .done 32 0xa5b69238c742395c68ba743b65a98c724a32b95c7486926534ab78c624795ab3c872856ab493c8236a9b754c7c8b263945a2695ab3784c96b42a538c75cb93a6847232596cb4a87278b945c63a8c6a39b7542c3475a89b6239b25a4786c683bca742598a57634b2c9b97836c25a497b8c2345a6375ca9b2486836a95c4b7279b2c8a6435658cab937249786c52a34b97c52a384b65893b4ac6277c3695ab4828b5a693274c5a78493c62b4b2738a596c),
(0, [42, 642], .done 31 0x98256c73ab4cb35a74926845ca786293bb7236c89a542c634a987b528b6c453a792876453b9ac354b7c62a89cab724863592a8c365b7492459a6c83b726479a835cbc379a58b264ba67c49832556ac3b284798394a725b6c83b79a2c564782c49365ab85c2a3b4976c24935a67b8859b23a4c7686bc23a4975b953a2674c8259a476b83c2ba936c4578a3246b978c58c54b76a3928cb92567a433b2798c546ac9b43582a6797c25a4b386)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_2 : ∀ c ∈ keys t3_2, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t3_3 : List (Nat × List Nat × Tree) := [
(0, [42, 644], .done 32 0x82b6a53794c2b739ca4658b572c6a384978c54329a6b2694387b5ac7394cba5826c5978b26a34978ab453c263bc7524968a36ac9b7248586b7ac93245b6845c379a28659b73c42a6b9a472583cc97a2b356488c675924a3b927a35684bc8a37b96c425c97a3b6524882a936b457c7c269483a5b8a24957b6c3839ba26754cb384c75269a8c6597a432b7c9524386ba293bc86754a964ac23b5877bc924a5638b7a8342569c8c9765a432b972486cb53a),
(0, [42, 648], .done 29 0x253ac68b749296783bc4a5b73859ac42685b9a76342c2a5c968b43735487bca296c387b649a5274389ab26c57c4893b65a2b7694c53a2863ab59c8274527a49b836c85cb2a73946c8623ba57499752a38bc4684b793562cab2c75a64938726a5b8439c763824a5c9b972ac4583b6275b6839ca497c54a3b286b67ac3284953564c798b2a6359478cab2567ca49b23897c4528ba36826a9354b7c869524bc73a),
(0, [42, 656], .done 29 0x4b78259a36c695374ab2c87b42a86935c2843c9657ab8356942ab7ca3c8674529b567a9b24c38968a5c24b37b5842c637a98732cb659a45ca793684b23a27495c86b2b75a436c9896c54a3b287a63b8592c47c87ba62435946389a72bc58263a5479cb964283cb5a7586342ac9b754b389ac627584236ab9c7974ac5238b68b6a592437c8ca56934b7283a2b96754c2c48a7639b597c5a24b38682a359b764c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_3 : ∀ c ∈ keys t3_3, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t3_4 : List (Nat × List Nat × Tree) := [
(0, [168, 208], .done 33 0x86b23c4795a5b72a98346c3c4569b728a4b53729a6c86cb4573289a9568237c4ba574269ca3b89c378b564a278a62439c5b9b25c4876a395bc8a74263a8396452cb798c52a734b672384ab659c35672cab89469ba32574c87ca8b694352438c5a9267ba6b84c9253768ab3275c49a653c42b9876c7a942538b2537bc94a86582439acb6779c3b6482a56c7a539284b7236594b8ac25749a6c8b3359b64c782a7569ba83c2489cb243675a72638b94a5cb84635a72c9),
(0, [168, 336], .done 31 0xcba529476838c753a6b942a45372c68b9645283a7bc97c986542ba3a84b32765c9546a7389c2ba9387bc45267c548639b2a736b428a95c58c9a4723b67b95284a6c335827a4c9b67648c59a32b3a8672c49b55ba6c389724b87a26c35497c2683495ab582c34ab6977c635b498a2c935b87a4267c63b5a8942247963c85ba39c764a25b87c63a8b59426ca7829453b546a3c2798ba683c459b27934ab856c727ba9486c25372368a5b49c),
(0, [168, 560], .done 31 0xa9874c63b258534cb726a996a5328bc4784a69725cb37c48b52a6939267b58ca433b479a825c6758a63c9b2435c29b478a69623b8c54a77b59a8c2643a3b9c87264552487639abc86bc249573a579c623ab486cb7352948a89bc756324a57ac34b6928582bac394673742c5a8b9673246b598ac6c83a75249b8ca7246395ba7324c859b694738652bca5ca693b4872586ac9b3427a749b3526c8c8435a26b79354b98ca7264527cb398a6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_4 : ∀ c ∈ keys t3_4, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def t3_5 : List (Nat × List Nat × Tree) := [
(0, [168, 592], .done 29 0x7c3a548b96262b47a958c3a3679542c8b3a26cb87495482ca95b6375cb6872493a2647b938ac589652c4b37a5c36879a24b57c3249b6a836892b4c7a5365ac29b847925b64873ac63587b9a4c22673a9bc54886c37a249b573a98254c6ba7893c452b67b465a289c3753cb6a98247c5a86b4923359c28b4a76a6384c952b76ca8739452bb9643a75c2835472c9b8a6b4637a82c597c845a6b2937c638b495a2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p3_5 : ∀ c ∈ keys t3_5, Done 3 c.1 c.2 := batch_spec _ _ (by decide +kernel)

def cuts3 : List (List Key) := [keys t3_0, keys t3_1, keys t3_2, keys t3_3, keys t3_4, keys t3_5]

theorem cuts3_done : ∀ g ∈ cuts3, ∀ c ∈ g, Done 3 c.1 c.2 := by
  simp only [cuts3, List.forall_mem_cons]
  exact ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem complete3 : Done 3 2 [] := finish _ cuts3 cuts3_done _ _
  (.node 0x4008002008001008004020002010001010002004001004002060001020001002001180002004001004004004002008001008008008001002002002001008008008001001008008002004001004004004002060001020020020001002002002001010010010001001010010001002002002001004004004001001004004001002002002001000060060001001020020001001002002001001300000 [.node 0x4008008008008008004180010010010010004004004004060060180180180060180004004004004004004008008008008008008008008008008008008008008008004004004004004004060060000000000000010010010010010010010010010004004004004004004004004004000060060060000060000000000000000060000 [.done 0 0, .done 0 1, .done 0 2, .done 1 0, .done 1 1, .done 1 2, .done 2 0, .done 2 1, .done 2 2, .done 3 0, .done 3 1, .done 3 2], .node 0x8008008008008008020020060060180180060020020020060020180060180008008008008008008008008008008008008008008008008008008008008008060020020020020020060020020020000060012012000010010010010010010000060006006020004004004004004004000002002 [.done 4 0, .done 4 1, .done 4 2, .done 5 0]]) (by decide +kernel)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.split_mixed
  (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.close_three StarPairSearch.complete1) (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.close_four StarPairSearch.complete2)
  (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.close_five StarPairSearch.complete3)
