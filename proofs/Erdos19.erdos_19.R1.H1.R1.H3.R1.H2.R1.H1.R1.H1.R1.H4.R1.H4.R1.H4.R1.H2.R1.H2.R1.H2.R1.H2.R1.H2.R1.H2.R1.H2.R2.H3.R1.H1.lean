import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-! Seven further blocks avoid the center of the star. For every canonical list of three of them, a few labelings of the points by residues modulo 13 color all possible sets of four more blocks: a pair of points gets the sum of its labels, and each large block takes a color whose pairs at its points are already covered. The checker computes the colors itself, so only the labelings and the symmetry indices of rejected prefixes are stored. -/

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

/- Connection with the pruned enumeration of the preceding reductions. -/

namespace StarPairSearch

open E19OutsideBoundedTree (branch_form_goal cover_form_goal from_cover_form_goal)

def start : List Nat := [2090,7,25,97,385,1537]

def lows : List Nat := [52, 76, 82, 84, 140, 146, 148, 164, 176, 194, 196, 200, 208, 268, 274, 276, 292, 304, 322, 324, 328, 336, 524, 530, 532, 548, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1036, 1042, 1044, 1060, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2068, 2116, 2128, 2180, 2192, 2240, 2308, 2320, 2368, 2564, 2576, 2624, 2688, 2816, 3076, 3088, 3136, 3200, 3328, 4108, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4228, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168]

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

theorem start_small : ∀ m ∈ start, m < 8192 := by decide +kernel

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


theorem grow_pool (test : List Nat → Bool)
    (g : Nat → List Nat → List Nat → List (List Nat)) {n : Nat} {i G l₀ : List Nat}
    (hG : G ∈ g n i (i.foldl next l₀)) (hl : l₀ = lows) (h0 : ∀ i p, g 0 i p = [i])
    (hs : ∀ n i p, g (n+1) i p = p.flatMap fun x =>
      if test (i ++ [x]) then g n (i ++ [x]) (p.filter fun k => Nat.blt x k && compatible x k)
      else []) :
    ∃ l, G = i ++ l ∧ l.length = n ∧ l.Sublist (i.foldl next lows) ∧
      l.Pairwise fun a b => compat a b = true := by
  subst hl
  exact grow_transfer test g h0 hs n i _ G (lows_sorted.sublist (remaining_sub i lows)) hG

/-- Every completion of `xs` by `n` further blocks is good, if `xs` is a canonical prefix. -/
def Done (n : Nat) (xs : List Nat) : Prop := Classical.choose (branch_form_goal 1 n xs)

/-- All sets of `k+1` further blocks are colored by the stored labelings. -/
def leaf (k : Nat) (xs : List Nat) (n p : Nat) : Bool :=
  pick (every (fun a => Nat.blt a 8192) xs)
    (forceList (xs.foldl nextFast lows) fun hs => acceptMany k (start ++ xs) hs n p) false

theorem leaf_spec (k : Nat) (xs : List Nat) (n p : Nat) (h : leaf k xs n p = true) :
    Done (k+1) xs := by
  refine (Classical.choose_spec (branch_form_goal 1 (k+1) xs)).mpr ?_
  intro _ G hG _
  have hf : nextFast = next := funext fun p => funext fun m => nextFast_eq p m
  rw [leaf, pick_eq, forceList_eq, hf] at h
  split_ifs at h with hsm
  obtain ⟨l, hGl, hl, hsub, hc⟩ := grow_pool _ _ hG (by decide +kernel) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
  obtain ⟨q, cs, hcol⟩ := acceptMany_spec _ _ _ _ _ h l hl hsub hc
  rw [List.append_assoc, ← hGl] at hcol
  have hsmall : ∀ m ∈ G, m < 8192 := by
    intro m hm
    rw [hGl] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact small_of hsm m hm
    · exact lows_small _ ((remaining_sub xs lows).subset (hsub.subset hm))
  obtain ⟨f, g, c, h1, h2, h3⟩ := packed_good q G cs hsmall hcol
  have k2 : ∀ s, s = start → (colorRows (s ++ G) c).Pairwise agree := by rintro _ rfl; exact h2
  have k3 : ∀ s, s = start → (colorRows (s ++ G) c).all (available (s ++ G) f g) = true := by
    rintro _ rfl; exact h3
  refine Or.inr ⟨f, g, c, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩, ?_⟩
  · exact decide_eq_true (k2 _ (by decide +kernel))
  · exact available_transfer _ (fun _ => rfl) (fun _ _ _ => rfl) (k3 _ (by decide +kernel))

/-- Check several extensions of `xs` by one block, each with its labelings. -/
def batch (k : Nat) (xs : List Nat) (l : List (Nat × Nat × Nat)) : Bool :=
  List.rec true (fun c _ ih => pick (leaf k (xs ++ [c.1]) c.2.1 c.2.2) ih false) l

theorem batch_spec (k : Nat) (xs : List Nat) (l : List (Nat × Nat × Nat))
    (h : batch k xs l = true) : ∀ m ∈ l.map Prod.fst, Done (k+1) (xs ++ [m]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change pick (leaf k (xs ++ [a.1]) a.2.1 a.2.2) (batch k xs l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact leaf_spec k _ _ _ h1
    · exact ih h m hm

theorem cover_of (n : Nat) (xs masks : List Nat) (h : ∀ m ∈ masks, Done n (xs ++ [m])) :
    Classical.choose (cover_form_goal 1 n xs masks) :=
  (Classical.choose_spec (cover_form_goal 1 n xs masks)).mpr fun m hm ht =>
    (Classical.choose_spec (branch_form_goal 1 n (xs ++ [m]))).mp (h m hm) ht

end StarPairSearch

namespace StarPairSearch

open E19OutsideBoundedTree (cover_form_goal from_cover_form_goal)

def d76_0 : List (Nat × Nat × Nat) := [
(82, 47, 0xa54297b83c6765c2b384a947b93ca2586c964b32578a7524c398a6b4cb32756a89896b3a4c275b6327a48c598695c4273bab72a49583c65463bc7a2897c5a9263b48bc7a23485698ba7592c46365b48239c7ab8495a372c6a7385c9642b35c2478a96b5267bac3984a75c834296bb72384596ca6b492583a7cbc5294867a3a2569873bc445c7b3862a94732abc698576c395ba428284ac67b3954c8a6352b9782a3c6b49577295bca384637bc625a9487c498325ba6b8a5942c37693a768cb524642cb93a5789268a34cb755742c93a86ba97863254cba738c54296b46a5b92c3789483a5627cb7a98cb36452c542a768b3929b7846a35c38c64a527b98c9536ab247)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_0 : ∀ m ∈ d76_0.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d76_1 : List (Nat × Nat × Nat) := [
(146, 44, 0x4bc7963a82593785a2c6b463ab489c725236cb74589a69a5b738c24b687a35249cc72ba548963b3986ca24758b67a52c49374952bca3862785a9cb6345748b2a96c3b295c86473aba786352c49235947c68ab5b69ca23478875ca36942b76ba592c8435c42637ab9823958b6a47c7c49b82a635a6c58723b9482b6a35c7497a98b2c645339bc26758a453ca784b2699785b4ac3622c7a493568b9a326b7458c9467cba28356382b4957acc78b495a632b7c362948a5b53869ca72489a7cb24653a726b5389c43759b4c286a2a489537cb6a3785c2694b47ba3659c82ba598c236744b3a782c5968963a42b75c865732ac4b9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_1 : ∀ m ∈ d76_1.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d76_2 : List (Nat × Nat × Nat) := [
(208, 42, 0x46583c9ba722783c54a9b65a743b89c264a972c3865b23a4c5876b9ba6985c32747328965acb43bc759864a2a76cb5834929a652c7384bb82c673495a936c4a578b23a24b5689c78ca463927b5a259678c34b3586b49ac27985c346ba27b42c7386a9572b39548c6a47ba326c985924a8376b5c9a652b3847c368a4c57b295b783649ac2742c8365b9a7295b3684ca826795b34cab3286a759c446a8b92735c826357bc94a67ab23458c9b625493c7a827b6945ac38c2b3487a5967b3a42c6598c7b3958a46252ca4b38697826ab7349c5972ba5364c8976b24ca538b64a523c978965a483c7b2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_2 : ∀ m ∈ d76_2.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d76_3 : List (Nat × Nat × Nat) := [
(642, 43, 0xba762594c38397685cb42a6749bc532a8c763248b95abc437862a59b428a76935c48593c27a6b286c739ab544873b5c269a96845abc2732c578b93a642c48a657b93b8c2546973a2546837ac9b4b65ca79328c7249b536a82965a487cb3cab236875498952736ca4b74a693b8c252ca648573b97a9c8345b62892467b53acb9856a32c745629c487ab3a96738cb2543795b248c6aac24357b698965a84bc273a495672c38bb79c236854ac5372b8a96487a563c2b94ab48673c592c7b2a548369c7a84b369522b63a759c489cb5234786ab75394c8a62973864a2bc565b924ac8379c5a8b74623a284b9637c5),
(644, 40, 0x7c4b9532a863b6c7a249856c32ba4597874cb8396a25c749238b65a4b8a762c593c3b926475a8a2b69584c373cb459a872652a7c468b93b56c239a784483267a59bc37485ab9c2682596ab374c692a35bc47897c3b25a6849724b68ca3562a3b79485c26a78453c9bb648a3275c994bc25386a7926a3b7c584c24963857aba95b837624cb26378594acb76a32849c57c953a826b4354876b2c9a9238764bac563bc872495a2789cb6a534b9a387c256489cb36752a437c2598b4a69a87536c24b5c8736ab4929ab3254c68784b6a37c29539cba768254846597a3bc2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_3 : ∀ m ∈ d76_3.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d76_4 : List (Nat × Nat × Nat) := [
(648, 44, 0x7294b5c3a68ba9548763c2695874c23ab46b3ac52879a6c82b9473546ab85273c9364a75b298c72953bac846b7598a32c6479a5842b6c37bc46385a2984a7b2693c56a2b8c9435767b438a259c9b523c4867a276b95ca834574c9a3628bc3478a9b2563876ac4925b2983c675ba4728a956cb433c59b4a2768c85294b6a372c65a4893b7235cab74869825736bca9446832a59bc78ab9763c524b7483ac69257a4bc3859623b2459ca87652b674c3a898cb925647a34783a95cb62b2a78c53946c4a3b98562747389bc2a656278b354ac9c92637ba45897a5683cb246bc8a3279457a3b48c69525a46cb789328c9537426ab),
(656, 39, 0x425bc96a7838a6579c2b43364a98b5c7296c358a4b279435a86b27ca54c276839b6b94ac37852c7956b2384a38457bc2a966c7a85492b36a982c5743bc8a49b572365c97a46b3288295a6b47c3cb732698a45b73a4859c629547ab6c2838ac73b45962c56a83972b4b35c689a42725cb984367a4a398576c2b82a3b65c749bc584a972638c9547ab3263b2694c78a589b76a35c24ca98345b2675649ba38c274b873a6c295728659bc34a4bca92537687c964a825b3b25893a6c745c879b6342a7a2c598436b97cb486352ab9865374c2a843276a5cb9),
(2128, 21, 0x8ac6b29543762b78539c4a9c4785b2a36c8a3425796b9ba286574c3a54cb293768ca74b362598a9437c8256b3267bac8459948b67c253acb948a5627363c89572a4bb34926ca78556a49b28c7358ca42b3967753c6892a4b9a5c86b3472895a764c2b3abc6487259335c762b984a56b94ac7283)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_4 : ∀ m ∈ d76_4.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d76_5 : List (Nat × Nat × Nat) := [
(2180, 22, 0x342b685a9c7a8c39462b757a8529c36b48423a9c5b67c96832a5b743b46892ac57845769b2a3c8bc52a769349b683572ac4742c3869a5b975b248ac36ca236b85794294c65873abbc7a49382659467cb83a257538cb4269ab76249a8c537536ba9482ccab93524678a28934bc675b968a3c25479ba386725c4),
(2192, 20, 0xa7b3926c8542795a684cb349653ab78c2859b6a73c4265798cb4a239342c8675abb94385276ca726c5849ba3279c5438ab6bc43586972a9724b6c35a8b6c45a92378846a5972bc386a3cb925747c63582ba94c463792b85aa267b35948c56a4b928c73b64927583aca69758b324c),
(2688, 17, 0x59b2864a37c7a3695c248b52b8ca63497927658a3c4b94786c53ba2a3578c2b9642b4c36a5978cb26795834aca389567b42bc42a378965bc9643a5872c38694b2a75872c65439aba57c346b98287b6935a2c44753c6a2b894275bc39a86),
(4114, 6, 0x95427a3cb865c864b7a92358ca4b639726452b738c9a647b2538c9abca47856932),
(4176, 5, 0x4b5763ca82942ac3958b76965a3487bc2b654c29a87346c93ab2875),
(4226, 3, 0xa294b63c8755742b368a9c4c59a8273b6),
(4228, 2, 0x3c94786b2a5649b78c235a),
(4232, 3, 0x76532c89ba469ab85c7342698a74352bc),
(4240, 2, 0x7a38694b52c8a2436c75b9),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p76_5 : ∀ m ∈ d76_5.map Prod.fst, Done 4 ([52, 76] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c76 : Done 5 ([52] ++ [76]) := from_cover_form_goal 1 4 [52, 76] (d76_0.map Prod.fst ++ d76_1.map Prod.fst ++ d76_2.map Prod.fst ++ d76_3.map Prod.fst ++ d76_4.map Prod.fst ++ d76_5.map Prod.fst)
  [0, 0, 8, 0, 1, 1, 1, 4, 4, 4, 0, 0, 0, 0, 8, 8, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 8, 1, 1, 1, 4, 4, 4, 0, 1, 2, 2, 2, 2, 1, 0, 8, 0, 0, 0, 0, 0, 8, 8, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 8, 0, 1, 4, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨p76_0, p76_1⟩, p76_2⟩, p76_3⟩, p76_4⟩, p76_5⟩))

def d140_0 : List (Nat × Nat × Nat) := [
(146, 52, 0x67985b3ac422a8b5974c6389b26ca5374c76823945babc5a8732649a76924b53c8423b79c856a6b49ca53872a2679834cb565834927cab36985ab472c63bc25984a79786b25ac4346ca3928b57723bc6985a42c94537ab68c6954b7a8232c56a4893b76c9587234ba6547829ab3cb795c2a64832685a7c4b9396c42758a3b8b9562a743c583ac4b96279c8b26735a4234895b6a7c937a826c54b4825b7693ca9a837bc6452cb26739458a4983a5c267bb4256c98a738b632ca5479cb327a6894568c4b7a2593c358a7264b942c7ab59386b74853ac269c536982ab74a9483765cb2485ab263c7989cb346a2578695ac7324b9253c7a648b638795ac42b79bca68524337c54b92a689256a78cb3439bc274a85687b653a42c95ca786924b3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_0 : ∀ m ∈ d140_0.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_1 : List (Nat × Nat × Nat) := [
(194, 48, 0xa25c7869b3452b8743ac693abc9867452c436a8927b582bc63795a46384bca729597568a34bc28c673b594a27958bc3624a947632c8ab58769b45a23c83c254a976bc468a735b293b27a6c548975ca4b392868b36597a4c26cb4983725a457cb32a8695978bc2463a324a985bc764a83cb267596ab3982547c9a3542876bc865a7bc32947469cb83a25bc685a923742683cb754a9c582763a49bba48596723cb95a3c7648297bc3526a489435bc67a82a58763cb294ab6c482735975c938b24a665a783249cb37cb62849a5b92856c347a69cb348275a2bc68a593748c69b752a34648ca32b95754769832bacba32845967cc9b432856a7985a42b673cc82459b7a639785bc3462a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_1 : ∀ m ∈ d140_1.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_2 : List (Nat × Nat × Nat) := [
(208, 44, 0x65984c723ba485a37b296c37b459a8c26684a2b7c953b9583c7642a593a842cb67573cb986a42a53cb96428745b98367ac292b53864ac75736ab294c85c7a9b628342b84a759c6386c493a72b59436a5c72b89286735a4bc4b8a53769c2473b29a568c7a592bc4863b286a7345c9473b58c6a2976bc38954a2573ca69824b92c58674a3b7924c3b65a872598a634cbc524768b3a99c76832a5b464ab583c7928736b2a95c4ba59428c763628acb9574398a45cb36727359bc86a4229c67384b5a54ba67c3892ba24593c687b6a54832c79b3597c8a624a783c65942b392c7a6845b32c68a7b4592759b8c463a429c58b736a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_2 : ∀ m ∈ d140_2.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_3 : List (Nat × Nat × Nat) := [
(274, 47, 0x7b58364c29a324965ac87b7c38946a5b2ba43579c68263594827bac3a9568b427c7a42b3c5968475938ab26c42ba7c59683c7954286a3ba2839654bc787692ba3c45276b8c95a43453682b97ac47a96bc8325c26589a743ba267b89354cbc347856a929b463a87c2556ac4832b974683a52cb7923496ba7c58c683974b5a28c36ab24579b867253c4a9c7b35a489266c74b95328aa783426c59b26b37ac8459637859ac42bca9564b7832ba24639578c8367bca59248263547a9cb657a2c8349b97562c843abb9385c7a64272ab6359c84ac837b546297a3894b6c528c36a74b5299758c26ba438c63ab24579a9345b6782c739ca4586b2528b49a7c369c83b467a52)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_3 : ∀ m ∈ d140_3.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_4 : List (Nat × Nat × Nat) := [
(322, 43, 0x4ca632b95875342c8ba67957bc934286a7c38b26a59445b26a7c39896783254acb7b38ac5649265ab879234ca6483c2795b3ac584267b937ab956c428c82b93a47652345b6a98c7c3429ba6785a25b697c348b976352c84a4c3b2978a65975832bca648756a394bc242cb586a397b58436a72c997bc26345a8a6c3957b482c28b9567a34bca57389642ab87352496c97a5c842b638c597a632b4b75824c36a9652bc849a734ac392b5768b2598c76a43976b2c4358aac863924b575b69a2748c3a583976b2c4529c8b74a36a9b34c287563572bc9a4682ca437b6958c7946a3b8524796a853cb2a2839576b4c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_4 : ∀ m ∈ d140_4.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_5 : List (Nat × Nat × Nat) := [
(324, 43, 0xbc86a34279543b2a7568c9638a749bc2534952b76a8ca279c65483b6c4ab9873259587ba62c43b54a26378c94258a6b73c97a4b89c63523c762b45a89a7b5c632489b2a786349c57c9583a462b9276a5b483c4ba795c2863b9a36482c572a83495b67c27a9386c4b5237c59468ba572b834ca968263b75ca49465a9387bc242c9835a7b6c69482ab3577896bc435a22c49b583a767259cb64a38925c834a7b69b5ac7326485649a2c8b3734c682a79b525c489b37a6978a23b65c49c845a3b7627256c9a384b9c8342765ba38596b74ca2b84a53c297656a4cb389724b8a356c27962ab738594c82b5a9647c3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_5 : ∀ m ∈ d140_5.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_6 : List (Nat × Nat × Nat) := [
(328, 43, 0x3ba7568c942827bc593a46a64c93572b885347b69c2a2b4c7a3659865c4b7a2839c83b9542a76a7935862bc4bc2536479a8c28b9537a64b5873924a6cb8946a572c37c95b286a34c79b32586a489673b4a25c264987a5cb39b5a436872c25849b63ac749c37b6a528573bc9a6482c932b8465a78c5b6237a9493856ac274bb73258ac6496794bc8a532c7856a34b299a87234c6b529c87365ba429c435b678a7b958642ca37a9685bc432928637cb54aa63b842759c9758b6c42a3ab6745892c3795a62bc8435786cba3294a25983746cb64c2a98b35772593cb6a485c4a738b629428a935b67c6c9b328547a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_6 : ∀ m ∈ d140_6.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_7 : List (Nat × Nat × Nat) := [
(336, 40, 0xcab86943275c8b93a6547248bc763259ab563a7849c2ac387652b4978b5692c4a33946cba82577869234cb5a8a36b49572c48736a952bc26a437b895cc75a983624b37b2458c96a723a894b6c59bc623a754859a3bc62487573ca6b29842b84539c76ab32a67459c876c29543ba832ba957c84682b539a47c66c78253b49a43b9c2687a526547938bca728b596c43a7395bc684a2825b39a47c6387b9c6a542275b4986ac35783a2c9b645a7c6298b34ac264b895738a634bc572946a87c935b2875b4a9c2632b6c4937a58379ca5642b8c472a95386b7b95a86c432)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_7 : ∀ m ∈ d140_7.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_8 : List (Nat × Nat × Nat) := [
(530, 46, 0x37ba24685c957862c9ba4338c57294a6b83b24a657c9cab73482596c4a5837926b74c25a368b9796328ba45c6b847a239c5b94a3265c8727a3c694b85cb24a57698375b89324ac66c2398a5b478732a5c4b966c47238a5b9acb32478965ba6c8954327ca7b94823655a8cb9246374c87b6a29538236abc47596273ab584c9a3982467c5b3c4a279b568569b2ac843757ab483c962a657382cb496b542389a7c2b5ca3946878a7bc496352b859763c2a489cb247a65379c523864abb98c326574a89a4326b75c92658ba37c48ac2596743bb9a28635c4737c5289b64ac8742563ba99238ab5476c98325acb674b9a54367c289752cb4a36876a2943b5c8),
(578, 44, 0xa7bc345968296b325c8a479a32c57b6847abc4539862b43986527ca9a527834c6bb952a386c4737ab4895c62a7c42b56983b2678c94a538394567a2bcac63498b5279b87254a63c8ca795632b467293bc45a8893a56b724c35cb269478a85c23a67b946428c3ab97597b26c3a5488c365ba9427b9a3874256cb68a947c2532563b9a78c46b3295c874ab967328ca45ab67328549c72cb953648a8c956a732b4c76b5942a83c279a45386b9753bc2468ab76a23849c59746cab83256c5a89732b467243859cba758326c4a9bc7a54926b83627ab95384c876a95bc243a957c4b386259acb6843278769bc543a23c56a79b428)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_8 : ∀ m ∈ d140_8.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_9 : List (Nat × Nat × Nat) := [
(580, 42, 0x8c596a7234b46523ab7c896ba279385c426a457c389b78963a452cb7c6485b392a297683c54ab87b59246ac39c85b4a63725736482ac9b8c637b24a95584b9c3672abc6327985a4a25794c3b68a84259b6c37bc84527963a3576bc2489a87a5b62c943b6a5849237c35ca67b4289ba23678495c267a54c389b7ba32c65948826a957cb434579ac2b386b7685a423c94736b9c258a5c7a64893b27536bc2489a86cb23759a4c465b98a27352b94863a7c2495c7386abc4638a72b5972a6b39584c2473c65a98b82b6a5349c7c9b4a865372bc85392746a39c86b2a75447b2593c86a84a523bc967),
(584, 43, 0x82cb67439a52584bca9376bc865a4293747a958b62c382635ba49c762b34c8759ac27a439586b46bca5328972c59a384b67476c35a9b8272c683459ba927683c5ab497b432685ac69b35a4c872628379cba458a926bc7435ca7924b3856a4c629853b7b7495328ac65c7ab8629434c8b753269a4a23bc958675a9c64b3782743b59ca6824395cab68276a3c9524b7839b78625c4ab78345a26c9ca6985b4273397862bac453846ac7b95272cb943586a8c735a429b632b7a5c846996345abc27834c678a925ba7b286394c538c74b6a529b78a956c4236a3295c784b732695bc84a5ba368492c7893a75bc246)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_9 : ∀ m ∈ d140_9.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_10 : List (Nat × Nat × Nat) := [
(592, 39, 0x372b9658c4aa679c5824b3b732a468c5923a479c658bbc8623475a94c9a857b62383769bc254a7b592ca643872596a834cb7cb2386954ac57ab983642b97a8653c247c269483b5ab63c952478a6c593b7a42859a3c8b46277c9524b638a28a35c947b62ca74968b5389753264bca9724865ac3b73a52649c8b928bc6534a72ac4739685b9c5a7b864233a2c9654b87ca4953b62787c83a564b293495bc2876ac732a69b548c549a2b3768a748b35c96272a695b43c829c43b78a565c243689ab78c47369b5a2ca689534b72574b3a92c68cb632578a49),
(642, 46, 0x54396abc82752498c36ab7a784bc96235c549b6827a323ba5c69478725986bc34a9b5a8634c2779265a83cb4c387a5469b2895b7a2436cc86b547293ac7496a835b23b5a74892c62657cb8349a3985b46ac27653427ca98bbc542387a967a694583cb297a3b486c259c8325674bab542896ca73c34278b659a827394ca56b23547acb986c9a7245b8369a423bc6857c7425ab83699bc785a6432bc25794836a42a395c68b74738cb96a526784952cb3a647b3a8925c28497a3bc6592c6584a7b3a4279635c8b59ba346872c4863ac795b24753b8c692aa26378459bcbc59783a642c968b435a72b4325978ca647b8c356a29a98c6b573249c25b38647a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_10 : ∀ m ∈ d140_10.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_11 : List (Nat × Nat × Nat) := [
(656, 41, 0x84325abc967a3598742bc648a365c2b979cb87356a426ba73c54298c4b932768a5978562c4ab34b235ac8697b478c236a595248cb9736aa9842b3765c3586cb492a7c89b425a637b64ac35297856c24a98b3724b395c68a7823a5bc6479b79684ac253c4826a95b733a249bc57688b6ca597243a9674285bc347593bc286acb26745983aa758962c3b44ba278369c5239b6c4a578465a3b92c789724a5bc3869ab685c74236abc958743272598c64a3b4867acb9523acb987645234758ab3692c425b98c736a8463a5b92c75784a6bc92356387a249cbb3587c96a4275689bc234a),
(672, 45, 0x9c8b76543a227634a58bc9832a9567c4ba5c4672839b82569ca473b9384a652bc77a982456b3cc73a95246b8b75a483c69284c6b7a532952bc3a69487b6a8347c529ca45283976b96ac3b458729a865b2473c89ab657c2438436ba592c728c635a794b98a634c7b2534c678a9b52cb7a3624589976582c4ba3624c83ab57996a48c5327b9c83a5724b6564c2798b3a643c92ab58773a59cb6842a65987b23c472a6b3845c98b6a74925c37b62c38459a475a29c638b6c957a834b27b589ca64324839a5c2b76b2a7568c349574a36b892ca2763b4c98547389bc2a6589762a35cb4a853b942c767a829436c5bc5872b6934a829764cb53a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_11 : ∀ m ∈ d140_11.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_12 : List (Nat × Nat × Nat) := [
(704, 39, 0x789c32a564bab28c695374a7b4628953c7a59c3b824627cb683a9455c3b8942a76825c3ba69747536ca8924b47b8a532c694526b9a3c7886a72954c3b346c29ab85729cb583a76493678b52ac4573ac9b84627c8b5a936242c9468a537b8475b632a9c2638cb7954a8b596c2437ab896542a7c3463b5ac2987397c5ab4286b754a6893c24b8a76395c2578326ac94b5c243a7b896b943876ac524b935a67c283b7a26485c95c374289ab6a6b97543c82a748c93652b78c495ab236cab283967459c745a6832bb295a468c73bc876a345298c73954b62a),
(770, 39, 0x94b87265a3c7943a6b85c27348b2a95c6bc769a5348254acb236897486753a9cb23cba784659296387ab452c79cb38542a6b934a587c2682cb97a63458abc627954326859473cbaa9c345b276898674b2c35aba435869c722c4a3657b988652c4739ba84637ab95c235cb97264a827659ab84c38263ab795c45c9b378624ac79ab2863544928673ab5c7c9324a5b68b73ac95248643b9562a87c592b367ac48254ca3b6987c392a54b687a5b3248769c5784ab9632c2b3694c85a73a6b84725c9964c2573ba8865ab27493c362ab4c587927b6c3548a9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_12 : ∀ m ∈ d140_12.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_13 : List (Nat × Nat × Nat) := [
(772, 37, 0x397ca54682b9573b642ca88237946cab58c9b6532a479b342c685a725b8a347c96c8a4b259367ca96423b5788c69b7a342585bc396274a927c56a483b57ba483c692a756b289c34b78436592ca75463b9ac2892b5a47c6834758ac3692b723648c59bac5b9a3824764c6a2b83957ac4283695b735c7b92864aa87954b3c6272cb8a95643296c54873ab5248b9c7a6379cb428a3568c6b97a35247295ba648c39786425ab3c7c836a5924b8376c9b4a5282695abc7433872cb6549a5c86279b43a2367a895cb4b7a2384c695),
(776, 40, 0xc5b2864937a4c689b2357a8976c235b4a57cba64293828bc435796ab65a782493c3984c27b5a652ab97846c3b732864ca958c6b95237a4a3492c7b8658367ab9524ca8596cb7423365a7849b2c7a92b835c6482a3c657b942a7b369c4855ac39264b8759ac4b37682b9256a843c758496ac3b278627bc4a9535738ac42b699a56c7b3482a983b467c52652b7a8349ca592483c6b77b95a62c8439783256ab4c97bc348652a42bac65839792b658a374c97bc6458a234876cb3259a8974bc653a22a73b68495c89736b25ca4bc678a94352a56b2c73948a7b523694c8),
(784, 36, 0x938b6c4725a583c24b69a75a2b963c78474b82c53a695247c3ba8968c594723a6b72936a85bc4c4385a9b726926c84a37b5b963527a48c857ac932b648c74365b9a2c5347826ba9b9638c2574aca42839675b275836c4ba93c5a829476ba45938b267c83c6a295b743ac6592b478b8a67542c93527a63948cbc5a73649b826a59b38472c94cb365a2879438c6a52b7ca35869427b2958bc7436a8a6c43b97258c63ab74529b2569a48c73a89bc576432a7b2483c6958c4675ab29347b58a963c24793bca2685)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_13 : ∀ m ∈ d140_13.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_14 : List (Nat × Nat × Nat) := [
(800, 41, 0x5479ac6832b327694ba8c5b32476ac958469c3872a5b43b8a92c75626845cab937a9837b65c2469a52b3c487b86c49a75236985ba374c2a758b263c946c5974ab823c94b3875a262845376abc9846327ac59b4325b89a67ca3287c569b47ac384b6295c86327a594b89a7563cb42a42c596387b927acb8453635ba674c2989c5a7b8243634567c289ab82596abc74379cb38a624549cb382a756bc89573624a42573ab968c5ba8362c4975bc3a642798384b76c259ab96a5372c84ab48c6735928b5a63794c2659b27ac4384729a5c638b783ab6c9542ba93254c687246ca98b375),
(832, 35, 0x52bc63a89746a589c4723ba3c7829654ba62b57389c432679ac45b8b52783496ac8ab5423796c472358bc96a8567bc394a297b35a8c46285397cba4624758acb3926a6c972b3845bc36958247ab9a2435c687953a6c824b72b4c5a36789495367b2c8ab7935a8c462b27695c4a83b859246a3c78a792436cb573ba496c285cb7a6328594397abc48652c7a463859b2a9845b6c372246ca98b375473cb9a2586843a56297cba7c58369b24b52843c69a74c8a6329b752ab548c39764bc95836a27),
(2116, 22, 0x9c832476a5bbc6a89274537842b3659ca82a674cb935b65a4832c79273bc6854a95268ba74c394975bca8326396c4b7a528392568cb74a2754386cb9a392b86c57a484a369c5b72b354c26a879928a34cb657b65349c8a7238c7b96425a79832ca564b46953ba872c8b6a735492c74638ca529bc65943728ba),
(2128, 20, 0xc8972364a5b6783a29bc54c26458b79a36749ba8c35257a69438c2bca83952467b92c57a8364b86b9c7a5243b987a534c629b25c68437a42b573968caa7486c39b259476bca283583ca792456b75b2849a6c34a7b52c36985387ba629c482a65974bc36794ba23c588736b5a92c4),
(2192, 21, 0x6749b328ac548b9675a23c4a635bc8972c94832765baba2376489c5254cba98376465ab937c2892a3586c4b738957c624ab4893a572b6c8432b7ca965bc24798536a362cb48a759847ba96325c7c5968b432ab98367254ac8ba627495c363b9c8475a24578b3ca9268ba345697c28b6a32795c4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_14 : ∀ m ∈ d140_14.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d140_15 : List (Nat × Nat × Nat) := [
(2240, 22, 0x68b324c597a5a42bc7368926943578acb27c9863ab452a94b83567c94a56cb83723c6297a845b36a582b97c49c854ab3726ab386c527949b6835c7a42a76b329c4858c59367a42b9b768a5c3427895b46a2c3a9762b5c84363ca892b5745748ba3692c796b23a584c538427ab96c4783c9b256a465a29b8c37),
(2308, 20, 0x86a759c423bb8493652a7c36c8295a4b782a6cb43579934abc78562b6253c4a87937594abc628b934856ac278a3c759b26434a28976bc59c38a7526b442c9385a76b46bc83259a7a238769c54b7a95842cb3636cb254879a237c95ab468c73b269a548529c8a74b36b2a63c59478),
(2320, 19, 0x6cab324785936b4ca59827b5a3426789c2ba76c498354863cab95274396ab7c8255c7a234698b493876ab5c28396547bac236ca4b5782952bc689734aa2385c97b467395c2a48b636ac2859b477638c495ab26497bca352893c54a8627b76593824bca3b4a762895c),
(2368, 19, 0x25cb934867ac98652734ab3a75b94268c52a4bc6837952b8ca4796356c23a487b9c627a59483b9bc634582a7b9832c6475abc543a879625ba6289437c2b4c369a8759a248c5367b3895abc62477968a5b2c34284769b3ca58c7a24693b59b324ac865784a37bc2659),
(2564, 16, 0x268a5473bc942a836c975b3924ab6c578354627cb98a928345a67bcc35a28497b68524637cb9a42c37659ba88a9732b5c6454a697b3c28586acb423978c95427ba362a3b948765cc6982735ba4b73c8596a4275cab862943),
(2576, 18, 0xa687c4539b242cb8736a597254c98b6a379c2834ba654738b9c256a6b89a37254c4a92c7b35689764c53b2a8895b6a347c2a5839b476c2bc24639587a75b6842c9a347a5cb329683a874c652b956a4c3792b86938a725cb45ba6983427c752984ba6c3),
(2624, 19, 0x62a8b59374c23675ba94c872a85963c4b7c594823ba625cb94387a66a952c8743bb28ca394765b35c46879a23a95b47862c25483a67cb9a76983cb2549526a4cb8737649bac3528896732bca45acb4538697225364b78ca9b69452a738c56b9a4c32877268c9b5a34),
(2688, 17, 0x4b36a2597c89b7c235486ab6387a52c49c63a295478b6c387ba5492bc84376925a7ab692c8435a8c7b692435b6a589374c284bc2596a37824937ca65b6478bc2539aac8795b23643865427ca9b593ba648c2746bc9538a724275bca9386),
(2816, 18, 0x83c95a24b67839a4b6c52749a83bc7526327a4bc6985a8b724c5693a72b36c945869c375ab4828459bc6372ab75a463298c3b52a86c4975867c342b9aba7634952c83678a4b25c992a68c7453b78c63b2549ac795a42b8635c7a328649bc932b76584a),
(4114, 6, 0xa39c42b5678b549a62c3782a387b9c456ac6825b4793b695823c4a73ca8b426597),
(4162, 5, 0x2a587c3b4966a58cb94273237a89b65c498b342ac576972c8a5b643),
(4164, 4, 0xc52b87463a9ba5478293c63968427acb546a53b9782c),
(4168, 5, 0x4836abc75928597c263b4a4ab356928c7794c235ab683bac6724859),
(4176, 4, 0xa8957643b2c8c9724365baa8397642b5c3562bc794a8),
(4226, 4, 0xa54839672bcb67a59c34827a59c24386b7ac368594b2),
(4240, 2, 0xa84257c36b9b5a36c48792),
(4256, 3, 0x8c967ba5243b9862a34c579256a43c8b7),
(4288, 3, 0x5693c284ab7954c6872ab3978642c3ba5),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p140_15 : ∀ m ∈ d140_15.map Prod.fst, Done 4 ([52, 140] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c140 : Done 5 ([52] ++ [140]) := from_cover_form_goal 1 4 [52, 140] (d140_0.map Prod.fst ++ d140_1.map Prod.fst ++ d140_2.map Prod.fst ++ d140_3.map Prod.fst ++ d140_4.map Prod.fst ++ d140_5.map Prod.fst ++ d140_6.map Prod.fst ++ d140_7.map Prod.fst ++ d140_8.map Prod.fst ++ d140_9.map Prod.fst ++ d140_10.map Prod.fst ++ d140_11.map Prod.fst ++ d140_12.map Prod.fst ++ d140_13.map Prod.fst ++ d140_14.map Prod.fst ++ d140_15.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p140_0, p140_1⟩, p140_2⟩, p140_3⟩, p140_4⟩, p140_5⟩, p140_6⟩, p140_7⟩, p140_8⟩, p140_9⟩, p140_10⟩, p140_11⟩, p140_12⟩, p140_13⟩, p140_14⟩, p140_15⟩))

def d194_0 : List (Nat × Nat × Nat) := [
(324, 40, 0x5a2b67c839458697c234ab79a5cb842635a246bc37892a4c869753b3562a47b8c9a56987cb432ab967c85324ba695824c73b342578a6c95c73268ba94268574ac93b8a39c7624b5a25967b4c837b4865a93c2b649823c57aca42958637ba465983cb27c374b859a629b76a2345c85ba7946328c84a359762cb5b342879ac68639b7c54a2c57482b69a35c8342697ba58bc347269a365c92784ab924a738c5b65c73a8492b67c953b6482a8465a723b9c8ab97c63254546ac3829b742c985a637b84362a59bc752cba479683945a387c62ba93c4768b5273954268cba)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_0 : ∀ m ∈ d194_0.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_1 : List (Nat × Nat × Nat) := [
(328, 43, 0x7b632548a9cc79546b238ab85972c46a368c2a35b7496c38495a2b7a43876c592bb6485297ac3cb245936a87a48375926cbb42769583ca4a53b9287c6b37854926ca9b7a83c46523ab2594c786b7365284ca9c8a324695b77c6a549b823965843b2ca7465238a9bc7c658b4723a95a869cb43725742bc8a936589b42a6c37c74b35a26895b2896ca347ba43829567c479c83b2a65c2945a7638b86b92a3574c259b64ac8372a9453b8c766a59c32487b8657acb42938ba763294c5945abc32867b245a67839c5678acb42933b6c2a745897654a9bc38282a3947c5b65c382b94a677c593b6482a5a689cb4273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_1 : ∀ m ∈ d194_1.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_2 : List (Nat × Nat × Nat) := [
(336, 41, 0xa7b649532c893a82b7c54626a37b958c4b35ca6972484cab253796875b2c6a4893c42536ab987c24a9783b56ca83b9462573427a89cb565436bac987256782bc439ab4a67825c93c47938b562ac5362789b4a62854c37b9aa75438b692c2a984cb367565c827439ab6c347289ab5c78294ab35676b2a59c43868a453b279cbc78326a9455c28a74b396964b523ca78a2b5967c34836c24b958a782596ca374b82673954bca5b982c37a64b73945a682c3a5c49b286772956a843cbb694287c53a3625b9c4a873b5987a64c2569bc27348a269584a7bc32c7a549683b9ca762b8453),
(580, 40, 0xc8657a43b2947bc86a5392684a32cb7597a563c498b225c498763ab4b3a5982c769b28c74653a267a4589b3cac9532b68477c86954b32ab92567483ca6859b243a7c24c7a95836b9c763482ab5a7896b4523c738a9c65b42b84ca9625738a965423b7c94326758abc92b34c6758a5987a3b642ca49387c5b2647a53b8692c82675934bcaba953c672484723ca9586b9783a52b6c4ca3287b6954a4875b3629c3ca546927b8c794b532a869c5b27864a3a5b3482769cc463a895b276a87b32495cab4367c5982c3b8592a476a576b3c829445c68279b3a935268cb47a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_2 : ∀ m ∈ d194_2.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_3 : List (Nat × Nat × Nat) := [
(584, 44, 0xc52486ab973c5846b2a79359473ca6b2824ba56c93879a7b856c4327c9a36824b592768c34a5b5b8736a94c2b43c8276a95c794b532a868ba7965c3426c857a92b432b76a594c38b6842c7a935c85942b3a67bc32a5874968cb57a693425924cba36788ca59b72634c25a7946b83745896ac3b2a6534829b7c4bac2359867c974863ba52a89534c26b7498b673c25ab95a68c237497b528463ca2958b7463acb9345a628c7a4673c529b8c794b36a2856c597a8234b645abc32897c7469b3a582524a3986b7c3459ca8b672825b36a49c7ca95b8634722673b9a485cc25a4796b8348a3b796c2562ca8974b35a5796b2384c),
(592, 39, 0xb97c436528a9c63587a4b26583a94b72cc567328ab49bc86532749a48a7cb92356a347598b26c72653a49cb8972c856ab43a47632c859b5c9478623ba7248b36ca59a68794325cbc57432ba869b6284a3c9755c7a863b429c8b27a43695cb435a97682b96c352748ab7ca53684297cb3596482a6872bca4593c7592b346a82ca354b9867c59a432b678c8a59b36274469ba587c32a83756c4b29845a69327cba3c8597624b73c28ba456925743b9ac68c34b957628a82679534acb5968732bac42b8956ca437cb376294a85827b6a9453c945ac8726b3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_3 : ∀ m ∈ d194_3.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_4 : List (Nat × Nat × Nat) := [
(644, 40, 0x6823bc7594a28c574a963b3bc695a7248478a362bc9595a7b4326c88327cb65a9462c87b94a53c697b42853a4695abc237839b42c657a8a65c87b329497c53b8642a6a493758cb2739c58b462a725ab368c946487a35b29c26384957bcacb325a749683956842b7ac7a89b2c63549758b32ac462b485c36a9787c6a5239b4c65ab728934b7958a6c42373c685a9b24ab496c87352b2a9856c734b4783956ca2b295a76384cb843a56c27974ab6395c282b9c5634a787b2c365a49846b9c32857a9c253a68b7482a763bc945c2a35b98476b9673c85a428c76b9a4325),
(648, 43, 0xa74cb259683b7a2598c3645b8c9643a27623ba78c549c698a5b3274cab52468739a73b9c68542cb4a856932735cb48796a25a42c38976bcab623795843b6c72849a57c9523b6a48c784362b5a92ab3659c478c327856a4b9a9b687c23545b6a438927c96743b2ac5884679b325cac49b7865a32b649283c57aab89632475c374b5982c6a962c47a385b97bc5a84263a9c78635b42b295a67384ccb3a98642756b2a48c7359c54936827ab736b2ca548992c5473b6a88259cb74a3657ab4982c63b2958ca3647b293a67c548238c95a7b6468ca234b759ac59b432768657a82c3b94357c426a8b957b3a8c6924)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_4 : ∀ m ∈ d194_4.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_5 : List (Nat × Nat × Nat) := [
(656, 41, 0xbc495a786232c748b359a6946ac8b3572b9c27a3854685476c2ab3993b47ca6852a4b962c578352786c4a39b3a9b267458c7362549ab8c824ac6953b79a24c5b3678c37a24b86956cab37459288a5932cb674283b9a564c75463bc29a875468ab3c7929365247ac8bc9425a736b823985c67ab4b9a53267c8429678a3c45b38742bc5a697438c26a95bc6382b79a45cb267958a43976a38b25c4a289674b53c254a3bc689739cb42856a7a923867c5b44357abc8962a46375c28b98c365a297b4528963a47cb7469a835b2cb2598ca36473b28495c7a6829c7654b3ab5c34782a96),
(672, 43, 0xb4a536728c98b672349ac5c56b287349aac54b239876c248b37a695956724b8c3a23547acb6895c7a63928b4928b54a36c783246c95a7b3c7ab284569c3594ba7628483b7652c9aa5942b68c372b8956c437a8a6b542793cba84695c237c2b3587a9649ac8245367bcb638927a545c9a274b8368c6395247ba4b69723a8c5697b832a45c34a867c925b87cb95246a33867b4ca5297ba54c862393859b26a74c9c87534ba629b3528c467a79326c85b4a6a9253c487bc632a7b45898295637b4ca8a592c6374bba597624c8397b685a42c37b95a32486c25cb97483a637486cb259a9874235ab6c67a59cb2483)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_5 : ∀ m ∈ d194_5.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_6 : List (Nat × Nat × Nat) := [
(770, 39, 0x9386c5b7a24c64a83b25973ca9562b4789374a5cb2684ca2839b756a9c6b4325785c693b427a89584a32cb67b294a78c63596253bca78437b2a56c894b52496a38c77a632bc4958cb7295a68347638b4952cab9328c6574a397652ba84ccb254936a87ac87653294bcba523498677285936b4caa3c827965b4a4235789bc6b6287a359c43b4786c92a52c3b47a85696c7a954b32889a34265c7bba49528763c826b5a9473cc96a732485b5436278cb9a23cba749568a596c874b32293a8b5674cb9643a5872c9c8b75346a22b594a7836c2ca4796b358),
(772, 36, 0x98243ba6c75c2943b6a857b736a52489c257a83bc496b432c865a9764a783c2b599562b87a34c6b2354798ac7584623bc9aca2536b49787924863cb5a72b3895ca4623c89a45b67bc69a78234573c95a6b2842ab849c36758263a47b5c9c427395a86ba4785b369c2c34a57869b25738c942b6a928567a4c3b2a6c48b3975a495b23c7862469cb8537a9b34268a5c779a64c3285b28b9637a4c597856cb42a3b4a6578932c749c82b653a463ab78952cc7a43892b65827563bc9a4329b86745ca9c7a845b326)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_6 : ∀ m ∈ d194_6.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_7 : List (Nat × Nat × Nat) := [
(776, 38, 0xc35a9824b676428b7c39a53ac865974b284a59bc2673c582ba496733cb2468a579845a6329bc72749c5638ab523749b68ac27b849536ca5b98a76324c8c36a7492b5b7239c6458a839b7ca265452b87a4c6938b7a523496c462538a9bc7b35a6894c27465a7389c2b36c24b85a7954ba39827c6c7a6b54892386973245cbab2c67a384598723459b6ac2894ba7c635cab849753629acb4235867293b47c865ac354987b26a9b256a3784ca79486b52c38b9573246ac8236bc9475a235c698a4b7c648a537b29c492a57386b3798a5b246c),
(784, 35, 0x2395b86a47c973c5b864a2ba54932687c4b239567ca878245963acb86b7594ac3254b287693ca6b947325a8c9275c83a6b4ab923458c677285c69a4b39a2367845bc524acb3796865832cb94a738c7254ba9697385acb26492673584bca97c52b834a62a3bc674589ac34b659278874a92bc653724963cba582689b4ac7536ca792345b8c54b386a7292a6c495378b8295a3c746ba5279c38b46275b3c9a846a283b76c549a783246c5b99875c246b3a36cb5897a245937a68b4c27829cb6a534)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_7 : ∀ m ∈ d194_7.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_8 : List (Nat × Nat × Nat) := [
(800, 38, 0x935ac8426b73c2ba594867ca948b75362c65a9b48273b84ca95263776b3894a2c5593a8724bc6a2b65984c3724a9c78b653b7243ac698582c6974b5a32859cb4a763acb648759237946b3c85a286a59c742b38b7a523496cac2b4869573ab78364259ca794658b23c2394a7cb658c297863ba54a6b25983c47845a6329bc78c9263574ba49c27b6a835a283976c54b83b956274ac8c59736a42b3549b82a76c578692c4ba3c792b4536a88372a56b94c8acb974526382956a74b3c893724abc567b698432ac586395a74b2c69b7c34258a),
(832, 36, 0x3cb4a278965ba7c24356986a24958b37ca53698c472b965a72c348b842ba6c9357b7a2598c3643925b4a678c2c3695874ab954b73c6a286c879b5243a2cb4a3789655c9b624873a65724b9a83c6259ba7384c2359ac8b7648b36a7492c5425b3786ca9394b6728c5acb98365724ac35724b6a983b8759624ac573abc94682b4a3967c528ac8359762b4c586a327b948acb94752636b253c7a984375c4a6298b3784ba6c59278256bc4a9376952bac48384b963a7c2546cb9278a35ac83b69527489a542376cb),
(2116, 21, 0x7549638ac2b4a5bc3987268723456b9ca8c63759b42ac65a832b79484c36a597b2c65927a843bb4837a9c62556c92b374a86a98b45327c97a56b834c2bc2549836a7a2b397c456865872cb3a94a759c32b4862b94ca73685257463b8ac98b2c654a3798b6a234579c945a7682b3c7c58a9346b2),
(2128, 21, 0x6bca587439274ba63c8592a96784b2c5394a5b326c7845873b2a96c23c5a96b487b295c68473a7b895ac3426285ca3b796484b952c376aca4b983762576b93548ca2ab869752c4347632a59bc84cb738629a538a54b2679c7ca5632894b49c657823aba968c43b57239bc682a457c9824b365a7),
(2180, 22, 0xb85432c679aa2c586b97436738c24ba5958a64392cb76895bc2374a5837cab92469b7635248ca762c4b9a835b5367a94c823276ba945c83976b824ca53a59c624b78c2b3795a468bc4236587a96c952347ba8596a34b872ca76b953248c93524a86cb784a3c2795b6723b9ac6854829a56b37c43a8c42b5967)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_8 : ∀ m ∈ d194_8.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d194_9 : List (Nat × Nat × Nat) := [
(2192, 20, 0x5384ca2976b629873a54bc8c964235b7a9268a7c54b386a52bc4739a978c236b549538c764a2b38b45927ca693a578b4c262bc4765389ab478c239a65c74b35a8629584ab729c36c7b564a92832947c63a85b9a5c6723b48652c837a94b8796ba2c543a58463c79b2c73b589a246),
(2308, 20, 0x2ca4678b35983572ca9b64c385a97b642bc5a78923649bc624783a52938c657a4b2b6c957438a6c384259ba7a7425863c9b67c23a9584b429ab83c765ca4723958b6a265b87c93495876b24a3c84235ba76c9362459b7a8c2ca4573b89649b32ac67582985a746cb3286b954c3a7),
(2320, 19, 0xb5829c7a346657a832b49c7a84c3b62958b3642c75a9b6327ca5489384ab9c725652ab4697c8332abc7654899658c423ba7ab23c46957859c72b4a68359782cb3a4698a5c762b34c26734b958a93b4567ca28b23a896c475a483679b52cac865973b24a73b6c28495),
(2368, 19, 0x932876ba5c45694ab2c783a276b958c3443ab56798c2a2796b4583cba957864c32954b827ac63827963ab5c4c54a36b78923a964827cb52b48c563a97493b5c87a629a6c4b785324ab29763c85c76a35b8294b96a4582c37a238b67c5495c3a74698b245c982a637b),
(2564, 17, 0x69572ca84b35c97b4a26387a943682c5b87392ba456ca72348c596b973b5ca462862837ac594b3b2a47685c92c869a4735b7694c32ab585964c873ba2c47b682935a8c596ba342728c47563ab99bc267a4538bc245987a63a9c342b5678),
(2576, 17, 0x684a9735cb263827abc9543a86cb42957243b569c87a46b53278ac9a34295b8c67ab759862c43c6a479538b223c5a4968b76852b4a739c8579c3b4a265638b942a7c9683a24cb7526a75c389b4593c24a8b679253a4b7c68754263cab89),
(2624, 18, 0x93b7854a6c298753b2c6a48ca4639275b8c42a7b36595b6923ca4877a389cb26549b683c2475ac698237ab5439cba428657692584ac7b3c52b37964a88b726a493c5b7a598c23643a8749b6c254c53a8729b6b8497a36c256c87b32594a54c768a39b2),
(2688, 16, 0xb3a5728c964534b2a9678c43a958762cb593cb4a2768945b6872c3a49b3c2865a778592b64ac337c24b69a858357cb964a2532c7b98a642a7b386c49583627459bac45c378ba962a4576b2c89343cb68725a95738b4a962c),
(2816, 16, 0x8579bc346a225947a368cb4a9276b358c8693a4b7c522b367a5c49889cb7a653249a867c2b4359b8376ac5244683957ac2b964b7a358c2b2497a3c56876243c8ab59b4876a25c93ab95c348726796ab43285c5784ab3c629),
(4108, 6, 0x256798acb348b76524ca398c5b24a9367a37c869254b36ba597248c935c68b4a27),
(4114, 7, 0x3724659a8bca42b65973c87ac596b8234cb8654a9237972ab34c568cb357928a4656382749acb),
(4164, 5, 0x9c8642735ab5b8376a94c2b459c8673a2a35c49b6827c45936b78a2),
(4168, 6, 0xa3526cb9847ba785924c63974acb3256842b3ca97568798342cb56a5768ba493c2),
(4176, 4, 0x84a7593cb62cba3986427545cb39268a7abc74362598),
(4228, 3, 0xb5678342ca98b96a74c523b542698ca37),
(4232, 4, 0x8b36a57c49263479ca58b2524a79b3c86a4b2967583c),
(4240, 3, 0xa543682cb9765ab97c4823436cba78925),
(4256, 3, 0x976bc48532a2b5c847369ac9a47b86352),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p194_9 : ∀ m ∈ d194_9.map Prod.fst, Done 4 ([52, 194] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c194 : Done 5 ([52] ++ [194]) := from_cover_form_goal 1 4 [52, 194] (d194_0.map Prod.fst ++ d194_1.map Prod.fst ++ d194_2.map Prod.fst ++ d194_3.map Prod.fst ++ d194_4.map Prod.fst ++ d194_5.map Prod.fst ++ d194_6.map Prod.fst ++ d194_7.map Prod.fst ++ d194_8.map Prod.fst ++ d194_9.map Prod.fst)
  [1, 1, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨p194_0, p194_1⟩, p194_2⟩, p194_3⟩, p194_4⟩, p194_5⟩, p194_6⟩, p194_7⟩, p194_8⟩, p194_9⟩))

def d196_0 : List (Nat × Nat × Nat) := [
(336, 36, 0x82a95c6374b7624583ca9b8657924bac376593a4c28b86a379bc542b694a28c37525c47a9b368b59638427ac827695acb349784ab3c56274ac2b6985382679534acb485a397cb623b986c2457a8573cb4a692978ba4562c37695b8a42c3974b2a5c86383a7c2b456978594b6a2c3396cb25a8477c9a546b32823c75486ab982a695bc7438cb536a2749cb257968a43264ca75b83987365a9c24b3657b49ca8239b2a74865c86439a75b2c56b38497a2c5b2473a98c6276b59438acb837c92a645a53c24679b8),
(592, 35, 0x6b7a498235ca6839b4275ca6b589247c38436a2c7b95836b24579ac7b2c5843a96254739a6b8c97685ac34b28cb9a6547235976a82b4c32765a34bc898423b57ca69c758293ab468c7a654b329972c8b546a337c45a89b265864c3a972b7a6b2953c8458bc63a792447b93a26c85274ab83c69574b59a8632c9b236a54c78ca2b7486359a4678395b2c9b6a2c345788a9345c276bb96348a5c277a8b9634c2598257463cbaa7423b9856cb79a542c86386a759b32c45476bac39282548b9a7c36)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_0 : ∀ m ∈ d196_0.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d196_1 : List (Nat × Nat × Nat) := [
(642, 40, 0xc5679a2b3848a9bc3674255c762439ab8c7a483b26959764532ba8c3a789465b2cba94253c6872a5b96c8473ba762584c398a79b325c64b4673c98a5296a45b2738c463bac925789625b37a8c4c4958a2673b8a473cb5962ca328b469579752c3ba648852c639b4a7c2487b36a59c76b295438aac24b68359772958364acb593678ab2c4a93c76b85422cb3457896ab29465a7c833b24ca598769724c5836ab6c83724b9a5827a6394b5cb6237a948c59cb3528647a5237684a9cbb2c6453879aac678b92345465ac9b32782695bc7a483b9365847c2ac5368249ba7),
(648, 40, 0x475a82cb936a56c94b38726a79b253c8427a6b38c4592c3b547689ac8425ab936793c2746b58a26a489cb53737245abc68989647b2a35c6984ac253b7c9268b7435ab934c6825a758bc3a426977c5a63b2849c973b26a854abc69537842837c9a64b2597b2538ac4684c67b29a534b8a76395c25724a3b89c6a958b3c64727623c954b8a8ca67532b494bca5276938475acb92368423b57c9a8647ac3258b697c9b864253a826a59cb73497256acb8437b592c8a4367359bca462826387459bacab587c96243b3789c45a624652ba973c83a7498b5c6257b348a692c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_1 : ∀ m ∈ d196_1.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d196_2 : List (Nat × Nat × Nat) := [
(656, 36, 0x42ab58c936782ab67549c3b96832c475aa56b49387c26459c827ba347632a9c58b6c8479a25b3ca4239b68573b8246ca97562b3c7a859447385ba692c237ab4c6589b7a395c24863469a827b5c57bc3a489262ac75b3694845b983ac672475b3ac296846bc3a928755b792c84a362763cb548a9b47852a693c3586b9c27a4a267839cb4597b3a6c2485837ca2b456967a5b2983c4c46378a5b29c63895a7b24a7384b2c569b7a4859c3628c63a5b924786cb37954a2784259ba63c7b954a6328cb7596a42c83),
(672, 38, 0x45a963cb782a295638bc47b35896ac724c379854b26ab9c23a85746c9a6b75428357ac3b6298469a543c7b2876bc8425a9363597b8ac245634b98c2a75764b293c8a57b284ac9639368bca45275c4a36298b7c795382a64b524ac3b697839cb7a28654c6832b7a954ba76239c48523ca586b749897364bac525c837629ab4976824cba35b9436c58a277b95ca48236a7b2534c968342a9587cb6c48ba375629524ca368b978c69b7a4523bc5423a9876723b954a86c97b68423ac5ca635987b4297cb85246a36a85cb93274b528c36a497)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_2 : ∀ m ∈ d196_2.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d196_3 : List (Nat × Nat × Nat) := [
(770, 34, 0xc276b8a34595a42c86793ba2b3c697485ab684c397522c95a43786b864c92a75b3a98c2364b5787642c53a9bb485a93c726b78632ac4959ba768c2534a984372c65b5a23b96784c7659423ac8bcb254936a87c7896324ba5ba23c49576826735b489ca7c5936a28b4c69b324a8754b953ac67286c8327b5a4952a4cb69738b98347652ac5c2874a93b67682cb9453a9a8c65b4273c2945386a7b6738b2ca945593a8cb46275cb26a9847347cb8396a528c4a632b7595c9234b6a87),
(772, 33, 0x84a629573bc869425ac7b329a35c78b644758ba293c64863a52b79c93586b74c2ab528c36a79436958b47ac28293a7b5c465792368bc4a239ac76b4584a3c92b5768a29487356bc7b59ca4328672a389b45c68257b964ac37ab298c6354578496ab2c32794cb638a557bac39246852b3a7c9486c842b596a37b89536a2c745c2437896ba2a84cb97635ab52487c6939bc8532467a7b24ca8359652cb4a79683379548c2b6a7c36248b59ab843a6c25979736b4a258c),
(776, 34, 0x36b972c458ab895c347a62c735a84692bc974a52b368ab8c956723468b93457ca22b58c69473aca329b47658785942ba63c927c8a53b64b928c7a5643ab6743825c96a952c43b78524c8b9736a9276a5c483b7358c962ba4c736592b8a489632a75bc4792c3b4a856562c49a873bc645a9b32877368452cba9bc986342a75b2ca349867528c64b39a5747c9a532b682bc5976834a5249ab37c68ca397b286546c7a8b3492572a943658cb78ac254b63978c259643ab574b9c8236a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_3 : ∀ m ∈ d196_3.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d196_4 : List (Nat × Nat × Nat) := [
(784, 33, 0x783a24cb695c32b78459a6a83c925647ba3849672bc5ac486b729532ca7b865934826c379b4a58759cba63245c862b37a9479384a5c6b24b8a673c295c96273b4a582a8c5b93674b7948a6c5238c593a72b4625763489bcac4689a35b728b7436925ca5c64b39a7827c95a38b4265263a8749cbb857429c3a6b7a4326c85987c69ba32549724c6835ab5b374a8c296479c38b2a65a624c97b8359384a572bc69b5a473c628b46c3875a925a89b76234c94587b62ca3),
(800, 37, 0xa379c4b56282c53a9b647828b73a64c59a537c482b968b5a249376c9ba584c7263698c23b475a3986b4ca75257623b94c8a94c67a2b85357284a39bc67249c6a8b53528b63a79c43b7a54298c6c7596b3a2487ab384c6952c7683a952b4c37a26b8594846937b2ac5796c84ba352bac346825976a295bc7843246379cb58aa943b6c2875c8b95426a37a395c872b4648a5623cb79b7c65a384297a8592c64b3b6c3498a257839b7452ac6753649cb82a357abc682946a84cb953273987654c2ba675a94bc82339ac486b257),
(832, 33, 0x6bc38a245797a946b5328ca9385b276c4b4927c5a86323a754c69b87c63b95284a35987c4b6a28693b7c54a26c584a927b38976b43ac2526b59a4c783b9a5238674c763ba5482c95c7648a93b265b2384ac79357462b8a9c8ca57b926438256a7349cbb3759c628a442a9c83756b98245cb6a373a4567c92b82a54c3978b652bc3a6948739bc468a2577389c254b6a296cb5473a8ca7b2846359329b65ac8478c73956b42a7895b3c64a273ab59826c42794c6835ab),
(2128, 18, 0xcb3a27946585ab2869347c649b238a57c7c496a532b842b8593c67a9b8c532467aa849b572c36ba49528c3676a592c3478b8c3b56974a273948b2c65a769583a24cb4c8ab3265794753cba6928428c573ba69a286b59c347563c4927a8b8a9b6374c25)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_4 : ∀ m ∈ d196_4.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d196_5 : List (Nat × Nat × Nat) := [
(2192, 21, 0x82a49b765c32485a937cb6b2a65439c8739b8c27a564b724685a93c27583ac46b946b235987ca7b38c25946a346c78b529a8c546a7b293a9486b3c572c6837b9a42553bc8692a4749b876ca52357a4b8c692334cb96582a74a75bc9638247bc39a2586bc946357a82a2b6594c738ba98c754632),
(2308, 19, 0xa98376c4b258bc6457a329acb35946728893a75642cb8267cba5934948b7653a2c78593c246abbc3a4968257a967483b25c628ac95b7349ba74c6832547cba936582b27635a849c9b8623475ac852c69b7a34473bac96582b64c392758a84a657bc329cba74523896),
(2320, 18, 0x348c695b27a2a3b894657c84a52367c9b574ab26c3897c953864b2a67ac823b95482b3657ca4994b5a72c8633a67b825c9443a9c6b85728a2b95c4367936b8c2457a38ac57492b627b684935ac8c5b63a4927b7583c92a4632cab6594877a59b32684c),
(2368, 18, 0x6b85243a97ca469c83b275534abc2769865ab384279ca295b76c34884a6597c32b824963ab5c7b63498c2a5726c43597b8a8c63974b52a92a4c67b58397c582ab64364a283c9b57596acb42387ab572968c4392b86a5374cca635287b497c9b56438a2),
(2564, 18, 0xa5243c8b9675c2486793ba23c74698b5a7a6354c28b9527ab6c48396c28b795a43c985b3476a2cba586942735a879b3c62482b359746caca2b8697543bc864327a95946a258bc73b7a2495c368b7594c32a6897cb523a6849b256c37a4883769bc254a),
(2576, 15, 0xb25c673a4893698524bac732ab86749c5a738592b6c4a768b5c9234978a6c352b4752b48ca3969b5387c26a48ba7456c2397c8ba592634975acb364283a2b4875c96b268435a79c8436b57ca29a7853cb2694),
(2624, 17, 0x6489c372b5a8b5634c72a9c4a2b38579629a43b8c67553c748a62b9c627345a89bac42593b67859263c74ab8479cb532a687c85964b32ac79235b46a889a3c62b5747a3649528bc2c869a7b534893b65c274a3a2b564c79848c2a3957b6),
(2688, 17, 0x7c28654ba932b49a7c38659b83765ca24b52a43698c778cb362549a3a7c2b4589676c25a9483b7c385ab2649ca36428579b3ab24795c68ca58b6973427c3a5b6489247b3a9c8526bc784935a26ac34b285679cb7a94832657b42365c89a),
(2816, 16, 0x49b5ca783622643b785c9a6ab92387c54a8b274c56939a2583c467b82b95a746c35a49b3726c8b7a8256943c7a6b832945c5a87423b9c6b958236c47a75249c68b3a6b857a9432cbc492856a3794786ab253c7694a2c8b35),
(4108, 8, 0xc254b68379ab7a963248c5b7c23a958649423a68bc75896ba42573c39b26c754a86748259ab3c35cb742689a),
(4114, 5, 0x7583b9462ac5ab269c73487c6823495bab542a78c639c97b54283a6),
(4162, 5, 0xb879254a3c6cb953a68247a8673c52b949a685cb3247382c9467a5b),
(4168, 6, 0xb3762c9a5848b32456ac799426b853c7a5876a4c39b23459c7b862a96c5328a4b7),
(4176, 5, 0xc85a76392b4965a438c27b734b26589ac83b96c5274a7c5468a23b9),
(4226, 4, 0xb934286a75c24bca397685672c354a8b9cb3482a5976),
(4232, 3, 0x693b82ca54773c24658b9aa36c482b975),
(4240, 3, 0x63bac2749854c5ba396287a6c435b9782),
(4256, 4, 0x85cb73a2496b7c3a9584625c784a692b348a6b259c37),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p196_5 : ∀ m ∈ d196_5.map Prod.fst, Done 4 ([52, 196] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c196 : Done 5 ([52] ++ [196]) := from_cover_form_goal 1 4 [52, 196] (d196_0.map Prod.fst ++ d196_1.map Prod.fst ++ d196_2.map Prod.fst ++ d196_3.map Prod.fst ++ d196_4.map Prod.fst ++ d196_5.map Prod.fst)
  [1, 1, 1, 17, 0, 4, 4, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨p196_0, p196_1⟩, p196_2⟩, p196_3⟩, p196_4⟩, p196_5⟩))

def d642_0 : List (Nat × Nat × Nat) := [
(772, 40, 0xbc48693527a6bc839724a587493a6cb52723a954b6c8bc85693247ab852674a3c954c986b732a2395bc7a4869732bc5a6846b9c25483a792763845cab36598427bca89c6735b42a567a38c94b2c963b87a2457923458acb643b267a85c9856ca7b42395849a6b7c2326854acb739cb248573a969758b6ca423b4687a35c92c974b68532a52473ac9b869a768b534c2735ac82649b26a4b7358c9279c638b4a5327a65bc984a36854c79b2674a38c95b259872ba436cc5b4827a36976a59284c3b84253a69bc72984673ab5cba498365c72ac63248b9758ba7432c659),
(776, 42, 0x625c4837b9a5c7a42b3968a89423cb7654c658a379b2c46ab932857c3a7b2984565824b9c376ab3c8a954276769b85c42a39cb643a2758932b4ac6857ac453b96827b9857a623c448c6a5b9327a86c5297b438254b793ac697ba5234c68c67a4923b8582c6a437b592a483bc79658ab6c579324652c4b7a9389a7638cb452b476a935c287ab38c96452823a79bc54684bc52a39768ca6b497523a56b872c9348524b7c3a96abc65479823a94b386257cb96748253ca7925ca8b346639b4285a7c8b2a36c457972ba36598c47a6b329458c69bc2384a57a9c64387b5275c3b28a964497652cb8a3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_0 : ∀ m ∈ d642_0.map Prod.fst, Done 4 ([52, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_1 : List (Nat × Nat × Nat) := [
(784, 39, 0xc95ab74236869ba43852c7a678cb92453bc3a52497682c5374b8a699a4b382675ca5cb82496739ac23486b57b72463c5a89ab35c794268bc47a236589a69b3c4287593c68ba52474b795ac6238297b63ca8545cb4a3289675b364a298c79524cb86a37698c47ba3259ca56b37428c54b68723a9ba256948c3798a567cb432c52874369abb23a6c5978426384795bca3968b542c7aab78c932456cb243578a96ca253967b48562bc934a8757bc96243a872a638bc5495478c962ab3593867ab2c4ac8739b2546475a2c3896b4b583729ac684a37965c2b),
(800, 42, 0x2ca489573b6c9827a5364bb4a5326c798685ac2947b36794b52c38a853967bc4a2c76b235498aa79532c8b646ac32b58974a385c672b492c384796b5ac9347b586a26c7a49835b2957a2bc483674a89365b2c897b4c2a653ac79236b45849c63b78a258cba596437225cb473a968b946c7a2358a6c5239748b357849bac267a23b68495cb764953a2c88c95b32476a986a43572bca853c9b247697856ab42c3a938b24567ca2b9546c8375274b689a3ccb32564a8973c7a9b568427c83b6a4925b9a67c84352465bca39782b9a5623c8475c7a62498b36b92c7a8354c937b48a2569832b45c7a6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_1 : ∀ m ∈ d642_1.map Prod.fst, Done 4 ([52, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_2 : List (Nat × Nat × Nat) := [
(832, 37, 0xb7a34c52968b386ac245794859bca6237539a47b682c28c4a39b765a697823cb54b95ac2634872c63ab85479942a8c5367bc586a943b27c795823a4b6673549bac285c849b6372a592836cb7a47c865a923b454c92a7b6835a9b326874c8b374a592c6b7c236548a9b7584362ca9c7963b4258a7654ab3c9829b3a68472c58c9b53746a2c5793b862a4b947a62c3582a53bc846798c7a6b943258c764b5293a2a9458c367b9b58c37a42687c523a49b697ca582b643839b24a765c8b5a734c6923876452acb982637594bca),
(1282, 29, 0xba238697c548923a7cb4659b453a2678ca5436bc28792b586c94a378a23c4759b687a2349b65cb4c6957382a27635b948ac27b845963ca5c9b3a2487694235ba6c873c5a96482b76bc2a89735442598b37ca65b2839c476a26385b49a7c9b6453c72a82ba68c54397926c85a374b93ba768254c96b4a7c853224a98b763c5293b74c8a56ac6b879234554638729acb96345a2cb782cba374896529b5a374c68),
(1284, 27, 0x4835ab7962c965c842a7b339825c764ab59634b72ca8bca5692347894378a52c6b4a7c3b268595c72a8493b68673942ca5b925786a4c3b872469bca5342cb63958a797c352846abc74563289abc4689257ba3b97a2364c5897c524836ab6783452cab9b9c63a4285748bc95a6237b824693c7a527ca549638b82375b6ca497bca259643829a6c53b748c572b38a96467c283a59b4),
(1288, 29, 0xa69845b2c7342b5c9386a729378ca465ba79258364cb253ac4b6789783659ca42b27a936c584bca852394b76396258cb7a4875a3296bc4275c3b9468aa942c36587b2a6bc8973549a2453bc6879647ba5823c98c74a653b24c953b82a764875b9a3c62842ca6359b7b784c93652aa9b2386745c5ba924873c67b8293a5c46c384579ba62c74b98a5362b64938ac572364b72895ac8cb9756342a4783b6c2a95),
(1296, 26, 0x895a63724bc7596b8c243a4869a572cb33c825a9476b5263cb49a8726734ca89b5c763298ba45c8235964a7b8324b7c59a62547386cb9abc542389a67482b5769c3a5b3a84697c2ca2968b754327b6835a94c59c826473ab47b8c356a29236589ca47b7c36598b4a252a78b346c9823a9b6c5475263a7948cb2467958c3baab78324c59659ab436872cab42c359768)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_2 : ∀ m ∈ d642_2.map Prod.fst, Done 4 ([52, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_3 : List (Nat × Nat × Nat) := [
(1312, 29, 0x3abc2865749267b58a34c98759a423bc6c596387ab2459a47c8362b972483abc562a89b56734c4cb59a3876249b863ca7525ab76893c4297bc3a682456a25c49783b79384bc56a2bac24867539b74965a8c23924ba8675c389bc76a3254762c3b895a43865b974ca2579cba3648227439cb86a53c2748b659a483b57c962a728643ba9c5839b6c7542aa73529846cbc73542b698a7a69bc84352ca3579b6824),
(1344, 24, 0x5396278ba4c27c68a9b4537ac2b3649589468ca7352b56b37298ca43824c9a56b7675a2c384b9a5249b6c738684abc527938a349275c6b5972c384ba6ba36c2849754895673cba296345abc872c9b4853a726b762c3548a9c5a4692b3789b85c73462a26ba79485c3a973c28564b8376bc2594a8643bc9275ab96453c27a8b736c2845a9),
(2116, 21, 0xb9c3a684752bc6a2548379b73695c8a249743a2658bc2b54a9c6837bc46953827ab652493a87cb295c736a849b6738a452c5963ba4872c276549c8a3bca35b4897622547ca3869b758b3c9462aab76385492c83b62c759a44739ca58b26c8963b24a5742ac67835b925934a678bc3ba6c529847),
(2128, 19, 0x95b78423ac6897bc3564a238a9c542b76c672a598b43b43a9582c678c67b43259ac75ab6832498b3467c5a92acb48629357672ba8c5394c983a7b42658723bca45698ba695732c49c25b36a48776b59428c3aba8259c6374c79532b46a82b9c56843a7ca24b683579),
(2180, 22, 0x2b58374ac692854ba673c9c34275869ba472ca93b6586b48a753c92ac342b789652679ba485c394a83567c2b82b936547caa329c58476b87b4659a23c9b73684a52c3967b4ca28587653abc924594a6b8732c74c62938b5a27835c94ba6ca593824b762b59c6a78433c589a6247bca65982437b6273459b8ca),
(2192, 21, 0x259b837a46c8976cb4325aba75492c36836a85429bc72c95b8473a6598bc376a42ba25943c6876a2c59b43783b7c56894a2846375bc92a47953ca628b95c28476ba37964852cab36b43ac87259c729685ab43b96a357c8428b6c34275a92647b35ca98853274bac6985932476bca92a4538b76c),
(2240, 21, 0x7a9c23b8645b735942ca8634c7a5b286923a4c97b8659a67b8534c227953ab846c9cb8a6725348675c324b9ab965c4327a88573b4296ac7a429c8365b2b3a478c69542a76359b8c3b5a46c98274a736b8529c69237a85b4c32a9c5b4768ab957248c639c38724b56aac4b86293573627ba845c9),
(2308, 20, 0x423965a8bc76859b42a73cc25b6398a74a7239c8b654ac72b368945b76382c45a9953a4b6c782284ac5639b72a568c379b45ba42896c379cb786a5423769253bc84a362cab594787a238b95c469b537a4c8264982b675c3a7c35b29684a3648c297a5bac75296b84383b296574ac),
(2320, 20, 0x726cb34985aa34b7895c2659cb682a4379b7685324acb38954a2c76945a86b3c272649ca3875b273659c48ab975a2386bc4974c6ba258326ba74985c38b6a79425c3a243c7685b965c394a87b2b2a65934c785c9b32746a894cab58627347cb8936a5275364bc29a8b2a75c64839),
(2368, 17, 0xab5c2396748569b42ac3873649cba258786c3a52794bc95a6432b87947cb5a28366c8395b72a47a236b9c48579382b456ac92345cab6782b9536c48a79ac65827b437ba542639c894bc678253aa9235b68c479c5876b342a2543c768a9b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_3 : ∀ m ∈ d642_3.map Prod.fst, Done 4 ([52, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_4 : List (Nat × Nat × Nat) := [
(2816, 17, 0xa5c9b723486a59b687234c267a45389bc4792ac365b83b962754ca8285b39c746aba25896743c2356b7c89a429a67354cb85c37ba86492c32b9756a48c5879246ba3a75b246c398798456cb3a29c25b38647a598b4c26a378b346c275a9),
(3328, 14, 0x8723bc6a5492b8c564a793b97a5682c4346c39b7582a27985b634aca5c426b9783b2a756384c9685a2cb934724cb3759a8654873b29ac698ca276543b83ca246795b84769a3c52bb76459a832c),
(4108, 6, 0xbca26843957248ba6c7539a2849bc5367ba87435269ca2c9b5487639723c4568ab),
(4114, 6, 0xc659b4a723825a9b6743c88394a725bc6ca23698b547c976832ab545a38472b9c6),
(4162, 6, 0xcab38267945c9b465328a7b297a48365c82653974bca2645793a8cb6cab5973482),
(4164, 4, 0x8a6937b4c254ab2839675c895473ab2c6683c5b4279a),
(4168, 5, 0x2ca659478b3c95a324867b758362bac94478b5396ac26a85c3b2974),
(4176, 3, 0x754acb32896b62a957c3484ca62b83957),
(4228, 2, 0x96ab58327c46839b47ac52),
(4232, 3, 0x4c635b287a9c83b465279aca36752489b),
(4240, 3, 0x932c74ab8659ca382b65746c82a359b47),
(4256, 3, 0x43c6b5a8729ab2354c796859b23ca6847),
(4288, 3, 0xa5c7493682ba6b254c73893748cb62a95),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_4 : ∀ m ∈ d642_4.map Prod.fst, Done 4 ([52, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c642 : Done 5 ([52] ++ [642]) := from_cover_form_goal 1 4 [52, 642] (d642_0.map Prod.fst ++ d642_1.map Prod.fst ++ d642_2.map Prod.fst ++ d642_3.map Prod.fst ++ d642_4.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p642_0, p642_1⟩, p642_2⟩, p642_3⟩, p642_4⟩))

def d644_0 : List (Nat × Nat × Nat) := [
(784, 36, 0xc97a645238b497c52a863b423b9a7586cb7438a92c6576c38495ba245ac93672b847285369abc7bc4952386a97ba8456c23ab4293876c54a872b93c56a2485367b9c475acb693287c638b9452aab53874926c6784a2cb953935a7c264b86cb94723a58364957bac289b6a52c78432a586b479c3c4236b5a9786547ba239c847389bc6a256437a928cb5a3c7b69245882937654bcabc3a645927882b93a746c58c35b96472aa26793845cb48bc75a369292bca7845367659428ba3c72638b945cabc945a28367),
(800, 39, 0x7c32584a6b95946c7a2b83ba67259834c32976c4ba584a598762bc385a97bc4362463bac725989385b764a2cb7a56c42983c32748a5b69435769bac82cb7a236849557ba984632c98346ba57c2a46839c7b52946325cb87a9738256bc4a7ca4652b893b5736a2489c7b9a843c52647a9c3b2586c7b35492a869b6c48a53277b2348695ca9abc67485328cb2743a659b549372ac683ab7862945c7984362c5ab9acb34758622578b6c34a9374c6ab258968a32cb954785c9b32476a5748ab3692c38c7a45b2967c9538a462bb62c843a957bc84576932a),
(832, 34, 0x7654c38ab29579468c3ab25c78b96342ac37295b486aa28c9345b676a5834972bcc74a6392b853548726ca9b8c5b74396a28273c69a4b5c7a3b8526948a24bc635796ba79c28543a97c428365b539a8b6274cca3b24967585a42837b9c6725ab6c94838937b245c6a86a759c42b35c8a37492b64758a3b69c27c69ab5482357942ca6b83765928c3ab42456793ab8c29cb43756a826354897bca2a5869b347c2ca397b54868ca579b2634a4726c95b8323a4c5967b8c89b7546a32)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p644_0 : ∀ m ∈ d644_0.map Prod.fst, Done 4 ([52, 644] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d644_1 : List (Nat × Nat × Nat) := [
(1284, 24, 0x39a4527b8c67c594a8b623486c95b2a738c6a594273b8b9347562caba95427836cc8b632a4795ca8b23659472589cb6743a7c59b63284a42b56793a8c753b48c29a6827b5964ac3a247c93b685842b3675a9c29b845c37a68bc2956a3473a7b8425c96958b67c243a7c8a395462b6bc2958437a2a85c493b76487956cab32876b3a592c4),
(1296, 24, 0x24785a6c9b37b6c953a8243c827ba695459382c6b74a46a98bc7325b764a85c3294693857c2abb94a8267c352497b53ac68659a7cb8342462a8c3795b8b5a24376c9478a36c5b929b2c5637a4836b985a72c4395a47c6b28c9873465b2a9476cba5823469a3c8257ba2485bc967382c3497b5a62c94ab37658a758293cb642ac5896347b),
(1312, 27, 0xc976328a45bc2836b4a975b8a7654932c3c9586b724aa76b92438c5389a67cb254b65298c473a2836ac497b5486597cab328c73596b42a8a69374c52b598372a64bc532c7a964b863c98a74b25ac9723b6485bc39582746a728b39c645a769c8b2354abc6985273a4c9286a34b576b9c523478a3754b26ca89b2a3485967c4b5ca972386829ac6b4753b78a45693c2a5b9263478c),
(1344, 23, 0x69853cb472aa258c4b7396b263a5974c89c874a6b5239ca3476b8257829365c4ab9ba3476582c268c59ab73498372acb654465a29cb738b893c64257a7c5396a482bc7924a853b684753a69bc256c23478a9b7b94ca235864857369cba28c93765b42a725a4c986b39cb76a854326b4c539a27849b53a67c286783b9ca542),
(2116, 20, 0xa46c3b9728583ac764b592c94b587a623a875693c2b449853bc7a2639cb42756a836c587294aba28367459bc369b5748c2a4ca538729b69c74835a6b2ab68327c4593567c8ab42975b6c284a93759cb38462aa3958c7426b7459ab6c328bc345a69872a6534cb7982ca9b8524376),
(2128, 18, 0x3b726c94a85bc43685972a3542cb769a8a76984cb35289a576342cbc8249ba65377b4286c9a35a586934c7b2a5724c986b3a7865b2c9438637cb492a54785ba3c9627a8b623945c2abc86379457a843c69b2572bc596483ac3249b58a6793b4567ac28),
(2192, 19, 0xa68759b32c43b7a45268c92ba38c54697b63a4c97528476c28a935b256ba9437c88293b6547ca6b34ac857924736b958c2ac62794b583a75c349b682a843acb92576bc68395a4272a6c849b37556c398b7a24839ba7c5246364b725ac8927c6b59a8347ac3952648b),
(2240, 20, 0x8b49a62537cb5634a2789c39b46872c5ab23a897c5469b86ac723543526489bc7ac3825a497b6ac67359284bc26389b5a47632ba78c954364ab92c875238b4a65c79b7c65a423899b523c7468a78c256b4a9382ab39746c5ba25976384c84b5632ca79cab93254876458a392c76b),
(2308, 19, 0x749ca32856b673b54c289a94786bc253a64a53c7b9827928a3c465b57c3264a9b8b2978ca53646295ca7b8437c5893624ba235c68479ab2359bac7846bc52386a4793542abc796893256c8a47b3a2b7c5684984a57cb936263a7498cb52b895c467a23278b564a93c),
(2320, 16, 0x346c527ba89295ba3746c8573a9c4628ba48597b3c629268c7a5b34c48529673ab2758b9634ac23c6b84a5795a834b9627c462538bc97a3a64c8b975283a9b7526c4b25c637a4987395b2ca8462a846c93b7573592c46a8b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p644_1 : ∀ m ∈ d644_1.map Prod.fst, Done 4 ([52, 644] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d644_2 : List (Nat × Nat × Nat) := [
(2368, 18, 0x3472c58a69bb53986c472a9ba2356874c698abc743528a47c9b526356842ab7c937c9856b2a34264735b8ac9b7c956a248367382c945baa738c549b26b9c3a467285564cb3a79283824769ac5b73952bca48659ab6742c83a37895c4b62ba95326c487),
(2816, 18, 0x82754936bac6843a9c57b24b765a382c9b9425a6c8739c8b5634a27485a96b372c7a58c9326b4c8a6359b247ab432c68957287b35ca649bc48365927a65824acb973bc83a649275a65b9278c348ca563b924747362cab589c43a598b2763ab274c6958),
(3328, 13, 0x826a54c9b73c79482a53b6b2c49a58376c7892354ba665ac78b2934b742c38a69559b4c238a76b7c9a536824a536847b2c99768c2534baac2b486597394a6b78253c7b6249835ca),
(4108, 8, 0x684abc59372832ca965b74b7a69c48532a7b245c896372859ab364cca4728b635927c6493b85a532748ab96c),
(4114, 6, 0xc48625973ab723abc5486997c246835ab7ab4382569c97b68ac4532859643b72ca),
(4162, 5, 0x94cb376a5822b675438a9c73cb9486a528c6957b2a435c84b3a7296),
(4164, 5, 0xba93245c768849b57623ca346cab28759c8b42a69735468a3b9257c),
(4168, 4, 0xa28b673c945524acb63987b845c3a2976b5246a9c873),
(4176, 4, 0x956384bc27a5ba37c268498c967a52b43ab2c6745938),
(4226, 3, 0x28b9374c65a238b456ca793c4b92a7865),
(4232, 3, 0x78a4b5362c927854a39cb6679b832c54a),
(4240, 2, 0xb3a2c594768ac78659423b),
(4256, 3, 0xc85b67a432975942c63ba8942a6537cb8),
(4288, 3, 0xb436957c82ab24c8579a63286c3974a5b),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p644_2 : ∀ m ∈ d644_2.map Prod.fst, Done 4 ([52, 644] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c644 : Done 5 ([52] ++ [644]) := from_cover_form_goal 1 4 [52, 644] (d644_0.map Prod.fst ++ d644_1.map Prod.fst ++ d644_2.map Prod.fst)
  [1, 17, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 3, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨p644_0, p644_1⟩, p644_2⟩))

def d672_0 : List (Nat × Nat × Nat) := [
(832, 39, 0x976348acb525b428769ac3872349cb65ac2579b86a4352ba7c4968352ab867493c97b682a34c552983674bcac896254ab73836459bc2a775b324c689a9a42cb3785667942ca58b35b3a427c89663c978b5a24836b9752ac4bc3459a82678a379645c2b3648a5c297bbc465a9237842cb57a96837c95b23684a876395ba24c76ac25384b974a529c6b38c4983ab2657827b9564ac3b734ac625898b3657a94c27c5a286b49356a4b928c3754873a69bc2b9674ac2583b893724a5c6657c4823a9b3284576bca9584a9673cb2a2637b954c8a27cb864539),
(1312, 29, 0x576c38ba492365982c7ba4ca83b5672946cb7498523a428c5b3697a396578ab2c437a694bc5822c45a76b8932b84c753a96c62b37a4895352b64c98a77b62a8945c386b795a324c6a9b5c83274a685297bc34794b3826a5cca53829764b7a32c6b4859978c65b42a36a3529b4c78258c634ba79cab9248637579cba684253b2c4a357689cb59736a24886a5b9742c3ba25493c687bc93264a78579c4b6853a2),
(1344, 25, 0x4265a73bc8942ab7698c539b83c6a5427c6b57a289348c9672534ba526a9b348c78c5ab792634a46972cb5839b53c4627a88ab47c9526367a53298c4b573bac486292568b4937ac42c6b3a9587235968ca47bc2b93a864757c8569b432a9bc68a342757935bc6482ab6a5943c28736cb782945a594ba36872c82a6397b5c47286b3a49c57c245a9b638),
(2116, 22, 0x39bc62457a897b2c5a3846b92c36857a4c5b8632a49746c7259b83a48bc65a7329c5297ba86346352978a4cbc6b2738a9542a6c8b4395729cb76453a8a3427bc85695cba3462879b29834a756c5372964acb8a75896b23c49a85b6742c3483abc52697a68cb293574a4c7b965832c8b46a235974735bc92a68),
(2180, 22, 0x674953c2ab84283ca9756b8c9467a352b5c864a927b3c428956a3b78473ca5926b89b23c7a65459a34672c8b6257a3b8c9429abc758364b74ca53298684365ba27c9bc7a32465897a3b8695c422548b3a76c9c82ba49653774a5c986b32c7a45836b294c586392ab7ca386297b455c736a824b993c2865a47b),
(2240, 22, 0xb897346ac25793b628a54c5897cb6342ac64a25b78392a5c947683b84a369cb725c5362b974a8c9b4823a657286c5b9a73445c29b863a7b7348c92a652784a39b65cba39264c58748c653b2a9739527cba864ab68579234c386ca954b27ba78493c265a7953c82b64839abc75246c64b53a7892829a763c54b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_0 : ∀ m ∈ d672_0.map Prod.fst, Done 4 ([52, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d672_1 : List (Nat × Nat × Nat) := [
(2308, 18, 0x7863942cb5a32596cb8a7489246bc537a5649ab32c877a6b329485c48ca7359b26972a584b6c379c24b6a358478562ba93ca98346c7b252b568c94a73739a85c624b84a5b67c39284a32769bc5ca3569b7248983b5ca46729b852a437c694a86573c2b),
(2368, 19, 0x845a93c6b275c3a6294b782837ac659b48362a4bc7598349cb25a7648cb3a625978324bc79a6548bca679523427c83569ba46bc3a9257862584c39b7a293b458c7a6849b3765a2c987a346bc5276c2483ab597842b6c9a3597246c538abc5463ba87295342a7b6c89),
(2816, 17, 0x732b8546ca952a39b684c742ab6c39785bc892643a75cb983267a54953ba6748c247b2ac56389c57836249ab6a5c834b9277b86459a32ca265b98c43785c63274ba9856379bc4a272b83a94c65856a9bc4732ca985634b72928c7a6453b),
(3328, 12, 0x7a24cb8935693582c74b6acb75692a348c39568a7b24935c78a462b2c83b9476a58376bc249a5b894ac52673368ba7245c96a2bc957348463b2a9c57827a648c53b9),
(4108, 6, 0x765a98c324ba389b7c54627a365c8b4923274c85ab69429abc68573a4857b3c926),
(4162, 4, 0x329b7a4c6856283549a7bc274c358ba96b6c5327a849),
(4164, 4, 0x92b58ac63473ab27c694583769c5a84b2b259a468c73),
(4226, 3, 0x79426cb38a593c675b482a3b62784a5c9),
(4228, 2, 0xc83ba759462b748a36c529),
(4288, 2, 0xba4526938c7a28cb965743),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_1 : ∀ m ∈ d672_1.map Prod.fst, Done 4 ([52, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c672 : Done 5 ([52] ++ [672]) := from_cover_form_goal 1 4 [52, 672] (d672_0.map Prod.fst ++ d672_1.map Prod.fst)
  [1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 3, 3, 3, 3, 0, 0, 0, 16, 0, 16, 0, 0, 16, 0, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 16, 16, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 16, 0, 0, 0, 4, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨p672_0, p672_1⟩))

def d704_0 : List (Nat × Nat × Nat) := [
(1344, 23, 0xb382469ca57a4c26b783598c9356a4b27926a78cb534b47263c8a5997263b58a4c52643cb8a798c6957b342a7932b864a5c4c97386ba25cb98526a347c79b635a842c4528b673a9596487ac2b394c82a5b673b872593c6a42b958c67a43c76385a9b24a5847629bc3342576b8c9aa723548cb694793a5c6b28937ac86254b),
(2116, 20, 0x79a8b436c25b745c38a6292b8439c567a57b384a96c22b3a478c596c6372b495a8534bca987625724386b9ac9a5b432c687b39a278564ca2b76594c38c82b3794a56839bac657248a6c74592b334ab76592c8ca839527b46b6984c3a25728c5476b9a3479a38b2c65327ac65b489),
(2180, 19, 0x2ba4358c697a867b3c94527a689452cb3243b9ac675876cb238459a652cb849a73bc9342a786537685ac9b24cb835294a7623c8597b46ac7a5b83642928a46c5b3978397a5b46c224c6b5873a9628ca37594b7c2b9536a488b65372c4a92a84c5b397627489ca3b56),
(2308, 16, 0x548a3b792c63ba54826c794cb863529a7cb5a726839429a68b37c5482b37a956c49ca8746b52346a893b527c62c84795ab36a84b9532c79b4c6785a32b964a358c27bc8763a4529462358bca79539b7ca264876594c28b3a),
(2368, 18, 0x362ba7549c84abc57983622bac35678498576a29cb438c2a497b653b79435c8a26c6592b43a8756c2a34798b2c68ba4359797cb65843a29a728c5364b63a2b57849cb7954a8c362ba6c238794539c8b4652a7c3427a6b859a8b97453c62294a8376cb5),
(2816, 17, 0x2735c6ba9483968724bc5a3b62485c9a77254c9a8b36b8c496a257379cba384652976485c2ba327c3a49b658582b74a6c39a73b94652c8264573b8ca9475a39c6b82c6453a87b29289b6c543a7b23c4569a78b73684ac259c8a6357b249),
(3328, 13, 0x382c74ab695a67824cb53992cb4653a87738a2495cb64b76539ac2859b2a468c372389b6c745a685ba73c92498cb5637a248295b4c7a6367bc9483a252a946c83b7547c93ab2568),
(4108, 6, 0x89763a25cb447ab58326c94538c726a9b265ba38c9744a576329bc84ca653927b8),
(4162, 5, 0x739426a85cb7894b36a2c5ca793b2685492837b54a6c97b3245ca68),
(4164, 5, 0x6759c483ab2296c8b5a3748973a6bc245469a3b8257c47c269a583b),
(4226, 4, 0x7ab823c9654b53a6892c7465a3c82974b72356ba49c8),
(4228, 3, 0xb48ac72569337a65842c9ba6598723cb4),
(4256, 3, 0x9cab673825468b2ac5379492c5ab34867),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p704_0 : ∀ m ∈ d704_0.map Prod.fst, Done 4 ([52, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c704 : Done 5 ([52] ++ [704]) := from_cover_form_goal 1 4 [52, 704] (d704_0.map Prod.fst)
  [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 0, 0, 16, 0, 16, 0, 16, 0, 4, 4, 0, 4, 4, 4, 4, 0, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 16, 16, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 16, 0, 0, 0, 4, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p704_0))

def d2116_0 : List (Nat × Nat × Nat) := [
(2192, 13, 0x5ba9462c378a74cb295863956ab2487c3ac23497658bbc496357a82938c24b75a6763c824a95b268475a9cb33ca546b27897426c385a9ba7693542b8c724c368ba594a8b92357c6),
(2688, 15, 0x874c325a6b943bca59782667385ab492c76298c3ab5494a8c26b37559bca6423879786cb542a34c8263a95b77ab8236c4959578cba2463357a84b9c6285346cba7297ac28b65493a295b36c8747c8564b392a),
(4108, 7, 0x759c6a3b248c23894a576bbc6a3547892a729b63c4859c7a85623b48ac379265b4c579243b8a6),
(4114, 5, 0x3c58ab924767b364ca2859b8457c926a353cb6798a42cb58239a647),
(4162, 5, 0x83a7b69c4255b482c9a37652463a98cb727c9b8436a545632cb987a),
(4168, 4, 0x9ba52c674833952cb648a7465b3ac2798a7946c5b823),
(4176, 4, 0x824c7b3a6957b852a43c9626b745a38c9ac95784362b),
(4226, 2, 0x6b9387524cab25948367ac),
(4228, 2, 0x8b6c7a934257bc2384a596),
(4232, 1, 0x73a48265c9b),
(4240, 0, 0x0),
(4256, 2, 0xbc8a756249392a65cb8437),
(4288, 2, 0x829a73b45c68597c3b62a4),
(4736, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2116_0 : ∀ m ∈ d2116_0.map Prod.fst, Done 4 ([52, 2116] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2116 : Done 5 ([52] ++ [2116]) := from_cover_form_goal 1 4 [52, 2116] (d2116_0.map Prod.fst)
  [0, 1, 4, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 1, 4, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2116_0))

def d2180_0 : List (Nat × Nat × Nat) := [
(2320, 15, 0x5483b9a627c698cba53742b29835ac764943a7c6852bb7854c36a2982a67b345c9a2b6798c5437cb4589263a493ba6c78526327a84b95cc5b473296a884a67239bc594a58c7362b3b6c748592a9c68375a42b),
(2368, 16, 0xb46739ac5283c9a2b74856b65984ac32782596b34a7c6983ba5c27493c5274a86b24976c5b3a8c24a95b76382ba95c678432cb856a9743bca482369758936b47a25c267b35a984c39c6b8257a4a23679b548cbc95346a278),
(2576, 15, 0xca4972385b64625ba789c375c4368ba29672c8a9b345324976a5bc87a568b42c93637b825c9a43a4b78c259623986cb54a7856739ca42b976c42835ab8b6a793254c423a5bc68792476c93b5a8b8934a52c76),
(2624, 15, 0x7a5bc39684236bc942a7589352c7ba8648c6259437baa2678b94c359b7a83425c658472bc3a698c795a4263b3a5c4872b698476a5bc3297986bc2a34593c824b75a64659273bac8856a2c73b493a68247cb95),
(2816, 14, 0x387b659ca42562c98a4b37837b62c9a452546bc9a3878569c7b243a8a29547c6b378c2b6a94537c5a93846b24c8296b5a37428abc57396bc643a982757426a8bc3953968cb7524a62897354acb),
(4108, 9, 0x273658cba9496327485cab429bca37856a894b752c369ac5248367b5342a769c8b45793ac6b82728ac946b538ac674b9325),
(4114, 6, 0x4295368ac7b2c73489ab654ca35b679285c4a23896b7bc4a78356299b58a62347c),
(4162, 5, 0xa759c34682b3c245ab6879ac6742b5983b594a26c873c7593b286a4),
(4164, 5, 0x843256a7c9b9c6a7b85432a53c94278b6b263a497c8535c6ba78492),
(4168, 3, 0x2bc5a849763ab972c48635b7954c32a86),
(4176, 3, 0xa6c2347859bca8396b754247a8b2c3956),
(4226, 3, 0x5c63ba47298a3c2897645b7423b8596ca),
(4232, 3, 0x9b24856a37c2bc4a863795875b63942ca),
(4240, 2, 0xb5497a836c223a75c486b9),
(4256, 3, 0xb2a8456c97375832ca469bab946c87235),
(4288, 2, 0x6a87b934c256b9582a437c),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2180_0 : ∀ m ∈ d2180_0.map Prod.fst, Done 4 ([52, 2180] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2180 : Done 5 ([52] ++ [2180]) := from_cover_form_goal 1 4 [52, 2180] (d2180_0.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2180_0))

def d2240_0 : List (Nat × Nat × Nat) := [
(2816, 15, 0x2a89cb437569742c6b358aba45c968237a24c79b56839385a74b2c6389acb562742ca845693b77b2a94635c85a62c3489b77ca326598b459263c47ab8864a5cb973252bc6483a9757ab483c6298a6c24b9753),
(4108, 7, 0x7629854cab3b63582a794c62958ac74b39b85c7234a62b6a84c57939b843672a5c8b765942ac3),
(4162, 5, 0xa52694b7c3849386a572cba32b687549cc3a8249b567287a45c39b6),
(4164, 4, 0xa943b567c28427365c9ba8a5c3846b97293678bc2a54),
(4226, 2, 0x267b4893a5c986cb5a2473),
(4228, 2, 0x7a3b59c68428637b9c542a),
(4256, 3, 0x8724ba5c369b859a642c7325c96b374a8),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2240_0 : ∀ m ∈ d2240_0.map Prod.fst, Done 4 ([52, 2240] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2240 : Done 5 ([52] ++ [2240]) := from_cover_form_goal 1 4 [52, 2240] (d2240_0.map Prod.fst)
  [1, 1, 4, 4, 0, 2, 2, 2, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 16, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2240_0))

def d2688_0 : List (Nat × Nat × Nat) := [
(3328, 12, 0x976c835b2a4463c8a9275bca2579b864384b9a52376c849723a6bc52a4859bc736784a9c536b276289cba4537259bc368a443cb5769a28a6c5384b29728679b3c4a5),
(4108, 7, 0x947b852ca639276bc5348ac94276853ab2b68a395c74a7264cb39588563b47ac294538c79b2a6),
(4162, 5, 0x6c29a87b53453bc62a94787b5ac498362bca7943856293584b6c2a7),
(4164, 4, 0x9a7cb634582a75b486c293c9327b4a8658c69a43b725),
(4226, 4, 0x9a74356b2c8b297356ca8425a79bc3468923485c6a7b),
(4228, 2, 0x24b5c63a97849a58b62c73),
(4256, 3, 0x5246ca3879b8462537ba9c8c97b63452a),
(4288, 4, 0x285ba93746cc5836ba27498367ca59b2448a97b2563c),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2688_0 : ∀ m ∈ d2688_0.map Prod.fst, Done 4 ([52, 2688] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2688 : Done 5 ([52] ++ [2688]) := from_cover_form_goal 1 4 [52, 2688] (d2688_0.map Prod.fst)
  [2, 2, 2, 0, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 16, 0, 0, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2688_0))

def d4108_0 : List (Nat × Nat × Nat) := [
(4114, 0, 0x0),
(4162, 0, 0x0),
(4176, 0, 0x0),
(4226, 0, 0x0),
(4240, 0, 0x0),
(4256, 0, 0x0),
(4288, 0, 0x0),
(4736, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4108_0 : ∀ m ∈ d4108_0.map Prod.fst, Done 4 ([52, 4108] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4108 : Done 5 ([52] ++ [4108]) := from_cover_form_goal 1 4 [52, 4108] (d4108_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 0, 1, 4, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4108_0))

def d4162_0 : List (Nat × Nat × Nat) := [
(4228, 0, 0x0),
(4232, 0, 0x0),
(4240, 0, 0x0),
(4256, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4162_0 : ∀ m ∈ d4162_0.map Prod.fst, Done 4 ([52, 4162] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4162 : Done 5 ([52] ++ [4162]) := from_cover_form_goal 1 4 [52, 4162] (d4162_0.map Prod.fst)
  [0, 0, 0, 0, 1, 1, 1, 1, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 0, 1, 4, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4162_0))

def d4164_0 : List (Nat × Nat × Nat) := [
(4226, 0, 0x0),
(4232, 0, 0x0),
(4240, 0, 0x0),
(4256, 0, 0x0),
(4736, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4164_0 : ∀ m ∈ d4164_0.map Prod.fst, Done 4 ([52, 4164] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4164 : Done 5 ([52] ++ [4164]) := from_cover_form_goal 1 4 [52, 4164] (d4164_0.map Prod.fst)
  [0, 0, 0, 0, 1, 1, 1, 1, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 1, 4, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4164_0))

def d4226_0 : List (Nat × Nat × Nat) := [
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4226_0 : ∀ m ∈ d4226_0.map Prod.fst, Done 4 ([52, 4226] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4226 : Done 5 ([52] ++ [4226]) := from_cover_form_goal 1 4 [52, 4226] (d4226_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4226_0))

def d4228_0 : List (Nat × Nat × Nat) := [
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4864, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4228_0 : ∀ m ∈ d4228_0.map Prod.fst, Done 4 ([52, 4228] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4228 : Done 5 ([52] ++ [4228]) := from_cover_form_goal 1 4 [52, 4228] (d4228_0.map Prod.fst)
  [1, 17, 0, 0, 0, 4, 20, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4228_0))

def d4256_0 : List (Nat × Nat × Nat) := [
(4416, 0, 0x0),
(4672, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4256_0 : ∀ m ∈ d4256_0.map Prod.fst, Done 4 ([52, 4256] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4256 : Done 5 ([52] ++ [4256]) := from_cover_form_goal 1 4 [52, 4256] (d4256_0.map Prod.fst)
  [1, 1, 1, 1, 0, 4, 4, 4, 4, 0, 0, 2, 2, 2, 2, 2, 2, 0, 16, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4256_0))

def d4288_0 : List (Nat × Nat × Nat) := [
(4864, 0, 0x0),
(6148, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4288_0 : ∀ m ∈ d4288_0.map Prod.fst, Done 4 ([52, 4288] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4288 : Done 5 ([52] ++ [4288]) := from_cover_form_goal 1 4 [52, 4288] (d4288_0.map Prod.fst)
  [1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 0, 2, 2, 2, 2, 2, 2, 0, 16, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4288_0))

def d4736_0 : List (Nat × Nat × Nat) := [
(5376, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4736_0 : ∀ m ∈ d4736_0.map Prod.fst, Done 4 ([52, 4736] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4736 : Done 5 ([52] ++ [4736]) := from_cover_form_goal 1 4 [52, 4736] (d4736_0.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 0, 0, 16, 0, 0, 4]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4736_0))

def d6148_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6148_0 : ∀ m ∈ d6148_0.map Prod.fst, Done 4 ([52, 6148] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6148 : Done 5 ([52] ++ [6148]) := from_cover_form_goal 1 4 [52, 6148] (d6148_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6148_0))

def d6208_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6208_0 : ∀ m ∈ d6208_0.map Prod.fst, Done 4 ([52, 6208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6208 : Done 5 ([52] ++ [6208]) := from_cover_form_goal 1 4 [52, 6208] (d6208_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6208_0))

def d6272_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6272_0 : ∀ m ∈ d6272_0.map Prod.fst, Done 4 ([52, 6272] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6272 : Done 5 ([52] ++ [6272]) := from_cover_form_goal 1 4 [52, 6272] (d6272_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6272_0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem complete : Classical.choose (cover_form_goal 1 6 [] [52]) := cover_of _ _ _ (by
  simp only [List.forall_mem_cons]
  refine ⟨from_cover_form_goal 1 5 [52] [76, 140, 194, 196, 642, 644, 672, 704, 2116, 2180, 2240, 2688, 4108, 4162, 4164, 4226, 4228, 4256, 4288, 4736, 6148, 6208, 6272]
    [0, 16, 0, 16, 0, 0, 16, 16, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 0, 16, 16, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 16, 0, 16, 0, 1, 1, 1, 4, 4, 4, 0, 1, 2, 2, 2, 2, 1, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 16, 0, 0, 1, 4, 2]
    (by decide +kernel) (cover_of _ _ _ ?_), by simp⟩
  simp only [List.forall_mem_cons]
  exact ⟨c76, c140, c194, c196, c642, c644, c672, c704, c2116, c2180, c2240, c2688, c4108, c4162, c4164, c4226, c4228, c4256, c4288, c4736, c6148, c6208, c6272, by simp⟩)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1.H1 := StarPairSearch.complete
