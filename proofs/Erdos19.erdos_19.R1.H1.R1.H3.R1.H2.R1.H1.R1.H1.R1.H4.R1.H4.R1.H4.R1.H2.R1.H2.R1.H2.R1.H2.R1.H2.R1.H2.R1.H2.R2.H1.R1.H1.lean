import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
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

def d176_0 : List (Nat × Nat × Nat) := [
(194, 52, 0xb3a29c78654a368b795c42a548c763b925c632b8749aa369842c7b58b4c63a57928c6957a342bb36724a58c924c8a365b799762a45c38b5789b236a4c4859673abc297b3c8246a5b9438562c7aca974b35862ba3c4829765748b93c6a52359b76c28a454783629bca46a5b2893c7274c589a63b593c6a48b27bc3628a459724c6ab57398b6398a7452c7c4982b6a5342ca7b38596c2974b35a68739524b8a6c2b6c9a3874574a96bc583223489bc567aa3489b2765c2754a9c638b9742b5a38c6975ba8462c33ac94b25768259a78c346b26489735cba5b8634a729c2a5684c397b59b643c2a78b295c684a3732bc4978a6538c5ab74629bc5a428739648cb3a69527b7c3a6284957294cb35a68a263b9584c75b2c6a98347c42376b85a9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_0 : ∀ m ∈ d176_0.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_1 : List (Nat × Nat × Nat) := [
(274, 47, 0x24b9ac537869b28c76a5436c58247b3a976b9c84a352724a3c986b5c27a3b486597c365a294b869bc72384a56823b947ca5c574368a9b295b46ca387226498cb57a37a8324c5b69ba52c4937682b9573c4a867a382c9546ba43c68957b2ac9273b6845a783649b25c74635bca2899638724ba5c35274bc68a943b9c2576a8923b7c5486ab387c295a462649a7b835c32ba8567c49c632ba74985629738ab45c829573a6b4c2768c5b43a9c39572a4b6843672895bca7659a82c43b8a596324cb78c36257ba497295b8a463cca9526b73485c2438ab697a83bc5426798537b94a26c8276349cab5b5a72c94683c98752ba6438256ca94b37a653c249b78965a3b472c8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_1 : ∀ m ∈ d176_1.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_2 : List (Nat × Nat × Nat) := [
(276, 42, 0xc9a4b782653b3956a8274cc8346a5b29742978c635baa984736c25b9b86753ca24a8726c94b53c23b5a478964ab89c53672b4a37c95268abc78254963b2a93456c8728c695a437b97c632a85b456c8b2a79345c63ab49827473bc956a2889674bc25a3ca97362458b5c3846b972a823a6597c4b8295746bac3a745c3b8692c42378ba69552c89ba367427c6b43895a52ab69847c3a73c56b2984cab42365879957683abc425b697a42c389b5a6c42738a39b8576c4293687c524bab825934c6a7ca84b736259b63972854acc9b728356a44893bc5a2768c7a95b23468263b5ac749524a8b936c7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_2 : ∀ m ∈ d176_2.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_3 : List (Nat × Nat × Nat) := [
(292, 49, 0x7536bac2849378a45b62c9a9cb63542786279438bc5ac6b2845a73935748c2ab962a859c7364b4367bc85a29938a7462c5b4b9c5a32768738b642c95a9b3562c4a78895a63742cb49836725abc52c47b6839a4963cba5872b7953c48a62938a62c574b965a3c48b2765c82374a9b6c47589a3b298746c5ab3234c68b75a9287a2c49b653ba3295784c6783645a9cb2827acb94563bc7a836452927a9835c6b474a382b9c6542cba65938747bc9532a688c63ab79245b796a4852c3596a3c42b8747b3c856a2987cb926a345629854cb73a23457ac68b9574ab392c68283a6c479b5896a35b247c6a59b48327c975a8632bc42856c97a34b294cb8765a38973bc6a2549365ba8472cc5b96a24738)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_3 : ∀ m ∈ d176_3.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_4 : List (Nat × Nat × Nat) := [
(322, 44, 0x9786c4325aba49628b537c4b6c8795a236c38a5249b7c9867b34a523c94a52768b3a84bc952764ac7289635b76ab28345c972b39854a6c84c32967b5a57b89643ca25b3a862749ca7c936b8245ba9574c6823842365a97cb379546c2ba8a94b7c82356794b58623ac762384c95ab8c7a9b5423689bc24653a78a693457b2c4ba3827c5963c5a7689b2427b5a39c486829543b6a7cb93276c485ab8945a6c372b85934c62a73a87549bc2635c7a8b49268c9724b6a53c87b5a4639257c263849abb3947a6c85245839ba67c268a5b7c23943a2b7469c58a38769c452b267ac8b3594648c392b75a547826b93ca7a95b63284c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_4 : ∀ m ∈ d176_4.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_5 : List (Nat × Nat × Nat) := [
(324, 40, 0x359b6287ca475c34a298b658cb7a294369b538a6c724c45976328ab936c8ab4527584ac6b93276259ac48b3782b6a5749c32a6b7c584398964723bca5ab5963842c737ab24596c82973b685c4a47ac95b6328825ba9746c39452bc38a674a3b5972c6884327abc659b76945c32a8459a6c8b2376879c3a524b459b2c67a3896587243cab465a2798cb338b47659c2a97c53a8642ba387569cb24c54283b9a766a593cb4278c837ab54629a4387259b6c2645b89c37a27b5834ca69a93862c57b4c792a34b685473c8ba6529823abc954678267bc59a3448cb3a92576)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_5 : ∀ m ∈ d176_5.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_6 : List (Nat × Nat × Nat) := [
(328, 44, 0x48b9a2376c5549a2cb6378c7b93856a2498237ca564b6759432b8ac4a529c6783b658749abc23cb956a2438736c284b795a2394b8c56a7725963ac84b9a5c823b467b8453ca96725736482ba9c753b289a46cc8a43952b7672ba356c849b986c73452a9ac832b6754ba96847c53247ab69385c272a943c56b87295bc68a43285c9734a6b9b7a85c2346739586a4bc2926b58a4c373ac59b842676983a2754bc8c637a9b524b8952436ac7729568b4a3c93c7a45b86232cba94856754ba79836c2b2a653947c8b2a685349c7b54367c2a986ca78352b49b569a48c7324a9c35b678226bc47958a352ab79836c4974acb52683)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_6 : ∀ m ∈ d176_6.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_7 : List (Nat × Nat × Nat) := [
(336, 41, 0x548cb236a97258c47b396a8ab659723c468a7493b52c52b36ca9478368acb427594a586b97c32478b2953ac6ab5c6273498a9b78246c53ab67243895cb23a9586c4767c2498b53a7ab39c46852524a3b876c95b3a6c2497852bca6487937a69cb48532bc89a4376523546a7b9c28495b2678c3ac924875b63aa6853274cb9c78345ba62942ac378b59679a46532b8cc924b37a56837c94ba28657ab28435c698cb792a5643b6439a875c29578243bc6a829354ca6b72354ba98c6797b6c2843a5876359c2b4ab69457a82c36584729ab3cac86b39572482763b9c54a3b649a85c27)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_7 : ∀ m ∈ d176_7.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_8 : List (Nat × Nat × Nat) := [
(530, 48, 0x4c5a8b96723397abc25684c96b82357a4c9b8a3456728ca76b953246384b9a5c274b83672c59a93bc8a746254853a7b92c69386254ba7c7c9b5384a62a58742b3c96c73a84b95268bc2593a74667a532894cb29a67b843c56c3897a4b526c83952a7b48c36b75294aa623b9845c7c6382b4a95762ba357c849b63a482795c25cb48369a75487a3b92c6c742a39b658b92c867a3453628c59b47a3b28c6947a553c24b786a946bc3a957822b59ca73684658379ab24cc68ba749532937a8c2456ba75964b28c343a89bc6275259438c6ba795cb2a86473ac67329b8549238a46b5c72a6b7384c95a3958762c4ba749b8365c237ba842c65972896354bca3c8a9b67524872b5a39c46)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_8 : ∀ m ∈ d176_8.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_9 : List (Nat × Nat × Nat) := [
(532, 44, 0x637a4259cb88742a3b96c545372bc69a8c53a78269b4c37a26954b8cb725a89436864c95a72b39a3c48276b5ac4b5927386628973a54bcac4b3275986acb9836452748cb5a96237ab79c5238646549a7bc38247a593c2b68b376c859a243546bc7a2989b748a625c3b7a69538c24268c75a34b9b69527843ca39c2784b5a62a9bc547638b386a79452c9b326ca45783b7a42598c6a29865734bcb4a38c579262a86bc94573976b84235ac8ca56b743295b7c6384a927928c4653ab486ca7b95325c362849ba7a34c572b968b8a54932c767a93b485c62a64c923b578ab572649c389b836a527c4b25a4c78396bc59287a364)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_9 : ∀ m ∈ d176_9.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_10 : List (Nat × Nat × Nat) := [
(548, 48, 0x93857ab4c269b768a34c52937842ba5c6c5a42863b97c8634a792b52563c8ab47998a453cb76236b97c4258a4c8b6259a73a7638b4c59295648bca723846ca92537b867a2359bc4ca3256b497838769bc524aa263b5748c9a248653b79c45c687b9a32528c96a3b47a2679584cb3c74632985aba8c495b26735c3679824ab729435cb8a6a295786b4c32bc68437a593759ba46c2882597ac4b365b947ac863248bc673952a89bc643a752c4b968273a56a8495b327c27a354c698b973a6c248b575b348c29a6964352bca78453b792ac6848bc5a3769297ab2c54683a792358b6c4735c942b86a7459628ab3c729463cb85a3562cab4798a7849c56b2336cb47952a89873426bc5a),
(578, 44, 0x9a573b642c82b4a6c38759b58329c746acb2a945683765a7c98324bb83a6c4279554b2a73c698c37a589624bc72498a536b2783a4b56c9a25c38497b6a5b8437c269589ab276c346934ca58b27c85794b3a6258429ac376b529b8376a4c4ca685329b7c3894257ba6c29486a573bc63759ba42826cb59a4837c5b93a68247a4968352cb7a8b67c942536395748ba2c75b29c4836aa324c8b659727c65b9a38429bc48653a725b348c69a78ab26c375495498c3276ab9c3b5a62847b7429c5a638827965a34bc975ab43c862582bc374a9663b98a452c7237ac9584b6573ab49862c935a8642bc79c5834726ab4b985a7c326)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_10 : ∀ m ∈ d176_10.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_11 : List (Nat × Nat × Nat) := [
(580, 40, 0x6243cb98a5753c674a98b2b54837a92c674839cb2a568476ba3259c9a2538c74b65b84ca297369a8426c3b75479a35b6c28ba32489c7658c97a56342ba39c28674b5937524bc8a6b93a6428c57594b7a68c23c5b9243a86724c6a38975b267bc93845a7b58ca294364836b2ac579ab63285c4979c86754b32a987634c2ab54ac938b576289bc67234a5c297684b35a52a6983c74b72956ab38c4573ab6c8429573a46c829bb29c768354ab68a49c73524238bc9a7657549b6ca823cba3257986426a7b5c894392a35c6b478b675234a8c98263a4795bc9724c56a83b),
(584, 44, 0x42b8c956a37bc2568a74399725a6cb8343476b8592ca2ba498c6537389b7a5c4629b685a37c24c3872b5694a42c7389ba569a8426c573bc49b356782aba4972586c3c3a496572b8263954ab78c2b36a487c593a9425876bc826ac5439b7695b34872ca82a4975c6b36978a3452bc672cba85943b469a735c28927cb58463ac5478b362a948635bac27937ab645c982c54a2b783695cb489a73263658ba92c745794ac6238bba6c2543789976b85c234ac925a4368b7c5294a3b867b7526948a3c425ac368b976a589bc327458cb4a926737c8b9562a3457b2c948a637b9a63845c25c9b8a467236c7b853294a6a5b8c94273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_11 : ∀ m ∈ d176_11.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_12 : List (Nat × Nat × Nat) := [
(592, 39, 0x549723ac6b8879bc5a3264926ba78c543a769843b2c52b9c745368a2ba584693c7b95c8a324673c2758b9a649683bc4a7524759ba63c282859743c6aba4685b792c39c567a8342b3b892c574a692856b73c4a357c2b46a895b26c78493a79834ac625bab9432c5786379b5c6248aba789435c62632b89457ca79bc234a85692768b53c4a2763a98cb54c976a54b8324793ac82b65365a48b9c277cb3596284a7c265a8b394593a6472c8bb35476a289c67bc92843a552768a349cb792b54368acba6349785c27985bc4236a8293a754bc6a652c4b3987),
(642, 46, 0x49a6b52378c685bc324a97b8c2953a764c5b3987a6246795842ab3cb9423758ac6397c58ba6243a78b2c54692c945a367b8527a8463bc968493725bca9a547862cb3c2475a3b698456738cba92a2c4357b68929a7c4856b36ca43b879253859b462ca786c29b7a3547985a423cb69ca36b87524a463c982b5747a69532b8cc42376b85a9ab5978624c3c63b487a5298624cb57a3926837acb4597324ca568b97325bac6948c954862a73b648c2375b9a3568a9c7b4293475acb68279c53624ba8a63b294c5878ca3954b726b8c27a3594689a467253bc46a3cb8752925743986caba54967b32c8c7934652b8aa7c35842b6987a32456bc9c7263a549b8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_12 : ∀ m ∈ d176_12.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_13 : List (Nat × Nat × Nat) := [
(704, 42, 0x2ba854c793674b5239ca68b76a48925c33468bc75a92c4a86b973529c87425ab36586a7b32c4975c824369ab93b687c254a465b329ca874982c7b56a356c4a7b8293b48732a9c6592cb765384aa7b6954832c48a327965cbba94c56387225cb397a468738295c6b4a4276cb38a957564ca8239b98a4356bc27b9863452ca7425ac678b93b9843c256a7b9a87c46253b43a52c679884c62937b5a762c843b95a629584bca377acb34268599b5c6832a7475649a8bc23b654a89c327bc7a23985466ba297c4853285973ca64b938574bca264ba3895c627b74563a298c57b6a4293c8b842765a3c9),
(770, 41, 0x85b239c7a6456c23a478b982547a6cb396b84a7952c3bc7963245a896852473cbab4678ca5329b8546c3a97295b86743ca27cba3486259b46957328ca63bc297a5848ab47c9235638c572a96b46295ca8374bb63c748952a452b37ca986869547a3cb2cb85a4962373a5c849276ba7b45c923867cb6a25398464c82b35a973ba5986c42786c2397b54a283b4c9a6573c695ab27484679a3cb852384ab9c6572356798bac242ac83694b75ba856c94723627bca95843675bc3942a88623c5a47b997832c6a54bacb87392645746c3a9b825b9782a35c46a359b2c6487857329bac64)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_13 : ∀ m ∈ d176_13.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_14 : List (Nat × Nat × Nat) := [
(772, 38, 0xa9c6b375824764b39a8c256894c7a3b52234895c6b7ab234c68a57934578a69bc2a967c235b8483592b647acc7954632b8a524a76c8b938acb2476359725b3894ac6ab597c43268b7a39c52486a2b734685c94a398b76c52ca7b24358693726cb5a984927acb86345a23c48956b73ca9247856b5842b793a6c84a56b9732c8cb63259a7459a6bc48723bc87435a62969bc874a523259b786c3a49a6582c734b942c735b8a664c27538ab9a8456b9732c569843a7b2cb732c9a64853c48a529b769384bca567287a56b3942cc37a89564b2),
(776, 42, 0x984c67a2b53627a3c5849bac87b943625b589c46a72376b5a824c3942389c567ab478a6b3592c479acb583266259b384ac7ab59783c42645372bc69a8ab4235697c87294a3658bcbc2439a7865574ab396c28c5389b467a297423bc658a65a7b9c423838b25674ca9837a2c95b46728b6394a5ca843c567b2948a3c659b27c24ab379685b763a52c849bc946a35287856394c2ba782457693acb4a3895c672bb548a3792c67a5968c3b249acb42867539c6b857243ac9b856374a25a68c3b4972a7542b3896c24637b8ac95c47b9a568328a4c2b39756276c38945aba45698b27c37c5964ba823)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_14 : ∀ m ∈ d176_14.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_15 : List (Nat × Nat × Nat) := [
(784, 37, 0x34cb7a695828bac34562979a58673c42b42a9bc5637847b985a62c357934ab628c2483a6b975ca459873c2b6793482a5c6ba2837c9b546c68a35294b75c8639b2a7482637a5c94b97a8326c5b4b4967ca25383a45b72c986526bc498a372573684ab9c293cb85a46764a95832b7c473bac5628979bc836a4526a5cb492378c52b68739a4473cb958a62b749ac58623276c4b9a835ba632587c496a9528b734c9b5a6c4237847cb8a39562c5b394862a79b84a65c7235a38462b9c7286497b35caca948b362578cb7963452a),
(800, 42, 0xc28657ba93496c5327a8b43678a4c9b25267a85c3b49837ba295c46b2a38c965479785426ac3bbc236945a78c463a2758b98c637a592b479826cb435a42cb3a57698bc98756a4234c3a289b5675724abc389639b46ac28576c792583ab46b7a539c8427c95ab24638938427a56cb836724bc95ab852c76a394425ab3c86977ac426b83595a9c3b48762b6c43295a788c7ba69524359384a762bc8463a7b95c2a2678c93b458a36cb245795b26a749c3898c74b53a628c6a24539b7a9b27c648537895cb246a342cab3586975c38a427b96ca92483b765cb953642a785846bca237935689bca247)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_15 : ∀ m ∈ d176_15.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_16 : List (Nat × Nat × Nat) := [
(832, 36, 0x67ca295b8432b657394c8a395b7a2846c8a3c45972b6387c2a6459b724a9685b3c75c426a938bc74a235968ba6b432c79589cb37458a627acb284635975b6842a39c2936cab78458c596a2b437896c5a432b7c53b987a426ba492c5638775b98346ca22794c85a63b4c8b29a3756b4c7a628359c97648ba253573a84c2b698365a49b2c7837c2a94b65c76853ba249c2637a958b462a359b784ca986b25c47329a3b6845c79b38c5724a65396a784b2c9275ab83c46b35946a782cb96a2c84357c5b294368a7),
(2068, 21, 0xb987543a6c27a8b946253c36a5b9478c2a35c928b7648b97a53462c27c68b4a9359b68a237c45c8b72935a466c98a473b527c95a48b632c428637b9a5a79b653248c8b967a34c257b9684235ac428b9357c6a846c7325b9a84b763ac9257c59a48b632785924b3a6c46ab8357c296a9b83c7542),
(2116, 22, 0x6852a39bc47b9364827c5a78c54a6329b8ab63c7259479862c45ab3364a72b98c559346782cba9a8724b356c98cb3a5746282765b39a4c654a27b98c3a824b63957c2597683ac4bb542897a36c53482976cba52b849a736c8ca657492b33962b8ca754a23846975bc974268c3ba562ab5879c4384bc9673a52),
(2128, 20, 0xab968352c744cb8a536297c649ab83572965847b3ca29c386a5b427a5486397bc293cb8a562475a3b29c4867b8597ca6432a43c6725b89574abc62389c5b9362478a62ab587394c26a453cb798895a7264bc38cb9246357a7c83264b5a99c5324687ab564a279bc83bc945236a87),
(2240, 22, 0xb857ac496233a76b459c28876a5cb492326b374c59a8856924bc73a65c8a79324b42ab7c5839674c259a3b868467a3592bca5c36248b9784a36972bc5254c7a8b3698652a39b74c39b2c84a75685a369c2b4742c6a3b9578796c28453abc34256b87a9287b549a3c68b6ca2954738ac62b43975672ca3954b8),
(2308, 18, 0x428acb65739a6b974253c8a298b3c5467c53b82497a6c6b453928a7b758496a3c28b936572ac4237468b9ac529c748b63a58c42957a63b369b47c52a8b9436782a5c5c3a9b47826b645237a8c9a73c95b8462bc953246a87ab43596782c84793ac2b65),
(2320, 19, 0x945b82a36c725ac834b679837625b4c9ab7483956ac224c683ab5977386bc95a425b76843ca927a6bc9328458436b7c29a523bca9854767ab8c645329a25689b73c4bc493268a7579b6435a28c74b38659ac27ca654832b936bac249578895b67324caa76b542c389),
(2368, 18, 0x473ca589b627c3a4b9285674a95b863c2c437b2a58694836a527b9cc64b59728a39378bc6452a843659b7ac248cab5367927986a3b4c2556849bc237a9a8546723bc56a427bc3983ac76b842596bac539784224c658a79b3732984ba6c5c2b385497a6),
(2564, 16, 0x98c67534ba23b27a5c8496b569287a3c472a35c89b64b2543a89c67ab678943c25bc28597a364673c495a28bc5748b362a9465a93b8c7238a9765c42b379c842a5b6c938476ab5286259ba473cbc9625874a3b26c5349a78)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p176_16 : ∀ m ∈ d176_16.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d176_17 : List (Nat × Nat × Nat) := [
(2576, 17, 0x268cba74935c32b4a598677962c3a58b448c267a93b58a23bc75469b2537ac984628a695cb374ba4c36597282a943b768c52356c49b87a42ba57c3896b254c67839ab6945287ac378953264baca76b92483c59a785b236c4b9863452c7a),
(2624, 18, 0x9c6a74328b55a8734269cb276384abc5942bc635879ab9857ca43629a3b256847c34acb26895782679b5ca3469ab5874c32c78ba345629b96a3482c75856a429b73c3a95c8246b7b23a6c574898376ab24c5936cab428579396b82c475a7a85bc96423),
(2688, 17, 0x2cb5638a497b86ca349572b9a54632c8763849725bca93cb84a52679a57864b32c753b9826ca447bca6239584a75b932c688a42bc753962a8394b5c6785c6b9247a3b2a38954c76ca3b582974697c64a325b8b2ac4967385b736a42c859),
(2816, 17, 0xc74b2a569839b3a84526c753674ac8b92a259736b48c4c82b63975a96ba8c47523a94c5b836724978a65bc23b75a4982c639762b5c843acb593627a489248a53b76c7bc94582a637b54a2896c342bca758693b4367ca5892469b5837c2a),
(4114, 6, 0x239bc4586a7c94a2b68735756c24b3a8975c2386ab49548736b9ac287b6c295a34),
(4116, 5, 0x27ac59386b4783b46ca925b7a4236c859b56c983a724276b849ac35),
(4132, 6, 0x983c6a5b472a96b72854c353cb6a49827892b743a56c46b9c32a857a876c35429b),
(4162, 3, 0x3a6c94572b87ab6c489253572bc8963a4),
(4164, 4, 0xbac683254978936b2c574aa39b84756c2467925c3a8b),
(4168, 4, 0x89762435abcb96a285437c4ab39285c67bc23a697458),
(4176, 3, 0xb9863c5274a4a8cb9725638c42a7693b5),
(4226, 3, 0x98c67a435b2453cb87926a2598a47c3b6),
(4288, 3, 0x45738b9ac62796c42a538b237cb64859a),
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
theorem p176_17 : ∀ m ∈ d176_17.map Prod.fst, Done 4 ([140, 176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c176 : Done 5 ([140] ++ [176]) := from_cover_form_goal 1 4 [140, 176] (d176_0.map Prod.fst ++ d176_1.map Prod.fst ++ d176_2.map Prod.fst ++ d176_3.map Prod.fst ++ d176_4.map Prod.fst ++ d176_5.map Prod.fst ++ d176_6.map Prod.fst ++ d176_7.map Prod.fst ++ d176_8.map Prod.fst ++ d176_9.map Prod.fst ++ d176_10.map Prod.fst ++ d176_11.map Prod.fst ++ d176_12.map Prod.fst ++ d176_13.map Prod.fst ++ d176_14.map Prod.fst ++ d176_15.map Prod.fst ++ d176_16.map Prod.fst ++ d176_17.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p176_0, p176_1⟩, p176_2⟩, p176_3⟩, p176_4⟩, p176_5⟩, p176_6⟩, p176_7⟩, p176_8⟩, p176_9⟩, p176_10⟩, p176_11⟩, p176_12⟩, p176_13⟩, p176_14⟩, p176_15⟩, p176_16⟩, p176_17⟩))

def d584_0 : List (Nat × Nat × Nat) := [
(642, 48, 0xc75a8b624938cb45269a7324a93b6c5879bc6a48375276452cb3a89c495b3a672828637b9ac544a596283c7bbc893652a476c79835a2b47583ac9246b7b23965c84a89632ba5c7489b25a743c62745a398c6b67a3b42c5988759ba243c6a2835cb49676ba5948732c7a52c36498bba6795482c3239b574a86cc7a5326b9483268ba945c78934c6b275a38c6a54b92795246738cba7a9c2386b45c738a9b24655794ca62b3869bc34258a7b54c28a63977c9b46835a28463b7a295c4c69a35b7287895c23b64a7ca9836b245953b6a4872c8b6324ac597796c84ba253b75634a29c8573649a82cb594876ab2c3678cb25a9436c29457a8b397c35ab28645b2698473ac4759c3a6b82),
(656, 44, 0xb57a86492c348c73b65a293b87462c9a556bac4897236b2c4895a376c5947b328a92458ca36b797a4c5b86233ac24b95768976ca84b3529754a38cb625c723a8b69479c3864ab25c726389b4a5c695b7a328464a5238b97c6a539827c4b35849bca726b6c725498a3a259b3476c87358c2ab4695324c89ba6779c624b3a8536274a59b8cb65238a49c7c97b83425a647386c59b2a97a584c36b252c73ba648979256384bac9b2568a437ca5947862cb398b3c5a74627c5a3864b297b85c296a43b62c5a48973c8b745a936289746b352ac25bc64398a7b72a386c5944267bc835a93564acb9827ba24679538c79b358426ac)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p584_0 : ∀ m ∈ d584_0.map Prod.fst, Done 4 ([140, 584] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d584_1 : List (Nat × Nat × Nat) := [
(770, 44, 0x42c6b3a9587976c4358b2a2376c5b84a9b5c3284a96779238ca5b46726c5894ab33b24c6875a993b4c582a763ab9562c78467a5394cb28c82b9a74365b6745a8c239ca76392584b85247ba6c39ac9b42768533bc682a794546bc59a2378a723b68495ca98b325c764c2b694385a797cb45836a2529b36ac7488b64c29735ab6483a975c29258ca6374bb7c35a9842676c458a92b3bc7a386459242769a35b8c678cb25a94324386cb75a9b95a26743c89467bc5832a7a8b39c5462938b6a5274c69387254bac39c6ab752482a394687b5cb462c37958ab28437596cac29573a46b8b786a4352c9bc543a82967c768329ab45),
(772, 40, 0x5b2a68943c7642cb98a57369243875cba63578429acb392ba786c54c5a62b839745b639ac48724a953bc27687624958bc3a3986cb7a254c9746b8523a82a96c53b745784bc23a692b594863a7ca65924c378bc47836a529ba273c9856b47c84956b32a49a563b2c784236597ca8ba7c36492b856b7a845c239c2a39b6485779cb36452a8279c648a53bb746c358a29ca4b2876359b3594862a7c83a62b97c54574ab98236c89c3a725b46cab92354678b36a742c85997cb86245a3679c458a23b4537a9cb6823a2b8c697548c63957b42a9c3a5286b74c538b7264a9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p584_1 : ∀ m ∈ d584_1.map Prod.fst, Done 4 ([140, 584] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d584_2 : List (Nat × Nat × Nat) := [
(784, 39, 0xa453879bc26965a7cb32842cb4583a9764367c85ba9282a9375cb467b36a82c5949c38a47b5266a5984b7c322384b695a7c85cb72a6934a3b467259c823c7496ba589a5c378624bc3582b649a76438c925ab78a679523bc4c57a246b389b849726c3a5bc7a52489635c7a268b49359c4a32876bca247586b93462a3857cb95937a82b4c6672c85b43a97c5649a28b349c8b75a36282a37b549c696a538c742b65b7984c23a97b8c4a65238c39b47625a238bc64a9757495263ac8b462ab758c392a635978bc4384267abc957ac4b3952683b5c26497a8),
(800, 42, 0x849572ab6c3bc49a5267838b7a94362c592c6a75b8432c98a35476ba6b945c8237847a5632bc9c964b3827a5482bc637a95bc5943687a227c638ba9452bc3a6794858c6425b37a958436bc7a29c8a764b2593c859473b26abc3982745a68645927ba3c7a923c4b865c795368b24a9284735c6baba3c2695487b89576243ac3ac62b49758c8375ab942648b2a63759c8ca364972b57a245896b3c7382b694ac589cba675342c5489b2a76387236bc594a89735c64ab29746cba2583524a7bc6389a23496c8b57648b57c29a372c8a56493ba6598c27b34723ac98b64597a438c56b2796b38a524c),
(1282, 28, 0x79a5632c4b8ca87695423bc3789a5b4622947a38b6c5c5293786ba4426857ac3b96987b543c2a958673a24bc387645b9c2a953cb6a274885a27bc36492967cb853a43bc4657289aa6384cb2975246c58b73a97538b94a26c385a72c96b49b4635827ca8795cb632a4cab942576388732c65a94b32895b476ca8b95376c24a9c86b5432a7c7945a83b62cb3594a872686cb3a5297429b38ca4567)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p584_2 : ∀ m ∈ d584_2.map Prod.fst, Done 4 ([140, 584] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d584_3 : List (Nat × Nat × Nat) := [
(1284, 26, 0x47932c8ba56675c9823ba4ac596b7243852ab7468c932736859cb4a72bc49863a5a3bc594678247926bc5a38b28436597caca426b978357923584acb67c53982b6a45c68a7492b3274c659a83b6245a8bc793c842b9a356747639a52b8c93a64c827b5b9c645827a3b29835c6a47c87a594623b84759362acb27a6483bc597294b386c5a42cb7538a96b9c3a284657),
(1288, 29, 0x3ac78659b4238527c469aba73b26548c92863b9ca457c395ba784625c432ab7986649783bc52ac4b685379a289c6ba75243a6293cb78547c593862a4bb978a3c65244839bc27a6589a6cb75243ca42b78536939782c65ba4a254b6983c7c84b9253a6737b45c2698a475a293cb684b53c796a2848a36c72b95264a7583cb9a976c3b54827968bc3524a573c8a6249b4ab32795c682a8cb5476392bc648a9537),
(1296, 26, 0x83b7529a64c42389ca67b57c82956a4b3ab9467c82537a65c48b9328ab5943c762b95c48a7326c659824b3a7c782b9643a57ca5b2983649a76cb832543a249bc57687985bc2436ab47236c8a59238c9b65a7482953a6c74bb76ca8234954873c5b269a459c87b3a62392b7845ca6c39b5827a46cab743852699b5c368724a985b6423c7aa23569c48b7927ca6534b8),
(2068, 21, 0x74c65b382a96c9b853724a42637958cba9cb6843a2754abc5273689a587b6c492372485639bac8ba723496c5b7463ca8529976ca5b24839768c4532baba4957263c8479a3b58c26bc364287a5976238b49ca5836c24579bab5a326874c952b39ac74862736c59a8b48c4b759a6233ca582b6947),
(2116, 20, 0x485967b3a2c2a3594c86b72649c8753ba9c5a68432b75a968b2c347b82a976354c7c953862a4ba3c867429b585c36ba27499b6735428ca3476952ac8bb93286a74c527cb459386a46c3b9a758283b7a92465cb28934a65c752b86a9c473b7934ac85263927c684ba583247bac659),
(2192, 20, 0x78a5cb23694bc2496a7385723bc6498a5a24679358bc6cb3598a472b749a3568c252ca987364b4735a9c682b52cb634897a8ba6793254c537c29486ab43ba7582c9648a3b9752c66a75b92c8342354c986ab7b76a3489c258c63427b59aa2943b586c792c643a758b8c6ba492753),
(2240, 21, 0x6a8c27b395474238ab965cb95a36247c89b85c7236a48a32b745c69635b92ca874bc7a8936524642b53c798ac93b74258a6469b378a25c34597c68b2a843279ca65b9ba7358264c745968a3bc226c857a93b4892cb4a36578395ab7426c38ac42b7596846a5792bc37c3b26485a9ab785924c63),
(2308, 20, 0xc8b25a43769593b6a4278cac3589746b22ba694c83572b7563a98c4265734cb98a73286b549ca5298643cb7ab859623c7a4b4756c9382a8c52a3b4679b854a6c297349a57c2368b4cb3678a529a283b56749c8ca4b7639256732895ac4b36b9a75c2848736b5a4c2939c8574b62a),
(2320, 19, 0x672b3584ca93c286495b7a36ac824759b5c9a346872b9ca86b53724ac382b67954623859ab7c49c8374562bac723a5946b859c3ba627849a285674c3b697b3c84a524259b738a6c8cb7635429a9683524acb7a2b3c5674892b457a36c897439ac5b86269a5b827c43)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p584_3 : ∀ m ∈ d584_3.map Prod.fst, Done 4 ([140, 584] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d584_4 : List (Nat × Nat × Nat) := [
(2368, 20, 0x34256cab78998c2563b7a4284a65b7c39423a856cb977a83bc2645976c2a43b5988967cb253a43c9b264a5788649bc752a376849a5b2c392c63547a8b7c2648a59b32b5498c67a348acb532796b32c46857a979c38245ba69c2b345a6878736b594c2a9342bc675a8b2953ca6478),
(2688, 19, 0x42b56c7a398a7654c2893b5924783cab6b94c82657a3c6a47b29853953b68c2a47b6594c8a327c7b342689a538597c46b2a2a94c783b569a8456c27b38432c7b569ab342a5698c7947c6853b2a39728cb465a7982c365ba49b6c84a27539c8637a45b249b56c3872a),
(2816, 18, 0xb896c23475a386724a9bc59b764a5238c7ac3b485962bc896a32475594876a2b3cb643a5879c2364258c7ba96c749ba5832c5682379b4a2495b8c63a7a7238469b5ca453268cb972b5c386a947279bc68a43524c65b793a89b36a54c728389b54c7a26),
(3328, 14, 0x82b379ac64542538bc6a9789a63275cb4a9367548cb2bc876a934252548c736ab9853a6c72b4975c24b368a95b24697ca38cb9a3654287cba479832659a836c5b742a6b398275c449bc5a63872),
(4114, 5, 0xb794258a3c6794cb3a2865c26a8b95347c92b567a348829ba35764c),
(4116, 4, 0x293c568ab47b2764853ac9b263c4a79856597ac438b2),
(4132, 6, 0x278b56349ac46785b32ca923598a76cb4928b35c476a293b47c586a526734b8ca9),
(4164, 5, 0xb5937c2486aa48c7b23956963c58b24a7c52873964ab58ca9327b64),
(4226, 2, 0xa649b7852c3847b5692a3c),
(4240, 2, 0x24768cab9358c26b43759a),
(4256, 3, 0x365a289c4b76c28437b9a52b86c573a94),
(4288, 3, 0x534b72a9c86a4328b5679cb6a23c57984),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p584_4 : ∀ m ∈ d584_4.map Prod.fst, Done 4 ([140, 584] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c584 : Done 5 ([140] ++ [584]) := from_cover_form_goal 1 4 [140, 584] (d584_0.map Prod.fst ++ d584_1.map Prod.fst ++ d584_2.map Prod.fst ++ d584_3.map Prod.fst ++ d584_4.map Prod.fst)
  [0, 0, 44, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 44, 44, 44, 44, 44, 0, 0, 0, 0, 44, 44, 0, 0, 44, 0, 0, 0, 0, 0, 44, 44, 0, 0, 44, 44, 44, 44, 0, 0, 0, 0, 44, 44, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 44, 44, 44, 0, 0, 44, 44, 44, 44, 44, 44, 44, 0, 0, 0, 44, 0, 0, 44, 44]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p584_0, p584_1⟩, p584_2⟩, p584_3⟩, p584_4⟩))

def d642_0 : List (Nat × Nat × Nat) := [
(772, 38, 0x4a7c869b3259c5a3b84726b295c743a8679263ca4b8579238bc4a5638469b5ac722c37ab569488a97543c62b928bc6a4537b5982c4376a4596b872ca3536bc79824a57a3b6c29847a382b95c6447a2b5963c846593a28b7cb724856a93c4a763b95c284b58367c29aa63bc487925279b865ac4359264a3b7c85a6c3498b728b925c346a782976b345cab93c5a4268782c59ba6347562bac483799742bca658386c423a79b56328954ab7c25c69b3a47826c9a4837b5ac67b94382597835a246bc76259a83cb47cb4639528a5924687b3ca),
(776, 46, 0xa654b92783c725c86a39b47ac53694b8264c253b789ab46c3a25987c49a782356bc27a685394b34a589c672b5a279bc4683b76852943ca678a532c94b3c7ba5429862ba3c8569472b36c89a5479b5c368724a7a38b29c65454279b3ac86c32476a95b8239587c6a4b8497a365cb2c63b925a4785b2698374ac27a384c56b997bc58642a3cb7925a38648723ac9b64525638b7ac495c7a842b693b96a7c8452387a3649bc52b7a64398c258465b973c2a7b596a8c2439286435a7bc6cb495287a395a742683bc85467bca923c6473b852a93ca59b67824c6247583ab92c945a368b7b7a294568c38c564b327a9cb8523a6947875c64a3b92cab34295867)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_0 : ∀ m ∈ d642_0.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_1 : List (Nat × Nat × Nat) := [
(784, 39, 0x74b238a56c9b9c3a54672897328acb6458a4c65b2973ba58974c6325b296a7c34878c53a246b9c396a4258b752847cb3a695cb83a69274267a89bc3547a836295b4c97cb362a8452b5937a64c885249376bca6cb5a4237897a9c2386b4593a28bc56746c83257a4b99652cb4a783ca6523948b7c7632b945a8c72398b46a55b3a867c4928a6b542397cb7c64358a2929cb3a865475a2b7398c466bc32a89574a5784692cb32c94ba7638584635c97ab29bc63a28547ba32c485796ca294b368572c973b65a84859bac67432473c9b56a28c563724ab89),
(800, 45, 0x456278bac39b3a5c6982479a783c26b45a5426379cb8ab9638c5427cb68243957aba487c65392b567a9c2348a82c3794b56a62c3b58497a723c4658b998672a35c4b62ba834957c97b32a645c8b6935a8c247a82c49653b765b9847a23c357648bac29c89537a62b469a7438cb52a26bc3859476c8a237b594ab9657832c4295376cb4a82598b643c7a49abc7523868c637a592b44738acb2569c4236b85a7968495bc2a7327a3846bc59a7cb829536436498a275cb27ba59843c665b9a2874c3b4c2a73569839bc42a5687a29456837cbcab24986357c5247b3a869a6b284593c749bc67a5382563cab48279c53284b97a682975ba634c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_1 : ∀ m ∈ d642_1.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_2 : List (Nat × Nat × Nat) := [
(832, 37, 0x6a9583b724c436a895b2c7cb5428379a6325a9cb8647793582a64bc267b83a59c44638ab5792c47ab6358c2987b932c4a6559b2c36847a96358ba742c574ab98236c92a48b7c5369b25746c38a46c2a3579b82658bc937a48a95b4c367235782b46ca9547a8b32c9627c63a549b8c49b8a32765a7843b2695c425a9cb83677368cba5942ba69c287534ca798623b45c72b68345a9a92b846537ca84c59b267397523c46b8aca897b35264b2a569c73843b42a86c597b2784c9536a423ba6c9587475938c6a2b82569b3c7a4),
(1168, 32, 0x6a758923bc46a79253cb8497c6243b8a529c5867a4b35284b9a3c76b76254c38a9463872ab59c7985c3426aba782b49c5632385c4967ba4b3a28596c779824b653acab983c6245749365ac8b278794cb2a65358463ac279b8432ac69b7524b689375ca27c96a5438b24376958cba6c24b783a59743c9a628b5c5a649378b2924a5c6b73834cb98a5276a4b2893c67563945ba872cb237c684a59b638492ca752635cb89a47c6783b954a25ca7348b692),
(1184, 36, 0x9b2c546873a2cb85496a373a427598b6cb6873a524c925c6749b3a8b836c52749aa4b9827635c829a6c74b35526798a4b3c5c28b69743a9c6785ab42373426a8bc95b794a6285c3276cb59438aba35c28794693b27c5486a982ba4c35678c43257b6a9b746a35298c6b84237c59ab6a758c349284b569372ca6584b97a23cc3857a269b4259c6ab8437bc425a37896342bac59876a7b864329c5bc254a69378753849b6ca2264acb59738865a74cb9323b54a86c2977c4b5a38269543cb96a8727526b384a9c),
(1216, 32, 0x76925ba843ccb7946a82532c57438b9a6b432c86975a8b2ca9356748c345b6792a3946782bac54c68a3b295754783cb9a62b396854a27cc4b27835a96928543b6c7a8ba96375c24c4925a673b8473cba8526973958ab4c6286b2a974c359732a45cb68593cba42687a843c56792bba497c85326ca67b835429c3584b7926a42a93b8657c9b876c3a542cb6a9485273928c65a374b9752c34a86bca247b9538646a2c3579b847c35896a2bcb536a89274)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_2 : ∀ m ∈ d642_2.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_3 : List (Nat × Nat × Nat) := [
(1282, 31, 0xb485a3672c93582b496ca77c3a2695b848b49325c76a276c9ab85432a9457b836c6bca7523894942a3578bc64bc5287369a5c748a692b3836b54a27c9765ac94b832527c89a364b7a4823b596c74295a36cb892673bc5a48c586b34a792b2687c54a39894b7c256a3876b34a52c98967c4253abc6a578934b22bc589a643723b6c57a489c7352a9b84674298c35ba628b7945a36c8a427b3695c59a7362c4b89a3b245c687b96ca325874),
(1284, 27, 0x32ca548967b5c7ab9263848675c293b4a4c6389ab7524c9ba2863754263a95bc7826435bac8797ba9642c358b3c5298476aa4c657928b3b8257c4963a36ba278c549c57923864ab5b37a2698c48632ac547b98b239567a4cb649783c25a2b958a6c374a7465b28c395ba8723c496725a9bc6834c658a4237b96ca78394b2526974acb835c649738a25b843a526cb972489a765cb3),
(1288, 31, 0x69a23c75b48263485bac79784c6a39b2598756ab32c4c763b8245a96bc27a89534b9348726a5c57ab923846c3279658a4cbb257a63849c98a76235cb446b9c2a35876a9472bc385843c7ba265998354a2bc679756ca248b354cba678293852c693a74b75cb362948a273a8594cb687235a6c94b8ab27496c53b352a8c649769572a84c3bb7c35498a26243679c85ba9238745c6ba65cb89a72348cb463a7952a5c34b9278679bc6285a43),
(1296, 26, 0xbc359428a769243a687bc53947b68a25c63942587bca94a52c687b396c385427bab4a53c87692c5b278693a49a352468c7b35bc7a29486cb3658a7249975c836ab425c6b8429a73486735cb29a42653897acb97bc3a24865938c56a2b479ba7625c8432c76385ba9496b3a587c244c3657ab928537984ac62b3ba8476c5922ac68b47935b2c35a48697826c7b9354a),
(1312, 30, 0x9426a3c785b9268c4ab7537c43ab25869a4627b3c8599b5a6728c434c8256b39a754ab297836cb7ca4698325c7428a96b353a298b75c6442367859cba928b6a7453c2784c59a63b97bc3a682452947b3658aca753c49682b6cb8259473a37ca9b285463a895bc6247893ab467c522476395bc8aa497568c32bcba68235479935a467bc8289bca235746276b94c58a33ac8b2467594a9b765283c26357a4c98b75c6a389b42),
(1344, 25, 0xa3968c274b557692c48ba3c9745ab8326a693b57c248a65892b74c329b3675c84a82735b9c6a452863abc97426759b43a8c7c36ba592482c3a5487b6935849b762ca7a623cb89458c569b327a42985ba36c47c397b25846a3967b4c52a8b2a37c645987243a895c6b3a6c824579b43b7a8c65922a8645c397b7abc85639425c4768a92b35837ac42b96)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_3 : ∀ m ∈ d642_3.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_4 : List (Nat × Nat × Nat) := [
(2068, 20, 0x3bc7254986a58693a42b7c26a7485cb3923574a8c69b6984c2a5b37653897b4ca2b4a97c35826748b9ac3625523b947c6a8c26b54a3978c6354b98a727a2984b5c6326573a84cb992a85b736c48763bc5a942c68294357ab8b5a347c2962473cba956859ac6b32748763295ba84c),
(2116, 22, 0x2a3579c84b62784a53c6b9cb6924537a84576c8a23b96c82a73b594a28436b79c5c29a85b4367ab436c95872bc247a638592376498abc5b23845a69c77863a52b49c3a5978c642b2759c6a43b86c59a8b7432574289cab369a5b78426c3a78395246cb8b4c325a6797bc93a42856b25839a74c67b6a452398c),
(2128, 19, 0xbc47a3265986759a4b238c54a67832c9b93678b245acb9a7346258cb695843ca72b845a9c7326578b324a96c632945ba78c7549bc328a6a96753248cb2b65498ca733842b95a76c7249368bc5a5a9b243c6878ac274b6953b7a6349c8259a8623c754b2ac68b47935),
(2192, 22, 0xc3b8526947ab5a743c96827253b6a948cbc9a85342764358c796b2a62b94c58a73396278ca54bb4c3a876529493867cb52aa7c8632b4598c6a9452b379c785a6b324326cb9478a5876cb42a39556c29378a4b32b964a87c5b75a84369c28723b4ac65989bc736a25436b95a2c84723b6457ac89b9678ca4352),
(2240, 20, 0x8367b425c9a8675234c9ba4a637852c9b5762b3ac498b9346c2a875852ba796c34829ba573c466578ab94c23a4632b7895c7a5869bc32436b95a842c79a5c234786ba73894c56b2b96a35842c739275ab4c86792c8365ba4b86c532749a9b6c3842a57a2b97543c8639b248a5c67),
(2308, 19, 0x95cba268743243a9cb578652843a6cb9787c3a29b5647582cb693a4cb3596278a48a9645327cb3796a5c48b292c5ba4786324c657983bacb469a3527835a647bc28976a543982cb947c5682ab3b4c685397a2ba87c6495238463ba527c9abc394678528ba3247695c),
(2320, 18, 0x375a46b9c288cb924563a738675c9a42ba23c675849b5874936ba2c8b2c546a973389b5ac24674c83729b6a59b6a532487cb9346ca2587b9678a52c347c36ba59248ac675934b287895a4b3c6273b2a46c859c468b295a738c24579b6a3593c87a4b62),
(2368, 18, 0x5263c479b8a546ac9372b84a3b5c82967b96a4c352785b384726a9c4257869bac334a5c968b278723645ca9b2ca78b496353268c47ba95b867a42c3599352bc674a84c3697ba5284638b9572cab3c7526498ac95ba4286376483b759ca22a4965c873b),
(2564, 18, 0x6a8bc5327499a24c6587b32ac79b864536c4a238795b3647b82ca5992548ca37b6c679b28a453ac24689735bb32ca64957854b8a67c3922c4a895637b873abc546929b652ac487387c5249ba6376239cb45a83648ba579c28a5b249637c5748ac96b32),
(2576, 17, 0x64539ba82c74c678a9b523c682594a73b256bca49837697825bc4a34795ab38c625b62784c3a92ca3b5764893c5428679ab254937a68cbc9852473ab63a2c5649b8783a475cb2699485c6a2b37b5c26734a987a382495c6b9b3a86524c7),
(2624, 17, 0x83a72b5c964475b69ca8233a764589b2cc563b9a4287267ac53b4894a76c392b85b4563ac97822576ac3b94878c625b349aac23675489bb85c76324a99478cb65a325264b378a9cb4a68c359277a854632c9bc98624a53b77b468392a5c),
(2816, 16, 0x8354a72c96b563928c4ba749673ca58b23b78592ca645ba7324986c76ba8c92534a3b267954c8793284ba65c823a7b6c594b75829436acb7c96458a32ac82b7946535867c9ba42374a9c38526b827469a5b3c265c48b97a3),
(3076, 11, 0xa798c632b45698a53b74c22c4975b63a82895bc6a473263754cb89aab597824c36c3472a9b586365948ba72c26a948c57b3328975c64ab234a65c89b7),
(3088, 11, 0x795a4c8b263235948cb76a26a7958c34b7a3b6c2984548a3b6c2795a2bc4589673cb3a9746582ba6925483c736ab2c75894b2c389547a637ba28c6459)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_4 : ∀ m ∈ d642_4.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d642_5 : List (Nat × Nat × Nat) := [
(3136, 13, 0x25c83b6749a63549b87ca2986ac7b42538b2a947c5636c8374925ba32a7b9c648562a5837bc942b37549a68ca5c269b847329cb573684a84bca357926c2a4b8576393724ab9c685),
(3200, 12, 0x9c42a58376b93826b7a45cc635a4789b285ac32b9746a7c834652b99b8452a67c34a92c67b358298c63b547ac5382976b4a94bc572a3869487a6c253b649325c87ba),
(3328, 11, 0x2c387a945b6b425693ac87cb274a589633b62487ca5928653acb974b9a248c367583a675249bcc76258b49a3c39b276854a76c3948ab25b962c75834a),
(4114, 6, 0x743ba6c89258759a6c3b4247a39586b2c4c67283b9a5c82459a7b636cab5743982),
(4116, 4, 0x64c293875ba8b57346a2c95284bc3796a392b7ac5486),
(4132, 5, 0x65c482a37b95c7862ba439b2c57a846395ca736492b8b564278c3a9),
(4144, 4, 0x28c73ba4659372869b4ac5276a8bc5439a745c39268b),
(4162, 5, 0xc96835a7b24789a5c463b23a2cb957486594683a7c2b286c57349ba),
(4164, 4, 0xa9572b8c634a9c352768b4a5c3624b9873c824b679a5),
(4168, 4, 0x7b362ca8549273a84b69c5b48572a63c96b7958c24a3),
(4176, 3, 0x6c734298ba542ac87b35962c58b94a637),
(4240, 2, 0xcb3497a5682ab32957648c),
(4256, 3, 0x4863a975cb2c38745ab962a765c92b483),
(4288, 3, 0x5864a3b7c929347c56b82abac23487659),
(4354, 0, 0x0),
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
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p642_5 : ∀ m ∈ d642_5.map Prod.fst, Done 4 ([140, 642] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c642 : Done 5 ([140] ++ [642]) := from_cover_form_goal 1 4 [140, 642] (d642_0.map Prod.fst ++ d642_1.map Prod.fst ++ d642_2.map Prod.fst ++ d642_3.map Prod.fst ++ d642_4.map Prod.fst ++ d642_5.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨p642_0, p642_1⟩, p642_2⟩, p642_3⟩, p642_4⟩, p642_5⟩))

def d672_0 : List (Nat × Nat × Nat) := [
(770, 43, 0xc5287a9463b67849a2b53c2359cb8a47698ac673b245564ac287b9362794a538bcc89625a734b3c95a67284b579864cab23b895c7243a62ca3967b54825ca9374b86378a9b56c24a638954c72b7548369ac2ba475328cb962b637a8c5946cb37a254982b3a56894c758274ac6b3957249b8a63ca47862b9c356ca54289b734729bac638538bc74a26599bc432687a592a4786b35c89b47a652c3975a836cb422394586ba7ca9382b674c52684a79b5c376594a8b23c7ca543926b892a68b7453c7932c4856ab78a46c953b2b75a28c364987326594bca84367bc2a599c4563a27b8752b9a384c684c6372ba95),
(772, 40, 0x54ba29378c6a8c56b723943984ca75b629a3c75864b242ca783b9566b59c2a83475c892b67a348769425ab3c39b2ca786457382a6b49c59285b4736acc96b73258a446cb392a8573964b7c28a52b594c63a78a284b36759c4257a6c8b936738c25ab49c935782b4a68279a563cb475463bc29a8278493bc56a3c42b976a585248b9c7a63c79386245abb2596a8c473567a28cb493bc92645387aca7b2485369475a9bc6328923a4c5b867cb7a94862355c389b26a47b84375c26a95934a6bc287a295376c84ba65cb39248738bc246975a729584ab63c2a6c459783b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_0 : ∀ m ∈ d672_0.map Prod.fst, Done 4 ([140, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d672_1 : List (Nat × Nat × Nat) := [
(776, 46, 0x5b48c9a6723963b47c25a874635982cba8a592bc46738ca369b257482cb79a365463b9a72c584c43269b87a5a28c53749b6cb5976a4382a7c58b693242a84c96357b823b65ac7497295ab64c387936a5824bc39842bc576a8bc796a5342ab6c824359796cb854a32763298c475ab52c498a6b3792354a68cb7c47658293ab59b3ca426873849b7c2a56938bc476a5275b9246a83c463ac9b25789874bc256a3847a2c5963bb7a64c983257cb954623a884a5b26c397926b7ca384537689c24ba5b75a98c2364a4876b329c539687c24ba5c3624b95a78b742a59c3687895642c3ab7263ba9584c7a8324c5b692c89b75634ab95384c267a6ca783b4925),
(784, 39, 0xc7b4362958ac8b96a423755c9ba862473c259b7864a3a398265c4b723478acb6959275c483b6ab63a59782c48c63249b5a789bca4653725cb468a729339857ab6c24a27cb69384582a79b536c457a62b384c92a365b84c79a84c756b392725ac86394bb4a6c859327c46a73852b97ca52864b93c386294ba758c5a247b693b64a59873c2c62b48357a97ac23b954688c37b94256a8c697b4253aa57c439286ba485b9c37629c7635428ba9ac657348b22bac98564375c7a862b49352a349b78c6b95c463a782978bc62a543ba7c3942865a734c29865b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_1 : ∀ m ∈ d672_1.map Prod.fst, Done 4 ([140, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d672_2 : List (Nat × Nat × Nat) := [
(832, 37, 0x74293bc65a86a529374b8c689b3c45a72ab9573c4682352b6879ca42c56b943a7879234586bac23958467cab873ba56294c9358642cba7a27c569384ba7423958b6c7ac2b89536484397ab2c65c342b795a6884b73652ac926783bc954a829c6b7354ac92a57863b4cab23654879423bc6a9587c258ba36479283a9b5476cc5b9876a342c42b83a57967c8a9653b24897ba6c5342a69b85c7432cb957a683423a6258b97c497bc64a258396c27ab3584983426ca5b7792543ca86b75389c4ab2687942536bca467c9a8532b),
(1216, 31, 0x6ca5472b8935c94738a6b2ca39768b2546b953a842c7ab924c876534a7c859632b765ac32894bb953a467c82cab746853928b4736a92c5c9b5382a764c7352b6a8493a48c2b67597c42a6b8359487bac632953b7648ac5922c4a97b38565487a93cb2682395674abc423576b8ca9389572c4ba6bac47965328c73658b42a95c283a7b69482b96ca3745a76b954832c93cb85a2647c73658b49a252a4b36879cba763c42895a76495b238c),
(1282, 30, 0x86597b432ac742a9635b8c438576bca29c928357a46b4825b7a936c258cb34769a9274568acb3c76b423985a459bac2867393785ac62b474c289a5b63b76c58943a29b3c856a72487b6a52c943c3647b92a588256b973a4c2c5ba3764899256847a3bc2854a739cb6a532b79468ca3b6547c928a76c4538b296c4ba7593289a2c4b85763a7cb468239527a39c5864b76b854a923c763b298ac54c56b83724a93956b47ac82),
(1284, 27, 0xa29c758463b32a4c89756bc82b3a94765b5c829673a44785ac9632b748b6a35c928c574a63b298a432795c6b273b6584ca9927635ac8b442b3867c59a54c382b9a67574ab928c363895726ab4c842ca765b936bc395a48727b482ac3596a239b58c6479b467a8352c729c5a68b3448b3c65972acb28674359a5978643cab2ba824567c39b986473a25c42759ab8c362759bc8a634)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_2 : ∀ m ∈ d672_2.map Prod.fst, Done 4 ([140, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d672_3 : List (Nat × Nat × Nat) := [
(1288, 30, 0xc759642b83a92a86c74b35465c8932b7a658c3a4729b5a24b397c6897ba3456c82753c86b24a9796435cb8a2a24c758b63983296cba745726ab39584c5c69a73482b45a8c672b93c9478b5a263396ca5b248792a8435b6c7b9a26c358472c45a9736b87c6a458b32939b5c27a846938652c74abbca52849367c53a26974b83946cab278584a3bc92765b2635497ac879a5c2648b3435927a8bc66a52b48397c2a84b5c7936),
(1296, 27, 0xb43c52978a658243ba7c69a23769c8b547845293a6cb4965b7a3c28a7246cb5938856b9432ca7c23684b759a4267a8bc395653a4cb92787982b4c635a724938b5ac6b42ca839567b978ac3425698cb542367a85c647b29a394568b73a2c8395bc247a6275b6398c4ab8934a52c768ca7634b29576c9a58423b479a3c5862b34275ac8b96c73b82645a9862c7495ba37923b8456ac),
(1312, 30, 0xa46387529cb94bc68327a597c2a354b68a2635b947c836ac75b28949438c6ab5279764b38a2c5bac439582767a6984b32c567934a852cb9b4328a5c76bca38967254627395cb8a42637ca4b589843b6957ac2ba6975483c2845732a9bc6857b6924a3c94678acb35246b782359ac385a9b4726c496cb352a876cb925438a786a5b97423c925c6874a3b276538c49abc74b365a2894783a9bc2657b36a5498c2c578b24936a),
(1344, 25, 0xc4b27a365982c5b76489a38473965ab2c4823bc7695a7c63594ba28896ba24735cb65a43279c89438bc6a7259285c674a3b523849a7bc66b739482a5cac367b98452c85ab279634bc524837a96ba34c6827959a6b475328c47c529a638bca386259b745b8963724acbc956a348277236ba84c595ca4b693782bac3764952882367b9c54a53b9c6784a2),
(2068, 22, 0x234b7658a9c6c254ab93786a492537c8b48c29ba376527945836bca759c2b8a4633986a47b5c2769b35ca82472a3895c6b493785ac264b45cb8937a266b2c83a497558cb746a932395ac2b84769254c67a8b38c32657a4b9a239b4675c8a2839567bc4756948c3ba27ac3b645928268c4735ab98937bc24a65),
(2116, 21, 0x6497cba5328b96537824ac25987436cab39682cba4756a942c53b78a5346b879c29b58624a7c3746abc82359379ab56428ca94c672835bb84ca367529a6234c95b78a65b27c3489b684a79c235a46c927385b8ac2634579b5cb63a4287982a6347b5c99b6c2a58374c97b38a52467cb69284a53),
(2128, 19, 0xb2ac384967574cb2a8965374593b6a28c479a382b6c536524b879ca9285a6c743bc83a24956b74b3279c6a85bc284937a657cb694a3825a82c679345b5786b34ca29b568279c43a92a46587bc3bc7952a8364c643b8527a96c85b97423a8b6937c254aba43582c967),
(2192, 23, 0x5c472b63a983a24c798b5629c7ab83564c8b2745396a3b5942687ca8c576ba3249b6439ca7852a63c94b7582ab48653c792c87b295463a5ac4627893b792364cb8a5425938b7a6c579b4c3826a47a3bc95682485ac2b93678c96a753b24b29c53a64876c85739a4b2c7583264ba939a2b45c6788537c4b9a6238ab426c759)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_3 : ∀ m ∈ d672_3.map Prod.fst, Done 4 ([140, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d672_4 : List (Nat × Nat × Nat) := [
(2240, 21, 0xc9524786a3b6324c89b57a897b6c35a427463a89cb25a54863972bc2594c63a78bb23a5c4697865bc47a2398c93b48762a5a4c7258936b9b5834627ca738abc2694575cb926a8347a39c5468b2396724c58ab84a32c79b65a3942c786b57584ca926b37a3c826549b4c758239ab6948a7652c3b),
(2308, 19, 0x692ab4873c5c96358b27a472ca598346bb349a8256c78537c269ba43b7a2985c64b7a6239548c8c67b42a953486957a3bc284a65c3297b825b6c97a34c756b2943a83a26c45897b34acb268957295c846b3a7836c7b9524a839b57ac6248b29c6743a5b649c8753a2),
(2320, 18, 0xb3a8c769524b35a9c62847bac64259378839b57ac4269a8b47325c64c8b92a653757c4296b38a7ba2894356c9c863a527b49bc25a683476b485ac27937496a8c23b57ab832c6459c89ba426537a29b36c5487c6b479825a3c23b85496a76359cb472a8),
(2368, 18, 0x32b78946ca5725b43c96a82a67cb934584867cb5239a32ab64c958779b85a6243c39468a752bc58c62973a4b6cb93a4728575c48b362a948637a5cb92386254c9ab797683cb45a269845273abc529c684a3b7923a846b5c7839a6b2475c6a8c532794b),
(2564, 17, 0xc23865ba749c42b975386a6359cb8a7248c42576a9b36273a85b4c96c23b495a78c65382b7a49a23965b748c36287b54c9a42ab38c65798a24569b7c3cb5a367928484bc9a75623698a4572cb374b82ca6539254896c37ab45c32976ba8),
(2576, 18, 0xab84569c2739c74263a58b4537c68a9b2986723a4cb5c624a9735b8b6a34c8795237ac25b4689b795a3264c85ca74b382697c639582ba493cb82a4675a659b3482c7b29c58a3647c6839725ba4ca8647b2395b96a43258c74a693785bc2937b4a826c5),
(2624, 17, 0x59a36284c7b5924acb36876c457a239b83c6974ab5826a23c5b98478ca6937b245436c725ab89672c59834ab5ba4873629c63492ac5b872ab6973548ccb9476a5283862c59b473a3627bc89a543a2b54c9786658c9ba274393a58742c6b),
(2816, 15, 0xc735824a96bc7582b469a32b6a8c3947529a48365bc78c594ab2637264798bc35a7a9cb4268357c3a596b482b63c824795aa438952bc67a8329b654c73a627cb98548359ab74c6284a97b6532c5c367489ab2),
(3076, 12, 0x587a3b46c292a659c847b369382c5b4a7263ab75984c3987cb24a65a279c68345b9a2c568473b832c6b75a94b72854693ca75ac48923b669ab378425c569b3a8742c),
(3088, 11, 0x6274a35c98b8493a652b7c2378c649ab55649ca287b39a3476528bc52a49b3c6787ac3546289bb6a3549c872c792683ab4593bc85a2647b6a534892c7),
(3136, 12, 0x583a27c64b97429b86ca5329a738b64c5a465798c32b8b73a4956c28c7b594263a267ac483b9585cba7946329847cb5a2363a59c62874bba4c768239592cb8463a57),
(3200, 11, 0x849ab576c3223a4c687b9583c69572b4a9a7c863b425963c7b85a244769ba83c528952a4c37b687c5b2a49639268a453bc7a2b58749c36b76a935248c),
(3328, 12, 0x5a732c94b86873a5469bc283294765acb3248c59a76b463a9587bc27c5498a263b97a34b58c262738a46cb593846b2c795a7c86a4592b3264c5a738b93c98ba56247),
(4114, 5, 0x263ab5948c7c7653b249a892c673a84b54c96573b8a29ac843b6572),
(4116, 5, 0xa7c269854b37a5b9648c32a8c57b42396b3684ca75922c5b9843a76),
(4132, 7, 0x8b4395672ca6a854923cb7a74253b69c8469b382ac57842a97b6c3529a43c8b567c8a45b36297),
(4144, 6, 0x9468cba5723924ab576c839832654b7acb96a485273c36b248a5c79c5627439ba8),
(4162, 4, 0x7ab29c43865a36b249785c2435a9b78c68b5a342769c),
(4164, 3, 0xa923b58c7648c79a5b4326b834ac27596),
(4168, 4, 0x8c792563ab4ba59782436c75683ba294cb93c8467a25),
(4176, 3, 0xb36298c45a728ca97436b589a7b243c56),
(4226, 4, 0x98c3a5b6427937a248b5c69a23756b84c86b2c94a753),
(4240, 2, 0x5286947ac3b64ac835b927),
(4288, 2, 0x85a97c63b425ca342b9876),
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
(4672, 0, 0x0),
(4864, 0, 0x0),
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p672_4 : ∀ m ∈ d672_4.map Prod.fst, Done 4 ([140, 672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c672 : Done 5 ([140] ++ [672]) := from_cover_form_goal 1 4 [140, 672] (d672_0.map Prod.fst ++ d672_1.map Prod.fst ++ d672_2.map Prod.fst ++ d672_3.map Prod.fst ++ d672_4.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p672_0, p672_1⟩, p672_2⟩, p672_3⟩, p672_4⟩))

def d770_0 : List (Nat × Nat × Nat) := [
(1284, 26, 0x2574a69bc83ba93586c247c542973ab68a6c97b835429a47368bc255ca743b629859b23ca4687a76c5b98324b982437a65c2786c354ba979c342ba8562485a39b67cb74c92536a889674b253ac93768bc2a545267cba3849396cab75248bca95367842826c3ab4759a6b293584c7ca75934286bc642b8953a79265cb84a379348bc672a5ba4c65873296a854b9723c),
(1288, 31, 0xa32c7b849569b5348a67c29c24a5768b39a76832bc45c87695a423b49c653a872bcb79854326a2bc67459a3845827ab3c965c8297ba6349c6325847ba728b4936c5a2ac95847b63c736b8245a92c6b83a745926a954837bc95a3b8c264789763b2ac5457b386c49a2357984bac269834765acb2b97a382564c875cb2a6943b738ca429652389a7c64b57a8b35c2964a74325b6c89ab2435876c97a29b8c53644ab53c9287697385ab642c),
(1296, 25, 0x853ab47962c39c5482b7a6bc63a98275497c2b54638a97568bc42a3785a346b29cb98243c56a747acb936528acb9375462889a4bc37256b7436c58a29245b9a367c824b8637c59a2674a8c3b95297a4b658c38c7a4652b93b9c6a542387468b5a273c9c426a9578b339865b7a4c236b745c28a9a4963b7825c2937b8c654ab23c6598a747a329685c4b),
(1312, 31, 0x732b9c584a62586b943c7ac5978b4a263365a72cb948256ba4c87934bca9386572974c2685a3bcb59a4867322b3a5967c4828ba49735c636b95c87a249b325a6c874273b84a6c592348695c7abc685a7239b46c95372b8a475b268c349a475c2ab83692c379a456b825bc3a764898acb347596227b6c3548a92736b598a4c5b498762ac3293b8574c6a47abc958362ab6759843c226b9a3785c42a84b376c592694a7b85c32b35ac97648),
(1344, 26, 0x45632a978bc582bc47693a62c8b9a754392bc675384ab9235ca684798b2c67a345ab3286c49754c5738ba692a8b2357c6494cb56a392788265c3b479a54269b873ac978635b4ca29852b74a6c3b4a379528c6ca53b27469876923c8ab54c42865a79b3c236b5894a73ba6874c59239b25c8a7642c35487a9b68324b695a7c4286573cab97b6348a29c5b2a37648c95),
(2068, 20, 0x9a2b84567c39b476c5a823856a32b97c42345c79a8b652849ac7b639b67c2348a5c2497ab8563c69452783ba27ba836c54985a74bc6239569b34c278a7c36ba42859a2678b4395c3859c6a42b72ca4938b657c679583a24b75b368c29a49c6b835a742ca5826b4973ba39462c587),
(2116, 22, 0xc25a7648b9367b389a52c4942b3c8765abc6592a347893b8567ca24a8b245c796327c69453ba886bc95a427394a7bc52836a2678945b3ca948235c67b9c2537b684a26c958437ba245b8ca93674c3587ba6923a495c6b8722c659b47a3883956b27ca476c239458ab297b83a45c64538792abc6925a47836bc)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p770_0 : ∀ m ∈ d770_0.map Prod.fst, Done 4 ([140, 770] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d770_1 : List (Nat × Nat × Nat) := [
(2128, 20, 0xab9458326c79758632ac4b6a83b42795c284a5c36b79c934a5268b74258bc396a746a8b2973c5943c2a586b797534ab628c2b7a5c9683426c8b7953a42b8c37546a9bc598a47362759c3b24a685749c632b8a9352c76b8a47849a5cb263329b5a46c782a986b4c735267594ab38c),
(2192, 19, 0x7436c9a85b2a7c45b683922c4795ba6388c6594b327a9568b2c374a7c849b6325ac5368492a7b75a9432c6b88596acb4732758296ba4c3a26c4583b9784632b7c59a39b472865ac84ac697352b8c27453b6a97c958a2b4368463cba275984a6b973c25ca49538276b),
(2240, 21, 0xc243798ab567c924b35a6823465c987ab72b9a8c4536b78c92436a5ba59463c27854872a3cb96b935a764c28b9467c2a8535267c9a384b76932845bac6cb5983427a2cb8734965a764829c3b5a925b4a8637c928b3546a7c256b7a38c497963c8a4b52685bc32a974c97a4635b28ba48763c259),
(2308, 19, 0x495278b36ac5a9263c478b52c7864a9b3349bc75a286b5367489c2a35ca924b76849587bc63a2b783c6a249537c6a52b948289b735a6c4c5b3689a472cab965478328b2496a357c39c65a48b72c8a765249b392ba357c864ca596847b3225a7b394c688794b6a325c),
(2320, 19, 0xbc3a68547298bc56a3472974352c96b8a836cb92a7459c5234687ab65879ba42c3964c75b38a27436a289bc52745a96c38bc34b6259a78564a7389bc2c8362a4b9574b8236a957c9c83b7a46522ba736c94857ac32b859649c38b4a576284a67b329c53a4957cb268),
(2368, 19, 0x735928cb46a4ab27c98365c6742389ab583764b9a52c69bac42758324a35689b7c23478b9a6c53a98752cb46c2b869a7345b57a496c28347a8b9c6352928674abc536ba38297c54c93b5a724868bc53297a469b6c538a247ac9b32875642bc5a786493ba4295683c7),
(2564, 19, 0x3cba9425768ca29b547368962c538ab746b3ca7495825a7462c8b3952ab364789c964a7c238b54ab39578c269a5b263c784c6237a589b483ac2b9567459847cab236b62c48953a7ab84259736cc39b62a4578ba59246387c59a23687bc49a542c6783ba63285b74c9),
(2576, 17, 0x9274bc863a546b58a3c9725c936ab278429ab853c7465287a9b34c627369c548ab76834c95ba2b72a68954c384bc3a27965764b259c38ab685a3279c497548b2ca63c97a683524ba924b687c5323a7c5496b845bca23679856b4c9a7823),
(2624, 17, 0x63a4789cb253ca56849b2725489ac763b69b743c28a5bc2786493a584cb965273a9b3c6a572484a83bc6972529a7b53486cba982576c43b437c2698a5237659bac84c89b4236a57c578b36a42923498c6ba755a92b36784c96b7a5c8432),
(2688, 17, 0xb2869ca35478b5976a324c547239cb68a243b78c965a6bac32894577a9438b5c62c6794a832b589624bc537a95bc2a784368463cb72a59cba5467923853786942cab529c4a3b8677463ca2958b289ba356c477a32c68b459c7b59a38426),
(3076, 13, 0x56379b48ac2a295b36748c785246cb93aa286749b35cc3a4b859267935a47628cb59687234abc34b9c652a87956a74c8b3228b9546c3a77a2cb649835892475a3bc6936b85a4c27),
(3088, 13, 0x2a53c4978b6b82493a65c7c2b594a3768c3459ab87623b8ca594672c4b2368579a92435ab6c78c6b297853a44c6785b39a2768549a2b3cb4825ac7369623a45c879b7463c9a5b28),
(3136, 12, 0x5679bc38a4296ab85473c2947c6ab83522a459873cb685a69bc234742639a758bc38a59b4c76287a532b9c64c7495ab83263c7a945862b2b7a5c93684b26493a758c),
(3200, 12, 0x265a4bc38979c78b635a4242768bca395c9a7562b384a5c784b392639a28b7c564b732c96a845264c5ba3987263478c95abc847a29b5366ca54289b73278694c53ba),
(3328, 11, 0x87c26349a5b5b689a27c432a376598bc484759ba3c269468ac5723bc45b723a6985692cb87a4347b85ac23962749a3c56b82a895643b7c53a7492b86c),
(4114, 6, 0x6ba35489c72938a75b462c2ba736894c5529863a4bc7759a63cb8244acb3865927),
(4116, 4, 0xbc24967a53865b4987a32c4283ac7b569a95b823c764),
(4132, 6, 0x7c6824593ab4c28653a9b7c4687ab9352b26a5397c849738bc642a534287cba569)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p770_1 : ∀ m ∈ d770_1.map Prod.fst, Done 4 ([140, 770] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d770_2 : List (Nat × Nat × Nat) := [
(4144, 5, 0x269537b8ac4894a567b3c2453bca26897965a3487b2ca76824b53c9),
(4162, 5, 0xc354b826a976894bca25735628ca94b37ac3b56249786b48c295a73),
(4164, 4, 0xa6c8452b9739c7658b342a2659a8c473bb3c246857a9),
(4168, 4, 0x2567ba483c9859742acb639ca68b7325447abc382569),
(4176, 4, 0x8c697432ba547c26a53b894652897cab382653bc4a79),
(4226, 3, 0x67c459238ab76928a543cbca2486975b3),
(4240, 2, 0x76834c5a29bbc6a5298734),
(4256, 3, 0x7a5cb238694c63a459287b9724a5c638b),
(4288, 2, 0xa589462c73bc842a5639b7),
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
(4736, 0, 0x0),
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p770_2 : ∀ m ∈ d770_2.map Prod.fst, Done 4 ([140, 770] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c770 : Done 5 ([140] ++ [770]) := from_cover_form_goal 1 4 [140, 770] (d770_0.map Prod.fst ++ d770_1.map Prod.fst ++ d770_2.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨p770_0, p770_1⟩, p770_2⟩))

def d776_0 : List (Nat × Nat × Nat) := [
(1296, 26, 0x3c42857b69ac485a92673b8432cba56797326a4cb589643978c2ab5b824a359c6747358bc6a295c76a23b498835726ac9b473bc629485a584b3c79a26b3872c54a69b542c9a63788695b2ac7433bac25894769852c76ab432b8c35a97647c3b654289a47936cb2a85ba43c8697525cb97a38462cba58726934a38427c95b67b486259ac3ca249735b6884365297abc),
(1312, 30, 0x6a9b83254c7425c3ba7689b98745c63a2b397c6582a479bc4286a35c74b92586a3b582c46a397278945cb3a68967cb352a448c23a5769b725a6983bc439b2478ac5658b6a439c2742bc56a879327b56c943a86395487ab2c64c3895ab727a29c68345b8a7b269543c8974a35b6c2c6832a79b54b9a568342c73984b5c276a473ca9b85266259c8b4a3748b73a59c264c75a83b692cb9628374a5359ba4286c78ab45c97632),
(1344, 26, 0x32a7b86c954b79456283ca985247ac63b8532cb76a49b8524679a3ca9836b57c242ac84697b3529374c86a5b9b346c275a84875bc3269aca3b8295764382764c59ba89c63b2a754459387a6cb23749bc2658a7a8324bc6599267cb5384a9ba748625c3b74528a69c327c68b439a57463bc89a5227c8a59463b823965ac74b7263485bac942a38bc697582c63a9574b),
(2068, 21, 0xc5872b9a46326bc8a54793826745bc3a98937cb2a6548a926c7b4359467253b8ac7b83964ac2539786c25b4ac63527b98a4b89425a6c73c45369b78a2264795cba832b6c48a95376b92c3a4875ac29687453b849a37c2b659a85346b72cc76382a4b594ac7b896352476385b9c2ac73629b48a5),
(2116, 20, 0x58b4c27a639cb2639857a432594c67b8a6c2ba7839548c7b26a354942b3c95876a63872c9b5a4c37a9462b8582a9b673c54c89b7a35642c43826b75a92ba7c58643983c69b7524a5896ac4b732a7984c2b65339c24b6758aca384725b69b76c849a5328259b76ca347ab384c5962),
(2128, 20, 0xc37ba85649274b5ca83269c5ab98274638295b364a7c756894a3bc282c734b965a7ab345c28696a497b2c53854873ab926c89b2a36c57439c8427b5a62bc845a9736794b5a8326c8973cb6a254bc8439275a67394cab86526b492c85a737c5b9463a8292cb7a34568b7c95428a63),
(2192, 21, 0xa8369725b4c873b5ac4962a6923457bc8b7364958ca2c724953b86aa2846c973b5956b478c2a39724c68a53b376842acb95c4638297b5a723b8495c6a76495cb3a8245723b968ac763bac29845256ca3479b85a9647b3c2875983cba46248c6a75239b87b263c495a35cb274a698c73b952486a),
(2240, 20, 0xa632c497b5848765bc2a93b9687a524c334289ba567c2738c64a9b58932b5c674a5946c7ba3826587bac29438ba5269473c84a367c2b957c49ba6358287a4529b63c8497b632a5c7cb8354a2694538b9762acc98564ab23762845a7b9c38c59b7a36425cb4a962378b789654ac32),
(2308, 21, 0xc39b764285a35ab962c7484357b9a268cc3b254a978687c56a2394bcb7a356824983765b92ac4bc238649a57c87b4a35296ac2963857b49b3286c574a942c3865ab7a7395468b2c364a5b87c2983a564729cb795ac62438b75482cba369c892374ba656c852b94a37b63485a79c2825b6a9437c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p776_0 : ∀ m ∈ d776_0.map Prod.fst, Done 4 ([140, 776] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d776_1 : List (Nat × Nat × Nat) := [
(2320, 18, 0xc5863ab92472b34c9586a7639b2ca547839c864275ab65c897a4b238ca457236b945c38279b6a7248ac9b56367352cb498aa25b78946c3cab68324579a256b4937c8758a6b294c36c87b495a323b892c5a4767b2485c3a69c2b749368a58b23946a57c),
(2368, 20, 0x5736ab2c49869234785bac3a56c2b4987a76c5938b246cb9273854a57bca648392846c7b23a599a264c3b58793856cb724a6495b837ca26c874b5a932c73a5b82469796b834ac529342bc675a8752938ba46c7b834a26c9537249856bca9274a65c8b393c2b4675a8b9c634a7582),
(2564, 18, 0xb867ac59423b387426c59ab428953c6a74a763cb2598ba9c5478362658927acb34768c95b324a243a6c958b7672a9cb4853a89b246c75385cba2967343674b2c59a826a79348c5b826b75ac3499ab42586c7348b27659ca334ba592c7686ab95387c24),
(2576, 17, 0x4652b398c7abc8436257a925ca473b689796a35c428b9b83425a67cbc98726345a9c874a526b3a43c725689b8c2734596ba5796bca243872ca943b68552869bac437857c6932a4b8459a76cb23ca74b82536956c32948a7b8a2456973bc),
(2624, 18, 0x36b2ac59487927ac8534b6365a74c298b48523796acbc78b5a23469c45328b79a6c3a7b94685247b58ac2396523a8467bc978c632a4b954a2c76b938593c78652a4b7248c69b3a53648cb725a9b35a8c74629ca6b5834972a294c7b3856346795ba28c),
(2688, 18, 0xa2397c4865b9c46b5837a296245b87ac38b5794c236a9243675a8bc8b7a94562c379c2648a5b37964b238ca557a862493cbbc7a2398465a24c7b6835924c6b587a39869b724ac5384c792a3b5652b6c947a3826854ca93b79b564283ca736b79548c2a),
(3076, 13, 0x847c9a32b658abc367925423bc49a76852579ac846b323845c9a7b694ba583762cc347a8592b69832a54b67c8267b934c5ac24a7385b965c387a2b694259cb64a7389b6c58427a3),
(3088, 13, 0x86327a9bc5442956a837bc29738ba45c6453c6a8b79238c654b29a7482a5cb39677836ab594c23a598c4b27645b92ca386756a27cb948329a84c3765b36cb275a4893c48a5b2976),
(3136, 13, 0x2534c6b789a7a8342c569ba73b24c569835289b4ac7669b534728ca6238b74c59a9a24c65783b28347ab65c957296348bcab2538ac67495ca3249b78683a5b97624c769548b32ca),
(3200, 13, 0x3ab4976c58276b35c84a2939bc687a254b5283a476c9ca6935247b8b6935c8a724657ab98c2348756a924bc3b72a4c6859392c7a58364b94a856c273b76ac25b34897b4568329ac),
(3328, 13, 0x43ba67c95283745a8bc296a2b678945c36c4b987a523b253ca7684948957a36bc2bc5a2437968a68592c37b475248a6b9c34256a3b8c972794c86a53b748a62b59c369238c57b4a),
(4114, 6, 0xa7c43b98526684c75b9a3227583ba64c9c47a6b952386b4932c875a935a2847bc6),
(4116, 5, 0x78b3c542a698cb75a649235c79842b63a3bc62578a49564b9738ac2),
(4132, 6, 0x62cb594a8375cb3a7248693a9b248756c9348c65a27b46c2a839b75239a8576cb4),
(4144, 5, 0x2695b34ca87475a93c628b5b39648ca279c642587b3a4297c6ab583),
(4162, 3, 0x5bc926a37845b8624a93c7874b5a2c693),
(4164, 4, 0xa2765cb89348476acb392556c2ba897439536b4872ca),
(4168, 4, 0xb5c36894a27c263a5b948768b427c9a358b579a6c243),
(4176, 3, 0x9723c5a864b39b742c685a28c65b3794a),
(4226, 2, 0x9a67258b34c28cb635479a),
(4240, 2, 0x5a763c4b9823a24b785c96),
(4256, 3, 0xb2895a6c34728c736945bab248ca57639),
(4288, 2, 0x93746ba5c82928a6573c4b),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p776_1 : ∀ m ∈ d776_1.map Prod.fst, Done 4 ([140, 776] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c776 : Done 5 ([140] ++ [776]) := from_cover_form_goal 1 4 [140, 776] (d776_0.map Prod.fst ++ d776_1.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨p776_0, p776_1⟩))

def d800_0 : List (Nat × Nat × Nat) := [
(1344, 27, 0x934258c7ba6896c57423ba973ac6285b4ba24375c98686c734295ba465893b7ac25b426789c3a37846cab295a2837cb5946a7536b4892cab256c49738c4b8632579ab986c73a4257936b58a24cc924b83a765c6b7342a85923978a56cb4cba7825936489764b253ac7c38a54b6297963bc4a85293b4c25a67884367b95a2c2ac65b479388b253a6c9477a3c86b2954b975836ac24),
(2068, 19, 0x86c32b495a784a3692c57b29a4b8c576384a3bc69752b2c759368a497c5a3684b2762c548b39a792c836b5a4bc6a2895473364b597a28ccb7a325869435c8426b9a7c63b45972a8423bc5a6978896542ab7c3a6b3542798ca9386c4752b9b86532ac472b76ac59348),
(2116, 21, 0xa37c2b8496532479bc68a55c86a7b29439452ac87b3627563c89a4bab7c25638942b3a7c965848c962475b3a7ac649b5832a967c4b5823cb7a69283543ac6489b275963bc7a2584567b9ca42835693cba8472839abc247563984b672c5a9276cb34a85c579348b26a23cb896547a7583bc2649a),
(2128, 19, 0x539486bc72ab46935a27c883c72659ab4c5927a36b84ca6b752439889b4765a32c29a45c738b639a2b6c845789ac427b356cab3842975623548c67ba9347862c9b5ac6358b7a942ca3b9657248b2a4c6378958ba35764c92b58624a93c783a7c29564b9bc62a58347),
(2192, 21, 0x7b5849c6a23645ab879c232a365b9487c67bca5392844695c3b2a78ca3b7549628c625834ab79a384527c69b6b3275ca849b89563c7a248cb7a53462973a4582c96bb78c9432a65a85c92b3764245893ca7b676ac4358b928a56942c7b375834962abca5c48367b92a7c4b532689c4293b675a8),
(2240, 20, 0xab683c54972c56472ba389c97a58264b332a958b4c674875cb32a96c6b283794a58a6b79c24539c76382b5a4b7c35462a89b9847c6a52336498a5c2b7c84a9b365728a69457c32bb92a68543c78a4cb726359923bca4856779c4265a8b3c93b68547a282a9c63475b42a9cb76538),
(2308, 20, 0xb68932a457c8ba6795c42372386cba945b5289c6a37468a37b94c522b76598ac432568734cab97a942c863b59b67235c8a447a63c59b8289653a2c7b4a7689bc34526983c2b7a54a485c693b2797345ca2b687859a42bc3638cb5a49276974a8bc65325b427a3c89675b62483c9a),
(2320, 18, 0xb452c36a987643a9c2b5879a2547c368b569ba32748c367ba5298c47a2684cb395cb459a2836727a684bc3958457b9a3c62ba3c59467283967ac42b8554389c672ba8ca647325b9c9a5b637248653c9b84a2787b236ac95445a927b3c688c465a7b239),
(2368, 21, 0xb457a38926c2cb7364a859759ba638c4257a46b8239cc57b96a4382486c37b259aa756b82c39474b386ac59285672c9a43b52c67ab938434276b5ca8948c6ba397254938c5b276aa93cb652478945b8ac362794c75832a6b387a26b495cc54b3a79826478ac953b624629ba573c8a75b69283c4),
(2564, 17, 0xcb6a47592836b89432ca757c39265a8b48a5942b367c654a2b98c375ba48296c7332cab459768c54a63982b74793bac6582b25c7a3498645c39276ba8928ac65b43746ca8532b79a65bc2734894ac75b83926c57a269b384a65247b3c89),
(2576, 17, 0x68a4c72b953b4a5867c329b7a48239c56c26a9b38574ba697382c4579a465b38c27a483b69c25245b39c67a8a4b32576c9848cb6a59327b79c2a8546326479a35c8ba763c45982b2ab394c5687a983b4675c27c594268ba34257ca96b38),
(2624, 17, 0x7c35862a94b52b9a64c387a39286c7b54a4b269538c7492b83ac675c6ab3895427a4785b9c2634c5a839b27683b9c675a4283942a76c5b42cba9765389278a56cb346c259b84a37b5a7924836c74b85a9326c458c6927b3a3c4782a59b6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p800_0 : ∀ m ∈ d800_0.map Prod.fst, Done 4 ([140, 800] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d800_1 : List (Nat × Nat × Nat) := [
(2688, 18, 0x273869b4ac54683572acb9b29c7a84563a72c65b389426abc3794858549bca763253b9ca62847469b25ca8735cb63942a7838bc5a49276ab85673492c9432a8c75b6427568cb93a45c3b8762a9829ba476c538b23956ca474738ca96b25ca653927b48),
(3076, 14, 0x4bca5987632a672b3594c879c8542a3b6a5b24c69378974c35b862ab948236a75c58934ca6b2778c95423b6a9a6c754b3822a893647c5b9a6bc48573289b7a6c534287a369b52c4489723ac5b6),
(3088, 12, 0x8b3ca752946938b457c6a2724956ac8b3a3624bc85979a52cb34786c93784b52a6ab794c62538745b36289ac39a85724bc67c3ab689542b5a284693c7473acb92568),
(3136, 12, 0x58bc6432a9792673a8c5b46289cb34a57854b37692ac75b4923ac688cba534972658a74632b9c42b39a6758c842ca736b95b9c3a76542827986c3ba456298ab735c4),
(3200, 12, 0xbc54896a7239cb245a7863862ba734c595984a2c376b72849ca5b366458b9ac32797b3c52846a8ca345927b6834b95726ca7b9548ca2632a476398c5b8a2c7b65394),
(3328, 12, 0x2b937a5c468b7a42c658937a68354bc9292384a5b6c7975ca26b843b82a743c965ac6542b937889653a2c7b4bc3a8742965ab23c69785434672b58ca9b3c65749a28),
(4114, 5, 0x7832b96c4a52b8a36794c5a43b289c5766573482bc9a9ab3246c587),
(4116, 4, 0xb43a58726c94957b8c3a265893627ac4b648c32975ab),
(4132, 7, 0x2a836b749c53a6b94c827528c739a45b6458abc39276345a27b986c8364b97ca25c87a9546b32),
(4144, 6, 0x2498b63a75c97c6b3485a2ab68324c59745b983c7a628c69b7a2543b25a3c96487),
(4162, 5, 0x756c29b43a87cb62389a4584c7236b59ab567ac938422a689bc4735),
(4164, 4, 0x59a3c782b4632b954c68a734c6a5982b7a6b98c43257),
(4168, 4, 0x4583c7a2b967b49a8c62535b48a7693c2a7c4385296b),
(4176, 4, 0x6b2a9c8574382b9a5374c69843b5c627a84675b923ca),
(4226, 1, 0x9867cb43a52),
(4240, 2, 0xb7592a3c864b72483ac965),
(4256, 4, 0x76b3849ac52c5ab3672948b823497a6c53b498a2c657),
(4288, 3, 0xc39457b82a69234cba68577a9b86534c2),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p800_1 : ∀ m ∈ d800_1.map Prod.fst, Done 4 ([140, 800] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c800 : Done 5 ([140] ++ [800]) := from_cover_form_goal 1 4 [140, 800] (d800_0.map Prod.fst ++ d800_1.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨p800_0, p800_1⟩))

def d2128_0 : List (Nat × Nat × Nat) := [
(2308, 14, 0x7a26893bc54b83479ac26559b83a6427c843c6ab975252a3c6b8497a685c247b934257ba3c869c942a8b3765395a4628bc737c5624b9a8a7b6293854c72bc8963a5476952ba4c38384a7b59c26),
(2564, 16, 0x395cab48672873a56bc9425926a3c748b845736ba9c22b796c354a823c8b6a7945846a75bc92375a43629c8b85b9a6c3742257683b9c4a7c6358ba29437c4869b5a27c2b86495a3657289a3bc46459a7328bcca38b964275),
(2688, 15, 0x42bc9538a678b546c3a792753b9624c8abc43a567982386742ca59b748a9653cb2945b7c86a3295a6c783b427b5946a283c9b7c68425a394cb756382a8563c7a4b2976b39248ca536bc95824a7765a9c2b483),
(2816, 16, 0xba8347952c649587a3bc62b2853479c6a27894a5b63ca3b24859c767a59c24386b7c6b25483a9286bc79543a634987ac5b285bca4679322c7b56489a38436bc2975a8967a3c2b457684a35b9c24693b528a7c76293845cab),
(4114, 6, 0x46a572389cba435b2c7698398c76a542b79a36b24c8582b963ca745826b3a597c4),
(4116, 5, 0x83c6742ab9536524b879ca4372b8956ca526b48973ca98372cb64a5),
(4132, 5, 0xa95c83672b4b5643c7a8295cb3987246a58b463c279ab7a83642c59),
(4144, 6, 0x4832ba765c973429c865ab6c798543b2a672a89cb3543ac6b298574632549ca87b),
(4162, 4, 0x874a3b92c56a43bc8576297ba3694258c986734ac5b2),
(4164, 3, 0x7236498bc5ac43296a5b78c95273648ab),
(4168, 5, 0x928ab35647c7942bc6538a34597bc862a98c5a2643b7b569a3274c8),
(4226, 2, 0x67b5a8394c23bc948725a6),
(4240, 2, 0x465ac927b38c7a4269853b),
(4256, 2, 0x6a5b8c497233ca5b986472),
(4288, 1, 0x856a73b4c29),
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
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2128_0 : ∀ m ∈ d2128_0.map Prod.fst, Done 4 ([140, 2128] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2128 : Done 5 ([140] ++ [2128]) := from_cover_form_goal 1 4 [140, 2128] (d2128_0.map Prod.fst)
  [0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2128_0))

def d2240_0 : List (Nat × Nat × Nat) := [
(2308, 14, 0xb2a894c563742b86c9a5735386a2c79b4ab3c2975684c43285a79b64acb58326973c52b98647a782c63b459a49cb6a52387837b296ca542ac6459783b8c69b7a25349c5a6b34827c947b85a326),
(2320, 14, 0x489372a5b6ca7638b2945ca958b2c67435478269ab3c8457bc36a92a5368c7b924abc6982475346bc3a589725c8b496237a3a657cb42896a94758c2b329b3584c76a7859c4b3a6259a624c738b),
(2564, 14, 0xb63a954c2782bc873954a67893b6c524a8b3295476ac5c367ab28499b6c52a84739ba25c648378ca9b763524b39a648c25746b95ac8372925c86a473b3ab7c652984c62b4a38795258473ba6c9),
(2576, 16, 0x963845cb72a8c96a5b473252a74c68b397a38b69254c756bca928433a2b4987c5689cb23a675493675a82cb4763895bc4a2769583b4ac29b5c863724a8479a5bc632b253a6c748982a436b759c8c42657a3b984a7b92365c),
(2816, 15, 0x879324c56ba7b59a428c638236bc9547a9b684c5a723a758694cb3279682ab4c3532597cb648a762389b4c5ab643ac8795235bca7264984985a6c3b72c6829b375a4b2456c39a8726457a38cb946c3a9b2578),
(4114, 5, 0xc8b9763a2452cb894563a72384b967ca524b573a986ccb2594863a7),
(4116, 4, 0xab8376c92453ab489c276558b67c49a325c842967ab3),
(4132, 6, 0x7b63285ca94c897253a64b83956b74a2ca96b23548c75824793c6ba9c748b5a236),
(4144, 5, 0xa496bc827354876cab5329b369a4527c852b346a9c873c42789b5a6),
(4162, 4, 0x53bc29a67848c36a4927b52b6c5837a9452486397bca),
(4164, 5, 0xc4589672a3bcba7369458267b5c23a894342c56789baa8c46b29357),
(4168, 5, 0x7a965832cb449b37a8256c92a3645c87b72c5948a36b8cb57a92346),
(4176, 4, 0x327a48bc659b832c5749a6b5a79c42638b648c35a792),
(4226, 3, 0x987463a5cb23284a6b9c7594c8673a5b2),
(4240, 2, 0x347a85b96c2756894b2ac3),
(4256, 3, 0xc8253a9674b84a639c27b537c62ab4958),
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
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2240_0 : ∀ m ∈ d2240_0.map Prod.fst, Done 4 ([140, 2240] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2240 : Done 5 ([140] ++ [2240]) := from_cover_form_goal 1 4 [140, 2240] (d2240_0.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2240_0))

def d2308_0 : List (Nat × Nat × Nat) := [
(2576, 15, 0xa2c4b7839568ca769b34528c6745ab923357926bc48aac8539726b47689bc32a54352496abc78398267c5b4a25936847cba8745b26a93cc583724ab69b346a8259c7384a52b76c99b5628a4c7342b83a5796c),
(2624, 15, 0x3ba49726c586b278435c9aa3965cb82478539b7a6c248342a79b65ca2679c3845b59bc3a6278454b2786a9c384a759b36c2c67328b945a56489bac2377a48c932b5694687ba352c92c754ab863976a3542cb8),
(2688, 15, 0x654ca23b987b4a3c528697a8b792c4653a948b32c6755827c9a346b9458ac6273bb35296487acc562893a74b4695bc2a3878ca762b5349a84b96c3527b928346c57a3a8c27b96546594723b8ca26cb753a894),
(4114, 4, 0x3bc728495a6963b825c47a49c62a357b8324a7698b5c),
(4116, 4, 0xb86924a53c78276ab549c373b849625caa26b5c97384),
(4132, 6, 0x9b86c3a524725c9b4783a65286cb9a4738297a563b4c8c637942ab5c57a3b86492),
(4144, 5, 0x9a5b2c68437acb43576982487b25a3c697bc245a9836bc627398a54),
(4162, 4, 0x8643c5b72a9c56b972438a92b63c57a84cb359824a76),
(4164, 4, 0x52864b973ca8ca6b934725ab84325c796475abc38962),
(4168, 4, 0x357c28b964a87924563abc2a4986735cb568c2a934b7),
(4176, 2, 0x8496acb7532369b745ac28),
(4226, 3, 0x6b5a78942c38ac3425b697765ca23b984),
(4240, 1, 0x463b5ca8972),
(4256, 3, 0x2c8a496573b3ab75649c2876c248359ab),
(4288, 2, 0x75cb483a692c5368924ba7),
(4354, 0, 0x0),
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
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2308_0 : ∀ m ∈ d2308_0.map Prod.fst, Done 4 ([140, 2308] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2308 : Done 5 ([140] ++ [2308]) := from_cover_form_goal 1 4 [140, 2308] (d2308_0.map Prod.fst)
  [0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2308_0))

theorem complete : Classical.choose (cover_form_goal 1 5 [140] [176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308]) := cover_of _ _ _ (by
  simp only [List.forall_mem_cons]
  exact ⟨c176, c584, c642, c672, c770, c776, c800, c2128, c2240, c2308, by simp⟩)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := StarPairSearch.complete
