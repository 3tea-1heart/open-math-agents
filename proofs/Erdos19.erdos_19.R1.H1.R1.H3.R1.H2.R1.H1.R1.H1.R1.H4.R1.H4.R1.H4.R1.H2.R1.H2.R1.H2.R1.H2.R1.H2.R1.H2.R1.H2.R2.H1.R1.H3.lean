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

def d274_0 : List (Nat × Nat × Nat) := [
(532, 41, 0x84697a5b2c34b9a268537ca28b96543c7a423cb86759a26738bc549c3947625ab86b3a782c549372498ac65b246c359b7a8ac67b8245938a935c42b67967a248b35ca26789b3c45893ab6247c53a7b89c625446b928ca375b4762389ac59c5a6b427387ab5349628c2b94ac73568237a89c6b5492b568a47c3c795832b64aa259386cb473b54682ac978c6b53a79422a9b56c73488c63a75b294253974bc86a5a63cb87942865732acb942347c5b86a9c56289a47b328ca7635b49642573cb98abc984276a53596b8ca4723ca253697b48b23a78c56493b956c2487a79c3584a62b),
(548, 45, 0x6a4c93275b845a682cb793b268573c9a47b4a69325c83b256c874a995ca3642b8779c65324b8a2ba4c89673565a27b83c49c57a398b62456b3ac29487b26ca3795844a932876c5b473b9a265c8ba8469537c22a943678b5c5b87a36c492b248a37956c8463ab2c597ac68279435b82374c9ba65b79a3452c867ba6498532c82957ba36c48c952ba36478c9b372456a7a943b26c5845ab826c7399c56a784b23975842c6ab327485c3a6b99ca53286b74823679ab4c5cb598a632477286ba94c3534c629a785b87365ab42c9a49567c3b28c65923b87a4925c8ba463752389bac64792465a7b83c6583b249ca7a9436c5872bb3598c76a42)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p274_0 : ∀ m ∈ d274_0.map Prod.fst, Done 4 ([140, 274] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d274_1 : List (Nat × Nat × Nat) := [
(578, 40, 0xa2c847956b33c8467a95b2682357cb9a48924bc63a578547b9c23a6b74963825acc48536ab927ab42367895ca259b87463cacb53296478c289a53647b5378ab62c94a348657cb299b85c63274a52a98763bc42c95b83a4768763452bc9ac974b8356a22c837a6b594247b859a63c962c5874a3b958bc276a436847b923ca5ba593c462783b486572c9a8c4a59627b3b26a94c85378265b9a374c2594687ac3b8a24c563b7987cb54a39622ca4b376859ab6792845c3bac69534287b6325c849a7a7498356bc226ba947358cc5497ab38624839c5a6b72c6a532987b4),
(580, 37, 0xb8329ac6475c986532ba74a7b2835694c6bc928a437563849b5ac27b748965a23c96b572438ac349b76ca2854759cab6328479a6c58b2389a57bc4326b859426c7a3459c832a76b8597246bc3aa724b53896c8c693ab25477b5a4893c62a783952b46c8c7a923b546453c2ba96787238ca4b6595b3a824c6978c25ab964733c4687ab592b4c67a35829a56b38942c7c6a589237b439a56c4872b2679b345ca84c8736ab59285b463c92a72bc45786a39756948bc23ac75892b46a32a8b4c67935628b3a59c74375a84b6c29)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p274_1 : ∀ m ∈ d274_1.map Prod.fst, Done 4 ([140, 274] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d274_2 : List (Nat × Nat × Nat) := [
(642, 43, 0xc2b758a96344cb8795326aba5796438c28374b6a92c57a423895c6bcb7a94862355ab3269478c6c7a89b354286a73492cb59c87b6a32546b7a352c849b6847925ac32cb94a87563859bc7a3246395c264a8b77649acb85235c4286ab793b23576948cac5748b369a2658c9b4a73228c4a79b5637a832b9645c64a7b32c895cba758234698c673ba425923854ac67b968b9245ac37c78236b45a989b673254acc76395b48a2268345a7bc9ac356b978249a3842c6b57cb8935427a657b82943ca6372b8ac64599832b46c5a79653b4a782c4798b2c635ab695234c87a95b4c7862a39b6c7358a42578362ba9c4),
(656, 39, 0x5cb2647a3988759236ab4cb65439827cab7382c94a5682cb95364a77c23a8b65492ab8596743c8c957423ab69278acb54365ba3694c72859c34ab87262738a46cb59cb48a9576323cb87a594629285c6b374ac93b287a5649b562c4a78382597ab3c4697b52a463c88679ab2354c2679a4835bc8a56329bc74329a745c86bb9a57286c349a8376425cbab27486c953268c57a39b4ca7b3486259cb486a39275b9482ca53765ca796824b3872b953c64aa7b4839c5628b9524763ca9452c6a87b3c6529a7834b89b6a2375c4b784c6239a5c68372ba459)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p274_2 : ∀ m ∈ d274_2.map Prod.fst, Done 4 ([140, 274] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d274_3 : List (Nat × Nat × Nat) := [
(672, 44, 0x6c2458793ab23a5b976c845c4a26b93789478cba3526ba849c357262ba93c78465a987cb32465732a98b45c625cb938647aa47c2638b59657a38492bc597a632c84bc7946a8b352b359a8726c4c89253a64b789a732645bcc67923a458b25743ac6b89b782c65a34934a5796c82b26b93758c4a52ba987364c498362a57bc97a842c6b352b986c37a45b6957a842c3485926c3ba7732b6c49a858759ca3b246534769cb28a23958ac674b95867bc24a35874623a9cbc634a598b728bc64372a5938569ba7c42ca83b29576486c2b9753a4976b2c5348a5c7a9836b4285b743c29a6a736254c89bb8c37492a6586cb27953a4),
(704, 38, 0x2a946bc3875867c325a49b52864ba739c3c4a596287bb3245678ac972ab4659c83a345297b86c263ba84c5793b7a48659c2976528b43ac47ab5c38296c597243a86b7692834ab5c528ab76c94385c2ab63749c482693ab75b54273968acab7985c62433ac78b95264b2c6875493aa643b9578c28c9574326ab4b26793c8a592b86753c4a6b7a249835c27c6483b95a9752b34a86c437b2a9c856b625c4983a7925c843b6a7cb245986a3787b3659c24a34692ac75b839cb6a85247a984cb65372a9356b87c242b965a3c847ca98532467b),
(2068, 22, 0x7a5cb34896253697b824ca2ac548973b6b27a465938cca79643b52829cb48653a7675938ca24ba94c38b2576237c954a68bb694723a85c264973b5c8a27c5489ba3693c28a4b6757c8936a524b8b36a24c9577c953b24a869742c8b635a9276bca3845a2b3564897cb5c376824a9b64982357ac9285bca7346),
(2116, 21, 0x3985a72c64b2638497ba5c493bc56728a584a293c67b45bc38962a7a7625b4c93853bc86a7942867329cb4a5a6783b2c459978ab4c63526b49a238c57c8592b637a4c67a5b49283482c3675ba92683a4bc759284c7a3b5968b93c7562a4c283547a96b493a75b862cb85469c72a33968c7a524b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p274_3 : ∀ m ∈ d274_3.map Prod.fst, Done 4 ([140, 274] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d274_4 : List (Nat × Nat × Nat) := [
(2192, 21, 0x8b52a346c79c25a47983b62a8c96b34755c2483ab69729a756834cb2c9573b6a48c93a5748b2687cb9a54623237654cba898295c7a346bb854a2937c6b967a8342c58c6b52a794372859cb643ab236a7849c5925c8637ba4cb9463a78255a4b869372ca9482b3c57645382a67b9c8259a6b734c),
(2240, 21, 0xac674b385293794268ab5c8b36754a9c26c479ab2853bc87432695aa348257b96cb2c87536a49a69b527c834b26c973584a8c79245ba6383ac67594b265b92734c8a9c5a867342b85a43b7c62936b294c58a75cb24a978637c92a54b6382b4c693a5786b8c5923a74bc786325a942cb8a356497),
(2564, 17, 0xac4875326b9bc34a298657945367b8ca27b36c958a4237925c846ba479abc58623264a97b85c328736c945ab7a48b3c259649a365b782cb7a36c59428a576b92c3849ca78532b46576a289bc43c2634789ab5c54386972ab8c7a365b249),
(2624, 18, 0x967b3824ac57a5936c248b94a37628c5b76832c954ab8b36a79245ca45836b27c98b952643ca72b8c4956a37c48b36759a2a7b6538c9428765a493bc282376b9ca457c9ab65382436ac84572b9564bc9a782348b96c2a735234a687c95b2ba36c97548),
(2688, 16, 0x5329c87ba462a9bc6475837654ba23c8953b2c9a468737849abc562972ab4c586342ac3b75986c293b8a5746c537b64a892a9472b6385c8c96a52b47337b2486c59a724963cab5879c2458b3a6a29b65437c8769438c52ab),
(4116, 6, 0x35b278c649a642c359b7a8cb24a879536bc4259a3678863acb7524926c894b5a73),
(4132, 6, 0xb796a82c345b9784c32a65a2b395487c6289ba3765c4a65c3b842974ab7692c538),
(4162, 5, 0x2b893a5c46764327ac89b5c47a8632b5998c62a5b34725a6893b7c4),
(4164, 4, 0x546837acb92a297b84365cbc2356a78947b8693c25a4),
(4226, 3, 0xac96548732ba83b279465c8497b263c5a),
(4240, 3, 0xac8694357b24ba7592c8369658347ab2c),
(4256, 3, 0x29a4b3768c55c874a629b3845a9327c6b),
(4288, 2, 0xb5389426c7a647a235bc89),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p274_4 : ∀ m ∈ d274_4.map Prod.fst, Done 4 ([140, 274] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c274 : Done 5 ([140] ++ [274]) := from_cover_form_goal 1 4 [140, 274] (d274_0.map Prod.fst ++ d274_1.map Prod.fst ++ d274_2.map Prod.fst ++ d274_3.map Prod.fst ++ d274_4.map Prod.fst)
  [9, 17, 17, 0, 0, 17, 0, 0, 17, 17, 0, 0, 0, 0, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 17, 0, 0, 17, 17, 0, 17, 0, 0, 17, 2, 2, 2, 2, 2, 0, 0, 17, 0, 0, 17, 17, 0, 0, 0, 0, 17, 17, 17, 17, 0, 0, 17, 17, 0, 0, 0, 17, 2, 2, 2, 2, 2, 2, 2, 2, 0, 17, 0, 0, 17, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p274_0, p274_1⟩, p274_2⟩, p274_3⟩, p274_4⟩))

def d276_0 : List (Nat × Nat × Nat) := [
(530, 41, 0x3c726b4895a92a8bc7534695a6c7823b483a4659b27c396b7825a4c87b2964ca35325976bc84a7438cab296579c5263a8b48297ac634b597a5c3246b86294387abc5c87a954b23686a3c29b5478b6ca3249757a95b2486c3b4a5386c9726498c2ab35782679cb435a97b32a465c8b259a7c8643829567ac34ba48765b92c38596a7c23b4bc825936a476a958c27b434c67328b5a92738c694ba554786ba932c976b52c483ac7568294ba336529c478ab2349c57a68bb4c7368295a47a59b3862c85632ba9c7435724bc68a98acb259467345cb23769a88abc23769542ba6435c978),
(548, 43, 0x39b6745ac82659c7b3284a5ca3628947bc368792ba5425874ca96b35c879463b2aa7682b3c495283ab95c467cb59872463a79bc86354a289564a372bc962abc4387549bc3652a878c6b957432a72953a6cb485cb23649a8742a53cb8976283a6c975b4237459b8ca679ba632854ca9c63487b529a32487c65b46a8592c37b25478b3ac69b25c6478a9392a435c76b8639b5a748c2837c96a5b242c384b769a54875bc693a2486c53a2b795784b3629caa74b83c2596c874695a23b3a7b48c59625964b378c2a367854bac2929a4c5638b758a9bc63472657ab38924c8257cb6394a7c4658329bac63842957ab)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_0 : ∀ m ∈ d276_0.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_1 : List (Nat × Nat × Nat) := [
(560, 41, 0xb823954ca67c245378a6b93b6a27498c5279586c4ba3c38569b4a27b369c8245a7a63b925c487c47863a52b9694a385bc277295a683bc42b387459ac6a4c38b59762a248956c3b7c28ba7359467894bc56a32c9473b25a86c53a96247b8c2958a47b63c429a5687b3a6c87524b39b46985723ca8376bc9542a483c765ba92b74ac9536825c38274ba965437b926c8a82695bac347237c48ab569659b87a243c37c6982a4b547a563b9c8269835b7a24cb753ac92486c49a76285b3b6a429573c8425ab7c869386a5379b2c42ac5b947638b3598a72c647395a82c4b67a85b39462c),
(578, 38, 0x6b34725c9a87ab28c359647ba6325c84963a84b25c7938ac6b95247273895cba46cb486397a5294568ab37c2c697b8a4235a2973568b4c932b5c876a47a3285b69c4564cba382799842a75bc637bc29a538649643c527b8a23abc647958259b84c367ab642a5783c95643ac8792b4b87396c2a56249b783a5ca597864b32c4796a2b58c362ba354879c43a92b6c75867b5329a84c284ac5639b79467bca38256b94537a28c45728c693ab482c75b3a69b3826c9a574b59428a76c3452c73b98a643a5cb69872b254c8a36974358a972c6b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_1 : ∀ m ∈ d276_1.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_2 : List (Nat × Nat × Nat) := [
(580, 36, 0x8b9763ac425a7b3952c468c64789253ab79832465cab275bc84963a7b9a5c432686384a792bc58c5926734ba357648c9ba236bc58a29744ac65b723988376b9c2a5493cb8624a57b895763c2a46a9473528bccab78436259ca23b78596473b65a8c9249b85a73c624b53c972a46882a6b59c743279a63845bcc638297a45b9b4735826ca725abc486934739cba8526ca38b7452694795c3b6a28a48b52697c3c683b7452a9c583b9267a44cb38a57962c97b84352a6537a498b2c667928a45cb347a5293cb68),
(584, 39, 0x9b5ca687342c7956a32b843759bac64288765ba943c2c37542a689b5a24869b3c74376b852ac9265b37984ac836c9b275a496a4c5837b2b862c53974ab246ac785938297634acb546cba398572ab95326784cc52ba479638a69cb578234b789a3652c46429853bc7a94a86b5372c47c9a83625ba95b8467c237359a6b28c425678943bac54ba68723c934ab72659c8254ca7b693826a79c835b4ba587496c328b2375ac6947ca539428b69c5a678234bb3a759826c48562b7c39a48ab7c356942948bac675324276b8539ca4635a987c2b6ac28937b45)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_2 : ∀ m ∈ d276_2.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_3 : List (Nat × Nat × Nat) := [
(592, 35, 0x6495823cb7aa87632c95b4a45bc9873264ba386c725945286ab379c5b4379ac628acb243679589b245c76a38ac83b6527497cab5234968a6835279c4b47835a92c6b7a539624c8b8a49c37256b97cb862a543a259637c84b7a5968c234b45738c269aba48735b26c9a384b7952c6276c8394ba5c24a935786b5b248a96c378c5a7394b26825b67a49c38b2ca95476348a3bc976254b8c2a573697c635ab28496c5a847b9237285cba3946ab4583926c7267a9c835b4b73ac56248979c63ba5842),
(642, 37, 0xbc23957a864485b69ca237b92c563a847a73826954cb86a2743cb59572b9a38c6445362a87b9c628c9574a3bb26c435879a68c49b5a7323b4687ac59247392ab8c65c3549b28a672a845b9763c8c65b934a2795b4c7862a363b294a78c55a239684b7c475368c2ba972a9365c84bc538a94b2769ac85627b4347cb68a59326873c5942ba8736bc5a9425c476a823b9b4c73982a563247c958b6a548763abc929c786b5342acb4278a9536758324c6ba9b9a35487c265928a63b4c796c4b7852a35a968b2743c6385ca7294b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_3 : ∀ m ∈ d276_3.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_4 : List (Nat × Nat × Nat) := [
(656, 37, 0x9a7b48532c6945637bac82b362547a8c939b278c54a623c97b56a485c38a74b29662c89573ab435274a968bc3948bca52678c6ab3547293294c76ab5874386b29a5cc792a6354b82a543c8b9766cb53a847295c387a496b2c45862b73a923c5798b46a483a6b52c97c742398ba56648c2b95a7384c63279b5ac46893a2b5775ac842936b236c85a94b79458bca6732b5c2843a9677c6a94325b8c42568b73a992678c43a5b9374c652ab872598b6ca34457a923bc86ca6953b7248cb245a86937c53b42769a8a294386b75c),
(672, 38, 0xcab7296853426b475a938cb732c596a4842a596b83c7c5a436829b723a8946b5c7a7b59c42638a27bc9638543a952b46c87732c8594a6bb4c795a3862b985736ac2456a3bc89724846375a2bc928a36b97c4523c69ba745858ca24b6937486c73a2b958a596732bc4692b378ac54793b68c2a5497284ac6b35947c3ba285682a36794bc55c86b9a7324b43a8c56792926c4758b3a52a9387c64b9573c482b6a9b286a34c759a38c26754b7ca5b392846c763b5942a8795bc34682a2c978a536b4a25b4683c798ab6435972c836259b47ac)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_4 : ∀ m ∈ d276_4.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_5 : List (Nat × Nat × Nat) := [
(704, 34, 0xa7862b593c492b8ca35746a76b324859c495a672b3c874c286a935bca92835764ba56273c498bb63524987ac4a59673cb82792684b53acb84ac967523b796342ca58539ba6728c42b54a3c968752ba7964c387364b82c95ac5284a96b37239574b8ca63b5a78492c6a9c5b84632747b58a3c96276a5829b43c2b7a5463c898b635a7c42953c8b924a672a856bc73498ca7b954623943658a7cb28ca957b36246c2859a374b4ca2b587369ca38b4762592c978b35a64c3b289476a5),
(770, 37, 0xb795a2638c4962ac4b783527c489b365a74628ca539b825976c4b3a83c69b275a4793248b56ac874a629b53c47cba53698275496a2c38ba7b6593842c2a76c9b3485542b36c87a98c9b76a4325583c24a967bb842c569a7347538bc2a692895b37c46a95a38c64b277982b635a4c76238954bca6728a3c495ba843c26b7952a95cb8473673a8c24b56927b6c8934a5c73695b48a287924ba365c836c9b275a4c795b2643a858a4b796c235634a928b7c8b52ca37946267a4859b3c9ac24b875367a3894c526b5986c7b234a),
(776, 37, 0xa678b235c493a59b26c874659248c3ab7576b9c2438ab978a542c63ab9675248c36ba2c9837543426a958c7b752b9846ca3c25ab84739675b9a8c3624a5847629c3b2649b3ac875528367ac94b82b963547cac8b532a9746792c84b56a3b9864a35c27753689c24bac72536948abb8452ca9376c76b82549a3235879c64ba9b56c8a734242b83c7956ac9285a63b74726b9584c3a47538bc2a692b6c859734a3c24a576b89562b79c348a475a93c2b68938a7652b4c73a648b29c5b973c4256a83964b7a582c524a3c97b68)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_5 : ∀ m ∈ d276_5.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_6 : List (Nat × Nat × Nat) := [
(800, 35, 0x495273ab86c8a79b432c65893a27bc6549672c48a35b628359ab47c8ca7369b524b79842a63c57cb5236984a6a382547cb96a527b984c3c583a9726b4b4876ca29538237569bca4b76c5423a989a2548c367bb658c3a9724a68c3257b9493ba687452cab294c76538c64a7285b9385b976c3a243625b4ac9877359c82b46aa73b29c64857c625983ab48267bca394529734685bac32569bac8477563a894b2c7acb39864523cb276495a8bc63258947ab749c358a269b35c6827a4c528b9364a7),
(832, 33, 0x4a5c6b78932a4387b2c965924ac65b378c758b9624a3a93c7b48625bc9547682a3b2945c67a837ab8c946352247c6a5938b54bac7362893627a54b89c264ab98c375584a7b32c9659643cb2a87cb673a98245b859ca62473426cb7a85393576ab24c89947c3ab286537462a58bc929a4b7c5386b57a689432cca3b27954682c94b8a63757ba594c62387ca5469283bb3c8a9762455ca7238b4969b3a78425c69b682a53c47a9c47635b824739cba8526876ac2b4935),
(2116, 20, 0x765932c8b4a5b78a62c4933a4b2587c69a78b694c325527acb839468a2c974b635a29538b4c6794bc7835a26bc5486a72935c8724ab693cb24857396a46bac538279853a697b4c2238956c74aba6b483572c94cb82569a37b85976234caa976b34852c5c42369b78aa7635b4892c),
(2128, 18, 0x57463ba29c8976b8542ca3863cb74a25925846b397ac28a4c53b697a7694538c2b59a3284b6c7796a3bc584274ab638295c529bac6847332ab67c4985c73289a54b68c6ab794325c75963248ab8a967b432c5a6c4987b532b5a624879c378cb63492a5),
(2192, 19, 0x9546c3a28b78ca746592b39478bca6523b759386c4a2ba2795483c679cb63284a5628a79c4b537bc9a523486b8a45c693275c783a6b29443cb87596a298c74a6b3525983a47c6b2c3952ba6784c6594b83a27ca9b56273489b2548c367a89674b3a52cca94853267b),
(2240, 19, 0xc2b7938546a732b4895c6aa4869b523c74753b982a6cb74963a258c2cb3a8456798b634579a2cc5372b648a97b9c863245a856a2c73b49bc34a96587289c2457b3a695ba87c364223946b7ac857265ab849c3bc496387a52ba49827536c846a57b29c385376ba294c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p276_6 : ∀ m ∈ d276_6.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d276_7 : List (Nat × Nat × Nat) := [
(2368, 18, 0x276a9b3584c647a9b3582c7423cb8569a746a5bc93823a596c2b874b634c98725a8796325bac48a362b74c598b365497ac235bc84792a68c4a569b723386ca52479bc73569b42a88596b7a2c34bc892357a64396bc72584a8b32c56a4797436a895b2c),
(2564, 17, 0x826ab94c3579257683b4ac85c7a9b2643a9765b4832c69234ba7c58697bc2583a463942ab78c5a7962b4835cb92647853ac92a4c56738ba28bc69534785a36bc7249297463c5ab83987ac426b5ba3c584792682a695bc74326a7485cb39),
(2576, 16, 0x7ab3295c64825c6947ab3825b8a3679c449cb6357a82c435679b8a26b8724ac593c6875a49b23a25cb39748657a36b42c89bc85a734629b7549c32a86c43b26587a9ba4c365972872c6ba958435c37628ba94589a2c4763b),
(2624, 17, 0x3cb7526498ab43c6a785293458b726ac973c86a9b425a659b32c4877ab34c825698ba5267c493bc6748259a382b73a5c94627846ac539b3a5c26978b498b632ca57482c9a673b456bc8a237954278a3645cb9745a8b9c6239367b852a4c),
(2688, 17, 0x846c5297ba356a842793bc3a942b7658ca64823597bc5a48763cb2974a9bc856237c59ba6284384a3b52c967472893c6a5bb395726c48ab29384c7a56c687253b4a924378cba596c568432b97a42cba836579c4692b358a77c598462b3a),
(2816, 16, 0x2b79c6834a5c69582a7b43496785cb32a436c72a8b95bc28473a9657395b8c2a46c94238ba765487b3ca5962c4532b6a879b897a5423c6789ca2b3465327c85b64a9872459ab6c3c495823a67bc467b2359a89b3847625ca),
(4114, 6, 0x653a4b9782c47c6a2b8935925c837a46b93a58b7462cca9b83742655a83472b9c6),
(4132, 6, 0x85467c32b9aa7863295bc4a985732b64c5cb3647a9828ab62374c95ca253697b48),
(4144, 6, 0x4b638c5a7293a5984b6c27c547263ba986c5b27984a39bc652834a7b542a3679c8),
(4162, 5, 0x52c49a3876b6ba5378c49269a42587cb3c794a8352b6bac57648329),
(4164, 4, 0x974c6b5a832ac859632b47b6a382974c57a3c248b596),
(4168, 4, 0xa5c48b692375986ca7423b754b362c89a3ba527c9486),
(4176, 4, 0x2b58394ca6723a7546b89c9c582673ba495c487a3b62),
(4226, 2, 0x36782a9c4b55b867a3c294),
(4240, 2, 0x98c63ba5742724c38ba695),
(4256, 3, 0x7b4c9a325864b87c6392a548ac526973b),
(4288, 2, 0xc476328b95a956748a2bc3),
(4354, 0, 0x0),
(4360, 0, 0x0),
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
theorem p276_7 : ∀ m ∈ d276_7.map Prod.fst, Done 4 ([140, 276] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c276 : Done 5 ([140] ++ [276]) := from_cover_form_goal 1 4 [140, 276] (d276_0.map Prod.fst ++ d276_1.map Prod.fst ++ d276_2.map Prod.fst ++ d276_3.map Prod.fst ++ d276_4.map Prod.fst ++ d276_5.map Prod.fst ++ d276_6.map Prod.fst ++ d276_7.map Prod.fst)
  [25, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨p276_0, p276_1⟩, p276_2⟩, p276_3⟩, p276_4⟩, p276_5⟩, p276_6⟩, p276_7⟩))

def d532_0 : List (Nat × Nat × Nat) := [
(642, 43, 0x3ba52c849767c294836b5a5284637a9cb9425687b3ca5c347a96b8294a7c38562ba7625c38b946a8495b3c728b94236ac5775b3a69824c25846cb37a9783a2654c9bb26389c4a57b749c6a83259ca783b62548c7ab532649a2978b63c45c65a98237b4b8476c5239a86a39b247c5cb247a5963896738524bca892376cb4a5ac874b635295769842ab3cb75ca6489238964b2357ac3978426ac5b6c53b47a892a794c28b653c974a5238b69cba6834527524836ab7c9a379c58624bc795683a24b7a463b95c28c732894ba568235b9a6c477ca59248b6396b34c8257acb4523a97868369cba5742562ba4c3987),
(672, 42, 0xc5742836b9a6359bc847a285b9a7236c4327ab6549c8c69b823a75489245ca37b6b84a29573c67ca428356b9463b9587a2c9a587b23c46cb247a5983637c628945ba745896b3c2aa2856c94b37b8a65c49273c5243ab986789b3527a64cbc9534a62879468537ac2b9b847a562c3b376ca598247359ca26b8447c6832ba59bc7859324a6c23ab947586b8934c52a76a265978bc43829765ac34b942c635b87a83675c9ba246c59a78234b5749b23ca865967b432c8a92856c73a4bb98c743265ac9534a87b267ca9b682543592b83a476c627abc8394568bc475239a7c6395824ba832b6c4a975)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_0 : ∀ m ∈ d532_0.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_1 : List (Nat × Nat × Nat) := [
(704, 37, 0x865974abc326378ac5b4292458b3ac76974a6c3b8259648acb72359cb378a42956bc5438a7692a2673498bc595247ca638ba2b8947635c7263a98c5b43a254897cb6b7a24c65839b9324ca5687b563492a87c398bc64a2577a84cb95263c72b36985a4bc37954826a9785c6ba243b92ac73485689a52c7364b47b2593c86a452679b83ca7b8562ac9348253b7ac9462985cb376a484637bc2a5972a4b6839c568473a9bc52b4587c6a923c39a58627b45248ca9637b47c39a5682b4b59873ca26c423a96875bca856324b79),
(770, 40, 0x75a984b632c37ab49c258684c2367b5a97b5a48369c25bc239467a82973485b6ca6b3c84a72592b498567ca39c25b7486a32ab5389467c4326b9a7c58bc96a7254388a24cb6397523c59a7b468c24963a578b7923c4658ab86a5b37c924c6245983ab79c5a68237b4c5498376ba26c42398a7b59ca84b357627659ca2b834b85974326ac728bc963a45cb76593824a825bc936a4792a87b54c634795cba6328b384c6279a589a6243b57c85a2496b37c6749cba523827c9b354a86792368cb4a5cb95742386aa86c23b4975a6c5973482b253b9c6a48746372c859ab)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_1 : ∀ m ∈ d532_1.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_2 : List (Nat × Nat × Nat) := [
(776, 40, 0xa6854bc27934b63c2a8759b23a7c95846a4587b3c926639b4ac2875849a37c2b56972b4c83a562945c78a3b63a9c584b7266a5389bc4275c87a96243b3976c284b5a6283b57ca49764bca593288395cb672a4436c7852b9ac35a24b87698b95467c3a2487ba563c92c548972a36bc4a9362875b3527b94a68cb728a69435ca7486c39b5259b3a6c7482b2a7359c8467a84bc952638b36742c59aa95c3b486279c24a35687bbc598a42673b7529436ac88c3a427b5968a674c3295b48a5c639b27386295bc7a4b846c37a529547a3826c9b748b3659c2aa375c896b42),
(800, 40, 0x4c8b9a37526689475bc3a2a476c593b28ba59c738264ab4257693c8ab86539472c5cb7863a29457ba289c643348a652cb792658a4c39b78796bca4352926ca58374b893467c5ba25a9c86743b2b8c64a32975b85c39a6427b96c5a87423b79c3a48526b8435ca9672345a6278c9b73859ac2b462a95c684b374c5a76328b9b9c684253a7c847a2369b579b4632a85c9723856acb4b2ca345798654263b7ca8969a38cb7254947b35682ac5742ca96b835a486c97b23274c93b85a64b623759ac862b95784ac337cb265498a8a67b934c25ca749b8635249ab675c328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_2 : ∀ m ∈ d532_2.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_3 : List (Nat × Nat × Nat) := [
(832, 34, 0x29386ca54b7ca8b36245975b42c739a683a84297b5c65ba278c3469c249785a36b637ab8c29548c2b4a5967339b4a265c87672483c9a5b54b29a3c86739764b25ca82c495b7a6838c365ab92746c8795b2a437436ac8529b9c5a4b8726386a25943b7c532879abc646758bc349a29325b84ac763467b925c8a2ac386b75497b3648295ca8276cb9354a87b6a5392c4463a9b82c75c63b49258a784379ab2c652ac48b9763598b6c352a748263ab549c78236ab5c74992768a53c4b),
(1092, 28, 0x39a5c86247b7a36b5942c873862b459ca5984bc6327a74b8c923a659762584ac3b85a769b3c24bc9532a7864847365b2ac98263b95ca4772ba38645c95483a972bc6a28396b45c7b98c67352a4936578a2bc47ca359428b6a984523c67b6749235ab8cc624837a95bb93286a5c47a42978c6b35a28b94635c78ab743c692548a6c532b97b978a26435c2348ba976c5b7c49a58326b9a65c48327),
(1104, 28, 0x793268a5bc4652cba947833bc682479a525ba634987ca458b7329c627648bc359a8ab63c794528a43956b27cc547b3862a9c649873a25bac2478395b6c5248936ba75ca384697b2397b46ca258b37a9c865425762cab4983c7862b543a9486cb932a753a27c54b8696a8c2b94573473a9b5682cb4873ac2956a2c73b48596249358c7ab65b283a4c697894a76235bc59b76ac4382a74c3296b85),
(1154, 31, 0x98746a25bc3723a68c594b843975b2a6c42ba38c7569947a865b32cbc97256843a3862b9547acc753249b6a88795bc6a423276b4c93a584376ac5928bca9532b7648394b67a52c8a23b846c9756c89a753b24237a54c69b8a43698c27b595642c3ab879635cb42a78bc85693472a476c35b9a288b26a45c379874b236c95a2b495c73a86c726583a94b5b87362c49aa8b7524963c9785cb6a2439b7c58324a6536b98c27a4b294a63587c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_3 : ∀ m ∈ d532_3.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_4 : List (Nat × Nat × Nat) := [
(1168, 29, 0x47ac5368b92c4a369528b7cab946872357238c695a4b427983c6ba58a4c93b6257438ab2759c629658acb437b276a3948c52475a638cb9c39b56287a4c6278345ba9c2a648b359775c246ab389ba436789c528754692ca3bb7c58432a6996bc34582a742b753ca896cb723a54698b64879253cab8a54937c269c36a48752b749526ca38b83429b65a7cc432b9586a7b95a3487c26ac862347b59b98763a4c52),
(1184, 31, 0x43cba26758923c679ba485b32c67459a84b297c35a8689b2a467c539b843c5762ac73b962854ab8a6c359472b6839542a7cb7435c98a267592ac386b4573849bc26a4b7385c69a2c5ba2893764a5c368972b49a465723bc8c87a9b46532483cb7a2695423bca576988263b954ac784b769a5c23b73c49a85269268357cab496bc354a278c69ba48752356c327984aba9b483576c2892a73bc64592568ba473c82794563abcba87243c659),
(1216, 28, 0x24573a96c8b74cba82569332a965b47c8684c57a93b292ba7c53846c36b5a2849726c97a5b834b2435986ac7935286c74ab7c38a64295b79842b3ac658ba537294c679bc86a5243c5823a69b74ac49b682735928476a3cb542a8769b5c3928a356c7b4b26c754938ac3b75924a683248bc957a636c24ba857947bc583296a927a865c43b94bc68a75327ab8326945c756bc32489a7c3695ba284),
(1282, 27, 0x4a798b3625cc2b85374a69625b3847c9a8679c2b3a45368794c25aba57c6b98432ab58c632947a86c57b93245c7a983b4264a8b6c97532ba985276c3464789ba532ca2698354bc7265498cba374a8c2379b656237594c8ab7ab683c945257b4ac382969435ba76c828ac72396b5452c73b9846a5468c3ab729523ac4b9687ca968324b7583c69b2a574cb97538642a285b937c46a),
(1284, 24, 0x3984cb652a797386c245abc8a3b97265475ab698324c25a6c4873b9a29875b6c34a3647c2958bb9865c3247a9cb58a73426b4a85c69732847693ac52b8c6ba5347298b79623c5a427c8b5639a48b36742c59a97a5c86b2439b5c2a648738a7b34c692565b79328ac43ab427c5869843756a2bc9b2c736495a8ba34926c587a69c527b834),
(1288, 26, 0xb986a73c24554a9283cb67a942c58b7369c64a587b3234a8c6592b732cb6475a892c7849635ba3659ab4782c972bc45a68385b42c9673a26387945bca8a92567c4b38a7934c5b627594c38b6a2a328957bc64495b8ac2673b4879ca3526a96cb2354872a845967c3b829ac673b459bc85a326749c83675b4a27c59a682b433627cb458a98c75642b9a3a75b94c3682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_4 : ∀ m ∈ d532_4.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_5 : List (Nat × Nat × Nat) := [
(1296, 25, 0x9c3468a5b723294ac58b67924a6537cb857483b69c2a298a6c5347bab49285763c257a8c9346b978ba54c362a7852b3c964a6789543c2b38245a76bc93a24b7c5968a7c289635b4c476b235a8926c475ab839c6835b47a2978c52ab396482b956ac743b587932c46aba7c3985462842c73a6b595c367489ab29bc2854a73673652c8b4a9ca3b5897246),
(1312, 27, 0xa5386b4972c7b948a62c5338cb594a6727ab2849536c2543b9c76a893678a4b5c2a62b83795c4c385ab96247bca643278598c45a62b793c5b824367a982a3b5947c6c69b832a457a84b2c657937a69358b24cca2b4786359267a48cb9353b95a87264ca32b95847c69487bca563282b97a546c3c4326ba57984753a9c2b687983c4265ab459b832a7c697bc6523a4839b672ca854),
(1344, 24, 0x685c9b2a7345b24938c76a2a536c97b4883597a6b24c83c2546b9a7ca562834b79942c6735ab892846ac357b5c6a4987b2347ca29b583658267b349ac28a3b5467c9ac57983462b9c8564b32a739267cba8543a274cb8695c726395a84b6587ca4923b9b3a56824c782735b649ca73a5689b42cc75236ba94884a62379bc58b67935ac24),
(2116, 21, 0x7c9358ba6425b8c4a962739257b3a486c5726ac9834b69a738452bc6794ca8b325286549b7a3c854c3b926a7a6b3425798c26c4a7b35896b7a528c493843a56927cbca3897b5462b68ca5327948c3964a27b5735948c2b6ab43a87c659249bca3527867cb4598326a36bc597248ab63594c8a72),
(2128, 20, 0x952b74386ca6b8ac352974c56a432b78957c34a2b6985964b3872ca9b4c58327a69b485a7632cc726a89435b8465a9b27c396ba527c834c97a83b5246426cab59783745ac283b697a2659483cb37b89526a4cb78964ac3522436cb975a8b2543a97c86b85ca632479a7b6483c592),
(2192, 20, 0x479cb356a28765a29b3c4872bc8a93654c26a7983b5473492ca86b5453826c7ab956924ac873ba83cb649257839b75c624a7483c5ab9629874c62b3a5b72c695a438b24a6c597832b48c5a96378bc5742369a38a79c425b6826cb73a59447cb5932a6839a4c6b257836b95a2c847),
(2240, 18, 0x46835b92ca7a23486b759c3c7295ba48693a86752b4c94cb72538a657c3b268a947c8695b243aa96bc578234a65b42987c36ca78523b49389bc264a57b742a3569c8a3589cb6742a26b75348c9bc59467823a924acb85763a8b53c49627a978b5c2463),
(2308, 18, 0x45783b269cac6957428b3a9a243b567c8c63b74859a2ba2c976543842769ac835b582cb4367a93426b95ac87b758329c6a4cb7a8253964b67895a432c23b8a74695c475abc326892b5937c684ac724a3958b6b526a4873c9b96c574238a834ba62c597),
(2320, 19, 0x93567c2b4a8bc596a8742339c684b2a753c275649ab8bc7a8964532a5b398762c4c43896b2a576a49852c73b58936bac472ba492c3685756c9a3487b249b567c3a82bc5972483a6b459a8726c35c86b972a43ca36592487b473a9b5682c7a94c382b56bc87365942a),
(2368, 17, 0x9376cb85a425c28364a7b9a568b79342ca6859cb4723278456b39ac4625ba3879c6837ca4b95256b9a4873c2bc3a24965788b427a596c324ab589c37689576ab423c48bc972a6356b947238a5cb638a2475c9859ac263b478732acb9654)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p532_5 : ∀ m ∈ d532_5.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d532_6 : List (Nat × Nat × Nat) := [
(2624, 16, 0x256ba3487c92549bca3876a6354987b2c72b348c59a65ca3927846b2a6cb597834987a5b46c3238275c649abac698324b57b98634a7c25c549287a36b8937c6b5a245c3a68b942746ba952837c42cb5976a3846ac382795b),
(2688, 17, 0xbc5a69372483792a5c648b425c36ba9788263ab947c56978c4b253a24c7ba36958b24c3a59687763a58bc92492a45b8376c847b6a95c235987ab64c32b26c53a4798ca3b7485269bc24783a9655c76843ba927ac3924586b5a849b6237c),
(2816, 17, 0xa27b5c836949c24357a6b82654cb3789a574ab3c2968375a28b4c964267cb53a989ab6748253ca64b79835c2b6859c37a247ab389c625423a597c648b25796c3b4a87c4538629ba7a364c958b2764938c5a2b976cb584a325b76823ca94),
(3076, 13, 0x6439bc875a2a5c26398b47a46cb259387c7b3625498a38a69b25c74294abc3678579c2843ba6594567c82a3b46ba3958c7239acb2654872a68c59743b3526c7b984ac76b82549a3),
(3088, 13, 0x935678ba2c4b87a4c52639439587b6c2ac42563978aba74296b8c5375b892c3a6439ba64587c22a9cb374685a2b4c538679756c83ba4923689725ac4b5c24376ab984562a9b3c78),
(3136, 12, 0x5ac328b49766b89a23745c9b83c64275a7365c28b4a9a75c62b348992837a65cb4b5983c462a7462bc3a85972a3b9c65487273b6c9584ab2364a58c7983a79b24c65),
(3200, 11, 0x67594328cba3b75c28964ab23c68597a47923c6b485a2c793456b8a453b2896c7a48b357a9c62857ac2b9643a9cb25784362a4895c763bb8a74269c35),
(3328, 11, 0xa76524b89c33ab95847c628924657bac34836b7c2a5973956b482acabc52849367c5983247ba689a7cb236457453a92c86b9a5c864723ba76b8c59234),
(4114, 6, 0x3bc52894a769a837c6b524ab8c4279563569827cb3a423947b65c8a6bca3287954),
(4132, 7, 0xc759a623b84bc635a42879637b89452acca3b86794522ac568479b3b9284ca3756c8957a46b32),
(4144, 6, 0x85a72cb39649a4625c783b364ba258c7968a7b549c325786b93a24c6578cba3924),
(4162, 4, 0xb64a28935c77985234bca63926b7c584aa459b3876c2),
(4164, 5, 0xc468ab7539292a8657c34b87394b5c62a98243576acb25b84a9c736),
(4168, 5, 0x652743cb89a34b756a92c8b79a34562c83cab2749568735ac296b84),
(4176, 5, 0x7ca32b85946a7358462b9c5b784a632c948c37b5962a8a45bc76923),
(4226, 3, 0x438bca5927678364529cba4ba3c287659),
(4240, 2, 0x395846c7ba22ac438976b5),
(4256, 2, 0x8b2375a94c6ca7635924b8),
(4288, 1, 0x3948cb6a257),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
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
theorem p532_6 : ∀ m ∈ d532_6.map Prod.fst, Done 4 ([140, 532] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c532 : Done 5 ([140] ++ [532]) := from_cover_form_goal 1 4 [140, 532] (d532_0.map Prod.fst ++ d532_1.map Prod.fst ++ d532_2.map Prod.fst ++ d532_3.map Prod.fst ++ d532_4.map Prod.fst ++ d532_5.map Prod.fst ++ d532_6.map Prod.fst)
  [28, 44, 0, 0, 0, 0, 0, 0, 0, 2, 14, 38, 30, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨p532_0, p532_1⟩, p532_2⟩, p532_3⟩, p532_4⟩, p532_5⟩, p532_6⟩))

def d592_0 : List (Nat × Nat × Nat) := [
(642, 39, 0x47c28365ab93928ba7465c4b65782c3a9a24397b856c3ba64859c27a92436c785b96bc4a285732b739548c6a82a3cb96547ac76b2934583967b425ca8ac579b638249b84537ca628a427b9635c9284735ac6b7bc432859a6c89427365ba8b93765c4a29c83654b7a2b7a294568c3269583a74bc239865cb47ab2837a65c94c47b256839aa95c872634b7b59624c8a3b4ac5832697ba9c2586743c792683a54bc67b829a4534376958bac224a93b85c6794ca768253bb9a586243c783a4c657b92364958cab27a752c348b699cb283a6574c49b68273a5),
(672, 40, 0x9a38c2b76452567c3a94b8b469523a78c2736895ca4b38a4b652c973a8cb2675498ca6245b3974938275bac6b348762ca599723a4568cb6a28b37495cc4352b786a9c473a285b69c92b7a86354c4a53876b296349ba752c837b549a86c2a29563cb48746278bc53a9a9487cb26539a2568b347c7a83b295c64ca942b57863943265a7cb87534b6c28a95bc36a2498747ca295b3865476bc2938a46389ba257c5c289ab46372a6b845397c54bc873269a8ab942567c327b5849a63c9c74236a85b9638c54a72bc6423987a5b4637c2b59a8a6b859374c2c4689537ba2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p592_0 : ∀ m ∈ d592_0.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d592_1 : List (Nat × Nat × Nat) := [
(770, 37, 0x9b85c723a4649bc2753a869b345672ac8c8453a9b2763a86745c2b9b954326ac87b6ac5943278b98432a76c58cb6943527a3a749bc5826456738cba925b896a3c247ba592367c482647c3b58a9cb693254a8737cab465289b62a748c359b3c6284a5798724c6b5a939743cba2568c63b849a7527264538b9ac574b69c238aab9c65728439834a527bc627ab84653c9ab4c32756895c874a692b324cb9a367588b3a246c59779cba485362829c6745ba3543c76a8b92cb6432579a8276ca354b89bc82643957a4793c586b2a),
(772, 35, 0x9b6875c243a672a94bc853738649ac52b364789bc25a5879ca2b643893b726ac54a79384c526b8a7259364bc243b5786ac928b9746a3c5397a26c5b8445b92ca367875b9c8463a2c4a7269538b7b3648a95c29b84a5327c6b96c2a84357c3a7592486b7485ab629c3b7a69c48523a39587b26c4398467b5ca267a329c58b489c657a32b4836c2794ba5897b423ac56729568bc34ac46a38257b97c95a438b62b74a63258c942bc356978aca837b26459825a476c9b34367ba2c95827c493b85a6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p592_1 : ∀ m ∈ d592_1.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d592_2 : List (Nat × Nat × Nat) := [
(776, 39, 0x5c3a48b9672c7b9243856ab3846295a7cbac296345787b98a4c6532ba382c95467b578c9a34626b3ca425789c35872a69b47683c92b45a8596a37bc24a9537b42c86c53a489b7627b3846ca92562a7c85b934acb487536297c8b6294a53672a9483c5b2763a58bc4932b675c48a9b678532a9c4642593cba789b5c268734a738ab4695c27986bca5243b945ca67328b25c3987a64b47369c28a594c23658ab77928c4356ab47a835b692c7c46b8a2953b7c635a248952839bac6477c5a8b429363a8c296b547b2a3c659487b84ac5673298936cb2a754),
(800, 36, 0x86a52b3c7499276548c3ab298a4c7365b5769bc8a243ca3295b47688357249b6ac5847b6a329cc965ab2837467953bc824a8369ba7c52468372cba9546834a7bc529c685a4b9732a78692b4c3582397b6c54ac29458a673bc62b38457a92794c38b65a7392ca8b46548b75ac23963b62c57a84982a3964b57c6b93472a5c85cb63942a78b263c4a8597a7c9546832b2458ac679b35289ba6c37497cb36845a29b6a58427c3398b6c7425a27a3c48b659a62485c37b9564983b7ac28c5a69427b39a256847c3b),
(1154, 31, 0x975c4328a6bac2389465b75672b48a93ca4923b8c76528975ca346bb9475ac3862a6578b934c2ca326594b78c5a67b82493547ac93b6826c7b98a5432873ab4562c97823bc495a68ca6952b473586a42b9c73b69a785234cba9542c367824835b6a97c524acb68397c573249a68b38765c24ba9a6c5829374b2c5b7a48963c7b3249568a7a3b9c826549a267453c8bcb9853246a7b62c59437a8297a6b54c83ba6879c2345276cb5843a9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p592_2 : ∀ m ∈ d592_2.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d592_3 : List (Nat × Nat × Nat) := [
(1168, 28, 0x52a63798b4c4c5ab62987324c8b35976aabc2693548778a26c4b5938cb7635492a97465cb832a4c67385ab92a97c263b85489765a2c4b3759a246b38c8269bca354756c4a92837b6cab387294546925a738bc7c4a86592b36cb9873452a69c82a37b5425c64b37a98a2b56c94738c796854ab32cb9726a43859258c67a4b3365a2478b9cc9b268375a4a89567c4b23985c42b3a67486725b3ca9),
(1184, 30, 0x48539a276cb9b27c58346a54c23a7698b362c97485ba85b94a276c3c42b5a783965b8a36794c262a384bc597b8935c42a767c429ba56838925a3647bc5c86743ba92539b68c2a47bc862495a735698274c3ba2563a749cb8524938a6c7ba23b68549c79ca8356b724293a684b5c756a42378b9c2c836b9a5742ac89465b73423b56a9c877986c3ba452759cb286a43c89b53a74268a69c4b5723b7c826534a9389bc54627a),
(1216, 28, 0xb342567a89c49abc3527868c2374695ba473c9526a8b79b2c38564a84596a327bc23798ba4c657c6459a28b3b459ac26873746ba5893c27ca6954b832a659b3278c4946785b3c2a5c42386ba97a5839472cb646329bc758a753426a9c8bb6847c3a529476cb9a5832ca89b257346459a2b8367cc58679b42a35c9a3b8627456a4b9c83729634bc275a8b2a4635798c34a7b52c8968963a5b42c7),
(1282, 25, 0x5ba79624c839256a834bc7325864c9a7b293b745c68a3b49a5278c646c3b92857a762a3854bc92b9a5c7348674a658b23c98ac69b425733ca265894b78c2a37946b5234b67c5a98824b76593ac8bc76534a92cb3a9846725697a38c425bc6324a79b58ca2b473586993c56782b4a2467c9583ba5b248769ac3c62b38457a95926784bac3435962b8ca7),
(1284, 23, 0x5a68b947c324b9c3a867528ba2496c357a7849b563c275964c3ab28243c97b5a8624537a86bc9843a65792cb5368749bac2549c7638ba27b65483ca92b96753c248a73c82a6b495258a93b67c442c9b85736a3a42c796b58965b8427ca39843ac6b7257c9ba5628349b85c63724a72594a836bc5c3786ab492695a38c427b),
(1288, 26, 0x765c394a82bbc52a946378a235849cb762c683549ab7784b23a6c594b7659a23c8bc2657983a4897a32c5b4634279b658ac8c47329b5a67ca369b28458a62c73549b36b4c2859a7423b97a5c687a8c496523b798264c53ab6c8a9b23574c6b78349a52b5497a283c62b48a937c56749a6285bc39a835b24c76a52cb683749524ab63879c5c8463ab792a3b69c72845)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p592_3 : ∀ m ∈ d592_3.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d592_4 : List (Nat × Nat × Nat) := [
(1296, 24, 0x87b462c953a2537ba4968cb3a2458c769c789b2543a63b8a492c5679b87ca4632552ab693c47893c576b284a9a5cb2768434b5a973c628826c374a5b9742b9a3568ca6b498275c3478a3b965c25c4283a96b787956b432ac98c5a467b239bc658a2743b653a847c2984a6cb327597826453cba959a34cb2678ca36b254879b6a3594c872),
(1312, 26, 0x2bc9a43865786c4a72b3597cb4985236a8a36752c4b9594a378c2b6725b9684ac3397a62b5c84a54bc3672983864592ab7cb9487c6a35282a7bc943568a672493bc548c9653b72a7a596c4b8238c9b7a5243627459c3a8b6ca3b5697248463782b59ac7362489b5cac8b9472536a82b97ca6345493b67a8c25bc483925a762378459ac6b2a638495b7c3b9482c76a5),
(1344, 22, 0x564b2c98a7328574cb9a3684ac327659b7b5a94c28368c7924653bac98543a62b72a38bc954678a7346529cba7486c59b32478b3ca6925b7c93468a252348b6a795c87325a4cb96b7a5983c2647a2495b368c723ab5846c9cab863245792795c64a83bc54a63879b2762c58a3b49785a429b63c42b3ac96578),
(2068, 21, 0xc54ba3296788b42a76c35927c4b635a89586937b2a4cca4b38957266983b7c25a4ba496853c279276a853b4c389524ca6b747ab35c29685934c762a8b385927b6c4a56ba934728c48c29b76a35c2a56389b742973c684b5a897a562c3b475ca624938bc76392b45a8ca2b38457698b63a4597c2),
(2116, 21, 0x72638459bca57463a289cb23568c479abc92543a68b753b8469c72a9b3a846c752cab278463592648a95c3b77c948b236a584596372bca8469a3725cba5b23c97684c4295837ba6c23a8b95647b68a34572c9853c4692ba7c53b82964a75926a3bc478b7856329ac44b937568ca254369782acb),
(2192, 20, 0x645a382b7c95783b942a6c5479ba326c8a587b942c368634b592c7a6784ba23c953abc4582967a26789b43c5524abc38796a73562c4b9875386b94a2c8b96a7425c3c5267b893a44ba83c7265947c3ba82965b6597842ac37b698a5c423bc3a42785697a8395b26c4846957a23cb),
(2240, 20, 0x54b386ac927a4538c29b76657bca9284346cb3587a29ac4b75628933bc625874a96ab2874935c9586c243ba78c65423a7b9826379b5a4ca76c49352b8762485b3ac99a6bc574832bc685a324792b53498ac76768bc4a952345b92a38c76469b35a2c78ab3485c72969ac4583726b),
(2308, 17, 0xcb69435872a3724ba569c8ba692c73584823bc67a459769582b43ca8c62974b53a9b34c52687a782c635b94a9723a5bc864b75c463298a72c4a96b8359456c23ba87ca3b569724848cb5a729369482a657cb33567b4a9c8246cb5387a29),
(2320, 19, 0x79a42835b6c98a734c56b22684a7cb593a2837b9c54672b3856ca4935c9248a76b9ac4273b5688a3b267945c526a7b4839cc976a2853b48ba694327c5abc59736482946c23a75b87a963b482c582976b5c34a7496acb3825543b9a8c2677859cb46a32634b8795ca2),
(2368, 18, 0xc67ba253984a2765bc4938973c46a25b83c6594ab872473c9b82a6527b8964ac35857c9b264a3c528ba63974b3785c24a69c6284a935b72794836ac5b254c637a98b39a46825bc73a945c2b8679bc28a536478a2379465bc48a9b5723c6c57482a93b6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p592_4 : ∀ m ∈ d592_4.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d592_5 : List (Nat × Nat × Nat) := [
(2564, 19, 0x3a9c847256ba726b4359c8cb367924a5887423965bac24768359bca4b27a369c854cb38a27569839cb6a72458a65429b7c35c3768ab4924258ac6739b8b97a3c254657b64a9c38267c3b95a28457c9b63a2488c7b635a9246a235cb9784b629548a37c23a748c65b9),
(2688, 17, 0x3ab4926587cb938625ac74239b765a48c827653bc94a94a86c52b37754b86a3c296459bc387a27a95b3486c278c6a439b25cab39857246ac8b6594723967ab852c43762c95a483ba2c64b3859773c924865ab3c62b9a45877283cba5964),
(2816, 17, 0x39426bca7859c87a4b265359a2837cb4645c93b8a7627a3284b5c698c6a237b495947b863ac258a3975b42c6b7946a8c3526ca34972b58b7a2943c5867349c2b8a65a764c3859b2c932b7856a4c64a9b8257342cb579a3685c8276ab493),
(3076, 12, 0x6c953872ba4672c895a4b3c46325b79a86c3b529a874365c49a2b78a259683cb475bac637829427985ca46b35374c8962ba4b9a532c768395468bc27aca7238b5964),
(3088, 12, 0x295c7348a6b825c6ab4937a68394c527b68529734abc8539cb6a24796b52a4738c42a5c93b768b7c652a34893548b27c96a2a49bc638755c76348ba92384a67c925b),
(3136, 12, 0x4ac763b85922c94b386a75a4679c32b583b59628c7a46534ca8b9725c78b94263a96a7bc382542c8763b954a8b37c2569a48293bc64a754582a96cb3739c246ba857),
(3200, 14, 0xb5789a43c6254b637c298ab526943ca78834695b27ca25b6439a87c5a42876c9b3629837a5c4bba5296483c7258c4b3769a586c4a72b93b23ca4675899b3786c24a55974283cab6a239567cb48),
(3328, 13, 0x4a2b67593c86ab89542c7356bc42a3987c932b7856a46bc2a937584935a2c6487b42b95867ca37a628394c5b65c297a38b459b8a674c329b865432ac7ba2769c3485748b2c93a65),
(4114, 6, 0x72a4583b6c9b659238c47a648c953b7a24ca538729b67c6b5a3284934cb27a6598),
(4116, 5, 0xba596c83472ab7849c65328359a62c74b9325a8c7b465c67483ba92),
(4132, 6, 0xb7a548c2693672c5a834b9b286a37594c5c67823ba9482a7956cb43bc7689a2354),
(4144, 6, 0xc542a386b97b4a63c82957c798a3b2564927a5c64b38586947ca23b946ac8275b3),
(4162, 5, 0x5ca7249b368a43b97526c8624a7398cb5b59a6c4273837c68a249b5),
(4164, 4, 0x65ab7c92348c6a38574b927359ac2b4685c6387ab492),
(4168, 5, 0x9a84b376c5286b23ca94579a8324765bc26847935bca2ab34c75986),
(4226, 2, 0x7823b469ca5a6b9274c853),
(4240, 2, 0x3acb274965839b465c2a78),
(4256, 3, 0x564ca728b93c728496a5b3c28356b947a),
(4288, 2, 0x97b6485ac32465bc9a2378),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4736, 0, 0x0),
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
theorem p592_5 : ∀ m ∈ d592_5.map Prod.fst, Done 4 ([140, 592] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c592 : Done 5 ([140] ++ [592]) := from_cover_form_goal 1 4 [140, 592] (d592_0.map Prod.fst ++ d592_1.map Prod.fst ++ d592_2.map Prod.fst ++ d592_3.map Prod.fst ++ d592_4.map Prod.fst ++ d592_5.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨p592_0, p592_1⟩, p592_2⟩, p592_3⟩, p592_4⟩, p592_5⟩))

def d656_0 : List (Nat × Nat × Nat) := [
(770, 39, 0x38ab4c75629b23a789c465529b48c736a62cab358794735acb6829485a3c79624b97b42c835a689a264b537c8295c6a374b2567ab984c32a9584b763c4723b5ac8699cb3a587462273b9c54a865a2c639784b9b6a58423c7b96a8357c24876a92b45c35b4627c3a9896cb3587a24794283b65ac635984ba7c28b2c95346a75c8726ab4938923647c5ba927a3486bc5579c34b286aa463b7c895286792ba354c863abc97524c5923b4a7688263497a5cb463bc957a82395c84b276a47983b56a2cc75ba49286392bc76a453873542b689ac2b54c8a3967),
(772, 36, 0x267b3598c4ab7364958a2c3a84679bc2568b24759ac37b894c6a32574c2968ba5372bc9a35864564cb73928aa4567cb2938238b56a7c948c362459a7b839b5672c4ac432b7a568946598c3ab72263548bca79ac83795462bc768b23a9458c796b3254a6924c8a53b75c7a642b8933c584a297b6a84c256b79328495cb6a375c873a2b496839bc574a264758ba36c29bc863a527494b2a975c36856a42bc3987c5832b7a964246c87a9b5397c5836ba42bac32867549ca638524b793976b825ca423b9a6478c5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p656_0 : ∀ m ∈ d656_0.map Prod.fst, Done 4 ([140, 656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d656_1 : List (Nat × Nat × Nat) := [
(776, 40, 0x24cb95a67385a96c72b3482b9783c645a5c3678ba4295a249b837c636a5cb48927a795c4836b25c3a4982b7664ca92853b78c7b596a423528639ab47c65b482c73a93b6c947285a67c3295ab48a63895472cbc736852ba49c248b65a793b7c6a498325b2569ca3748a75824963cbb784259c36a89a4c5736b25c7a649b32842bc3a6759865a7b98c234a7b5c4236986c839b725a449c8b237a569a46cb85723a3792b8654c9b84a7326c5a3c4289b5678a6c4795b2365a384b927c36279b5c48a762849c35bab8a36c59427563a9b2c487a692835c47b78945a63bc2),
(800, 40, 0x58b47c6a239bc958427a36429c78a36b5a9b684c7532a674985c3b23765ba249c83c826a4b59739a58467c2b7b95c8324a6c4a783b562969a37c854b243bc2a7596867b8c35a942c638275a4b927369c8a5b465297ac38b4879a24bc65383657bac92478495c23a6b7684a5cb9326937ba8425c792a3b85c46ca956847b32c3749a865b27c9a536b8246794852cb3a6b9c84a572332c64ab8795463bca875293579c426ba834c28ab7596c3582a769b448b7a563c29a923b4658c7538c9b74a2657b923846acc89b2a57463ac85736b924b7934652a8ca657982b3c4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p656_1 : ∀ m ∈ d656_1.map Prod.fst, Done 4 ([140, 656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d656_2 : List (Nat × Nat × Nat) := [
(832, 36, 0x48ac7b63925ab8347692c5b6452a873c946ac5798b32379b5c6248aab8364927c5c246389b7a5c63b529748a7b329a56c48798642a5cb347bca263895a7964b28c353a24975cb86b369845a27c65ba8c93742935c762b8a472a6b3849c54738b9c6a255964acb2387b6a584379c2582ab93c47647b35a268c98ca79b365422795c64a83ba5c642b93782c4689b73a52384a5bc96726a8c94b537ca3b28975462b7a36894c5b645a9873c245b2a9783c67a38bc26954c687b3294a52a84bc67935537a846b9c2),
(1184, 32, 0x29856c34b7a46935b278ac5c8b94a67236b79c3528a4a7896cb34522485c9367bab945a36728c9283b6a47c52ba85496c37829b63ac745cb865924a37a75864b29c3523a46b879c564ab92c3786ba7492c835b96c48253a7c92438b7a56458379ca26b9b72643a5c83a8b59c6274435927acb8682a3695c74b8c5b273694a75b86ac2943cb584a23769826c957a4b3c8394ba6572249a76cb385c76598b43a248563abc9727c84563ba92ba2593c4678),
(1216, 29, 0xa825c73694b746c9a23b58ca8394b576232ab56c49875738ba24c968523c4b97a6b9c23a87456276c3a548b9bc954a678238b49a237c563695b72ca48a749b5362c86a3b275894c9b68ac5437282596374acbcb5a92346875c387a2b49693c56872b4a3a678245c9b82b965a473c5c4a368b2973bc829475a64738b5ac2694895a2673cb6a4c589b3728c5b24a3967278654c39ab5c76428ba93a65493b7c82),
(1282, 26, 0x7923854ba6c46a9c38b752b2965348a7c9c5374a628b687943ac2b5a27b9563c484738c596b2a236c5b4a8798367a925bc438a56c4b9277c8b259436a7294c36ba585a8c63b42792745ab36c895c867a9b423a92b7c35648cba6582349796a84735bc2875a39b26c4a794b3568c287cb3a942653294687c5abcb894a376255c836a2b497bc5392748a68437b92c56a),
(1284, 24, 0xac367954b82ac6b483759273c8b926a45395abc67482634a9c278b523794bc6a58b328a96475cc695b3a78428475bc92a365c47a62b893a352c87b4692c9ab37648529b73ac54867625c9b3a483c85642b9a746b3c98752a357624bca895347a82c9b62a9584b763c6c579b824a398c5a2b3467ca356827b498253b7a49c67428ca93b65)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p656_2 : ∀ m ∈ d656_2.map Prod.fst, Done 4 ([140, 656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d656_3 : List (Nat × Nat × Nat) := [
(1288, 27, 0xa894c57632b5824a736c9b5c269b7a834c5943a286b75a69c27843b59b346c8a272539bc4a867b632c5a74892ac7438b9568962537a4bc825673bca4937b2a9584c65c376a2b498b7a932486c55b369a7c824754a2cb9863973a658bc4294bc856723a7632b54ac89765a9c2384b34876c25b9a475a23bc9687c4b2a83965a9487c652b37ab34295c684739b5a8c627a32b69584c),
(1296, 24, 0x54a6cb32879b487a93c265a3b62c9548795867ac24b3236bc8945a7986b743c25a7c59b632a48a3c25467b988c69a74b523362c5a9b748678bca2349592a576c483b82675394bca8459cba3726593ca7846b2c6b7824a3595978463cab29a763b584c2459268b3a7ca35987b624c9b6c83527a482375b649cabc367982a45429b8c53a76),
(1312, 28, 0x5473b28ca692765bc843a9b7254398a6c8243596cab7572c639a84b46c2b9853a7cb742658a39759c34b28a63976a2b485c92b73486ac548b37652c9a4ab56c73289a64c83592b7c89372ab6549a3c75846b27352a8496bcb73a65892c45b8a362c4974796c283ba5392684ca75bbc392a45876578c69243ab3a8c95276b48ca96b32745c7489536b2a5bc34a987623ab2c8467595b7a84692c3),
(1344, 23, 0x875b4a32c69296ba485c73ab586c9372456a4c2b837974c2b93865a5b7a38426c9b9257c86a34895acb643727cb68a32945857ca93264bb7493ca258682a347956bc7842a5b3c693a4b879526c83569b724ca92b3675c84a56849ba732c956c87a2b438c953a74b26a7425b69c388c36475ba298c69a752b43527ab34869c),
(2068, 19, 0x9b476a328c532ba957c8464563ca8792bc7584a62b93ba584c3972657a62b438c986972ca354b84c26375b9a9ba7c624358bc596a824739476ac5283b47398ac2b6589b3c46a527ba785c4932664b7c3a582947ca3b95862a6852b79c433c4259ba786635987c2ab4),
(2116, 17, 0x68b4237a5c96395ba82c74ca64b258973259c673b48abc38597426ac679834ba252b49c635a78379b4c2658aa569c4372b82bc45786a3936c29b4a7588295cba4736a86c74b23954c8ab357962b58649a73c242a3579b6c8ac79265483b),
(2128, 18, 0xb652a38974c8576b24ac935c928b6a3474538c7a29b635c246b9a873a54297b8c669a283b7c454c5967ab3285b247a3c896c63a7b82495246c3895ab756b93a2c847c84a57b26395ba7832c496632c5b9a87452ba936847c4856bc3972a8246a37b9c5),
(2240, 19, 0xc2978b43a65548372a6c9b4b3ac295786a3879256c4bb4a329587c642a6597b3c8c62538479abc78592b43a66379a582bc482b6a54397cb2345c897a6c67845a9b233679ab5c482b735c4a2986a5b942376c8638a47bc5297b958463ac27bc28a63549ca25483796b),
(2308, 17, 0x93487c25b6a6348cba759267859cb32a4c5793268b4ab8c63459a72c2549b63a789b6c57a4328b5a3249867c8263a7b495c429b58ca367967ca254b38ac3245698b74258c397b6a74b35862ac9bc327a8956435642cb98a7ac897b63524),
(2320, 18, 0x685b234ac798a63b25794cb2495a68c739a652487c3b375a48b296c5c4937ab62892a46853b7c92786ca345b597c4a6832b9c845a736b257483bc2a6924c8a356b97264c98537bab475a9c63284c3729b85a6a283b9675c458a4bc327968ba3956472c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p656_3 : ∀ m ∈ d656_3.map Prod.fst, Done 4 ([140, 656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d656_4 : List (Nat × Nat × Nat) := [
(2368, 18, 0x3286c57ab4984a372695bca3654b87c92934b75c28a673c2ba8496593bc56247a875c894ab3262c896b537a492c56483ba7ba784c395268579acb6234c87ba3246594576ba829c39b586ca7324ca367b498527c623a45b897426c395b8aba3c8976254),
(2564, 17, 0x3462cab9758865a24b97c384c6a3b792563487b2c9a549635bc8a27256ac8479b3cb394a57628bca3426957896cb254a87359a6b43c87228b9675c3a4687c9ab425375b89a46c23c943862b75a8c69457b3a2b7c3549862a5b7a423689c),
(2624, 17, 0x56a83c24b97c6429ba75837685c94b23a7a9cb32684534c95a27b867293c58b6a4924c6ba7385ca689b5437236ab854972c83a5b29c46778c49b536a242cb9a765389762c54b8a346289a573cb469b57ca3829ba658327c4249a76cb385),
(2816, 18, 0x2895b3ca467843c7ab95626b9ac748253b289c6543a7a9c4b235678b94c2a673856c97ab85432c594a368b277648ac5923b485723b9ca62376b54ac89c4b378a52966589a7b42c397c5a8643b2269a7c5b384bc5382a7496a86c734b259ab736c48259),
(3076, 11, 0x843b296a57c3548ca7629b85b4c79a3629cab7634528859a67c234b29c685374ab94387c52ab6b798a3465c27683ca5942b469738bc2a55c7486ab293),
(3088, 13, 0x8cb6497325a5a482c973b624938b675ca47a6c35b928c6a72b384958a6734b529ccb3697a4582ac596b32847736b59428cabc793a8642565bc837294a897634c25ba2684c75ba39),
(3136, 14, 0x96c54382ba7728c6b5493a87c29b64a352a367985b4c42a9c357b682c63b9a8457c87b59a24639b867c3a524b23ac698475b57648c3a2986a7c5b29439b586ca7342b46358ac29748a9c65b372),
(3200, 10, 0xc5348b79a628cb42637a5995cba4783628a6c347925b3ab968475c2739b2ca6845672c945a8b38cb7293456a9a87c62453bca472b35968),
(3328, 14, 0x43cb72a6598c62547b3a986c5b274398a3cb2a7894565c7a268b493587c634ba92b9c42a35867274ca8539b658793ba642c65c849ab273b54623a79c8298ca6b34758c65b7a492373a59cb6248),
(4114, 6, 0xb83a976c4527c6249b835a365c94a827b2675c9ab43882a7956cb3498c2b4a7563),
(4116, 5, 0xc43896275ab87a5c69432b25ca684973b2a489b63c755786b43ca29),
(4132, 5, 0x2785649ac3b827bc954a36b76c49a238538c6429ba576c9b538a724),
(4144, 6, 0x9856723a4cba2349cb5867c84a97356b28ca95726b43526b47c938a4623cb759a8),
(4162, 4, 0xb2438a576c93426957ac8b468ac53b27928b9a47635c),
(4164, 3, 0x3c6572a489b2947bac53865846b379c2a),
(4168, 3, 0xc48596b73a287593c6a24b9c683572ab4),
(4176, 4, 0x2546b9c3a87b35c46879a287bc9465a328392a7c456b),
(4226, 3, 0xa625874c93b7694ca5328b584c9627b3a),
(4256, 3, 0xa34289c675b3284c6ba57929b576c84a3),
(4288, 2, 0x67984acb3528c57ab64329),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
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
theorem p656_4 : ∀ m ∈ d656_4.map Prod.fst, Done 4 ([140, 656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c656 : Done 5 ([140] ++ [656]) := from_cover_form_goal 1 4 [140, 656] (d656_0.map Prod.fst ++ d656_1.map Prod.fst ++ d656_2.map Prod.fst ++ d656_3.map Prod.fst ++ d656_4.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p656_0, p656_1⟩, p656_2⟩, p656_3⟩, p656_4⟩))

def d772_0 : List (Nat × Nat × Nat) := [
(1288, 27, 0x7ab584c2369cba469372586b897c2a3548265b7a394c5246ba873c95928473ba6ca6c43b9728542ab95678c3ca853746b29cb958327a462468b9c537a423acb58679b7ca43985263ac52b6794842a9b3c756883567ba492c6c83b294a5747a98536bc227b98c6a534b7a56c48329837ba96452cc23b657a498c4827635b9acb5289374a684253ab76c98b92c7a6354c29b48a6357),
(1296, 22, 0xba38526c74998243ac6b755b36a4c9278b7ca954268336497b8ac52c73582b46a937b68a2c9546c7853492ba56a342789cb47ca6b325982a983654c7b4285bac73693a8467c529b374865b9c2a736ca89452ba37b45928c6cab724359689b784362a5cb73a4962c85478b5396ac28cb97a546238c9b72a5364),
(1312, 29, 0x2695738ca4b74b23895ac67924bac538632ac984b567632c8a975b42784a36cb59b862957c3a49864cb5a732369b5c47a825a239bc48769b5c2a6834726497c358ba264ac8537b946b583279cac983567a24b84a397b52c6492a3867cb59b8647532cab5a429678c3847b53a26c9b73ac498526a248c3956b7c57a4b3982682953a7c64b63b79485ac2725a4bc96834578abc236948653bc7a295b27483c69a),
(1344, 25, 0xa5b69c82743b9c2a685347c579b2364a8843b567ca297ca5369284b7b84a2596c39b6a42c3578359b8c7642a8a63b742c593a26bc897547c3659b482a4a2b68c597376cb952384ac54793862aba72b84963c57c6b5943a2839b4c78a65246bc593287a82c59346ba78a5792346cb7632c4b985ab76c5a984239824a3cb6573698574bca2b936a2c5487),
(2068, 20, 0x837b96245ca964a735c82bb96a84c53729328c5746ba84673952bca275638a4b9c8cb9546372a825c7ba36945b7a382c6947a325486cb9736bc98254aa64523b798c76cb35492a8756384cb92ac84b2a59637469ca5837b2843679ac52b845b6932ac7b26a3458c97bc2859473a6),
(2116, 21, 0x782b5ca93647c9846b352a4cb9a5763287253bc469a8a39b248c75664359bca2875a9648c7b32bc6349278a584a6cb9523765b9847a23c63984b572ac75c24693b8aac2b6584793ac643b59872964a5873cb265c38794a2b73952c8b4a639c5b4a26782749b8356ca8b3759426ca93c58762a4b),
(2128, 18, 0x6c3a472895b8c9732b465a7a5236b894c58936bc247a3257ba684c9857a9b6c234ca592847b3684b7a3c96258ba9536c7244c5ab962738529a83674cb4ca59b2876347a5b632c989357a8c2b6482b63954ac7763ab82c5492bc957a38644cb8a396275),
(2192, 20, 0x9a362bc458727c89b6a534274c5a839b639b248c675aa536b9872c4b749ac5268385426bc379ac5962873ab42ac6538497bc84b7a2356965a7c4b893297c2486a53b52ba36c7489ac4b325698772b38495c6a7c59b24836aa96524b78c34978a23b6c54857cba932642ac7b38596),
(2240, 18, 0xc4b283a5796b86c27943a548a5cb32796a924c75b3683759ca46b2876b35a249c887a359b462c3c6b29a758434a89b2c567379425c6ab89b6c352a784bc8296473a55439b862ac77b94c683a52574ab98236cb896c27a4354b97ca3652876c32b458a9),
(2320, 18, 0x4cb825a369769c253ba8478b23c57a649c64b3859a7273a945c68b28a6579b324c64ac298b3578276395a4bca748539b6c293786c52b4a239b8465ca76584392ac7b48739ac2b567a95483b62c48a765c3b926482537a9bc75c63b498a2948ac65273b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p772_0 : ∀ m ∈ d772_0.map Prod.fst, Done 4 ([140, 772] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d772_1 : List (Nat × Nat × Nat) := [
(2368, 17, 0xab49628753c42b8739a5c63ab27c458695cb68a329745c42a79b38682b75964ac39bc5683724a24c6a7985b3c4b926375a873954862bca9c5324687ab7cb3528496aab35c76942885632b794ac839576a4b2c52bc7693a48b96c43825a7),
(2576, 18, 0xc59ba26438785947ab632c298453a7cb68473acb9652ac9234678b54ab82c79365364957bac288abc439672595c246a78b3234865ac97bb9563a42c873b2c6754a89ba497853c6282b9a7643c5b2457c6839a9a3462587cb73c59a268b4967acb53482),
(2624, 18, 0x7c3429a568b6259837bca43c4952ba6787638c529b4aa98b34576c2a46c39852b72a95346cb874829b375ac6c64b52379a8ac9b68547236bc2a857493b467c3a92589a2c658b437b3489a256c7a562c79b4838c596b7234a47389a5bc625c7824a93b6),
(2688, 17, 0x2475b3ca6897a986bc2354b7a64853c299ba5367c824265943bc87a735a29cb684b8674c5932a2736a4c58b997bca586423ca8563742b946cba932578267cb5943a88297c4a6b3548a76cb952339a56b8742c8b594732a6c79245a6b8c3),
(3076, 12, 0xab34726895c3a84b2c6957b76a23459c8832ab9c576486bca497325526bc7a34898c6a247b593b749258a36c832ab97c56435672b49a8ca78b6c5943297cb56a8324),
(3088, 13, 0x935ab728c64b2a9637584c57a4892b36ca75826b93c4ba7c326945858a62c7493b72b349c685a2a93b6748c575b8a6c39247a3b269584ca64c598732b79245a6b8c3b963ca47528),
(3136, 12, 0x465a2793b8c7649c382b5a3867b2ac9545c7a64293b8a695c72384bbc36248759a7c59b42638a4b376c529a8a3562bc78949ca5673482b274b89a35c646ac952738b),
(3200, 12, 0x46ac9b57823269ba83c547a7423c96b85852a4769cb3b7c653a84294758ba36c297a3b5482c96b76ac458392a75b2c69834b9a6842537c2a8bc69347582756b94a3c),
(3328, 12, 0x94572368abc2c549376ba882a4365c7b9a784295c36b43b5c7a86927a4c83592b6c5739b4a8623a59264bc787a6489b32c5a25348b967ca694b5c378246cba832579),
(4114, 6, 0xa76485b9c322c45b6798a38479ac32b569b3ac6245787cb3a526894c4297b86a35),
(4116, 6, 0x358ba96472cc67b5a38942b26c4a593784692b3758acb73628a54c9ca794385b62),
(4132, 7, 0x27a35bc8946c8a796324b5359ac24b76834a5c69b28752b6a7c948354689372bca8295b7ac643),
(4144, 4, 0xa2845967b3c73864a592cba73b4c856924a53b769c28),
(4162, 4, 0x362ba84c579c92b4a78365548793acb262967a38b5c4),
(4164, 5, 0xa2945c768b385739c62b4a7c9a562384bb93a57648c2674982bac53),
(4168, 5, 0x8a7659342cb3586b749c2a6b8a42935c73abc247965884a75962c3b),
(4176, 4, 0x49837c65a2bbc46a873952b23c95a7864b839a64752c),
(4226, 2, 0x825c63974ab52374a68c9b),
(4240, 2, 0x439a28b6c7576234cab598),
(4256, 3, 0x27483ca965b4b7c683a529c952378b6a4),
(4288, 2, 0x75ca83b642923c56987ba4),
(4354, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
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
theorem p772_1 : ∀ m ∈ d772_1.map Prod.fst, Done 4 ([140, 772] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c772 : Done 5 ([140] ++ [772]) := from_cover_form_goal 1 4 [140, 772] (d772_0.map Prod.fst ++ d772_1.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨p772_0, p772_1⟩))

def d2116_0 : List (Nat × Nat × Nat) := [
(2192, 16, 0xa854b27693cb9786ca5423832b45697ac475a86c239b3295ba487c647ca3b98526bc583a7294648b95a72c368ba645792c38c3ab9457628cb274659a3c8964532a7bc652ab9743846cb39a857276983245cab8c236a5479b),
(2320, 15, 0x948b72a653c3859c64ba27b94356872ca738a6bc52498ba3596274c384a7c592b646ab95783c24cba6982753237c8594ba67c95a643b288a9b7432c563ab45986c27b7c4a5983268c6a5973b248452369a7bc),
(2576, 16, 0x7839ac42b56a25438b6c792b58734c96a69834a257bc498b7563ac2524c396b7a84259bca8376b48c3a9672592587c4a3b647bca295638b34a286975c348b6c7529acba72458963c64b385a297ba87493c256896b32a57c4),
(2688, 14, 0x32845cba9677a895364cb284c276b9a5358c3b946a72c8295a647b3c537498ba6284a356729cbab867c94532b76a32854c99468cba352738cb725a649b25834a69c79c4278b35a695c2a487b63),
(2816, 14, 0x6ac23b879455c89a3b46278a9b24c67534ab2573698c38a59b627c485b97c64a232b54c3a87698c6a9524b732b54a7c6893a6b94c7253894ba65c3728b7638c952a4423bc956a87ca423789b65),
(4114, 6, 0x294ca35678bc763b9a2584826b59a374c5c42763b89abc7a382645928a3b7564c9),
(4116, 5, 0x89327456cab3246a97bc58bc453278a6938b462957cac93ab847526),
(4132, 6, 0x3a269b7845c2c94b36578a89b7346ac255236874acb96a7b94832c52a5b9c34786),
(4144, 4, 0x354689cb72a364ba85c2796ca7839b5244b3a869527c),
(4162, 4, 0x39562ab47c8843a2cb75968459c3a2b6745c9a2b6378),
(4168, 4, 0x935a6cb784227385946bcaac69b2783543a2c67b9458),
(4176, 3, 0x678a39b5c42589b3a47c26b83276ac459),
(4226, 2, 0x8c46a7593b23ba8625497c),
(4240, 0, 0x0),
(4256, 2, 0x67984cb352aa46c7593b28),
(4288, 2, 0x2879436ca5b8c63a527b49),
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
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2116_0 : ∀ m ∈ d2116_0.map Prod.fst, Done 4 ([140, 2116] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2116 : Done 5 ([140] ++ [2116]) := from_cover_form_goal 1 4 [140, 2116] (d2116_0.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2116_0))

def d2368_0 : List (Nat × Nat × Nat) := [
(2564, 15, 0x7a63b89542c9c5a463b7822749685ca3b8c92b4a76532ac649b58379b8a67c25349a3526c847bba9645327c8b754a83c69282956c7ba34b8a549c7326b96a84253c73a56782b9c4845b637ca29763ca8b5924),
(2576, 16, 0xbc623a875942b845ca769359b267a348c7b8653ac49279c236a548b59cb24836a727485b936ca645b93a7c28672ac84593bac9236875b496845b7ca2376b3c28a594b6543ca79828367a459bc28c63b752a49c87a26543b9),
(2688, 15, 0x5a76489cb3263ca2b598479a724c8365b84326c795ba3a59628bc74b34925a76c8a9384cb2765924cab587638579c2a6b43a79864352bc7695ca842b358ac734b2966a5984b723c74c6b2a9358bc98a436275),
(4114, 5, 0x34728ac9b56763b48c59a227bc869a3545ca4b796832ac94238675b),
(4116, 4, 0x256438c97ab39a8245c7b6473829ab5c67b95ac43268),
(4132, 7, 0x65743ca928b7a24c38b965c8324a659b726ac8953b74b9a635c74827a45c9b62389a42685bc37),
(4144, 5, 0x892b3ca75645b9c7a2386434a2897b6c556983ba2c74382b7ca9654),
(4162, 5, 0x468a52937cb968372abc5452a4879c63b46cb25a9378c5b8736a492),
(4164, 5, 0x2385b796ac48764bca523992a34c768b5542bc7869a3c942a5837b6),
(4168, 6, 0xc5286b39a4754b9c7836a22759c6ba83469b45c837a2649b8c3a572b96c845237a),
(4176, 4, 0x7ba6c984235bc3a87546294c59b28736acb35984672a),
(4226, 3, 0x295ab87634cc8b56392a746874a932cb5),
(4240, 2, 0xba49756c238a23b49678c5),
(4256, 3, 0xb976ca8453293865b2ac742a7c43956b8),
(4288, 3, 0x9c85b46723a96a57c48b3278bc3a69542),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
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
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2368_0 : ∀ m ∈ d2368_0.map Prod.fst, Done 4 ([140, 2368] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2368 : Done 5 ([140] ++ [2368]) := from_cover_form_goal 1 4 [140, 2368] (d2368_0.map Prod.fst)
  [0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2368_0))

def d2564_0 : List (Nat × Nat × Nat) := [
(3088, 13, 0x783546c2ba9469735b2a8c2649b573a8c429ac73b86575b894ca326c64253b897a3496c725ba884527ba36c98ca47b6352942ca67b359858cb4a3972625836acb4975396a72c84b),
(3136, 13, 0x84a93765c2b2b3a4c97658a2349b8c5769b768c5a42339ab2874c653a67cb8495268a97c345b2a2974c536b896cb7842a532b457ac6839ba4c68593272546973ab8cb8943ca7526),
(3200, 13, 0x4739c8a526ba32b9c874565c34a8692b78392567cab4872a5964bc396a5c42b783957c8642a3b7a9c8435b265478b3a92c684697ba352c847bc632a59cab35897246ba47c382596),
(3328, 12, 0x42bc58379a642b7ca5863975248c693abc67a953b284a5498c3b67276c5a893b4263c825ab794b83a4c675298496bca5723bc5a6893427ca286934b75ba84c372596),
(4114, 4, 0x5c473b6289a39a584c72b6285b94c63a7ca5938b7642),
(4116, 6, 0x267345ca98b4953c68ab27b83c59a7264c274b8a9653a469b27c3853b5c784a629),
(4132, 8, 0x2759b3ca846a275c64938b9ca785b342672a8bc94356ac95863472b78b324c59a6a2b56c978348c724a6b593),
(4144, 5, 0x8b3945267cac74a5329b8638cb62947a5ca2938b75462cba7583469),
(4162, 4, 0x586743b9ca2c978b32654ab297c6483a548b3ca52679),
(4164, 5, 0x5b24c3a78698ba4795236cb64a23975c8836a75b42c97698cb3245a),
(4168, 4, 0x7895c2a634b759c34ba628b97ac326845976a5c483b2),
(4176, 2, 0x463cab9852728c54a9b736),
(4226, 2, 0xb83a4c765925abc6983472),
(4240, 1, 0x826349ac7b5),
(4256, 2, 0x9825a476b3c2948cba7653),
(4288, 2, 0x7846a952c3b57bc6942a83),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(5122, 0, 0x0),
(5124, 0, 0x0),
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2564_0 : ∀ m ∈ d2564_0.map Prod.fst, Done 4 ([140, 2564] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2564 : Done 5 ([140] ++ [2564]) := from_cover_form_goal 1 4 [140, 2564] (d2564_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2564_0))

def d2576_0 : List (Nat × Nat × Nat) := [
(3136, 12, 0x47b5392c86a8b5967c243ac2687439a5ba3657c2b984352c9847ba6bc3976284a5a35c9b74268ba783459c26b74358c6a2989672bc53a482c93a4576b94cb867352a),
(3200, 12, 0xa82369b574c26a3c57b849a2789b546c3394a5728bc64957c6b832a3a2b7456c89b75c4368a2927a4c6b3958645289cb3a7a2956837bc4b5492a786c342a7cb59638),
(3328, 13, 0x4c78a9b362538ac62795b48a24bc953769a6b8357c42958b642ac733748bc2695a925a7684cb37b4983c2a56798a42356cb645b9a328c74c76859b3a293cb28a46756594bca7328),
(4114, 6, 0x79286a543cb3b87495c26aa93567b248ca73c95426b85247b6c8a938492bca3756),
(4116, 5, 0xac952b63847a26cb4973855c376a4b8922b594c8a3763a78b2c5694),
(4132, 5, 0x4c72659a3b89346c857ba2a75b68c42936493ca5b287973a4c682b5),
(4144, 6, 0x729835ab6c452436a879cbb4367ca5892b52a68439c794a87632cb57a59b684c23),
(4162, 4, 0x8ac374b29567ba3c9826457ca5268b49373b4c589a26),
(4164, 3, 0x2c9536ba4877264b85ca939486bc35a27),
(4168, 4, 0x39b6c8452a7b3764895ca29b6c2a58743762584cba39),
(4176, 4, 0x873a594c6b23c47628ab9558a4cb73296b7643c98a25),
(4226, 3, 0x7435a9c26b8278436a9c5b5ca7b983246),
(4240, 3, 0x873a29bc65468b2ac59473425378ac9b6),
(4256, 2, 0x9ac2684753b92c437658ab),
(4288, 1, 0x4635bc9728a),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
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
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2576_0 : ∀ m ∈ d2576_0.map Prod.fst, Done 4 ([140, 2576] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2576 : Done 5 ([140] ++ [2576]) := from_cover_form_goal 1 4 [140, 2576] (d2576_0.map Prod.fst)
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2576_0))

def d2624_0 : List (Nat × Nat × Nat) := [
(3200, 13, 0xb73485c2a96653b7a849c2b3648c7a592765a3c4b298a4c8952376b92736ca48b54679a538cb2cab983742569bc6254783a3b829547ca6a73c5b6892486a237b4c5952a4bc68379),
(3328, 12, 0x58c63ba42794527693c8ab582497cb63a7695ca23b8446738a9cb25b74582a369c986c35a72b4a27b95c34862875ca9b4637235498b6ac5642ac9b7834238579bac6),
(4114, 5, 0xc786b95a234c4b2a98653776542b3c8a9485236cb79a4538c7b962a),
(4116, 4, 0x8537b9ca46285697ba2c4386a52c74b938ca67392b45),
(4132, 6, 0x8a4296735cbb734a5c289692b5a843c762946a387c5b8765329a4bc93a7b64825c),
(4144, 5, 0x79264bc3a8545637c8ba92ca743295b6874632c5a89b2bc67a35489),
(4162, 5, 0x79b2538ca46628c5ba4973c58b9236a474387c6b952a6bc5a297834),
(4164, 5, 0xbc4398652a7c859a472b63b9a682c74352c4a839657bb9586c73a24),
(4168, 6, 0x728695c3b4a69a72c3458bac62534b79853b9c7826a4759c426ba833b5a42c9786),
(4176, 4, 0x3c2b4976a85934a7682cb598bc7a2564335b2c749a86),
(4226, 3, 0x795ac6b48238c6a32b4597ab7569c4328),
(4240, 2, 0x5b6924a7c836985ab2c347),
(4256, 3, 0x235a74c698b9425c6ba3873652ab9c874),
(4288, 2, 0xb29473c6a85cab43279865),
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
(4736, 0, 0x0),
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
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2624_0 : ∀ m ∈ d2624_0.map Prod.fst, Done 4 ([140, 2624] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2624 : Done 5 ([140] ++ [2624]) := from_cover_form_goal 1 4 [140, 2624] (d2624_0.map Prod.fst)
  [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2624_0))

def d4114_0 : List (Nat × Nat × Nat) := [
(4132, 0, 0x0),
(4164, 0, 0x0),
(4168, 0, 0x0),
(4256, 0, 0x0),
(4288, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4114_0 : ∀ m ∈ d4114_0.map Prod.fst, Done 4 ([140, 4114] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4114 : Done 5 ([140] ++ [4114]) := from_cover_form_goal 1 4 [140, 4114] (d4114_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4114_0))

def d4116_0 : List (Nat × Nat × Nat) := [
(4162, 0, 0x0),
(4168, 0, 0x0),
(4226, 0, 0x0),
(4256, 0, 0x0),
(4288, 0, 0x0),
(4354, 0, 0x0),
(4360, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4116_0 : ∀ m ∈ d4116_0.map Prod.fst, Done 4 ([140, 4116] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4116 : Done 5 ([140] ++ [4116]) := from_cover_form_goal 1 4 [140, 4116] (d4116_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4116_0))

def d4132_0 : List (Nat × Nat × Nat) := [
(4162, 0, 0x0),
(4168, 0, 0x0),
(4176, 0, 0x0),
(4226, 0, 0x0),
(4240, 0, 0x0),
(4288, 0, 0x0),
(4354, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4132_0 : ∀ m ∈ d4132_0.map Prod.fst, Done 4 ([140, 4132] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4132 : Done 5 ([140] ++ [4132]) := from_cover_form_goal 1 4 [140, 4132] (d4132_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4132_0))

def d4144_0 : List (Nat × Nat × Nat) := [
(4162, 0, 0x0),
(4164, 0, 0x0),
(4168, 0, 0x0),
(4226, 0, 0x0),
(4288, 0, 0x0),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4144_0 : ∀ m ∈ d4144_0.map Prod.fst, Done 4 ([140, 4144] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4144 : Done 5 ([140] ++ [4144]) := from_cover_form_goal 1 4 [140, 4144] (d4144_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4144_0))

def d4162_0 : List (Nat × Nat × Nat) := [
(4240, 0, 0x0),
(4256, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4162_0 : ∀ m ∈ d4162_0.map Prod.fst, Done 4 ([140, 4162] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4162 : Done 5 ([140] ++ [4162]) := from_cover_form_goal 1 4 [140, 4162] (d4162_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4162_0))

def d4176_0 : List (Nat × Nat × Nat) := [
(4226, 0, 0x0),
(4256, 0, 0x0),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4384, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4176_0 : ∀ m ∈ d4176_0.map Prod.fst, Done 4 ([140, 4176] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4176 : Done 5 ([140] ++ [4176]) := from_cover_form_goal 1 4 [140, 4176] (d4176_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4176_0))

def d4256_0 : List (Nat × Nat × Nat) := [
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
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4256_0 : ∀ m ∈ d4256_0.map Prod.fst, Done 4 ([140, 4256] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4256 : Done 5 ([140] ++ [4256]) := from_cover_form_goal 1 4 [140, 4256] (d4256_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4256_0))

def d4354_0 : List (Nat × Nat × Nat) := [
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4354_0 : ∀ m ∈ d4354_0.map Prod.fst, Done 4 ([140, 4354] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4354 : Done 5 ([140] ++ [4354]) := from_cover_form_goal 1 4 [140, 4354] (d4354_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4354_0))

def d4360_0 : List (Nat × Nat × Nat) := [
(4610, 0, 0x0),
(4612, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4360_0 : ∀ m ∈ d4360_0.map Prod.fst, Done 4 ([140, 4360] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4360 : Done 5 ([140] ++ [4360]) := from_cover_form_goal 1 4 [140, 4360] (d4360_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4360_0))

def d4368_0 : List (Nat × Nat × Nat) := [
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4368_0 : ∀ m ∈ d4368_0.map Prod.fst, Done 4 ([140, 4368] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4368 : Done 5 ([140] ++ [4368]) := from_cover_form_goal 1 4 [140, 4368] (d4368_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4368_0))

def d4384_0 : List (Nat × Nat × Nat) := [
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4384_0 : ∀ m ∈ d4384_0.map Prod.fst, Done 4 ([140, 4384] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4384 : Done 5 ([140] ++ [4384]) := from_cover_form_goal 1 4 [140, 4384] (d4384_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4384_0))

def d4610_0 : List (Nat × Nat × Nat) := [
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
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4610_0 : ∀ m ∈ d4610_0.map Prod.fst, Done 4 ([140, 4610] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4610 : Done 5 ([140] ++ [4610]) := from_cover_form_goal 1 4 [140, 4610] (d4610_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4610_0))

def d4612_0 : List (Nat × Nat × Nat) := [
(5128, 0, 0x0),
(5136, 0, 0x0),
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4612_0 : ∀ m ∈ d4612_0.map Prod.fst, Done 4 ([140, 4612] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4612 : Done 5 ([140] ++ [4612]) := from_cover_form_goal 1 4 [140, 4612] (d4612_0.map Prod.fst)
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4612_0))

def d4616_0 : List (Nat × Nat × Nat) := [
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
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4616_0 : ∀ m ∈ d4616_0.map Prod.fst, Done 4 ([140, 4616] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4616 : Done 5 ([140] ++ [4616]) := from_cover_form_goal 1 4 [140, 4616] (d4616_0.map Prod.fst)
  [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4616_0))

def d4624_0 : List (Nat × Nat × Nat) := [
(5152, 0, 0x0),
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4624_0 : ∀ m ∈ d4624_0.map Prod.fst, Done 4 ([140, 4624] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4624 : Done 5 ([140] ++ [4624]) := from_cover_form_goal 1 4 [140, 4624] (d4624_0.map Prod.fst)
  [2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4624_0))

def d4640_0 : List (Nat × Nat × Nat) := [
(5184, 0, 0x0),
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4640_0 : ∀ m ∈ d4640_0.map Prod.fst, Done 4 ([140, 4640] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4640 : Done 5 ([140] ++ [4640]) := from_cover_form_goal 1 4 [140, 4640] (d4640_0.map Prod.fst)
  [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4640_0))

def d4672_0 : List (Nat × Nat × Nat) := [
(5248, 0, 0x0),
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4672_0 : ∀ m ∈ d4672_0.map Prod.fst, Done 4 ([140, 4672] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4672 : Done 5 ([140] ++ [4672]) := from_cover_form_goal 1 4 [140, 4672] (d4672_0.map Prod.fst)
  [2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4672_0))

def d4736_0 : List (Nat × Nat × Nat) := [
(5376, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4736_0 : ∀ m ∈ d4736_0.map Prod.fst, Done 4 ([140, 4736] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4736 : Done 5 ([140] ++ [4736]) := from_cover_form_goal 1 4 [140, 4736] (d4736_0.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4736_0))

def d4864_0 : List (Nat × Nat × Nat) := [
(6148, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4864_0 : ∀ m ∈ d4864_0.map Prod.fst, Done 4 ([140, 4864] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4864 : Done 5 ([140] ++ [4864]) := from_cover_form_goal 1 4 [140, 4864] (d4864_0.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4864_0))

def d6148_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6148_0 : ∀ m ∈ d6148_0.map Prod.fst, Done 4 ([140, 6148] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6148 : Done 5 ([140] ++ [6148]) := from_cover_form_goal 1 4 [140, 6148] (d6148_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6148_0))

def d6160_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6160_0 : ∀ m ∈ d6160_0.map Prod.fst, Done 4 ([140, 6160] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6160 : Done 5 ([140] ++ [6160]) := from_cover_form_goal 1 4 [140, 6160] (d6160_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6160_0))

def d6272_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6272_0 : ∀ m ∈ d6272_0.map Prod.fst, Done 4 ([140, 6272] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6272 : Done 5 ([140] ++ [6272]) := from_cover_form_goal 1 4 [140, 6272] (d6272_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6272_0))

def d6656_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6656_0 : ∀ m ∈ d6656_0.map Prod.fst, Done 4 ([140, 6656] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6656 : Done 5 ([140] ++ [6656]) := from_cover_form_goal 1 4 [140, 6656] (d6656_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6656_0))

theorem complete : Classical.choose (cover_form_goal 1 5 [140] [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656]) := cover_of _ _ _ (by
  simp only [List.forall_mem_cons]
  exact ⟨c274, c276, c532, c592, c656, c772, c2116, c2368, c2564, c2576, c2624, c4114, c4116, c4132, c4144, c4162, c4176, c4256, c4354, c4360, c4368, c4384, c4610, c4612, c4616, c4624, c4640, c4672, c4736, c4864, c6148, c6160, c6272, c6656, by simp⟩)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H3 := StarPairSearch.complete
