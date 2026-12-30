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

def d292_0 : List (Nat × Nat × Nat) := [
(530, 44, 0xa79583cb246c9467ab832594a2b73c856ab4892765c38a5b942c3767ab39c425688b36a2597c426457acb39879a824c3b6543c26b5a78926b78c4953a5768c392b4a3769c8b254a4ba759c8362563c748a29b72b36a9458c2bc6493785ab48763592ca5c69ab834274b6753ac82979c238465abc259b37a486ba73c29546823cb95478a67a85b49c236c7864235ab98793a6b42c56c72ab85349a7b5842c963a6c8754b239ab59382c4677a2c639458bb43278ac695bac29564378726b9a84c35763284bac59a378cb94625b96483257aca7354cb29865c74368a9b29238a45b76c463ca759b28ba4963275c8872c69b43a5),
(532, 42, 0x7b5c96483a27938245cab695a2c7436b8c35a47269b87ba5698342c82a3745b6c92673c58a9b498426a57b3c973abc68524a3872954c6bb73a5c2948665a7b983c248ca7956342bb8a5c367492c79562a43b835b984c27a69c56a78234bb849c6a7523b27a4568c395c36b487a92459ba36728c6594a23b87cb75ac4623899376bca58242c59b76843a8ba7596c243473c95b2a86793625b8c4a4875cb63a92c765b23a9488a65249c7b3a6c487239b582bc5a36947b96a438c257596acb7842347ba395682c9ca584b37267c5938a426b9ba568c7234a25b7c48693584ac3b97266c83b5a4927)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p292_0 : ∀ m ∈ d292_0.map Prod.fst, Done 4 ([140, 292] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d292_1 : List (Nat × Nat × Nat) := [
(560, 46, 0xb297635a4c8b7a38629c45b98ac342576b725948c6a3c34a7296b586b8423ac79535c62b7a894389564b2ca782a679bc435389a64c25b7a395cb784623c597ab48263cb9576482a57ca463892b84367cb9a25698c3274b5a639b7485a2cb9a264853c792cb6a8543789735a642bcc23a8b5649796b3c24a85775482b96ca382a75b94c3645cb98362a77a2b8435c69938cb2a56746938ca45b72c6a325b9847728bc9a563458a493b67c2b794ca526838a4bc732956c42b735a86979cb428a356486732a59bc26754a3bc8937b25c9648ab2a638945c7378ab6542c9c6a5978324bc8b45927a3623469ab5c7884635ab97c2375689b2ac4b6a5382497c),
(592, 38, 0x56c29b4837a93852c64ba7852c374b96a8c95674a3b2b4763859ca239ab485c67247ac36b2589374b5296a8ca49583c2b672837a956bc4a3856972bc439a5b6c2487a7b359c64827824395abc658bc4a9267335294b768ac5c86b9a4732524cb83796ac53b847a962a8369457b2c4c83267b95a2a94835c6b77c86a5b43297ca4328b659b2438569ca787a56b9c3245298bac3746278ab6543c927cb96538a4529a374b86cb7824a9c63546cba39758249723ba5c6892a8b5c37465a6c927483b5b847369ac276c584ab23972956834bca)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p292_1 : ∀ m ∈ d292_1.map Prod.fst, Done 4 ([140, 292] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d292_2 : List (Nat × Nat × Nat) := [
(642, 44, 0x3a867b524c9964a53b782c6c8735492ba5a9768c324b2b98473a5c632ab94687c5529864a37cbc2947ba38566a87cb94235b28543976ca5349cb7a286b54298a3c6745769a38b2cc6389b4a257a967438cb528b92537ca64986cb25a734526a74c3b9859c4a37862b2c7936a845b46c7a58b239ba25849763c978a65cb243a6b2c543978ab9482c6753c4a73b5928675cb48623a98c67549b32a35cb794a268b45982c376aa75b86492c3975b3a246c86b34978ac25764295cb83a6c83957a2b4a743c2b698537a8562b94cab249c87356345867bca299a34b2c68575387a69b42ca75c943682b84962ba357c2ca7865b493),
(656, 38, 0xb3679a85c24237a95c846b6a9538b724c987654ba2c3845bc3a67295b279ca6438583a6cb4972a68927435bc54c3a2687b92a67b8953c4269b384ac755964bac2783cb248a36795b9286c4a753b7a498563c2529cb8a37467cb89a64325bc685a347292658a4cb937972364b85acb934876ac25ab783c594624257a3b9c867638bc952a4b826795a3c47936b24a85c5842bc6937a92748a6b5c348a52793c6b6b5283ac497b8a54c6239792856c73a4b7c94b653a28893ba6275c437b96c485a2276c45a9b3839486ba752c569827a3cb4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p292_2 : ∀ m ∈ d292_2.map Prod.fst, Done 4 ([140, 292] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d292_3 : List (Nat × Nat × Nat) := [
(672, 45, 0x8cb93265a745b637849ac249768b3a2c59643cba58728b25964c3a79b6ac7523489a476cb85329b85c2a463762b583a749ca8b9c54267347cba938265c783a5b294636b9a8472c573cb942a86527c93b58a462a739c5b846c73b96285a446cba598372c93b647a28548ac356b297582ba947c638937cb256a457c3ba26489a45968b23c7bc5349a6278a39256c78b49c34576b82a76389bca4259754b8c62a32798a364cb57c4936a52b8836c2b75a4924956378cab76a542c93b8526874ac9b3473ca9b258649cb78352a69ba3c587642a46c39258b76395cb8274a3a24985bc768a43b765c298acb3495762c89b54a3762425ab678c93),
(704, 39, 0xa2839c7b654684b2937ac53576a4c92b8b9c642a35783698ca254b7a748b23c569b259a4876c3bc958647a3246ab795c38249cb783a256253ac768b49b2379c85a64a2986c74b3548bc3567a2942ba3c87569a75b624c38993846527abc72c63a4b95852abc9647385246b3a978cb7a5926c84347a5b6c3298785ca296b342c9b6a87534967453bc2a8ba3c987526482b653a47c949b3c8526a7a83c45b2679386c49ab527a256b3948c7b794a5862c3b895672a4c3856a9bc2734974bc638a2573245a86cb9b97543286ac43276985bca267a4b5983c),
(2068, 22, 0x6389b425ac7ac4279b368598a53c6b247b649823a75c6c952783ba4539c482b76acb4936a528797c25b8634a735a2c9684b75b248693ca846a32bc5796297a58cb43453a72b8c6993bc87a5462bc28957a3649c3a854276bca3695248b76b4823ac7952a3b6c954785478ca362b98c79423b56a762c59834ba),
(2128, 19, 0x3b5c276a48969c4b5a2837a9754cb268352983b674ca3a752896bc42ba4c965378bc59a436872b95a6843c7265b498ac273486cb3a2579a8b34c9527695a4768c3b2b762483ca5985a32c967b4347c8629b5a7b49c6328a5c8b75624a938b63574c92acb42687935a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p292_3 : ∀ m ∈ d292_3.map Prod.fst, Done 4 ([140, 292] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d292_4 : List (Nat × Nat × Nat) := [
(2192, 20, 0x5b79c43628a47b536c982a4938c765ab2739ac28456ba8c362b9547a68459b3c27927a83bc546c347a859b626387a294bc53987c2b65a47395cba4862756b3a429c8b2458ca96373cb4a8729569b685c3427aa54832679bcb785942ca63254c6893a7bb7a4593862c95a6bc34287),
(2240, 21, 0x78a4c3659b249b3a657c8265a4b72c89342ca7b385968465ab9c732b76394825acb2a3845c679c84a27635b925c438ab6797a3b459682ca2b9658c3479b873462ac5b9a3485c672a567389b42c876a2b93c5442539ac6b7869835b74a2c35769ca24b8b7964c82a3539cb284a6579c3a56728b4),
(2564, 18, 0x6948a7b253cb94c8a67352ac649b87352938ac56274b26935c487ba279ac6845b3a396b287c549a5c426783b74cab826395862c34b97a5769324ca8b542c9b3a6578c573482ab969a68c75324bcb24856379a9268b7a453c26ca3b47589c45a32689b7),
(2576, 19, 0x85b2643ac9773c284596baacb73592846236c5b9a874653bca829473a4b2c76958a2b39547c686283bc549a77542b38ac69396c2875b4a8a42cb759638b3459726ca45c879b23a66b982ca53748937246c5ba4869bc5372aa8b76943c25976a28c34b59b5c8674a23),
(2688, 17, 0x8b2679a354c364827ca9b543cb8762a599b467ca2538c89ba327465c57b43286a9c52836a974b273a9b8456c674cb9a28353792bc5a84643c678a92b5a36c928745b524a3678b9c47359ba2c68c5b93a286477354a69c2b88c427b65a39),
(4114, 5, 0x2c867b943a5329a6748c5bc94b5a67382523b7c84a96324695b7ac8),
(4116, 6, 0x69c583a42b73c8547a96b248cb76a23957cb3268945a5c6b8347a92396c24ba758),
(4144, 6, 0xb95846c32a78463ab7592c9276a8c453bba2c38675498a5b234796c382a7cb9654),
(4176, 3, 0x76b542a83c9593876ac4b239b6c25478a),
(4226, 3, 0xb5692a3784c7632ba948c58a347b92c65),
(4240, 2, 0x48b3a75296c59a4c863b27),
(4256, 2, 0x92586ca473b2368c9574ab),
(4288, 3, 0x968732c54ab726384a5bc93a246b9587c),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p292_4 : ∀ m ∈ d292_4.map Prod.fst, Done 4 ([140, 292] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c292 : Done 5 ([140] ++ [292]) := from_cover_form_goal 1 4 [140, 292] (d292_0.map Prod.fst ++ d292_1.map Prod.fst ++ d292_2.map Prod.fst ++ d292_3.map Prod.fst ++ d292_4.map Prod.fst)
  [9, 9, 9, 0, 0, 0, 9, 9, 9, 0, 0, 0, 0, 0, 9, 9, 9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 9, 0, 0, 0, 9, 9, 0, 0, 9, 0, 9, 2, 2, 2, 2, 2, 0, 0, 0, 9, 9, 9, 0, 0, 0, 0, 0, 9, 9, 9, 9, 0, 0, 0, 0, 9, 9, 0, 9, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 9, 0, 9, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p292_0, p292_1⟩, p292_2⟩, p292_3⟩, p292_4⟩))

def d336_0 : List (Nat × Nat × Nat) := [
(530, 39, 0x593a68c4b724cb83a956723a7846b925c75493cb28a6976c328ba545b24786a9c38b24a35c7694638c9ab257a254679b3c8a26bc87439539c5287b4a6c538b27a9643c598a47b26758243bac964976a2cb853ca9b5837642c6a4b5937829b537ac24689852b436ca76254a983b7c86597a234cb793826a5c4b24a3596bc7847cb5a2369882a49736b5cc7862b3a549ca2563b4879b2863ca594763c245b87a9a9324865bc73529ab864c78ba3694527c5437c2a8b96b2853ca6947a3b267954c86783b294ca5b79a284c56374a86bc9325b842579a3c6),
(532, 36, 0x5c7a3b849265a9c7643b82823c56b97a434c2a8659b758b46a92c7382c6394a57b75ca462398b926b7ac4835b73c49a2685397c68b25a4584ab9273c65c483b6297aa9563b42c87392b784a65cc72b95643a85c832b67a944257ab3869c3acb48952679a235678c4b259784bc63a4753bc9286a625a9bc8437b23a6458c97a76b34582c926c59b38a745c4283b9a76b389264a57c79a683b54c2c723589ba4698a3cb54672a6754c98b3226c54a8b93772598463bcaa76b59384c27ca68532b494a52673b9c8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_0 : ∀ m ∈ d336_0.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_1 : List (Nat × Nat × Nat) := [
(548, 38, 0x87925ac36b46c893b425a76b4a52c978392684b73c5a3a5478c629b2ba4385c697b5846297a3cc85976a43b29c536b82a74c4823a79b568976bc354a27a38bc264598c362ba95745cba69478232c47b93586a23a4c8b6579c24ab95786397cba5863246983c427a5bc829a3467b57c593684b2a574683b9a2c92a865b43c7c72398a45b68a37b45692c7c95b68234a3982bc4a657856a7bc324984957a63bc259a4867b3c2826c3795a4bc759382ba46c2534a7968bc47632ba85935bc682a49752ab97643c89485bc6372a47a583b69c2),
(560, 38, 0xa6597bc3842539bc6284a737cb854692a739562ac84b2b948ca35674378bc9526ab7a4398c5629a83c26b5475c869b74a23c8a549276b392a8763b45c392c6785a4ba26b34597c868a4923b75c3b6875c24a94a3c9b862757842b536ac9b2589a6c3478b7a42596c3c5463b2a9877b2ca3954682a638b47c9525c4b39a8673c45a82b6974c68957b3a2396c7284a5ba3957b8264c4b9378c26a5c6387ba4592a29437bc5862ba78c43956b7358a4c926c794ba36825c8465ba73292769c84a53b7283a6b49c523a4c8576b9a93b5c62487)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_1 : ∀ m ∈ d336_1.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_2 : List (Nat × Nat × Nat) := [
(578, 37, 0xc3984a25b67ba23685c4792a3b4c9586756ab8c92473b542679a3c87c95236b4a898b64c5732a2ac58637b4927a354b8c698ba6435c27947835926acba34952cb678b3497582ac6368925ac47b7632b548ac9239c54687ab75c9b48a362c7368ab2495975cb43286aa7946c58b23385c2b7a649c72685b43a9b9234875a6cca38b7264598c3b5a947628c4a567b392c75942638ab8923467bac52b3a5964c873c598ab74265467ab8932c976c538a24b65b278c3a9485a46923c7b7249b3a5c6894c28ba75367a2384b965c),
(580, 35, 0x5c689b3a274b5362489c7aac876b5243975369c824bab27c35a849623857496cba928a56c473bc9642375ba8c67349ba258972653b8c4ab97263a8c456c8352749ba279c8b6a435c94758a32b69284bca6357a2b586c34976a95cb847328c635b74a29825b3974ac693a5678c24bb9a36548c2762c4ab89573863ac24759ba839b5274c6475a93b6c284cb382a69759a68cb273457a3864b9c522ab8564397c2a9bc4536787c95b63284a8c65b39274a72953864bca37ab6459c82b76a342c598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_2 : ∀ m ∈ d336_2.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_3 : List (Nat × Nat × Nat) := [
(584, 38, 0xb8934627ac54c627a9538b743a9cb58625c63847b92a7c3b64289a5c57364b92a8ca24539b786a9768325cb4845a36279bcb745a3268c93a4927bc58679c624358ab8c9643a27b535497bc26a8945a687c32b7694328a5cba342c57869b935286ab47c82a73bc46597c5896ab324bc34586a927b26a358c749b86c79a23457286ab3c5498976cb352a4726c5b839a4793b48652ac952b8436ca79a87b5c264376c2b4853a96c7a8532b495a96c24783b82a3b5947c6346259abc78b4253c976a8826a537c9b47c6a8532b4986b9752ca43),
(642, 37, 0x967ba8523c4762b5c9483ac43ab965827a95b28476c37c9536b284a476ca9352b85b2948ca3767354698bac27823ac95b469a68cb572437c95ba326489832a647bc5c4a65879b324625ba378c9b8a6593742c2a65b947c387bc92458a6397c623a48b54928563abc7c46a9b8527326593874acbba3689c7254ab57368c2945367c9b4a82ac9b6732548c42583ba6793c562a894b7297a34b586c6c78253b49ac65ab4279387c5936b284acba485372967549382ac6b9bc627345a8c79423a56b82b95a37468c5c28a6497b3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_3 : ∀ m ∈ d336_3.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_4 : List (Nat × Nat × Nat) := [
(656, 35, 0x2a857c946b369847b25c3a52643ac9b87849b2c7356ac3425b7a68928c54b736a9379264c8a5b85c374ba9627a4c539b2688253b7a49c6953c67a284b9458bac236776a5c93b28467ab54893c28a42569b3c7a4859b62c37a8c4672b3598c735962b4a369a4c87b5297bc83a6524b7a3645c29886a75b349c2479a3c5682b638425ba97c3756b4a89c2ca832746b59ca8569243b7374ca95682b4c7a823b695267a94835bc6548b2739ca9b52c63784a84756b32c9ac53b49267a876b284ca359),
(672, 36, 0x3ba54279c8692ba7865c43c934865ab278b9456c27a3a84b35c79268c6472b395abc2567983a44295b6a783c7896452c3ab8ca632745b95cb29a84367b5378c4a692b9463c78a2527b5943ca6879834b56a2c932856cb4a79736c52a84b72ab69c35488c6ab9725437ca685b43299786a3cb542c5483ab9726a987c2b5643c4367ab825923a7c46b58928b96457c3a6abc9587432a47659b28c3c795b8643a2a78b63952c4672c85ba3495c7a63428b9847b39c625a86347cb59a2a2956c8374bb7a582469c3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_4 : ∀ m ∈ d336_4.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_5 : List (Nat × Nat × Nat) := [
(704, 35, 0x9b76c54a82346ab93c8275543b92ca687735a29b846cc7a9362b5488a34bc95726497325bc6a887564b9c3a2c5834a726b958cab4369272549c76ab83a6954327c8b9ba453c26788463597ca2b86a57b39c42b7635ca42899ba56c748325b36a84c79235c27846ba979328b456ac847b9a5c326429587ba36cba6985c74326273984c5baa29586b43c759386a4c2b77c953ab4862c972b53486a3a4297bc5869258bc734a6b7a356c84292c745ba8963387b24ac6595c7a63428b9529c483a76b),
(770, 35, 0x4b38597a62c3c2786ba45957b984c236aba596378c248b24935c7a63bc6587a429829ba3546c75c47638ba92792cb4658a3b536a2c948758cb36a9724265b8ca7934a924bc87635b582946a37c6583492c7ab23c5a4689b7b2a3c46859724837acb5965c6324987ab986743a5bc28a7b32c5964342b65c87a997c685b43a297c563a248b8359b2c7a46c7b254a8963c6a5b3789424738b9c6a257a296483bc5a59b3624c8796435287bca7c953862b4a2796c84a53b3659c4b7a825c3642ab897),
(772, 32, 0xac2483b56792ba3756894c5a39b4267c8b7962853c4a452b6a783c9ca89b436752729368b4c5aa49b6c83725a7596c48b324978b3c6a2564b9ac3287547598bc2a633b249c5a876a87629b54c349bac7653825924a38b6c723794c86ab57c8624539bac7682b5a3498a24c69753bb63c82954a7c348579ba62259c6847a3ba2c79b5346882567934acb597864ac3b239825c7a4b67c95b63284a2ab8496753cc5729b4a8632a589647c3b2739c654b8a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_5 : ∀ m ∈ d336_5.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_6 : List (Nat × Nat × Nat) := [
(776, 34, 0xa76895c423b362c5a4897b253c7b864a99b2536784ac78b5649a3c2a72c498b5362796485ac3b97bca368425782c59ab436865742b9ac3a39586c4b27643cab59278275bc64a9389328a465cb7a2b657934c8825937ac64b5bc472a936825c4a67398b7b45a68c3924239a8c7b653649ac87b25425a9b673c846382a579cbc5369ba2847c76985b42a35b47c9326a88956427bac379bca635842475cb396a2895b2c38647a234897b6ac59876b34a5c24239a5b7c6872b94a83c56),
(800, 34, 0x678459ca23b57264a3c89bb92ac485367bc32576a48925c7a43b689c587ab34629298c3a56b4792cb3a48567239c58b74a659a32cb746842a8563b97c9b65c3a724873b2a5c684967a548bc293725948ac63bb586937ac42a64835c972bc8497a5b36275b36948ac27359a684c2bb58294a63c775a62cb4893b75984c2a6397b648532acc98ba7265434cb92a35876a683b2975c49b524ac3867a73b649c28529a3b8645c747b98a3256ca795b3486c28932a6c5b479cb823a6574),
(2068, 20, 0xc2367a4b958ca83b92576458b64ac2397ca958b426373ab4c275896c82743a9b6538c6452b79ac953867a24ba8b76c492537c956ab2348276c85ba3496b84a32c795a43b972586c9ac8725463b9a578623bc48a4936725cb846a79c235b8c32645b7a9cab23697548543c829ba76),
(2116, 19, 0x6a27cb854398ac59b762343567ba8c429847a9532cb659c347a862ba895b6432c72a49bc65873c5b2387a469a86b29c4357bc26975a438c429b65a8733c254679ba8bc2368a7954975c3ba6482879624cba359ca86b435275ba6983427c3c9ba5472685c36a74b892),
(2192, 20, 0x926a847b3c5b352c96a48785a42b39c7626a79583c4b83a52bc9674583c4ab97267869b345ac257423ac896ba2653b7c948593c2b468a7927ac8564b32a943b6587ca9c6834b7523ab2c654987843a6bc2759527938ac64b46b9ca5873249a83567b2c7a49823b65c85a7c96324b),
(2240, 19, 0x54c2a89673bca793245b6893c8425ab762b8459ca67379a8c264b53b7495628ac3ba4576c2893a36cb548297b7a395468c25648b392a7c9acb3478562237c4b8695a346c2a5978b7649bc8a352846a7592bc347589c632ab84a39b725c62c849b65a73846a7b9532c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_6 : ∀ m ∈ d336_6.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d336_7 : List (Nat × Nat × Nat) := [
(2308, 18, 0x64cb573298a9a87cb5643245b9826c73a5ac4638b792a72396cb854a579bc486322a79b854c36b73a84c2596ca49b7358629b53a7826c48b69473a5c2cb78a5932642a948cb76358b67435a92cca359827b4682567ab39c4cb829a673544738c295ab6),
(2564, 17, 0xc925b78436a27683a45cb9a5b267934c8965a3b7c428c23b8457a698a32769b4c58a65b27c9344975c3a2b86764c5823ab983675942acba378425bc9685c397b42a63a9c256748bc985764ab237cb85426a3923c6b8574a9a76c48b5293),
(2576, 17, 0x56c439ba7285c928b63a4778b635c42a9a8c3b527964a2345697cb884a53962c7b2a947c5b386b93c24856a789c532ba7649a245c6783b84952ca3b76c436b95a8728359264ab7c493567b8c2a9ab435827c683679bc254a72a4b98365c),
(2624, 17, 0x7c92ba368457ab4598362c8963b75c42a852496bc73a4258c9763ab8a96c27354b726a4b895c3b89a5467c3275832b496acb958c72364a5ba63924c78ab8432c5796523a4bc78698ca67b54329385ab94726cc583a9276b474a2bc65893),
(2688, 17, 0xc96a5b3487285a7634b2c98c3264597ba27638b954ca8473c2b9a652a598b6c7434b7a926835c385ab9472c66ba74395c289342586b7acbc596a42873732b9854c6ac6498a237b5859ac673b4247358bc6a297c594a62b384c592b67a83),
(2816, 16, 0xbc56387a4298342ca596b7496b8a573c28ba32c6497559b63742c8a3496c758b2a76c48932b5a24a3c96b578a2796c5b4832ca4735698b4792a3b8c6579cba834526a6b75c892437b483c6a9252683a4759bc52ab463879c),
(4114, 7, 0x6a49835c7b248b56ac3972c9a7245b3687294b563a8c48367b52c9acb245a93867ca859b34672),
(4116, 5, 0xc3a5298b7649a67bc4853298b5426c7a383967ac254b925c68a473b),
(4132, 6, 0xa67852b3c49256a3847cb9a32bc857694c38542a7b964568a3c7b923ba427598c6),
(4144, 6, 0x254cb8a39768c96457b3a278324ac659b8cb7a56294373954a6cb289387cab6452),
(4162, 4, 0x29a758b64c3932cb85a476972485b63ca52cb43a8796),
(4164, 5, 0x3c2b9685a74b97854ca32692a4b53786c23584a9bc674629c8753ab),
(4168, 5, 0x7395246c8bac4b372659a865a29873bc4839675a2bc454386a792bc),
(4226, 3, 0x783b429a6c5b23a6459c875a3c7948b62),
(4240, 2, 0x38a5c764b2985a69b2c374),
(4256, 3, 0x58b4ac39726ca8b43765298a79b654c23),
(4288, 3, 0x384956c27abc3a427698b5b2487395a6c),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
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
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p336_7 : ∀ m ∈ d336_7.map Prod.fst, Done 4 ([140, 336] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c336 : Done 5 ([140] ++ [336]) := from_cover_form_goal 1 4 [140, 336] (d336_0.map Prod.fst ++ d336_1.map Prod.fst ++ d336_2.map Prod.fst ++ d336_3.map Prod.fst ++ d336_4.map Prod.fst ++ d336_5.map Prod.fst ++ d336_6.map Prod.fst ++ d336_7.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨p336_0, p336_1⟩, p336_2⟩, p336_3⟩, p336_4⟩, p336_5⟩, p336_6⟩, p336_7⟩))

def d530_0 : List (Nat × Nat × Nat) := [
(672, 45, 0x7c94658a2b39c42765ba38b3574986ac27486a59cb234acb9276853329bc5874a64c23a587b69c38572b4a69c7b358264a98537249b6ac2563ab49c78b659782c4a39c685723b4a9653a4b72c839ba567c8426c7a982354ba695b2873c4ba389527c647c8296b435ab849a352c76753849ca26b2c567a8b394c9872b3546aa48593b2c67bc874932a65876a9524bc39a8274c5b6397658c243abc76832b49a562845973bacc2b853497a6b34928756ca49a75bc26836c738a9542b8963527a4bc27c536984abb9a35c87462839524cb6a76824ca59b37586274b9ca39a72654b38c87439abc2567c3264ba598bac628349754a27cb38659),
(704, 40, 0x78c329a54b646ac78392b52a8c9b675342c937b8564a98c4a35b762984bc65a237364859ac27b463ca895b27c6297a835b49786a42bc357596b8c2a3486ca97254b3c2635b7a4988c67954ba23c37a265849b9c53b4782a696b35a472c8976ba4853c2c75398ba2464258c6b39a767ac85243b9965ab387c249a2c85b3746643b7825c9a3298ab5476c6932b7a8c45287c593ab463276cb485a95b937a6824c8b3a54796c2a36589b2c476894b27ac5389a6b42c753749c56a823bac83675492bbc63845927a7ab6248c5399c6ba534827b6328c475a98c94637ba25)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p530_0 : ∀ m ∈ d530_0.map Prod.fst, Done 4 ([140, 530] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d530_1 : List (Nat × Nat × Nat) := [
(772, 39, 0x95b68734c2a579c8ab2463953c847ab26672983cb54a759a2cb8634b348276c95a5cb4238a769542893bc76aa65b27c3984475acb38962b84295ac376b26a7c584932b7c8a493653b982c5a6745c83a72b496ca85b924637b52843697ac9c3b5a87426a9b435867c2574ba93826c79834b6ac2527c4869ab35a4798bc635245789a2c36bc8593642b7ac796a48b35292765c83a4bc527b83a964ab4c37596282475b3c9a6836c27b4a9588a2c9b634759476b8c2a53b97c832465a5497628ba3cbc5a3986742246a35c79b84658ba273c9c63b584a927),
(776, 44, 0xc5869a23b474cb8975623abc3a59862473c94a526b78a8b7c3956429c8a635b7426384b9a5c27a4296c8573b385ab9c726436245a9cb87b289346a5c7952c7468b3a9c856a237b46a835924cb7c3857962ab4972c3a5b8462c7a86495b3b654832c79a928b34c576acb3698475a23956c72b8a4cb965843a72b7a3c689425a96c423b75897c58324a6b348759ac62bb956837ac42279c8b4a3652654c8a3b9789b72a35c468463592ca7b728a5463bc97a842b9536c267a385c49b52c86ab94378c35a6b74299bc4536872a769325b8a4c2b6593c874a5a62b897c434798bca236592568ba374cc2a34598b679a53876c24b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p530_1 : ∀ m ∈ d530_1.map Prod.fst, Done 4 ([140, 530] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d530_2 : List (Nat × Nat × Nat) := [
(800, 42, 0xac24635987bc84ba75362965274b83ac926b8a7493c58254a3b7c699c85642b3a784569b3c27a42b8c65379abc69523a47878b523649ac743b2569a8cb5347c869a29cb48267a53c5294a8b637b26c95a48378b49c23765a9abc52876436c859b2437aba4978326c5cba64259873b36927485ca859b76a3c422c597a638b497cb6482a53872456a39bc46237985bca9743bc5862a7b3528c6a9482a7659c34b3724b59c86abc4a7928563756ac389b42579642ca83b768bc93a524b6593c4a2782b6538a794c8397245c6ba64ca23879b5b749253c86aba862594c738ab29c76453cb3a6294587),
(832, 38, 0x23a948cb765a695b3842c74365cb782a9c3a785264b95824b976a3c8257b934a6c5c84b76923a5986472bac356cb3a297486a85b47239cb249a36857cca48956327bb795c82a34682b43a567c99a6bc5742382c9ab384567a7942c658b35c24a38b796b732c95a648b6952847ac3965a83b74c22c94a376b85b59a7843c2626548a397bc532687a9cb4a7389426b5ca26578b394c9742cba85635328ac9b7645738c2ab9465c38a4697b29a4b2586c73265a8b9c4737495368bc2a9657bc234a8ca593b682749b86537ac24c52b37698a4),
(1282, 30, 0xc68b7a2349572ca48956b335b2c67a849934b5a2c67876ca8359b422a857463bc97689342ba5c5687cba32949247c685ab325cb3749a8675386942bac743825c9b6a5a97862c43b29c65b748a356a4b9c2378b95a68243c748ac6732b956c957a834b296345ba72c8ac8692357b4b943526ac87ab483c7295696a578b234c5ca7b93826438c52a9b647597286b4ca3c35846b97a22794a35c86b23a75946c8b62cab758493)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p530_2 : ∀ m ∈ d530_2.map Prod.fst, Done 4 ([140, 530] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d530_3 : List (Nat × Nat × Nat) := [
(1284, 27, 0x825ca437b969a3276b4c85b923c75864a94c75b3a28685c3764ab923c58a42b7692a948b57c3627cb4a856396c52b78a3495ac2b643789968c24a7b359738c65ab423742a56c89b37acb25864968cb2594a73b96c3478a2574a3c258b699bc26a58347825ba37c946b9576a3428c2cb8594a63767439c5b2a85b7348692ca9743b586c2a743c86a925b54cba7693282a948367cb5),
(1312, 30, 0x38a5bc276945b3ac682749753c49b62a8b284c693a75c5794a2b386b395824a6c75a964823bc7846c5739ba238756c249ab8c6935427ba2ca78b563948763bc5a249b8a36c594272745ca38b697c294ba5638673b2984ca532a9b76458c73ca946852b5c3b682974a2754ba3c869296784c53ba27368acb945b63ca7598242c4a58367b9a76b29c54387295cb84a36ca24763958b95673c482ba8c6a5b243795a239b84c76),
(1344, 26, 0xb983a7264c58964c5b2a377c69452b38ac683a4529b7a689c27b53436a9b2845c7382c6794ab57ba584c923646c5b9a7328bc4362a7598695b37284ac8632cb954a795763bc284ab59c7386a428953a6bc247783abc65942263789b5ac4a942675b3c8bc7a82964538cb4927536ac5b374962a8b5a76c3482992687a53c4b5c3674ab8929a67b258c43596b4ca2387),
(2068, 21, 0x8763952ca4b947c8ab2365978a2b64c3523bc587a649cb54a729863243679c85ab7ac2698534b25cb367948ac29b76a8354493b67a5c822ca4895376b739a2b846c55967b4c283aa6b97c48532b74ac3986257a4983c5b6282c5a93467b5b986372ac43c65984ba277a9542b836c9ba487523c6),
(2116, 19, 0xac8623457b9835cb97624aab3976258c4a435c6b8972638a2b7c9459c8734a26b5936cba4785225a6c43987b845936bca27cb2853947a68a24596c7b3a3b267954c897862c53a4b763849c2ba557bca3462987bc93a42856934b687a25cba9734568c2856a3479bc2),
(2192, 22, 0x92b37a485c67ac2384596b46ac5832b978c6295a34b758c37a246b9c479a2b3658276458a93bc5ba63c2497893c62b85a7432a5c947b86ac59876243b73c62458b9ac76328b49a5a58763b49c2857a24693bc654cb9287a3ca8597326b4235974b86ac84367bc2a5995a367824bc9268c5a3b4787b954a3c62),
(2240, 20, 0x478ac396b2543ba596c827c3598b76a42c5384ba67292a36598bc747632945abc87463a598bc2274ac935b862ba6c7935486cb42389a75b852a3974c68c4a932b5764398bca6275bc27349a865b943c6a7582a2867b349c59b856c273a4c724985a36bbc32847a69589bc3a56247),
(2308, 19, 0xa3b7948562c352476bc9a863b4c2987a556b4c238a79859b7ac2643234758c6ab97cb3a6592482b375c984a6a435c62b978c8956a2b7349c587a32b46c6a743295b849a82c67b53873549bca629b54a3c286784a57b63c29a94276c385bb732a59c8642647b835ac9),
(2320, 19, 0x796534b2a8ca495c368b7253b9ca862479b5a78426c39485bc673a2ca74938526b2783b95ca648a597642bc39bc532a467887a3c49b5624ba32895c76cb9436857a2cb2436a57982654ca89b73273ba4c5869568927ab43c9752a6c483b234b7c98a567a63948b25c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p530_3 : ∀ m ∈ d530_3.map Prod.fst, Done 4 ([140, 530] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d530_4 : List (Nat × Nat × Nat) := [
(2368, 19, 0x295a63b7c846359b72c48a2438ba5c7695b7ac263489b24a3c9658727546398cab2647c8593ba2bc43a596877639cb8254a2c58b94a637936ba254c78bc69a7345286983274c5ab5c2793ba8647cb2a98456392768b53c4a7963b8a5c428a94c7b62532ab56c73984),
(2688, 17, 0x2a59c67483b54c7ba86293ca92b5476388593a6bc7429c458ba6372876a95b43c2a9426c75b38743598cb26a3b4872c695ac785239ba4652ba46c83975a3c689b247c6a42b7958334b895ac26787b36a542c989bca67534239852bc6a74),
(2816, 19, 0x957c2348ab65847cab93628569a4c7b32ba237649c853b2c4695a87ca836549b27a7b569c2483cb475923a68896752a34bcb258793a6c44258b3ca7968c34b6597a2a7c356b829425963acb8479b8547c26a3786b9453c2a3a49bc25867c8542679ba325a3bc87694),
(3328, 14, 0x973ca2b486546953c827abb6793425ac8bca64932785b8a9c452637b62953a784cb432c67985a3b254a6798c3597bc4a6283c98ab672452b537a48c69237ac9548b6593c78b624a2ca985376b4),
(4116, 6, 0x8ca495673b2896c4a2537b852b9647a3cb7a46c9852356483c7a2b97c84362b5a9),
(4132, 6, 0x92b65a7483c2a59847b63c896b743a25cb2547a68c393ac5784b9267a8294bc356),
(4162, 5, 0x26ba94357c878bc36452a925a946b38c7c3289b6754a5b63ac94287),
(4164, 4, 0xab5c42679382947a8b653c2a4765cb389a876b532c94),
(4226, 3, 0x6b9857c23a4674529cb3a839ba547682c),
(4240, 2, 0x27348b65c9a68a542793bc),
(4256, 4, 0xa78952bc6349c5b8a26374724385acb69ba52698734c),
(4288, 2, 0x2c54a9367b847ab29c3658),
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
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p530_4 : ∀ m ∈ d530_4.map Prod.fst, Done 4 ([140, 530] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c530 : Done 5 ([140] ++ [530]) := from_cover_form_goal 1 4 [140, 530] (d530_0.map Prod.fst ++ d530_1.map Prod.fst ++ d530_2.map Prod.fst ++ d530_3.map Prod.fst ++ d530_4.map Prod.fst)
  [12, 20, 20, 0, 0, 0, 0, 0, 0, 20, 14, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 20, 20, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 20, 20, 0, 0, 20, 20, 20, 20, 0, 0, 0, 20, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 0, 0, 20, 20, 20, 20, 20, 20, 20, 0, 0, 20, 0, 0, 0, 20, 20]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p530_0, p530_1⟩, p530_2⟩, p530_3⟩, p530_4⟩))

def d560_0 : List (Nat × Nat × Nat) := [
(642, 44, 0x8c47365ab293659abc2874473bca529867ab2483596ccb7849a6235268cb35479a67832594cba8923bc75a46b9365a82c4789567a342cb7a5348c269b6837a52b94c3ba5492678c97836ca524b7cb3982456ab63ca527489c5364b78a922a845b9c736c68ba573249a7843c92b6598bc627a534b7469a52c83ac94b37865223a748b6c5989cb54a37628a953467c2b54b93c82a67967b8345ca246385927bcaa8b345c629789b364a75c2975ab4c8326927a638c54bb649783a2c5765abc48329c69b47358a27384ac956b247bc5263a89785a9cb3462a794c2856b397a384cb652974c23a586bb5a237649c8463c598ab27),
(704, 41, 0x5c387429ba6863a2cb47953a79482b5c6b37c84259a66b7a824953c3724a5b698c79c5834a26bcb3549a7286ca7842b6359b34298a5c6742bca3596873ca72b9486598cb7a6534226495ca873bb74a5936c822abc4938756758ca396b42627a38bc5499a7c8526b43ca847b25369c89b425376aac793b825469a476cb35829a586c74b327ac258694b325389c674ba39a548b2c7682a765bc34938b4c5627a975b9c264a83837a2c94b6548276935bca7b6ac832945c58b6a247938c2b365974a5c9ba6834278c6397a25b43b7ac6285496b5987a43c28c3742695ba5c7486ab293)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p560_0 : ∀ m ∈ d560_0.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d560_1 : List (Nat × Nat × Nat) := [
(770, 44, 0x869ba7243c534a69bc28579b843257ac67964582bac3c28b49365a73b849c2a75646372c859abc65a792843bb824756c3a9436c58a9b72a47958c362b7538b496ca26b598ca72344cba783659237b5a82c6496b982c35a748c9ba574623ca3698b45722c7a45b36896c9b7283a5446cb923587a6c957423ab8ab32857946c72ba56943c8975486ca23b3b29564a8c7c9463b7a58242769acb38527a49b538c6523a47c869b8b54963c7a23a2954b786c756238c49abac795826b4393b45c672a8365b9c2748a47ba859c3626749853bca29b5c4a3276864837cb5a92a753c4b298686a35724c9b5c497a823b6294c3b7568a),
(772, 39, 0xa734962c58b572c8a943b697a24685cb3975483b6a2cb2a3c6495876c7b854a92348c695b3a727c6325894bac729b6534a8b57348c29a6c376ba59284365a7c2b948b4258637ca9a84295b7c6325b3c76a489374ac958b26cb286a35974c738269a54b43a29b76c8557ba642c3987953ab6248c789542ba6c34539cb2678a7624583abc98a694257b3ca28b379c546c47632b85a967954b2a83c8279346c5ba6b95c327a485c83947a6b247ac6953b829a58cb6423747a53b92c6857b284a69c3ca8346b2957ac832b695746ba7498325c4a6c97b3582)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p560_1 : ∀ m ∈ d560_1.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d560_2 : List (Nat × Nat × Nat) := [
(776, 43, 0x3695c8472ab479538c2b6a5b8a42796c3a759b6c82436a7594b328c7a2456c398b7256c893b4abc85a2379643625c498a7b49635bca82723467a985bc45c38ab9726b6c4a732895239bc64a87539247acb5687a23b69584c9724568ac3bc3658b972a4b7ac6432985453a27c698b62b5378c94a47a35b92c688c39b42657ac3485a967b257b2483c96a8b325697c4a8367c2a594bca2b7436859b4a26c798537c36452b89a83245697abc247a9bc638554269c783ab4c9a83725b65627ca4b3898ca497632b527c493b856aa29c8673b454bc2a76935845c62837b9a7582c4ba9638936cb7a254893a75bc246),
(832, 38, 0x76a4952b38cb3528c6a974976b8532ca4ca3b742586939c2a67584b9c5a2b84763834b975c2a6643892ab75cbc6a7325849a942835c6b76258ca39b748ba369475c2237ba8c64954653cb27a98269a5483cb7ac3296b547832c9b4a65877c96853b42a946c5328a7b672a34c85b9a6298c4b537975ac68423ba7945b3862c86594ac2b73463ab9c2578c539b24a867526ab8c37948c53a6724b9bc593a4286752c96b38a7482756b394ca769543ac28bb253a647c899cb342785a67259c8a4b36365ab942c787ca3b8625493c5ab296487),
(1154, 34, 0x769258acb4372498cb6a53483952bac76462758b39acca5926b73488976c43a25b8b927a546c3b56ac732894b732c46a589bc95348a276a2368b4c59742ba5739c685327ca689b4a7249563c8b5a69c8b34727834c26ba952759c648ba392386a7c54ba2c634975b89742c38a56bc9b4283a7658c237a596b4253647c8a9b45b936c28a76bca4857293cb82543a67989bc23a5746875ba32496cbc7958463a2c8752ba6439674923c5ab85493a68c72b7c6ab4829352a763c9854b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p560_2 : ∀ m ∈ d560_2.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d560_3 : List (Nat × Nat × Nat) := [
(1168, 30, 0x4c76389b2a5986b25a4c734798a536bc2857a96b4c239a562bc83475794c3ba6822ab6943578c7b938a5c64284b2367c59ac5b3247a968a72b58964c3738a5c964b2396b82ca457c53b62789a448ac5b937268b7a9432c56b4c328596a78ca436795b29b68c74a32589c7a2b46538273456a9cb5c789b36a424965a7b2c8329743ac568b62598374acbc4b968273a5748396c2b5a2736c598ba4c6b472859a3a536b9872c4),
(1184, 35, 0x9268a73b5c45b982c34a678cb97a23654389bac526745c7a4b92683b5a79c6284327845abc9632637594b8cac8925b36a74c74b958a63297bca58462352b39478c6a42bc6a57389c4972b358a6b56249ac873ca9b4235768a6b5234c9787c43b69a52873849cb6a257a32cb86459acb3928756438469b572ac476b2ca5839b2c65348a9775a69cb8423c5249b368a737a4c59826bc5243b968a7579cb438a6267832c549abc735b26a948bc957a823466c32b89a5742984b37c56ab7958642ac3),
(1216, 30, 0xa7965c83b24b74896ac523a49b6735c8227c4ba98536b394a72c85659a74bc2683c6829b3a754a37284c695b36274ac859bab582c7946367c295b34a89c584a376b283bc69742a5cb85746329a648723cb95a4895bca32679725a346c8bcb62a539478b2a34967c85a694b753c82cab7829536447a69c82b3547a359b2c6835bc7428a96769c5ab3284ac387b9526498b456ca73298b632ca5747968c4253ab7482c3b6a59),
(1282, 29, 0x429ca6837b5439bc856a72ac985b3267497b6a8542c3c863b479a25b7489a625c374bc953a8625a3cb8947622a35cb8467982b7a3c59466bc823a4957954378c2ba67a294c8365b8b6a245937c89a56437bc2c8369542a7bb795482a63c2378b5c6a4937a9b24856c9c64857ab32bc285a37964b29c568473a894b763a25c5a4b2c93687942a365b8c7a2b638945c7bc95463a728c69782ba453467c583ab29),
(1284, 27, 0x3257c8ba4693ac59b47862827c3a9456b79a5c48236b346782c9b5a846c3a75b29826374ab95cc42a8b793569764c538a2b6298bc7a53497b8c52364a8cb5476932a845b76ac923c5b978623a4bc7596482a339648c75ba2a73645b298ca2b538946c7cb6349a5278bc28934756ac9245a3b86765abc84793279cba324658a657c243b98b73c4a98526cba49527386c6b927854a3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p560_3 : ∀ m ∈ d560_3.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d560_4 : List (Nat × Nat × Nat) := [
(1288, 30, 0x539682a4bc76827a439bc5759824b36ac5742bc9a638975826cb3a4c9b3476a5823abc59864274ac7293685b8abc937456282367ba4c5997b36452c8a2ab37698c4542a9c653b879abc34857628b39765c4a2acb635842973b874a592c6a69b5287c34b4758a32c6939a5872b46c8967cb3a25452b869a4c37796ba28c543b548397ca6248573cb2a9634257c689abcab29785346c48a7b35296a35964b27c87ab32486c95),
(1296, 25, 0xca39874b6524c9387ba265a6835bc4279849a67b2c35a27c839b45625a643bc7982ac6459783b4735cb92a68cab92386457ac32546b798793c2684a5bca924386b57976ca28b5436b54a78c39247a26cb89358c63a5729b47583c64ab92c3a4859b6727c95b824a635378b926a4c8a7b92635c4cb9472a6835475a3892c6bcb367928a459a43578b62c),
(1312, 29, 0x279b465c8a3839572abc64a8c6547b923857c93a6b428236749abc55978a6cb342a42c95683b73427cb586a99a52483b6c784a96375bc2723a6b948c597536ab428c476a9cb28354863c2b957ab526943a7c8b76294a53c8869a5274b3c47ba6359c8257b29ca6483c29ba3847653a2b7689c54a95cb236478478b9ac632549b3c72a8569ba6c43287558a46bc23799724c65a83ba7456c3892b793b26c54a8),
(1344, 26, 0x268c4a957b3c9a84b67253b7286c435a958b3a64c729726a934bc587389cba62458c97a65b4328c7a9453b2652498a673cbbca42387569a2b5486397c8397b2ac5464276ca5938b35a7b298c46bc594a37826b5a6394c87259ac634278b5b63a84c7922a6c59b7348295b67c83a437245cb968a79cba2453867c6a358b4299b8ac5346727a9423c586b82b7546a39c),
(2068, 24, 0x28c74a593b6357c69a482bca94b738265c9854a37b627593b6428ac8c32a5946b7567ab348c29394a785c2b658463cb2a97457c38b926a253c68ab479a465938c72bbc785942a6324763ba85c937cb625a948ab79453628c6589b734c2a46a5b937c82a4679b3285c84763ba5c29b53c487962a3b654287ca9c2498b375a6ac45698b372),
(2116, 22, 0x63a8729b45c42bc978a35626a53874c9b8b3ca672954a3c5869274b97586c3b4a24c38256a9b7294ca87b6359276c48b53a5638249ca7bc4b9526837a3a6cb284957769cb34a285b9732c84a657b3c6a8294574952cba6838237a95c64b5c26739b8a483ab752496c3942c7a8b6559b3a642c8776839c45ba2),
(2128, 20, 0x4586b239c7a36852cba49778a42cb3695843ca6b57293827bc45a969b68324c5a79c38426b5a739274ca8b56529ab36847c37cb248a5698956a274bc3c23b45896a74726b8a3c597c46985a23bc827594a63b52b6a38c97482639b745cac94b7a683525874c296a3b23c869457ab),
(2192, 22, 0x934685cb72a4b7ca28369523b64875ca997a5286c43bb95a34826c7298a6c734b542389a576bc5ca3b94267847b239a8c659b5a864c723479c3b58a2656c394a827b439b75c682a58ac463729b892463c75ba345a72b86c97ab6832954cb7a589364c23a95c72648b48b372c695a7ac3894562b264837abc59)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p560_4 : ∀ m ∈ d560_4.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d560_5 : List (Nat × Nat × Nat) := [
(2240, 21, 0x724c589a63b6c2ab945738a6387b4c592b359846a7c247b93c86a2527c46b59a3842cb36a9578823c7b9456a34bc96a52873ac6249587b857639ba24cba78263945c89563b7c24a735a648b92c8ba6379452cb754c2a638939684ab257c8c9b547362abc4328a697595c683ab7248a24693c7b5),
(2308, 18, 0x53bca76849275c34b8a269bc2936785a448a79c3b5626794a28cb359342b5ca7685b823a7c9463867bc95a425438bca2796cab28749365c9b47a8235645c23b7a968ca687b293549c84367a52b2cb96847a3572cb596384a4793cba8526a7b569384c2),
(2320, 19, 0xb576c8342a95ba278c346994a57682c3b8596c2a374b83b456ac792bca3967452852a8479c63bb629a34587c7b943c6a825cab926375485c3698b4a279284a67c5b37395b82c64a839b2465c7aab764289c538c69a57b2349c74b8235a6548763a92cb89b657c234a),
(2368, 19, 0x3a95267c48b7c8b9a45362386b95247aca6984375bc275cba4963287c5836b29a48c24b96573aa842bc5693739c6b2a578473a568b49c278956b3a4c29a76385c4b2542bc638a976297c8a4b5346973bac28574869ab3c2552b3a4c7986b94a26873c569a538c427b),
(2564, 16, 0xb786a54239c7ab2c638459a45269b837c4cb98723a565b63987a42c798432bac65c54782b936a82a65bc4379387c94256ba276ac85943b9a84256bc374b7539ac2688cb736a952446298b573ca7ba4952638c972abc53846),
(2624, 15, 0x547b9c2a3688593ca762b4bc896327a54b7549ca6823b8325ca46978437c69b5a285347c62ba98b694375ac29a5c4b83672962b74538ac93b76854c2a7358c26ba946ba3c287954ca45238679b2ab6948573c),
(2688, 15, 0x76542b9c8a3927543cb6a89b284ac56738ab26793c542c769a453b83a87b46529c4b37ac528965397b4c826a63294857bac5267a9b8c34a45b78926c38a97c43b56236ba52784c92b894c573a66ba3849725c),
(2816, 16, 0xac6243859b77654bc23a98bc6972843a5a35c24869b734ab6c785295c9ab7638242b3a8c549769724a8c365b24a3c6578b9a723596c48b386c574ab92c97b28346a5265b4a89c375ca69b423783ab728c54967a3295864bc),
(3076, 13, 0x8ac3b974256753c248a96b9c5ba4283766492857ac3b593b4672c8a46bc58329a7c924b73685aa4927b6c3589ac5678324bc7a3589b246297458c6a3bb4967a3c8254b69ca57328),
(3088, 12, 0x47a263b95c89c48a27b6532a9b7c53684354b72ca986526ba9c34874762b893c5abc32946a5787b39c284a654576a93bc2856843972acb48cb36a9572369ca5b2874),
(3136, 13, 0x478a2639bc575c246b398a2cb54a98673b95ca768324374962b8c5ab543692ca78c39a24b58675c92476ba3857364ab289ca6234c95b7885a3c6b972436482b579cac98b34265a7),
(3200, 12, 0xb7659c48a23b76594a23c8576842c9a3b65987a43bc28c634759ab23c9b487256a42c976a35b8748b63c9a52596a847c3b2b72598a34c69742865ac3b593c4ab8726),
(3328, 14, 0x2a8c3b9756428b49657a3c48b53c72a967568a93b42c345296bac87b9a86753c247543c68ab929378c5a462b37849b562caac932845b76ab76324895c5c9b7a26843b378a56c249b7c248693a5),
(4114, 6, 0x96248a735bca925678c4b364ca258397bca8592b734674c5ab32689a786b2945c3),
(4116, 6, 0xb4639a7c825795b364c2a8ab452973c6893cba864527897ac25634bc87923a456b),
(4132, 7, 0x482c37a56b9a5827bc4693c5b9837a426837624c59bac5a96237b483527bc4a86956c49283a7b),
(4162, 5, 0x534287a9b6c58b279a346c327c9b865a48639c4257ba5cb286974a3),
(4164, 3, 0xb42685a93c7c37652984ba3a76cb25894),
(4168, 4, 0x46b279c5a3868374c295bac98723ba4659bc67a45382),
(4176, 3, 0xa56c3b78429abc679845236bc395a4872),
(4226, 3, 0x7423586abc95cb67a42893c37a98562b4),
(4240, 2, 0xb794c52836a289b743a6c5),
(4256, 3, 0x37569cab4829cb7682435a9ca7658b432),
(4288, 2, 0xc73826ba54937248965bca),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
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
theorem p560_5 : ∀ m ∈ d560_5.map Prod.fst, Done 4 ([140, 560] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c560 : Done 5 ([140] ++ [560]) := from_cover_form_goal 1 4 [140, 560] (d560_0.map Prod.fst ++ d560_1.map Prod.fst ++ d560_2.map Prod.fst ++ d560_3.map Prod.fst ++ d560_4.map Prod.fst ++ d560_5.map Prod.fst)
  [28, 36, 36, 0, 0, 0, 0, 0, 0, 2, 2, 2, 30, 36, 36, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨p560_0, p560_1⟩, p560_2⟩, p560_3⟩, p560_4⟩, p560_5⟩))

def d580_0 : List (Nat × Nat × Nat) := [
(642, 43, 0x834acb29576b6a4937c528ab5c46937827294c68b3a5c8237649ab53954a2bc6787ca3856b429962845b37ac6a9b23785c436874295bcac37a26589b49bc58623a74bc876a325942479c6ba38537bc59a8426b47536c98a2c47ba52638993854ba762cb3a5486927c2854cba37698ca5b7346293659ba4872c593c87a6b4226cb4a853793a78b265c94b6572ca4893b836c7a259426a8354c7b9728b946ca3548a7b3c2695b72859c43a6b7a243568c9a2b4c7638957a59c2b3486a6b359c24877ab83246c59bc5a864732927a6c53b9485c8437692bac75826b49a37263bc9485aa8746b5932cba82c357946),
(656, 37, 0x724a69b583c4375c9b2a865967a38b4c2ab639c784528297346bac5b6485a3297cca4836529b749bc635278a357ab6c9284495cb378a2626a45bc9783a2c64357b987b83a52469cb2638c94a57a9846c257b3c53b48769a2b74ca658329928c56a473b46c89357b2a9824b53a7c6c9658ba3274385976ca24bc92458ab63787235a9cb462a947386c5b425a9cb63782a964bc7835ca68953427b6b3789c2a542bc67938a4546a2c39b578c3b79526a48b7c64598a23827b65a3c94ca25b6379482a769538c4b58c6b9a7324)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_0 : ∀ m ∈ d580_0.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_1 : List (Nat × Nat × Nat) := [
(672, 41, 0xb468935c72a3768a9452bc7c48a36b259c85a23764b952638974bca569c4a72b8398425ab7c6393cb52684a75784a9b236ca4b965873c26938a547b2ccb245a89736b9a5348762c93bc62a584765a72c83b9483a27cb465983c2b9a4765832574c69ba5b6ac392748892b5a73c64ac6b3549872798b234ac564cb95a367824538b92ac675276bc3948ab74c96a8523c3587a9b264a63c5b92487c729a3456b88379c6b2a54973c6a52b48a32b95c6847c75b983a2462ba69435c78b8ac4259673296b73458ac9b674a523c847598a3cb2659cb4367a289bc86a2457339b87a645c2),
(770, 39, 0x239a74c856b523478b69ca7bc6935824a8c3a45726b948cb276a593a7c5482b936a7945bc26383cb4765982aa2b895634c7564bc3a7928b7a46c98325236c9b8a574453b9876ca2458326a7bc9584ac967b2373852496cbac98234756ab8963cb7a254c69b7a82345ac24538967bb64952873ca97835a26cb48b574a692c35ca6249837b253b79c64a882b476593ac7a35942cb86a723b68c9543a24c68795b7c63258b49a8b37a6452c9b485376ca295a2c693784b5849ba6237c97cb83a64258527bc436a97ba348c65924c9a532786b7283a9bc645)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_1 : ∀ m ∈ d580_1.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_2 : List (Nat × Nat × Nat) := [
(776, 39, 0x29b83c56a474325ab986c7a5923b678c4a437c6982b53b89624c5a7b98a76c5342537a68b24c98c95a7b6243946ca587b325946ac3278bb96c74258a389b437256acc728b6549a354687a39b2c47b63a289c53b256c97a483974bc258a6546923b7ca882b5c6a37494258bc9736a4296835b7caa985426c37b8c76b4329a58c3b297456a7c89a653b245b698c24a733a59bc864279385bc6274a89245b73c6ab4c6a23579839672ca5b482bc59a3784672bc958463a476cb5a839297346ba852cb2938764ac5b74c93a8526ca98234576b5c9b867324a),
(784, 35, 0x8c5624a937b972485b3ca67b9ca3568426bc3478a5297b2c6a495389385cb2467aa5746298bc3c8537642a9bc6259b83a4767ab84593c22794b6ca5388a3c497265b82a7659cb4339b4ac65287b85947362ca287964ba3c572a3b89564c382bc64579a52a384b769c463892b7a5c3ac4628975b3b7648592cab843c5a269742935bc7a68b8c39457a62ab594286c37739b2a8546c9a845732cb65b7a326c89497c64ba25838ac742b5369723bca659482bac754683997835ab642c5c7a862b493)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_2 : ∀ m ∈ d580_2.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_3 : List (Nat × Nat × Nat) := [
(800, 39, 0x372849b56ca389a275c6b48a36cb725948ca6b5429736a23b9c48578bc67a2359429c6738a45b39a5c72b4687568cb923a4c5362847b9ac635b9a7482732459cb86aa784539cb62bc9835a476227ca839546b4382ac97b56985c4ab376247352986abcc27a3b485968c75a36b4292753698ac4b876a5924bc3c5b96a34782c539824a76b7ca4653b892c96427b53a8b793c5a8426ba7c324569852b63a49c8782a7b9c354629c5384a76bc3876b95a422c6795a38b4b7596ca24835c7a638b29494cb3768a527842b53c6a9c97b38426a52a95763c48b),
(1104, 28, 0x78c3952b64aa62c9b385742b68c749a358a763b59c248627a395bc47ac86b49325a9c5b846327c56327b89a44ab7c3695284738a5b6c292854c7b396a95847cb63a236c4a857b29935a8642bc7a74539b826cc76b25349a827a98b653c45c879b4263ab62a94873c55b87a63c42982b7a69c5435ca734698b25c9478b362a34a75926bc8ba39c74625837c62b5a489257b486ca3938647ab2c59),
(1154, 31, 0x29ab548c6733a2c476589b7438ab2c569b35ac6492876b27583c49aa5384b2c769b87436c25a94ba5768329c985b4a27c637c3b9526a482b7c9648a35b693a5278c4832c9b74a657536bc8924a6238a59c7b4398456ab2c7b49763a5c288476a592bc39bc52a6834726c594ab738397b2865ca4786ca42b9533a2598cb4769635cba7428ab42c39567847ac6958b235c8736492ba295c6a8b437c695473a82bcba28637945429acb56378),
(1168, 27, 0xc5342ba9867a9b567c348227c3548b9a66932bc7584a3b724a568c96ca48b527398c59b74263a5368bc92a47b23c5984a679357a864b2c7c38a5b4296792b83a5c64782394ba6c5a65983b47c2c6372ba5894b49586a23c74b283ca9576846ab9723c5829567a4bc3376459cb2a8c2478635ab9c5a8297643b46a5b92c3787c89a6b3425cb8a4926735a4b2c796538ca258b37946)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_3 : ∀ m ∈ d580_3.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_4 : List (Nat × Nat × Nat) := [
(1184, 31, 0x4c8a527396b5c49b68273acb5982a3764769b38c45a286a9475c2b352a894b67c383a6c5b9724c79235b46a8763c952b84a243ac6957b8a678b2c9543c54238b67a925987436cabb483a56c7295b896a247c3c72b369854a87592ba364c9a687b5324c7a59b3c48622a6394b5c788c976b3254a475a39b6c28423b7986ca536b47a5c28929bca35684726734985bca8ac2359674bb8934ca2576b749ac38526473a5c9286b8a5439672bc),
(1216, 28, 0x3ab28674c9589374c256ba82bc7a5493629a5c8b367483ab57962c484a69573b2c926c8573a4b37ac4986b2596b425c78a3a48c925376bb832459ca7653897a462bc85429ba367ca293657c84bc7859b3a642c73658b42a94526b897c3a3892c6b4a57376b4a28c599a2b8367c45cb9583a2467c534b29a8679468bc73a253ab72469c586bc859372a439762b45ca839c6b4857a2a892453b76c),
(1282, 27, 0x374b56a82c92a678b5c49365897c34ba2c43698257ab528976c4b3a478a26b5c394a9c67b3582ab49c325678c27635b94a86ac87923b4596a352874cb8742b9c563aa2697b4c358c5798632a4b2a689c5437bb2956ac4837c649a7832b527b5836c94a3758a9c642b7a235489c6b9c83b467a25862bc37a954c3985a7b46239726b854ac795824bac63c76b958a2436cb97283a54),
(1284, 25, 0x7b3a4c68592a9783265c4bb694c57823aa5942c7b683247b5986ac37936c285b4a76b3c94825acb4265973a84237ab59c86b82534a79c6a5c839672b4c958a7632b4c79563b42a889253b6a7c4726a459c83b7c48362b59ac672943ba8583c69b72a54ab76c954328357b28c649ac548b37a2693ab42785c69c75b963a2488243796b5ca47935ba6c28),
(1288, 27, 0xa2486c93b5735692ab874c7b28539c6a4b98634ca72527356a9cb843659ab82c476723c85ba94b63a4c579823649c285ba76547ab2c839732b95a684ca3957cb6482b6a2345978ca49276c85b346cba53792852643b79c8a794a62853bc9c6734a28b57c896452b3ab97a382564c84cab732659bc83594726a4bc95a38726bc3a94258767a5b982364c8c9b367452a72c6843b9a5),
(1296, 25, 0x954a7863bc26485732a9bc76c584239bab736985c24a8bc754a329684bc5a32796b289ca57364827436c95ba8b7594a23c6a27983546cb256489a3bc784c657a92b32ca9b3548676b9c45378a2297c485ba3662c847a359b9384c52b67ac2b986a435789b3c72a5643572b6c948a5c43b97826a3a68b2c54977a2b64c398575c9a3b68247c6a495283b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_4 : ∀ m ∈ d580_4.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_5 : List (Nat × Nat × Nat) := [
(1312, 26, 0x8574a3c69b229b436857ac2c4ab7856393b9582c47a67526c389b4a347286c9b5ab293a78645cbc7a85623498ca67b94523b7423a6c859c76523b49a8973a62cb845c9b82a34756ca2347b6859375c46a9b8242bac73958659286374abc8a67b934c2547582396bca8359a672bc42a63c4b5978ab786c594324792ba563c88254c67b39a827a569c34b92a8b67453c),
(1344, 24, 0x46a57b382c9a457c6b392834b6598ca2749b3c7a65822379acb45867a54b63289ca3c4b956782c9a5764238b23c68497ba57b43c58629a2a5c6b479384258c9b736a84a5679c32bc793852ab46975864b2ca35873c649b2ab6342857ac9bc3726584a94783a5b6c297a4b9285c63c27348b96a57a2c9586b34ca3b59842765b48a7693c2),
(2068, 19, 0xc95b468372ab856a3c7492a7c4863592b54b983672acbc63a754892c359248ab769256a87c34ba67b4c985322c94b865a7397c546a38b25bc2a384679a962384c57bc783965ab4297cb4a53862bc2495a738678bc329564a84b769a352c473b9c58a62ac98243576b),
(2128, 19, 0x7b832456c9ab796324a5c87a9483652cb3b59ca42678c43b297a86527386a45b9c468375cb92a273658b49accab592346783ac5b864279832ba95674c753b94ca26865c83792ab469a28c54b739465a2783bcbc592437a86593ab6c74829b4852c367a3ab42c95867),
(2192, 19, 0xb7c6589a432a48693c52b756b3c492a78a84c69732b52b6c8459a3752a467b8c9346b25a79c3859a6328c4b7c54a98273b6b7934268ac5c5a726943b8ba4587c23964ca38b9627592c8465a7b374a365b29c8c5342b7986a9a4256b38c7c6287453ab9628c97b4a53),
(2240, 19, 0x37269548cba8a2c463975bac6b2348975539acb6274862cb8974a3575943b86c2a2ba7c694583a8b7c3694257a8b2345c69c9763b258a4a64c59382b7c7b5963a248b9346c5a8276b893c75a42384956ab27c276c49b583a4692bca35877549b6ca823cb7a9853264),
(2308, 18, 0x64c893725ab8b4697a23c5729568a4c3bc438b529a67a768942cb5352cb4a796834a7562c3b89793b256a8c4cb8974365a2ab4896573c2c79523a46b89ba2675c8437a98b4c63254a8b6957c32362574ab9c8923a687c5b442cb5763a898b23a56479c),
(2320, 17, 0xbac952678436b4c372958ac64a2987b3557b4c36829a9bc64382a57269b5438c7aab435967c289b826ac73458534b69ac27c5428b973a6825b976a34c523a689c47b8c7a52946b336b24895ca769a853cb2747b4c8a923563a2c4865b97),
(2368, 17, 0x375a2b4c8969ac4528763bba7863c9524b25834a697c7a6bc9352482c98564ba37a76b243859c7c96a5b28349285c7b3a4663285bca479b48c357269a97245c6a83ba6b289c74535738b64ca92945acb78623483b6975ca29476a582c3b),
(2576, 18, 0x4376b9ca2852b498c7a653254876bac39c94b38267a564cba8953273a967c254b842c395b7a687a59486bc3263a47b9c258a695b2874c39256a7348cbbc34826795ab75a34896c22765839b4ca7a382b45c69a5726bc894376c4358b29a27b8c6954a3),
(2688, 17, 0x97468a52c3b7a659483cb2a7934c2b658465a879bc23759c4683b2aa7652bc38948c4ba652937b96a25348c78a32c7b96545a8cb436972cb3426978a56984a72b53c7ab3c4625987bc469328a5394ac5b2678279468c3ba5369c2475ba8),
(2816, 17, 0x8abc2945763b7c3a598426c57a89643b2b648a2973c5b783429ca56ca7b38259642a9548c763b43acb9587624a385c729b6bc3759a284676b3c92a85475842b693ac9b836a7c524cb4285a6793837b4952ca6389c64a25b7385a9b26c74)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p580_5 : ∀ m ∈ d580_5.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d580_6 : List (Nat × Nat × Nat) := [
(3076, 12, 0xb57283c4a69ac6385497b2ac59342678bab4c67593827946a5b32c85247cb6839a4285a3cb796945268a7cb38b7a953c462239845a7b6c8c596a7432b3984b276c5a),
(3088, 13, 0xb453a28967c587ca46b93279248536abc79bc5624a834a97c8b2653a8953cb647245bc79a286348b7ca96352875b3a2469c83bca59472629a3c58764b9524cba7863895632ab7c4),
(3136, 11, 0x7582a9b346cb563a7c2489b7498625ac339245ab6c786395847abc2764538c92ba8cb32469a75b7596ca2483a7382bc945697cb8564a324367b9c528a),
(3200, 11, 0x7b4a3852c962ab3867c495a978c5b236423ca64957b875496ac38b2745869b3c2a7c6a23b5849c34692a75b8572ca39b846852a6cb93747462b8c9a53),
(3328, 12, 0x6c859243ba74c926357ab8c57a6b9432876483b25ca99c8b754362a56b9a73c4828c32479b6a596782c5a43b85b6432a79ca39c6b42758c52438b69a7849a5762bc3),
(4114, 5, 0x59b3874c62ac5943b268a737b4ca8625978236b594cacab98524673),
(4116, 5, 0x583c76ba249c53a4b7862945ba286397c8c7b956234a34c7b25a986),
(4132, 7, 0x342b685ac79b876253a49c9a3476b82c5a62b79c48354b365a728c9754938a6c2ba92b4c65378),
(4144, 5, 0x864a273b95c45a2c379b68739c58b4a628c9574b6a239843c56ba27),
(4162, 5, 0x98674bac25335482c697ba935c86b2a47a2b579638c44c835a9b627),
(4168, 4, 0xa8765c342b985679b34c2ab26a53c8497c42936b78a5),
(4176, 3, 0xb6a32c49875938acb725466b23c9a5784),
(4226, 3, 0x4657b923ac8b685a7329c49834a5762bc),
(4240, 2, 0x34c6b9782a54753ba968c2),
(4256, 2, 0x48b27a69c35b67c342a859),
(4288, 2, 0x73689a4b52cc536892b47a),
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
theorem p580_6 : ∀ m ∈ d580_6.map Prod.fst, Done 4 ([140, 580] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c580 : Done 5 ([140] ++ [580]) := from_cover_form_goal 1 4 [140, 580] (d580_0.map Prod.fst ++ d580_1.map Prod.fst ++ d580_2.map Prod.fst ++ d580_3.map Prod.fst ++ d580_4.map Prod.fst ++ d580_5.map Prod.fst ++ d580_6.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨p580_0, p580_1⟩, p580_2⟩, p580_3⟩, p580_4⟩, p580_5⟩, p580_6⟩))

def d704_0 : List (Nat × Nat × Nat) := [
(770, 39, 0xa836c2b974579b2c46a358b76c589a234cb5a389672469a58c4732bca8759b246389cb4625a3776945ab328c759243c6ba87ca534926b85243b9c876aba694c753287a389b2546cb75a693c248a43689b2c57839b75a624cbc2453689a79a2b35687c4b65a283479c879524bc63a6bc34a98752a9237b84c5656b94ca32789c5a764382b87b5a6243c97c9856b3a4286a4327b95cc857b249a63ab783c42956c658923a74b9a2c765483b679cb45a832523b78ac94689b7463a25cc3b95a2846774592368bac7683a425cb9c7b3285a9467ac5948236b),
(772, 36, 0x2843679b5ca47235a69bc8a685c2b93745a23c6b4879ac958742b36487c293ba654329ac7658b62359ba8c476c83275a4b9c32479568ba86a359b742cc57a9b83624ca652b87943b845a7c369227b45a38c6926a45783cb9a795c43862b267a5983cb484673952acb6ba5329487ca84c365b972563bc98742aa7b246983c55c364a892b78ca3756b4292863c9a47b56c5278493ba5624b3798ca3984b2657ac395842bc7a6c45962b73a83b2598ca47686a2b54397cba6378c2495c6ab572483976c9548b23a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p704_0 : ∀ m ∈ d704_0.map Prod.fst, Done 4 ([140, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d704_1 : List (Nat × Nat × Nat) := [
(776, 40, 0xba924c68735c2359478b6a975b4a3862c792b34c586a795ab8c62433984ab6752c39b26c7584aa4b932678c5bac39752468c62475a38b94a2bc68397584637952acb573ac648b9287a6395cb248c24a37b5965649ba73c828c4b9576a234238bc5769a6c4357ba8299b8c256734aa3c2b9568472a798b65c43839b42a5c679bc28457a63ca32b8467594a83cb6592772493ba5c68c57283b64a9b38467a295ca2b695c7483b98267c534a27958c4a63b5cb93a48267c48369b725aa7c645b23898465b279ac3cb367a952845742b69a83c278c954a63b6a5237b498c),
(784, 35, 0x72a689c4b35579642ab83c3698a4c725ba6c28b39547a685b3279c4cb425763a98c9482b5a763b76a539824c8675b234a9c5796a42b83c87593ac264b5986ba372c454bca3698278263b59c74a8c4a69327b57659248bc3a2a765b34c8985bc674293a5c289b63a47bc3a728956423956b4ac788c6795a2b43b67c842a359b76458c39a2ab8345792c6a45698b23c7a4876cb293527ab54c3689b7a6943c258b7c346a85292a94c56783b4738c956a2b352b78c69a472a3b96584cb739a54862c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p704_1 : ∀ m ∈ d704_1.map Prod.fst, Done 4 ([140, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d704_2 : List (Nat × Nat × Nat) := [
(800, 38, 0xb9c46358a272659a37b48c96a2578cb432b3a54968c7938574bca26b546293c78a9b67c845a23b5493a87c26a8327b4c6599b485672ac32a65c4b397865bc872493a5b7394c26a847b39a8256c58b29746c3aca7b82953648a3945b276c9a26bc738452685a4c37b9475c9ba63288c59b74263a7acb84369525b7a48639c2a26b795384cb2638a7c4957283b5ac64946c27b3a958a753248cb69826a974c5b389b2c7456a3b2635497ac8c39b8a26475a72456b83c9c42865a73b9ca472b3596883b596a724cb7a6495832c8736592a4bc),
(1282, 27, 0x352a8c9b6747bc36a4925875b3489a26c276bc9843a52a543b96c782bc8394a57685c23a47b96a64bc792853b75346a8c29479ab8c63258467bc59a32829563acb479526b87ca34359cba247863b248a7c596c5487b9a36292b6ca845375c276a3b498ba25c69347895cb3842a76729a68b354cc75893b46a27b85c296a4342936c785ba8a234796c5b2b6c578943acb4582379a6),
(1284, 25, 0x7b839a426c5987a32c465b823a654b7c9265374c89ab2397cb8645ac9387b6524abc5a9437268c7594b238a6a53c78426b928734b95c6a2c7a8b539647982b6a5c43a65823794bc94c3a8b756284a5b37c629b59462a78c373b9c25846a429a3c85b679b3428c76a5847596ac32b2785cb643a926c749a38b573bc25a68495c7a86394b2c72b53649a8),
(1288, 27, 0x26bac37984595a64872cb328b5749c63a479538bc62ac53ab769428829b6753ac4b6784c3952a6a7935bc428a942785b3c68942ba756c3396c8a25b477c36b4285a975ba26849c3b73c4a86529c74b358296a86ac372459bc38256a97b4b2763c5a4982784c59a63bb894c537a26a7924c3b568796b2835c4a39b46285ca7362794bac5875c983ba4629b6a57428c3cba45863297),
(1296, 24, 0x7c268b53a49837c456ba2969cb523a4875c267a3b49872958b3a46c8459372cba68753bc24a966bc843a572989362cb475a38ac72594b65b376a4c928b75a93c86244a97328b6c56247c95b83a748936c2b5a562c4ab93872748569ac3b2a8495c763b82c795364ab748536a2bc9c849ab27536cb489526a37a96b72358c494678b35a2c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p704_2 : ∀ m ∈ d704_2.map Prod.fst, Done 4 ([140, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d704_3 : List (Nat × Nat × Nat) := [
(1312, 25, 0x396c5724b8a7245cb368a98c9a3625b74a8cb36425797ca56b439287952a46b3c848a37bc259656b29a48c3774c628b539ab935c768a24837ac295b649724586ac3b3578264ab9c7c382b596a498bac52467382bc754936a78492ca6b35849b6573c2aa746c538b295983c4ab76247389ab256c79835b6a42ca93c45b2678b2a83c4759647a892563cb),
(1344, 23, 0x8765b342c9a47598cb236a97b86a53c422a5938b647c743a82b965cb893576c2a4a839647b25c942b537ac68c4326b975a8749ba8326c5ca9b563724859428763cbac48256a79b3c5b972364a859876a4c2b3398c4b652a7ab6723594c8c4a286579b3785a429b63c95a768b432cb854a3267c95b764a298c37ca6b943825),
(2068, 18, 0xa8cb492763578c4a95263bca25b63794823c549a78b63964b7a528cab9648c37253854ab2c769ac9285346b77c869423b5acb867a42359243b58ac9674ba8c923765847ba56392c8a45b97c32639c8b2456a7b93487c25a649a8b357c269ca58362b47),
(2116, 20, 0x679b53c8a2482c5764b9a36c34ba952786584723ba9cb93867c52a47b46c28359a2438675acb92ab98c37564c4265a9b3783472ab856c9537ac86294bb785964a3c2842ca65b7933b4a6c75289937c5862a4b8bc9735a62426a7c53b48975b6c32489a8469a3725cb8b93a57c462),
(2128, 17, 0xc85ab36972489c2a6b573495243c6ba87c7485b32a69b93468c25a78279b56c34a56c3b248a7956387a2b49cc724985b36a5639ba8247c7a328469b5c47a8293cb65873ba654c29c6237b854a94873ca96b528469a37b5c29b2a685347c),
(2192, 20, 0xc578463b9a2c6b245a978398a4c73b52693c84627ba57324ab69c85754cba829632a849cb637597a35b86c24a5b7c2984369a7684bc5235986a42b3c7264c95387baa48732b59c6843729b5c6acb369a48527627893cb45a346ca52b987756b49832ac863752a4b9c48bca627395),
(2308, 18, 0x2a4c7b6538976c8a39b2453a8bc459627473c8ab256947a9b3285c6273a4b9c658cab35692478328ab45967c8c63b57a429b869a4c2573739c5a8b2647c865a932b4c586a9273b4846759ac32b594ac687b233ac8279b46549c83675ba2bc5932478a6),
(2320, 17, 0x62593ac847b47a3c695b829b7a85c26342a7586c4b398c47236b5a99c875a436b2b84576c239a846792a35bcb23a6578c94a64395b72c8bc584297a6356b94278ac38a23469b75c9c4a783b625b59c823a76445a3c69b28793b856a427c),
(2368, 19, 0x62b45c7938a594a6cb83274a7538bc692cab27649583a65b92c34877b9564328acb2a658c37497a4b683529c54872369abc24c653a98b73ab94582c6746395a82b7cca3524879b65649b8a7c23a9467b358c2749c8b23a6582b7634c59ab789324c6a57c52643b89a),
(2564, 18, 0xb58c4a732692456378cab984957c63b2aa9c648b5723b34982a57c63ac7b295468a3c6754829bc3b25986a475c9a864273b48c73b52a96748a2bc96533859a2bc467cb253697a48b79a54c862342c7593b86a6c978324a5b7a5684239cba2c6354879b),
(2576, 19, 0xab34798562c34a8529b67c9256487cab327436ca95b835cab2749867a29b483c65596873ac4b2265874c3a9ba37859c64b24657c3b2a9893687c42a5b37269548cab825a693c7b4ab8497326c56b39a72c54849bca762583276894c3ab5c6248a935b7bc3462857a9),
(2816, 17, 0x3b596287ca4b9287354c6aa42753bc89635b4972a68cbc4a72659387ac38425b699bc3586724aa23bc4679855b3426ac897452a379bc863a5c24b968758c74a62b93324cab978657294cba586375b246c938a937cb86452a972c56b384a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p704_3 : ∀ m ∈ d704_3.map Prod.fst, Done 4 ([140, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d704_4 : List (Nat × Nat × Nat) := [
(3076, 12, 0x2387c694ab565a3978b4c2287bc6543a939b267ca85494a52867cb3a38c75b62498ab965732c4c79b563a2486b9283c4a5764b75a2c839b7a958462c37c32b6a9845),
(3088, 13, 0x27a85963b4cc5b96a728343462bc597a8c3954a76b8246cba938275298ba637c45b86549c7a2384c379b2a5637c5ab8642928b69437ca52b549a73c864c28ab67953b7348269ac5),
(3136, 13, 0x25489a673bc6823bc7a954bc73895264a42ac35b6978c96b852a437a86594b237c72593b8c64a26c5a3b9847342c5ab97863a2748c5b96b763c4a25895426a39b87c623abc79584),
(3200, 13, 0xc53b92768a4ab624895c37ca3876b4259c5837642ba984a5679c32b5c6a78b394234659cb278a8c76b59432a8c6537b2a494538ca96b277a4823b569c8ca365427b9c5978b4a362),
(3328, 13, 0x827b346a59c2b94378ac65728a3cb6549463b8ac7529ba673c85492457c3926ab8854b39ca7628c3a247b69593b56c472a8523a9bc748682cb956374a9a7c46528b3496c52b3a87),
(4114, 5, 0xa7396b8c54253c764ab9826ab7528394c46b7a2859c3c6872a59b34),
(4116, 5, 0x3a75c4926b87984523bca67c8594623ab6bc89435a7263a9cb84725),
(4132, 6, 0xb6352794ac88a972b36c54a985b6c73244a78b92c36587692cab345a967235b8c4),
(4144, 6, 0x9785a6bc34224b3c7a68959823746bca592a568b4c37457c896ba23a297b38645c),
(4162, 5, 0x6c75832b94ac3b268947a54cb9762385a47c2a98635b7849ca3b256),
(4164, 4, 0x8c96b57234ac5283796ba4859acb74326b856ac27493),
(4168, 5, 0x4569c73ab82ac349572b689a8b76c2345476835b9a2cba854c79623),
(4176, 4, 0x47b39a625c8429b5a86c7397ba245c8638c396752b4a),
(4226, 3, 0x932485ba76c6c38ba7295447365928acb),
(4240, 2, 0x9bc4623857a59683a4c2b7),
(4256, 3, 0x94a768c3b25c728956b4a336a8574c2b9),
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
theorem p704_4 : ∀ m ∈ d704_4.map Prod.fst, Done 4 ([140, 704] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c704 : Done 5 ([140] ++ [704]) := from_cover_form_goal 1 4 [140, 704] (d704_0.map Prod.fst ++ d704_1.map Prod.fst ++ d704_2.map Prod.fst ++ d704_3.map Prod.fst ++ d704_4.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨p704_0, p704_1⟩, p704_2⟩, p704_3⟩, p704_4⟩))

def d784_0 : List (Nat × Nat × Nat) := [
(1312, 25, 0x24c5837b96aab59784c36234b8c52a9764a6527b3c899384657ca2b38a4b95c6726b5c29a73486b873a2c495375642b8ac9a258493bc76a78436c59b2bc392a85476296b347a85c8c75346b9a2b925c4786a38967cb253a4cb4a2836579bc436a25879389ac76524b27c9856a43b92c7a35b486a2b957634c88c49a5326b73acb48952767a4b6c95832),
(1344, 24, 0x924a85637bc9ac76854b323485b76c92a479abc3652825c43976b8a3842a5bc769475b8a2c369ab7653498c22498ac73b658345c6a7b92246c9387ab5b7354ca2986398ac76524b2ac6b937548c283ba59674c723b5648a95c6a794b328b84a76c23959b6ca537248b8a49367c2535ca864b92747a93b58c262b7c953684ac524a3687b9),
(2068, 20, 0x2b5976c43a826475bac983c7b6395a2482a596c4387bc254b3a86976ca324957b87ac964b3285a54978b62c38b2c436a5798c7b246a9352654c9a38b739cb276458a85296b4a3c773b82549c6aa2946bc758352b6c8a3947a7b6539842c45389bc7a26823657b9c4a8c5796a3b42),
(2116, 19, 0xbc42a36985789c2b7a536478b952c3a64b4c27893a65a7246bc359852b876a493c84ac79235b6c678b9253a474b89c5326a425c67a3b98ba4253967c8368a7245c9b52a96784cb3762c948b53a536ba792c48b65a34c2789478b59263ca2395c84a6b7783b5962c4a),
(2128, 19, 0x87953c46b2a862c75934ba78634b952cac3258ab9674a3c59b42768365b9847ca276495ba2c38bc869a473525b86249ca73bca3486297583542b7c69aa395c276b48574a9c26b83584b36a279c8a65937b4c274b25a83c69248b639a57c95c47628ab3ca34859627b),
(2192, 21, 0x43b76ac2589c6295a3b48746bc59a3278273846c59ba5cab428796354b9c76283aa9382b76c45c45a82b79638436b972ca562ba3c58794758b96c3a247842ba953c6ca798b36254a2b6794358cb7638294ca59c5834627ba2673bc8a549392487a5b6c24673ac85b92749b865ac3b5429a673c8),
(2240, 18, 0x3678bc4a5929a87c5263b492c47683a5ba738cb96425ca49b735268849b57c623a4ab3c296758ba86c74932589cb4573a268459bc2376aca2b3874956b83c96a2475a74cb283596386cb24975ac78ba549623b6952a437c896a427c853b48a5cb32796),
(2308, 18, 0x826a45c7b938c63527b49aa75b29386c4856cba297348cb59632a473a768bc92542a843b9c7568632794a5bcc39b842a576ba6c73892545984367cab24ab29c578363a7b94c52683524a7b986c75389462cbab46935a27c88c69b5a37428cb73654a29),
(2368, 18, 0xa8c4956b273582634ca9b7c678b9253a42645978cab339867a542bc75964cab832a5762c48b939c8574326ba2653794cb8a84a3cb927563c42b9a7658946c28a75b3b349c2876a59248a67c5b35ba623498c7a62345978cb85293a7c6b49b5a68324c7),
(2564, 17, 0xa98542c367bc342687ba9598472c5a63b38795a64bc22b5ca93487692c6a7538b48c96b542a73924a83cb576a5432968c7b625934bc8a7ca6238b79459c4a68735b2b3a7826495c586a7cb9423ba367549c284b53ca86927c72b369a548),
(2624, 16, 0x986743cba524926c3a857bb25c486a3979b843a625c7524a37b968c82b95a7c643ca59b437268c628b7359a484697bc235a97a645c238b56743a829cbcb497a35862249b765ac83bc6a23785497349a58bc627cab3659842)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p784_0 : ∀ m ∈ d784_0.map Prod.fst, Done 4 ([140, 784] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d784_1 : List (Nat × Nat × Nat) := [
(2688, 16, 0x9278c654ab3a539b2864c7954c68a27b38469bac72354587a9b32c674a8b6c935256ab293c48774638cb5a92936cb8a472574c92a638b5942365b8a7c725ac96384b8cab9532746b7c53a98426b784632c5a9b7c36a52984),
(3076, 12, 0x2b3a7c98645ca68b2345792b75c348a69289c376b54a974a835c62b2a95c4b763897a2cb685348ca396427b5a84b956732cb736c4a25896798452bca36783bc945a2),
(3088, 13, 0xa298c65374b92ab385467c578b26a94c3385c769b42a6b73425c8a97a84b3956c2c52b78364a928bc439756a934a5cb826746ac3b8297592b8c5a37468b76a52c39429456837cab),
(3136, 13, 0xc6923ab85747a9538c2b64b526947a3c885a9746bc2393857bc264a892c73b6a4548c6b3a9275875b4269ac35ca6384b7925c7a638b492964c7ba8532742b9c83a65849b56c273a),
(3200, 12, 0x8acb2369457a7863b492c54729c685ab3ca82b93576469c528b7a3473c2896ba457b2a9458c639a72563c48b67bac4598327c546a328b98b96253a47c85a37c2496b),
(3328, 13, 0x62987ca34b53b2469ac857bc7642983a5b96c385274a7395cba4268c5b83a962478534cb9672a352b78c649ab746c398a25842c6375b9abc893a6745264c38b25a97b893a4526c7),
(4114, 7, 0x739528b4c6a9c6b348752aba5c238794675b8923ac64498ac753b26c5386a49b7283b756ac924),
(4116, 5, 0x279a6c843b536abc5479823c42957a68b27498b6ac35346cb5782a9),
(4132, 5, 0x86bc274a3595c293a4867b73a5468bc29c7a463958b2c473b9628a5),
(4144, 5, 0x834c7a9256bca9236b75489a42cb578369568bca3427ca4b8372596),
(4162, 3, 0xab6c39428576b7234c5a898b27a35c469),
(4164, 4, 0x34a72c698b5b534689a2c7574ab368c29bc62548937a),
(4168, 5, 0x86c2395a47b7859c4b3a62a8764cb925347385bc6a292ac48b67935),
(4176, 4, 0x352cb6497a8c3985274b6a97234b56ac89a28c6547b3),
(4226, 2, 0x87cba265439267a8395bc4),
(4240, 3, 0x45a38296bc72b58937c46a759c846ba23),
(4256, 3, 0x2836975ab4ca7365c9842b423ab956c78),
(4288, 2, 0x8965327a4cbb836c4275a9),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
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
theorem p784_1 : ∀ m ∈ d784_1.map Prod.fst, Done 4 ([140, 784] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c784 : Done 5 ([140] ++ [784]) := from_cover_form_goal 1 4 [140, 784] (d784_0.map Prod.fst ++ d784_1.map Prod.fst)
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨p784_0, p784_1⟩))

def d2068_0 : List (Nat × Nat × Nat) := [
(2240, 14, 0x7368452b9cac367b2584a95c42367b89a39865ba247c9c634a785b284a3562c7b9a6837b9254cba8634952c7bc8695273a442a893b5c76bc8967432a5b369248ca7547ba2c6895346b3ca58927),
(2368, 15, 0x28763ab549cb4a79c36825362759cb4a8264c3b897a539b45c7682a4285ba679c37946c8a532b938abc67254c67a4529b83b7534c98a624a32c796b5857cba348296743c9a628b5674852ba9c3b9c3875246a),
(2624, 14, 0x2786a3cb45972a3b8645c9478a6c2b935762b9538ac47583cb6294a852b4697ca393754a8cb26893b657a2c4c794b38a2562ca9834576ba87b4c52693c638b25a947739cb6a584258b24637a9c),
(2688, 14, 0x893a5b6274c8a95c2634b79b8756a3c242b75a9c4368b2346c58a79296a478c35bca4b7283596769c2a5b3848c32a4796b558bc6a79324c85a2479b369ac8b567243c798b2546a3b52843697ac),
(2816, 16, 0xca563b2478959642c3b7a8b74c26a395882936b7c54ac985a4b7326674a28cb59357bc3264a89ac4b59837266894cb52a3769ab2358c476b2a748c539cb4a782653926bc45783a9ac532b479868cb63a249753ac759b4682),
(4114, 6, 0xb26a94583c75b2643879caca9b748536272a3496b8c5586ac3249b72a79c6b8435),
(4132, 7, 0xa459683cb2752bc9a384768c96a7b245346ab853792c723a6b5498c96a53b48c72c4283697ba5),
(4144, 4, 0x7ab36c42598a563b2c749852a69bc83748679a52b3c4),
(4162, 3, 0xcab59237846bc7a48652393459b7ac628),
(4164, 3, 0xbc956a274834ba92386c75a49c673825b),
(4168, 4, 0x35426789cba5c2b83a6794938c674b5a28537429a6bc),
(4176, 2, 0x5a69847c32b937c5ab8462),
(4226, 2, 0x2b35c8a74968c96b574a23),
(4240, 2, 0xc57a63b82498bc26a37594),
(4256, 2, 0xb2639c8574a9b856ca7234),
(4288, 0, 0x0),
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
(6208, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2068_0 : ∀ m ∈ d2068_0.map Prod.fst, Done 4 ([140, 2068] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2068 : Done 5 ([140] ++ [2068]) := from_cover_form_goal 1 4 [140, 2068] (d2068_0.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2068_0))

def d2320_0 : List (Nat × Nat × Nat) := [
(2564, 14, 0xc7b286a43598c3642795bab7c46a5832947386a5bc928926a4b537c325ac6b94879285764acb3769c3284b5a69b452a783cbc25a497368748a36c925b47c985b36a23948b2ca657a75b24693c8),
(2624, 16, 0x79c6ab24583945a6c3b28759b4678c23a5a692cb84737ca948625b35c78643a9b2946c23a758b8542937abc6b2596ca748352839abc746347c65b82a98c37b5492a693cb25674a83a827c6945b465bc3a7928c97b84352a6),
(2688, 14, 0x42678c3a59b386c27b45a9658c9423ab7a48c9376b2545a239b87c642a3b956c78627b3ca58497c94a52863b6ab7342589c4975c6b832ab298743ac65354297c6ba8327c85b64a92348a795bc6),
(4114, 7, 0x739648b2ac583952ab6c74953cb842a76c7a6839b2545697842ba3c24a79685bc3753cb49a628),
(4116, 5, 0x4976ab5283cb754862ac39873695b2c4a8396ba7452c93c568a2b74),
(4132, 6, 0x92ba647358c7ab38249c653ac9584b2768697a3c2b45ab243c9587637cb65a2894),
(4144, 6, 0x43a2bc798569b5834c26a7483abc69572c47a639528b3c2b7a68594ab68943275c),
(4162, 3, 0x3a87b624c59c568a4329b77524a963bc8),
(4164, 3, 0xc763854a2b97568b942a3ca289b3746c5),
(4168, 4, 0x837ac6b2954a76b245983cc8b5946723a3b26c5a8749),
(4176, 5, 0x8cb239a5647b35a94826c735c7946ab28675832b94ca963b5c478a2),
(4226, 3, 0xc786439ba52752b4ac698394cb8523a76),
(4240, 3, 0x5386924bac73b58492ac76693475bac82),
(4256, 3, 0x5c382b4967a985b6324ca72463cba9875),
(4288, 2, 0x7283c9b645a7324b95c86a),
(4354, 0, 0x0),
(4356, 0, 0x0),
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
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2320_0 : ∀ m ∈ d2320_0.map Prod.fst, Done 4 ([140, 2320] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2320 : Done 5 ([140] ++ [2320]) := from_cover_form_goal 1 4 [140, 2320] (d2320_0.map Prod.fst)
  [0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2320_0))

def d4164_0 : List (Nat × Nat × Nat) := [
(4226, 0, 0x0),
(4240, 0, 0x0),
(4256, 0, 0x0),
(4354, 0, 0x0),
(4360, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4610, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4736, 0, 0x0),
(4864, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4164_0 : ∀ m ∈ d4164_0.map Prod.fst, Done 4 ([140, 4164] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4164 : Done 5 ([140] ++ [4164]) := from_cover_form_goal 1 4 [140, 4164] (d4164_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4164_0))

def d4168_0 : List (Nat × Nat × Nat) := [
(4226, 0, 0x0),
(4240, 0, 0x0),
(4256, 0, 0x0),
(4354, 0, 0x0),
(4356, 0, 0x0),
(4368, 0, 0x0),
(4384, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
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
theorem p4168_0 : ∀ m ∈ d4168_0.map Prod.fst, Done 4 ([140, 4168] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4168 : Done 5 ([140] ++ [4168]) := from_cover_form_goal 1 4 [140, 4168] (d4168_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4168_0))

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
theorem p4226_0 : ∀ m ∈ d4226_0.map Prod.fst, Done 4 ([140, 4226] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4226 : Done 5 ([140] ++ [4226]) := from_cover_form_goal 1 4 [140, 4226] (d4226_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4226_0))

def d4240_0 : List (Nat × Nat × Nat) := [
(4354, 0, 0x0),
(4356, 0, 0x0),
(4360, 0, 0x0),
(4384, 0, 0x0),
(4416, 0, 0x0),
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4864, 0, 0x0),
(6148, 0, 0x0),
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4240_0 : ∀ m ∈ d4240_0.map Prod.fst, Done 4 ([140, 4240] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4240 : Done 5 ([140] ++ [4240]) := from_cover_form_goal 1 4 [140, 4240] (d4240_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4240_0))

def d4288_0 : List (Nat × Nat × Nat) := [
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
(4864, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4288_0 : ∀ m ∈ d4288_0.map Prod.fst, Done 4 ([140, 4288] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4288 : Done 5 ([140] ++ [4288]) := from_cover_form_goal 1 4 [140, 4288] (d4288_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4288_0))

def d4356_0 : List (Nat × Nat × Nat) := [
(4610, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4672, 0, 0x0),
(4736, 0, 0x0),
(6160, 0, 0x0),
(6208, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4356_0 : ∀ m ∈ d4356_0.map Prod.fst, Done 4 ([140, 4356] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4356 : Done 5 ([140] ++ [4356]) := from_cover_form_goal 1 4 [140, 4356] (d4356_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4356_0))

def d4416_0 : List (Nat × Nat × Nat) := [
(4610, 0, 0x0),
(4612, 0, 0x0),
(4616, 0, 0x0),
(4624, 0, 0x0),
(4640, 0, 0x0),
(4736, 0, 0x0),
(6148, 0, 0x0),
(6160, 0, 0x0),
(6272, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p4416_0 : ∀ m ∈ d4416_0.map Prod.fst, Done 4 ([140, 4416] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c4416 : Done 5 ([140] ++ [4416]) := from_cover_form_goal 1 4 [140, 4416] (d4416_0.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p4416_0))

def d6208_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6208_0 : ∀ m ∈ d6208_0.map Prod.fst, Done 4 ([140, 6208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6208 : Done 5 ([140] ++ [6208]) := from_cover_form_goal 1 4 [140, 6208] (d6208_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6208_0))

def d6400_0 : List (Nat × Nat × Nat) := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p6400_0 : ∀ m ∈ d6400_0.map Prod.fst, Done 4 ([140, 6400] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c6400 : Done 5 ([140] ++ [6400]) := from_cover_form_goal 1 4 [140, 6400] (d6400_0.map Prod.fst)
  []
  (by decide +kernel) (cover_of _ _ _ (by
    exact p6400_0))

theorem complete : Classical.choose (cover_form_goal 1 5 [140] [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400]) := cover_of _ _ _ (by
  simp only [List.forall_mem_cons]
  exact ⟨c292, c336, c530, c560, c580, c704, c784, c2068, c2320, c4164, c4168, c4226, c4240, c4288, c4356, c4416, c6208, c6400, by simp⟩)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H4 := StarPairSearch.complete
