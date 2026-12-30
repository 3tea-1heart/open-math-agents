import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! No block passes through the free point, so all seven blocks are low. For every canonical list of five low blocks, a few labelings of the points by residues modulo 13 color all remaining pairs of blocks: a pair of points gets the sum of its labels, and each large block takes a color whose pairs at its points are already covered. The checker computes the colors itself, so only the labelings and the symmetry indices of rejected prefixes are stored. -/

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

def every (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun a _ ih => pick (f a) ih false) l

theorem every_eq (f : Nat → Bool) (l : List Nat) : every f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (every f l) false = _
    rw [pick_eq, ih, List.all_cons]
    cases f a <;> rfl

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

/-- The last two blocks are low blocks beyond `xs`. -/
def leaf (xs pool : List Nat) (n p : Nat) : Bool :=
  pick (every (fun a => Nat.blt a 8192) xs) (accept (start ++ xs) pool n p) false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem leaf_spec (xs : List Nat) (n p : Nat) (h : leaf xs (xs.foldl next lows) n p = true) :
    Classical.choose zero_path_spec 0 xs := by
  refine (Classical.choose_spec zero_path_spec 0 xs).mpr ?_
  intro _ G hG _
  rw [leaf, pick_eq] at h
  split_ifs at h with hsm
  obtain ⟨a, ha, hG⟩ := List.mem_flatMap.mp hG
  dsimp only at hG
  split_ifs at hG
  · obtain ⟨b, hb, hG⟩ := List.mem_flatMap.mp hG
    dsimp only at hG
    split_ifs at hG
    · have hG := List.mem_singleton.mp hG
      obtain ⟨hb, hab⟩ := List.mem_filter.mp hb
      obtain ⟨hlt, hcomp⟩ := Bool.and_eq_true_iff.mp hab
      have hsub := remaining_sub xs lows
      have ha' : a ∈ xs.foldl next lows := pool_transfer (by decide +kernel) ha
      have hb' : b ∈ xs.foldl next lows := pool_transfer (by decide +kernel) hb
      obtain ⟨q, cs, hc⟩ := of_sorted _ (accept_spec _ _ _ _ h) (lows_sorted.sublist hsub)
        ha' hb' (Nat.blt_eq.mp hlt) ((compat_eq a b).trans hcomp)
      have hlist : start ++ xs ++ [a,b] = start ++ G := by rw [hG]; simp
      rw [hlist] at hc
      have hsmall : ∀ m ∈ G, m < 8192 := by
        intro m hm
        rw [hG] at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (hm | rfl) | rfl
        · exact small_of hsm m hm
        · exact lows_small _ (hsub.subset ha')
        · exact lows_small _ (hsub.subset hb')
      obtain ⟨f, g, c, h1, h2, h3⟩ := packed_good q G cs hsmall hc
      refine Or.inr ⟨f, g, c, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩, ?_⟩
      · exact decide_eq_true h2
      · exact available_transfer _ (fun _ => rfl) (fun _ _ _ => rfl) h3
    · cases hG
  · cases hG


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

/-- Every completion of `xs` by `d` further low blocks and the final pair of blocks is good. -/
def Done (d : Nat) (xs : List Nat) : Prop := Classical.choose zero_path_spec d xs

theorem search_spec (ok : Nat → List Nat → List Nat → Nat → Nat → Bool)
    (hok : ∀ d xs n p, ok d xs (xs.foldl next lows) n p = true → Done d xs) (d : Nat)
    (xs : List Nat) (t : Tree) (h : search ok d xs (xs.foldl next lows) t = true) : Done d xs := by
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
      refine zero_path_of_children d xs (kids (xs.foldl next lows) p)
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

/-- Accept a leaf by its labelings, and a longer branch by its position in the list `cuts`. -/
def known (cuts : List (List Key)) (d : Nat) (xs pool : List Nat) (n p : Nat) : Bool :=
  Nat.rec (leaf xs pool n p) (fun _ _ => Option.rec false (fun g => Option.rec false
    (fun c => pick (Nat.beq c.1 d) (same c.2 xs) false) (pickAt g p)) (pickAt cuts n)) d

theorem known_spec (cuts : List (List Key)) (hc : ∀ g ∈ cuts, ∀ c ∈ g, Done c.1 c.2)
    (d : Nat) (xs : List Nat) (n p : Nat) (h : known cuts d xs (xs.foldl next lows) n p = true) : Done d xs := by
  cases d with
  | zero => exact leaf_spec xs n p h
  | succ d =>
    change Option.rec (motive := fun _ => Bool) false (fun g => Option.rec (motive := fun _ => Bool)
      false (fun c => pick (Nat.beq c.1 (d+1)) (same c.2 xs) false) (pickAt g p))
        (pickAt cuts n) = true at h
    cases hg : pickAt cuts n with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      change Option.rec (motive := fun _ => Bool) false
        (fun c => pick (Nat.beq c.1 (d+1)) (same c.2 xs) false) (pickAt g p) = true at h
      cases hk : pickAt g p with
      | none => rw [hk] at h; cases h
      | some c =>
        rw [hk] at h
        change pick (Nat.beq c.1 (d+1)) (same c.2 xs) false = true at h
        rw [pick_eq] at h
        split_ifs at h with h1
        have hd := hc g (pickAt_mem _ _ _ hg) c (pickAt_mem _ _ _ hk)
        rwa [(beq_iff _ _).mp h1, same_eq _ _ h] at hd

theorem finish (cuts : List (List Key)) (hc : ∀ g ∈ cuts, ∀ c ∈ g, Done c.1 c.2)
    (d : Nat) (xs : List Nat) (t : Tree)
    (h : forceList (xs.foldl nextFast lows) (fun pool => search (known cuts) d xs pool t) = true) :
    Done d xs := by
  rw [forceList_eq] at h
  have hf : nextFast = next := funext fun p => funext fun m => nextFast_eq p m
  rw [hf] at h
  exact search_spec _ (known_spec cuts hc) d xs t h

/-- Check several branches, each given by its depth, its prefix and its search tree. -/
def batch (l : List (Nat × List Nat × Tree)) : Bool :=
  List.rec true (fun c _ ih => pick (forceList (c.2.1.foldl nextFast lows) fun pool =>
    search (known []) c.1 c.2.1 pool c.2.2) ih false) l

def keys (l : List (Nat × List Nat × Tree)) : List (Nat × List Nat) := l.map fun c => (c.1, c.2.1)

theorem batch_spec (l : List (Nat × List Nat × Tree)) (h : batch l = true) :
    ∀ c ∈ keys l, Done c.1 c.2 := by
  induction l with
  | nil => simp [keys]
  | cons a l ih =>
    change pick (forceList (a.2.1.foldl nextFast lows) fun pool =>
      search (known []) a.1 a.2.1 pool a.2.2) (batch l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact finish [] (by simp) _ _ _ h1
    · exact ih h c hc

end StarPairSearch

namespace StarPairSearch

def t0 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 76, 82], .node 0x4008003008003008004000003010003010003004003004003060003000003004003004004004003008003008008008003004003004004004003060003000301000 [.done 3 0xc35972864ab4acb958236738427a5b6c9, .done 3 0x32cb49867a5c69348a5b27368c7ab5294, .done 1 0x249c5b3768a, .done 0 0x0]),
(1, [42, 52, 76, 146], .node 0x8008008008008008000000000000000000000000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000000000 [.done 2 0x5247b39a6c832a789b546c, .done 3 0x4895736cb2a27958b6c34a367ac24985b, .done 3 0x87a4c56392b497ac2658b33b9825a4c76, .done 3 0xca87364592b57bc29a48363c876ab2954, .done 3 0x6a24853b7c976235a8cb49294c6ba5378, .done 3 0x8759cb6a324b278c639a542ac759b3684, .done 2 0x3645bc8a297b63c28a4759, .done 2 0x895c4a6b237b2965a3c874, .done 3 0xba879c4563259b472836ca956b38c742a, .done 3 0x928a37654cbbc98645723a32abc568479, .done 2 0x9b58243a67cba38c647592, .done 2 0x87543c6ba29435a8976cb2, .done 2 0x6c8294ab573427a8bc9356, .done 3 0xc32a4978b65439b65a782c58bc96342a7, .done 1 0x478b2563a9c, .done 1 0x2c583b7a649, .done 1 0x59c3ab62478, .done 1 0xc745b3a9286, .done 1 0xb7c586a9342, .done 1 0x637a598b4c2, .done 1 0x36a85972c4b, .done 1 0xa5b264c9387, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 208], .node 0x8008008008008008000000060060000000060060000000060000008008008008008008008008008008008008060060000000000000060000000000010010004004 [.done 2 0x843c2657b9ac69574ab328, .done 3 0x2843a659cb7785cab4362934a726cb598, .done 3 0x945abc63827b92a85c436752b9ca37468, .done 3 0x37468529acb2c84657b93a427ca56398b, .done 2 0x59c43267b8a52837a649cb, .done 2 0x9c683754ab292b43657ca8, .done 3 0x9ac4268735b5b94263a7c8457b9682ac3, .done 1 0x27ab3c84956, .done 1 0xc6853724a9b, .done 1 0x289b6c754a3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 642], .node 0x10010010010010000010010010010060060000000060060000000000060060000000000000010010010010010008008008060060000000000 [.done 2 0x438297a6b5c653ac9248b7, .done 3 0x84a3c269b75b49325ac67874823cba695, .done 2 0x7968b3c24a56c9b428375a, .done 2 0x7c3a54b8296bc486375a92, .done 2 0x27c3ab49685923a654bc78, .done 2 0xa4c7b32596849c7b38625a, .done 2 0x6b9278a45c3ab38479c562, .done 1 0xa49b5c26387, .done 1 0x378c4b62a95, .done 1 0x9b2385a4c76, .done 1 0x24c573869ab, .done 1 0x386795ab24c, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 644], .node 0x1001001001001000001001001001006006000000006006000000000006006000000000000c010010010010008008008008060060000000004 [.done 2 0x483ca5926b77986b342ca5, .done 3 0xc587a463b299b42a8635c75b27c36948a, .done 2 0x82675b39ca4286bc5934a7, .done 2 0x7263bc9485a384ac6b9752, .done 2 0x846a25b39c7a2839b47c56, .done 1 0x497c38526ba, .done 1 0xb452c86397a, .done 1 0x2c5943867ab, .done 1 0x24c9a7683b5, .done 1 0x4627cab5938, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 648], .node 0x1001001001001000001001001000000000000000000000000000000000000000c00c010010010008008008008008000000000004004 [.done 3 0xb6a435927c857a6b98432c2b67c53849a, .done 2 0x8a7b362c459497a2c368b5, .done 2 0x29437cab658ac59376842b, .done 1 0x7b945a826c3, .done 1 0x9ac27b53846, .done 2 0x5374abc2968cb7348596a2, .done 2 0x365a7b8924c82a46c3975b, .done 1 0xa26374b95c8, .done 1 0x9a3784526bc, .done 1 0xac68974352b, .done 1 0x486cab59372, .done 1 0x5326487c9ab, .done 1 0x372c9b8465a, .done 1 0xa3c6845972b, .done 1 0x5b4c6389a72, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 656], .node 0x1001001001001000001001001000000000000000000000078300006c00000c00c00c010010008008008008008008000064004004004 [.done 2 0x6475c29ba382389a7c6b45, .done 1 0x4c36b72a598, .done 1 0xb57a3624c98, .done 1 0x4b593a67c28, .done 1 0xc925736ab84, .done 1 0x4c7925ab836, .done 1 0x38a7962bc54, .done 1 0x7493a852bc6, .done 1 0x396c875a4b2, .done 1 0x63ba754c298, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 2184], .node 0x8008008008000000000000000000000 [.done 1 0x895b3a724c6, .done 1 0x69745a328cb, .done 1 0x2a38957bc46, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 2192], .node 0x8008008008000000070010000064004 [.done 1 0x957ba48c326, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 76, 2688], .node 0x8008008008 [.done 0 0x0]),
(1, [42, 52, 140, 146], .node 0x8008008008008008021021000000021000000021021021000000301000008008008008008008008008008008008008000021021021021021000000301000301000021000301000 [.done 2 0xca67452b93832a798b654c, .done 3 0x8c9b453726ac2a59687b34cb4863759a2, .done 3 0xb58a9347c62759ba3c86423c76958b4a2, .done 3 0x6894357c2ab327a9cb65844368ac75b92, .done 3 0x7ba653942c8357a296b48c37a58469b2c, .done 3 0x5bc2798364ab739a6285c4cb987a35426, .done 3 0x69a752bc483457a2c68b936b7295c4a38, .done 1 0xa3c7598b624, .done 1 0xbc46789a532, .done 1 0x2976ca4b358, .done 1 0x5a9632b7c48, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 194], .node 0x8008008008008008000000000000000000000000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000000000000000 [.done 3 0x924a56b83c7bc5924a7836c3846a25b97, .done 3 0xb542ca789633795b8c4a6263a5489bc72, .done 3 0x82c635b7a49328c54b697a4529b637a8c, .done 3 0x8b9624a53c746382b597ca27b6495ac38, .done 2 0x2c89435a67b35a76b2489c, .done 3 0xcb6732598a4249b5a786c36b59a478c23, .done 3 0x2689ab3745c9a35c6284b7458736acb29, .done 3 0x845b239ca675983b64c72ac5a96238b47, .done 2 0x25c8b6974a34c7a98362b5, .done 3 0xa9b768c2345629573a4b8c3469c25b8a7, .done 3 0x5896cb2437acb5483279a65b472c3a986, .done 3 0xa7b46c32985249b7a586c387a5643b9c2, .done 3 0xa653794c2b82c97685a43b5b36c8729a4, .done 3 0x974cab65832452b9c8673a2ab78954c36, .done 3 0xb34972568ca9a8b7325c4692a753bc468, .done 2 0xab7843c5296825ab4796c3, .done 1 0x7a948bc3625, .done 1 0x5724ac638b9, .done 1 0x5986c7a4b23, .done 1 0xa8592476bc3, .done 1 0xa7c538b2964, .done 1 0x2ca8436b597, .done 1 0x4b672c35a98, .done 1 0x38a94b7c625, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p0 : ∀ c ∈ keys t0, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t1 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 140, 208], .node 0x8008008008008008000000000000000000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000000000000000 [.done 3 0x984b7a35c622659b3ca87472cb5936a84, .done 3 0x7c964b238a589526c3b47a5698cb2734a, .done 3 0x47862953cba927abc6458357c2863a94b, .done 3 0xb8769c35a4242a758b69c3946c58a3b27, .done 3 0x7ab24586c397a284b936c5b4739ac2658, .done 3 0x69827ab4c532a843795bc6a763852bc49, .done 3 0xcab459326877c2a489b3652795b3ac864, .done 3 0x7684ac39b255794386cab23428c5a697b, .done 3 0x36c2897b4a529635c847abb49a5c68327, .done 2 0xa6c375428b96795a423cb8, .done 3 0x8c24396a75b5b694ca27836832c597ba4, .done 2 0x6359427b8cabc59427863a, .done 2 0xc386a5b7924378ca9642b5, .done 2 0x95ba37684c273264ac589b, .done 2 0x6bc4753892a49a2587c3b6, .done 3 0x28c7365ba94ca86425937b93c258a47b6, .done 1 0x8c597a3b624, .done 1 0x25c9786a43b, .done 1 0xc289b7a6345, .done 1 0x2a768c3459b, .done 1 0x893b45c6a27, .done 1 0x459237a68cb, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 274], .node 0x8008008008008008305000000000305000305305305000000000305000008008008008008008008008008008008008305305305305000000000000305000305000305305 [.done 3 0x34bca8965727632549bac85469bc7a823, .done 3 0x6b7285a4c93acb3984652748cb632a579, .done 3 0xb42659387ca76234589acb456798abc32, .done 3 0xb48ca3279656c32978b5a46283ca57b94, .done 2 0xc85936b472a438a6b9c572, .done 3 0x9527c846ba3c687a9b2345b42c5736a98, .done 1 0x36cb589427a, .done 1 0xa7cb3954628, .done 1 0x462783abc95, .done 1 0x2b95783ca64, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 322], .node 0x8008008008008008000000000000000000000000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000 [.done 2 0x253a6c9847b42a7396b58c, .done 3 0xca8b2379645279ac5b34862b9c85436a7, .done 3 0xc47356a28b924539ab7c86c5ba8972436, .done 3 0x326c7849ba5639475ab2c85a86b93c247, .done 3 0xb728453a96ca539274bc86328a6479bc5, .done 3 0x3b584c62a972384957ab6c8236b75c94a, .done 3 0x7a264cb5938275cab48396347ac258b96, .done 3 0xca6745b9283b7a5649c3285ca36792b84, .done 2 0xc74968b532a536c7b42a89, .done 3 0x3b56c87492ac5942738ab67869254abc3, .done 2 0x53489b26ca73874956ca2b, .done 2 0xa759c3286b4ba294c78356, .done 1 0x856abc47932, .done 1 0x3ab74859c26, .done 1 0xa584b3679c2, .done 1 0x78325b946ca, .done 1 0x54c26a9738b, .done 1 0x4b56983c2a7, .done 1 0x3ba54c78269, .done 1 0xb74c653a298, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 324], .node 0x8008008008008008000000000000000000845000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0xb9425386ca73259c78ab6453a69b478c2, .done 3 0x4c3285b6a79bc94528637a5ab9324786c, .done 2 0x32b4968a57c67c53ab4298, .done 3 0x38b962c475ab2846ca9735b2c4378a965, .done 3 0x568b97ac34287b52936a4ca28346c579b, .done 3 0x43275a8b69c583ac76b924ab48963c572, .done 3 0x7695ba34c284837a96c52b67a59b843c2, .done 3 0xca94623785b324698ba57c632789a5c4b, .done 3 0xa49538bc67258a693b7c4295c27a46b38, .done 2 0xb372a96845c256ab834c79, .done 3 0x93c8a25647b3795c268ba4376abc84925, .done 3 0x3a7826bc594324695b87ac79b83546ca2, .done 1 0xb924c6753a8, .done 1 0xa4c2839b657, .done 1 0xc873695ba24, .done 1 0x475a986c23b, .done 1 0x87b39a45c62, .done 1 0x6783ba49c52, .done 1 0x65a4298b7c3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 328], .node 0x8008008008008008000000000000000000000000000000000000008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0x7a94356bc822b36a759c84527ab36c984, .done 2 0x5976243ab8c46235c897ab, .done 3 0xab43298c76532a596b487c62598b4a73c, .done 3 0x82a346579bcb8a4356c97223568b4c79a, .done 2 0xa72459836cb9ca6325b874, .done 2 0xa4c6253789b245ab796c83, .done 3 0x96c5234a7b8326ab57984c27859a6cb34, .done 3 0x843a92576cb5b7a846c29324a539b7c86, .done 3 0x73b254c69a8475ab29c368873549cb2a6, .done 2 0xb7236a548c94638b5c279a, .done 2 0xc7594a2638babc48276593, .done 3 0x72b83c4a96598b6c375a42487a3b2c569, .done 1 0xb7436c28a95, .done 1 0x3587a6b92c4, .done 1 0x742c983b56a, .done 1 0x3469c8b25a7, .done 1 0xa7b86923c54, .done 1 0x24abc763598, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 336], .node 0x80080080080080080000000000000000000000000000007a1000008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0xb4c3a627589496cab52873a39b7468c52, .done 2 0xac58b7346925243896a7cb, .done 2 0x4a38b2c59673284b59a76c, .done 2 0xac6258b9743283ab69c475, .done 3 0x7329ab458c6247b895c3a678ab9c63245, .done 3 0xa4c893b725636895b247cac8b569243a7, .done 2 0x2967c8a4b354795c62b38a, .done 3 0x8b52497a36c87425b96ca3a9b86357c42, .done 2 0xc62375b9a48768953cb4a2, .done 2 0x6a834c9b275c98526b437a, .done 3 0x7a349825bc66c2b49738a526c7934b85a, .done 2 0x59ac4362b87b7c93824a56, .done 1 0x849a756cb23, .done 1 0x27b684c3a95, .done 1 0xa6c4823b957, .done 1 0x3659872ac4b, .done 1 0xb2879563a4c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p1 : ∀ c ∈ keys t1, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t2 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 140, 530], .node 0x311311311311311000000311311311000000000000000000000311000000000311000311000311311311311311311311311000000000000000000311311 [.done 3 0x72934ab658ca96c53b724884b75ac6293, .done 3 0xb529c3a784623a5b7894c645732c9b6a8, .done 3 0xa95687b23c4324b5678c9a2398a745c6b, .done 3 0x9654a387cb246278b5a3c9c4b76a59238, .done 3 0x6a9374b528c6c328497ab59648b2a573c, .done 2 0xbc94672583a34265c7ab98, .done 2 0xa94b382c675b9c7348a625, .done 1 0x38597a62bc4, .done 2 0xba52396784c936a428c5b7, .done 2 0x3c62b75984a5643b97a28c, .done 1 0xb97c634258a, .done 1 0x92ba735c684, .done 1 0xac986b52473, .done 1 0xa5762b8c394, .done 1 0x5bc786a3924, .done 1 0x2b75c68493a, .done 1 0x38c694ba572, .done 1 0x2695ac8734b, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 578], .node 0x8000000000000000000 [.done 2 0xa56b9834c72b97a2486c35, .done 3 0x43b2596ac87a923b8c64754c925837ab6, .done 3 0x4a2c965b7383452b6ca8973976c28b4a5, .done 2 0x42a7c68395ba2685973b4c, .done 2 0x432a897b56c28c6b4379a5, .done 2 0x8a496b23c5784a5376cb29, .done 2 0x59b6c3a7248c823a746b59, .done 2 0xa463b9c52789c83524a7b6, .done 2 0xb85ac346279a635c278b49, .done 2 0x34a985b72c696cba872354, .done 2 0xab6327c459885362ab47c9, .done 2 0x82b43a6c597c9a4723b865, .done 2 0x27a5c3694b839c425b687a, .done 2 0x32cab4758962a683b7c495, .done 2 0x8934b6a5c72ab94253678c, .done 2 0x26b3c4598a75c82973a4b6, .done 2 0x24379a65bc828349b75ca6, .done 2 0x35479c68b2aca497258b36, .done 2 0xbca74862593367b2ca5849, .done 1 0x4736528cb9a, .done 1 0x4732ba956c8, .done 1 0x378b26ca459, .done 1 0x47c2835ba69, .done 1 0x53b97a4c862, .done 1 0x764a98b352c, .done 1 0x6327bca5948, .done 1 0x4687c9b3a52, .done 1 0x3895cb7a642, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 580], .node 0x8008000000000000000000000 [.done 3 0x467ac283b95b276a5948c343a8b79c652, .done 3 0x256b87ac3494278a5c6b9392b4378c56a, .done 3 0x7c845b396a2a2365b98c4778a35c964b2, .done 2 0xa94c7632b85c28796b5a34, .done 2 0xbc48259a3674759862cb3a, .done 3 0xcb72a453986346ca87b9527935c624b8a, .done 3 0xc2439b65a784c8392ba65792a54bc3768, .done 2 0xc3b2986a754c6429b5a738, .done 2 0xc8b7a69253427a36c89b54, .done 2 0x52b7a8469c38732ab9456c, .done 2 0x7b283c69a547b8a3459c26, .done 2 0x9c75682b34a27895ab63c4, .done 2 0x3b8472c59a67a8295b6c34, .done 2 0x9b2c734865a2945a7836cb, .done 2 0xa967b8234c539a24b56c78, .done 1 0x8a24b7c5396, .done 2 0xb75938ac26459a6487c23b, .done 2 0x345cb6279a883ca59b4672, .done 2 0x93b527a468c38475a9c62b, .done 1 0x9b4563a278c, .done 1 0xcb48625a739, .done 1 0x57c92486b3a, .done 1 0x845b279a63c, .done 1 0x3a9562c8b47, .done 1 0xa268bc49573, .done 1 0x53a8496b72c, .done 1 0x95487ba263c, .done 1 0x3548cb92a76, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 584], .node 0x8008008000000000000000000000 [.done 2 0x27b648a5c39a2685973b4c, .done 3 0x6837ba429c5794a6b23c58267cba84935, .done 2 0x64ac372859b72a54b93c68, .done 3 0x63ac847592bc6b45a29837ba9238c6475, .done 2 0x28a5c364b97246c5a93b87, .done 3 0xa3c679b28452835b9c467a697548b32ca, .done 2 0x427bc86a935bc3a6749852, .done 2 0x3847256b9ca7248cb5a936, .done 2 0x8726b39c5a4a35c824796b, .done 2 0x83a564c279b47365a8c2b9, .done 2 0x4bc869a2357a528347cb96, .done 2 0xc395a7862b4b4829675c3a, .done 2 0xb958a7632c4c359a7b6428, .done 1 0x6ab9257843c, .done 2 0x785429bc36a37c942a5b68, .done 1 0x2836a4b57c9, .done 1 0xab36497528c, .done 1 0x34bc857692a, .done 1 0x5649b8a2c73, .done 1 0x8b59c24367a, .done 1 0xa53bc726849, .done 1 0xb64a839527c, .done 1 0x697c84ba325, .done 1 0xac59348726b, .done 1 0x9ca527836b4, .done 1 0x372cb6a9845, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p2 : ∀ c ∈ keys t2, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t3 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 140, 592], .node 0x8008008008000000000000000000 [.done 3 0x5c7326b94a83b7a45829c662745a8c9b3, .done 2 0x9b3c62574a828594abc376, .done 3 0x97526acb384538ba69c72463a74c2895b, .done 2 0x934abc2856775b3c26a849, .done 3 0x9b5a362784c8346cab275957a39bc2864, .done 2 0x9a5c274b386c8456b23a79, .done 2 0x27c4a3859b642638ba795c, .done 2 0x9a438267bc5b463825c9a7, .done 2 0x4a53869c72b38b4695ac27, .done 2 0x2ab3974856c6329c87b5a4, .done 1 0x398b67a4c25, .done 1 0x3578b26ac94, .done 1 0x8425637cba9, .done 1 0x573b24ac698, .done 1 0x367259cba48, .done 1 0x9b2c735864a, .done 1 0x6724b58a93c, .done 1 0x8b597a64c32, .done 1 0x6948a327bc5, .done 1 0xa423c56897b, .done 1 0x2976a5c84b3, .done 1 0x98c67234a5b, .done 1 0x27a389b46c5, .done 1 0x5c3b74829a6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 642], .node 0x8008008008008000000000000000 [.done 3 0x54b3672a98c673b58a924c5672c3ab948, .done 3 0xab39c782456b6245a78c933276459a8bc, .done 3 0x4c358279b6a4a98325cb67845362ba9c7, .done 3 0x7a8b924563cacb754698238549c3b6a72, .done 3 0x3982a765cb4347a8965c2bc627ba54398, .done 2 0xa3c2854b6976c837925a4b, .done 2 0x4ba659c7283596c8ab7234, .done 2 0x92375bca8643a8297b54c6, .done 2 0x3756ac2b8945236ba8c794, .done 2 0x6ab4359782cbc584297a63, .done 1 0x98bc7a54632, .done 2 0x2957a836bc4a5726b98c43, .done 2 0xb926347c5a8ab42835976c, .done 1 0x925736ba8c4, .done 1 0x2675b983a4c, .done 1 0xab843c92567, .done 1 0x869ac7b4532, .done 1 0xbc24357869a, .done 1 0xbc597a38462, .done 1 0x8439b7ac526, .done 1 0x3249cb5678a, .done 1 0x8a23c47956b, .done 1 0x3985c7642ab, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 656], .node 0x8008008008008008000000000000000 [.done 3 0x9a48cb7235638ab94657c29436acb2875, .done 2 0x49a52b8c6373b5846a729c, .done 2 0xba8427659c34bc9376a528, .done 2 0x6293ab5c874427b869a35c, .done 3 0xa82c537469bb25987a634c423a59bc876, .done 2 0xa348b92756c72b93a4c685, .done 2 0x45b738a9c6256839ac4b27, .done 2 0x853924b67ac6c538974a2b, .done 1 0x26ac958473b, .done 1 0x83b49256ac7, .done 1 0x27468a5bc39, .done 1 0x567a2cb9483, .done 1 0x972c6b84a53, .done 1 0xa7356c89b42, .done 1 0x398b64a752c, .done 1 0xbc4385967a2, .done 1 0x9863b257c4a, .done 1 0x3b9427ca856, .done 1 0xc295368a47b, .done 1 0xc4523697b8a, .done 1 0x5bc7a682493, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 672], .node 0x8008008008008008008000000000000000 [.done 2 0x8359a672b4cc35849b267a, .done 3 0x953a7c482b67834b2c65a9948c53b62a7, .done 3 0xca63842b7953a6298cb5742c597a4836b, .done 2 0x83925b6c74ab7583294ac6, .done 2 0x527c98ab6347259b836a4c, .done 2 0xca75986234b57cb2439a68, .done 2 0xa829c56b734b98a42673c5, .done 1 0x2956c7a43b8, .done 1 0x9c35b62478a, .done 1 0x384b59627ca, .done 1 0x45bc27893a6, .done 2 0x786c34a5b292754bc369a8, .done 1 0x8467352a9cb, .done 1 0x39b4678a2c5, .done 1 0xc76a39482b5, .done 1 0x2758b4a96c3, .done 1 0x784b5a6293c, .done 1 0x45c38a6b279, .done 1 0xc3b284675a9, .done 1 0x7986325bc4a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 704], .node 0x8008008008008008008008000000000000000 [.done 2 0x5248367a9bc428a379b56c, .done 3 0x25379b8ca46379b28a5c64384cb7562a9, .done 2 0xa4c3b659287245a9b83c67, .done 2 0x478b3c2a65942c3a58796b, .done 3 0x9b6843275aca7953bc2864893a2bc6574, .done 2 0x986cb7a5432b248a736c59, .done 2 0x5a2983cb647635a7829c4b, .done 1 0x5c938a4627b, .done 1 0x456c983b27a, .done 1 0x2794ca5836b, .done 1 0x65c7b82a439, .done 1 0x69ac8b74235, .done 1 0x9c7864a235b, .done 1 0x38956ca274b, .done 1 0x8362a4b759c, .done 1 0x632c79548ab, .done 1 0x35486a27cb9, .done 1 0x28a39c64b75, .done 1 0xb5c348726a9, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p3 : ∀ c ∈ keys t3, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t4 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 140, 770], .node 0x8008008008008008008008008 [.done 2 0x67243ca9b583587462cb9a, .done 2 0x3846ab7592cb4782c365a9, .done 1 0xc628a9b3745, .done 2 0x4659cba723857cb94a8326, .done 1 0x57b6a8c9243, .done 1 0x38bc2a94675, .done 1 0x49a6b8c3275, .done 1 0xb9276a34c85, .done 1 0x5923b478ca6, .done 1 0x28b6934ac57, .done 1 0x2936bac4857, .done 1 0x2ac43b85679, .done 1 0x5b68c9347a2, .done 1 0x6295374bac8, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 772], .node 0x8240000007a1000000000000000000008008008008008008008008008008 [.done 2 0x34c856b27a996a3b27485c, .done 1 0x34572c86ab9, .done 2 0xb64897c352ab93876a42c5, .done 2 0xa83b529c74624678cb93a5, .done 1 0x75429c8b6a3, .done 1 0x89536cba247, .done 1 0xa23c864b957, .done 1 0x6c3982b4a57, .done 1 0x49c6582a73b, .done 1 0x75acb248963, .done 1 0x3a7c849b265, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 776], .node 0x7a1000000000000000008008008008008008008008008008008 [.done 2 0x76542abc3892ab573849c6, .done 2 0x89652b7ca3492784ac5b63, .done 2 0x7a5689b24c358a9427c6b3, .done 1 0x3b287a54c69, .done 1 0x379a8b542c6, .done 1 0x48c6a57b932, .done 1 0x369748ca2b5, .done 1 0x78a96bc5423, .done 1 0xc9678435ba2, .done 1 0x9b45a8236c7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 784], .node 0x7a1000000000000008008008008008008008008008008008008 [.done 2 0x6b495ac3728362c97a54b8, .done 2 0x2359c86ab748a63c57924b, .done 1 0x68c5ba94372, .done 1 0x4b6923578ca, .done 1 0x394ba672c85, .done 1 0x8b294c53a76, .done 1 0x269b38c5a47, .done 1 0x5b7a3c68924, .done 1 0x592a6b4c738, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 800], .node 0x7a1000000000008008008008008008008008008008008008008 [.done 1 0xab67854c239, .done 1 0x2a948b36c75, .done 1 0xa85b63c7492, .done 1 0x329584a67cb, .done 1 0xba97246358c, .done 1 0x82769b5ac34, .done 1 0x23798ac45b6, .done 1 0x6c5a8b47329, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 832], .node 0x8008008008008008008008008008008008008008 [.done 1 0xc5842b967a3, .done 1 0x784a93c652b, .done 1 0x6c79b82a543, .done 1 0x3578462ab9c, .done 1 0xb75834ac926, .done 1 0x68a4bc23957, .done 1 0x8b9524376ca, .done 1 0x45c63a2b978, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2120], .node 0x8008008008000000000000000000000622 [.done 1 0x5c249ab8637, .done 1 0x2963ba7c485, .done 1 0x472cb5a6389, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2128], .node 0x8008008008000000671000665000661 [.done 1 0x67c3259b84a, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2208], .node 0x8008008008000000000000000000680 [.done 1 0x7b568239c4a, .done 1 0x7ac365829b4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2240], .node 0x8008008008000000000000000000682 [.done 1 0xba32c895476, .done 1 0x6ab39c52748, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2312], .node 0x80080080086a0000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2320], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2336], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2368], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p4 : ∀ c ∈ keys t4, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t5 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 140, 2568], .node 0x0 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2576], .node 0x8 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2592], .node 0x8008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2624], .node 0x8008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 52, 140, 2688], .node 0x8008008008 [.done 0 0x0]),
(1, [42, 52, 194, 324], .node 0x80080080080080080e20e20e20003050000e23050e20e20000003051e00080080080080080080080080080080080080e23050e20e20e20000000e2305000010010 [.done 2 0x29b7ac834656348c59a72b, .done 3 0x976ca32584b467a9385c2b5623acb9748, .done 3 0x85c3b72a946b9782c43a565934b286c7a, .done 1 0x9ab52c74638, .done 1 0x7254ba3968c, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 328], .node 0x8008008008008008000000000000000000000000242000000000008008008008008008008008008008008008000000000000000000000000000000010010 [.done 3 0x68529ba43c7c983a6b2745324987a5cb6, .done 2 0x5a726b438c929a764b53c8, .done 3 0x968b7324c5a2a95368b7c4287ab346c59, .done 2 0x4b28c359a76a83492675cb, .done 2 0x2c35497a86b6284b597ca3, .done 3 0x3647258cab926c73b9584a3a842c69b57, .done 2 0x958a6cb4327482cb653a79, .done 2 0xb7a6495c328bc58a634972, .done 2 0x78a3c49652b438a9b6275c, .done 2 0x2bc7649853a324ba98657c, .done 1 0xc7632ba9458, .done 1 0x9b68374a2c5, .done 1 0xc942a73856b, .done 1 0x7c86b23945a, .done 1 0x36a7b954c28, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 336], .node 0x80080080080080080000000000000000000000002420000001e0008008008008008008008008008008008008000000000000000000000000000000010010 [.done 3 0x589426ac73b7c59b3648a246a853b279c, .done 3 0xa8253b97c6426ac573894b923654a8bc7, .done 2 0xb56827439cac7594a2368b, .done 3 0x265a97b3c48b597a843c627532649ab8c, .done 3 0x3c856a749b2289a4536cb747892c365ba, .done 3 0x64b98752a3ca2597843b6c3a864bc7592, .done 3 0xc35248b679ab5c6792834a472b965ca38, .done 2 0xba798563c249c437825ab6, .done 2 0x63ca948725b4b95c7a8623, .done 2 0xa2593b7468cbc85a376492, .done 1 0x9bc4265a738, .done 1 0xa9c7b365428, .done 1 0x974c36a85b2, .done 1 0xa3b9467c825, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 580], .node 0x3113113113113110000003113113110000000000002420000003111e0000000311000311000311311311311311311008008000000000000000311000 [.done 3 0x82ac6b973544723b8659ca64c27958b3a, .done 3 0x5394ac8276b435c896b7a25672ab98c34, .done 2 0xa35896b7c42326b7ac5984, .done 3 0x257a9c6b348bc25867a943b3487259c6a, .done 2 0x349b7a58c62429687bca53, .done 3 0x5b8a7c46392347ab658c92ab27698c345, .done 2 0xcb324a59786327a98b65c4, .done 1 0x8c9537a42b6, .done 2 0xb6895a2c437259ca783b46, .done 2 0x5268bca7943586ac29734b, .done 1 0xac8329b4567, .done 1 0x486a7c5b329, .done 1 0x268ab3749c5, .done 1 0x4ab875926c3, .done 1 0x8c97ab45263, .done 1 0x963ba82c574, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 584], .node 0x242000000000000000000000000000000000000000000008008008000000000000000000000 [.done 3 0xb8562c379a49745b8a632c5c7a689234b, .done 3 0xcb7a695824369a524b8c73b73654c92a8, .done 2 0x42c7a8963b52a8b4c75396, .done 2 0x724a36bc59823895b7ac46, .done 2 0x56723ab4c98c29b658a734, .done 2 0x85c63279b4a39527b48c6a, .done 2 0x294a83b6c75285c4ab7369, .done 2 0xa68594b723cb76c48a5239, .done 2 0x7a8b54329c65632b8a7c49, .done 2 0x328c57ba946b7a2694c853, .done 2 0x96b84a35c723c758b46a92, .done 2 0x9b3678452ac9724a563cb8, .done 1 0x57ac86b4293, .done 2 0x478c3b59a268b245c97a63, .done 1 0xc7345b89a26, .done 1 0x8bc97a24536, .done 1 0x86327abc495, .done 1 0x7c26983a45b, .done 1 0x376ba984c52, .done 1 0x42b98576a3c, .done 1 0x36c59b248a7, .done 1 0x8a5b632c479, .done 1 0x2863b457a9c, .done 1 0xa3976cb5428, .done 1 0x362cb8479a5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 592], .node 0x2420000001e0000000000000000000000000000000008008008008000000000000000000000 [.done 2 0x76a48bc2539c4962387a5b, .done 2 0x78c532ab6943c987ab6425, .done 2 0xca3b7469285b26a845937c, .done 2 0x7268b59c4a34b89a7c5326, .done 3 0x32845ba976ca476358b2c98437b2956ac, .done 3 0x76832b9a5c44365ab8279c7a95c6284b3, .done 2 0xc6ba9473528829a6c7b453, .done 2 0x3c9624a8b75438a59c6b72, .done 2 0x87b6945a32cb4ca9827365, .done 2 0x45cab7289636237ba9548c, .done 2 0x2a4b8c395769b8432a765c, .done 1 0x29847ca36b5, .done 2 0x2476859a3cb8427cb36a95, .done 1 0xc6793a584b2, .done 1 0xab7c8264953, .done 1 0x26793c485ab, .done 1 0x6ba25c84793, .done 1 0xb96c38752a4, .done 1 0x49276bc583a, .done 1 0xb25a36879c4, .done 1 0x24b63875c9a, .done 1 0x9625a4b378c, .done 1 0x46c2b5987a3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p5 : ∀ c ∈ keys t5, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t6 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 194, 644], .node 0x2420000000001e0000000000000000000000000000008008008008008000000000000166 [.done 3 0x369ca48725b6839274c5baa9c2764b538, .done 3 0x24587ba93c672b546a9c83b689754c23a, .done 2 0x73846a9b5c2a324b87569c, .done 3 0xc274a59368bb3946c578a25ca6428379b, .done 2 0xb2957a6348ca954832c6b7, .done 2 0xc7b4962358a8462357acb9, .done 2 0x3749bc26a5839a78426c5b, .done 2 0x498b653a2c782b36a457c9, .done 2 0x59387a6b2c43459c8b62a7, .done 2 0x245b78c369a9b674a5832c, .done 1 0x9cb2785346a, .done 2 0x7534ac2b96848a67c3952b, .done 2 0x27a5c63894b439b65a728c, .done 1 0xa8635924cb7, .done 1 0x8b96ac35472, .done 1 0x3c5926ba847, .done 1 0xc2764985ab3, .done 1 0x9b76c528a43, .done 1 0x7ac53b86294, .done 1 0x9a63847cb25, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 648], .node 0x2420000001e0000000000000000000000000008008008008008008000000000000000 [.done 3 0x8c23a5749b68627394ac5b357a4bc2689, .done 3 0xc87b549a62332a7cb8945675ac683249b, .done 3 0x329bca46587a4c9625b387236a985b7c4, .done 2 0x7c5b923864a97a5c324b86, .done 2 0xa82b3675c946b24357ca98, .done 2 0x3ca457b268926ac87593b4, .done 2 0xa435c7869b24589a723c6b, .done 2 0x96b5843c27aa942c76538b, .done 2 0x87cba25634976cb238945a, .done 1 0xc98a7243b65, .done 1 0x32ba4789c65, .done 1 0xca2b9834657, .done 1 0xa3b427c6985, .done 1 0x295a63c7b48, .done 1 0xba94637c582, .done 1 0x9736a2cb845, .done 1 0x485972a3c6b, .done 1 0xc9746b253a8, .done 1 0x68c29b73a45, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 656], .node 0x2420000001e0000000000000000000000008008008008008008008000000000000000 [.done 2 0x56c842a79b3294a7cb3865, .done 2 0xcb59a8743266b35a9c7428, .done 2 0x2b8694537ca938cb42675a, .done 2 0xb5296873ac489b5c4a6327, .done 3 0xba8596724c3297c4ab638543982a765bc, .done 2 0xcb3597628a4ca26385b794, .done 2 0x348b26c57a9a5bc9327846, .done 1 0x9b2856a347c, .done 1 0x2784b9a53c6, .done 1 0x2b639578c4a, .done 1 0x39b46a257c8, .done 1 0xcb637a52849, .done 1 0x297c5346ba8, .done 1 0x7a82965c43b, .done 1 0x8a37c4562b9, .done 1 0xa8692534cb7, .done 1 0x63978b254ca, .done 1 0x84b279a56c3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 672], .node 0x2620000000000000000001e0000000000000000000008008008008008008008008000000000000000 [.done 2 0x47b635c298a468a5b9273c, .done 3 0x359b87ca624497ab826c35754a298b36c, .done 3 0xc35b7a24698746c3592a8b289c67a45b3, .done 2 0x65ca847392b548b9a6c732, .done 2 0x6a2b489357ca2594763cb8, .done 2 0x6b2c359748a3c7a928b456, .done 2 0x5c9374a268bc7924ba5386, .done 1 0x9bc4a835726, .done 1 0x5a8746b293c, .done 1 0x68253bc47a9, .done 1 0xa6538cb2479, .done 1 0xa86c43295b7, .done 1 0xc967b82a354, .done 1 0x74ac8359b62, .done 1 0x78593b2a46c, .done 1 0x68b3597ca24, .done 1 0x67a529c84b3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 770], .node 0x2e60000000000002620000000002420000000001e0000000000000000008008008008008008008008008 [.done 2 0x748c26ab93542b965a783c, .done 1 0x79c684235ab, .done 1 0x5a98467c23b, .done 2 0xc69845b23a7489cb5326a7, .done 1 0x375c96ab824, .done 1 0x847956ac2b3, .done 1 0x2ab36984c75, .done 1 0x93cb5278a46, .done 1 0x4b32c6598a7, .done 1 0x27a983b54c6, .done 1 0xc9a5687432b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 772], .node 0x2420000000001e0000000000000008008008008008008008008008008 [.done 2 0x986b2ac7354287a9c345b6, .done 2 0x8ba7c5249364725cb3689a, .done 2 0xb748c92365a4987b3c625a, .done 2 0xb826547a3c9873b46ac592, .done 1 0xba87243569c, .done 1 0x39862bc475a, .done 1 0x86b32ac5749, .done 1 0x8427a6b5c39, .done 1 0x58b7a694c32, .done 1 0xc695b47a283, .done 1 0xb723c86a954, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p6 : ∀ c ∈ keys t6, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t7 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 194, 776], .node 0x2620000002420000000001e0000000000008008008008008008008008008008008 [.done 1 0x793524a6bc8, .done 1 0x57389b42ac6, .done 1 0xac7b5693842, .done 1 0x426ca95b783, .done 1 0x7b896245a3c, .done 1 0x82c37a9564b, .done 1 0x263b47ac859, .done 1 0xb7634ac9258, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 784], .node 0x2420000000001e0000000008008008008008008008008008008008008 [.done 1 0x396c58b724a, .done 1 0xca62b374985, .done 1 0x52986c47a3b, .done 1 0x6ca42795b38, .done 1 0x74cb2a59836, .done 1 0x437892cba65, .done 1 0xab57c346829, .done 1 0xb298c7453a6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 800], .node 0x2620000002420000000001e0000008008008008008008008008008008008008008 [.done 1 0x683a4259bc7, .done 1 0x739ca86b452, .done 1 0x589473ca62b, .done 1 0xa324b957c86, .done 1 0xb8965c27a43, .done 1 0x59b34c276a8, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 832], .node 0x2420000000001e0008008008008008008008008008008008008008008 [.done 1 0x79ca5382b64, .done 1 0x9683ba4257c, .done 1 0xba84275936c, .done 1 0xcb48639572a, .done 1 0x82b5967c3a4, .done 1 0xa4b52876c93, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2128], .node 0x8008008008000000671000665000242000 [.done 1 0xa425983bc76, .done 1 0xb74c3562a89, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2184], .node 0x8008008008000000000000262000000 [.done 1 0x59b82c4a763, .done 1 0x53b689a4c27, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2192], .node 0x8008008008000000000000262000000 [.done 1 0x8296b735ac4, .done 1 0x4a68c52937b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2312], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2320], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2336], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2568], .node 0x0 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2576], .node 0x8 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2592], .node 0x8008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2624], .node 0x8008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 52, 194, 2688], .node 0x8008008008 [.done 0 0x0]),
(1, [42, 52, 200, 336], .node 0x8008008008008008305000000000305000305305000000008008008008008008008008008008008008305305305305000000000000010010010010 [.done 3 0x2bc47a598364365a9b7c82837a456b29c, .done 3 0xa73c85b946269ca8357b42238a7b946c5, .done 2 0x3c8b29a7546b72468a935c, .done 2 0xba82679c345a25968b437c, .done 1 0x4c2b5a97638, .done 1 0x685b249c3a7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 592], .node 0x311311311311311000000311311000000000000000000000000311000311000311311311311008008008008000000000000000311000 [.done 3 0x6c842a7b359b2897ac456338549a7b26c, .done 3 0xc247936a8b5734a98c2b6598647a52bc3, .done 3 0x4657ba829c35a4389c726b69b38257ca4, .done 2 0x8a23c79465ba82c34569b7, .done 2 0x853acb762949b4527683ca, .done 2 0xb84c6a3579263c27ba9548, .done 1 0x4769b8c325a, .done 1 0x7a4983bc265, .done 1 0x2769c854a3b, .done 1 0x458a3c9276b, .done 1 0x7c486b29a35, .done 1 0xb4a938276c5, .done 1 0x857246ba3c9, .done 1 0x745396ca28b, .done 1 0x8b76a53c294, .done 1 0x7ac928356b4, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p7 : ∀ c ∈ keys t7, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t8 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 200, 642], .node 0x8008008008008000000000000000 [.done 3 0x72945bc68a33a857924cb66897c435a2b, .done 3 0x24ca79b3865634c7592a8b428a9b5673c, .done 3 0x685b42a9c736c2a47983b57a3c5284b96, .done 2 0x5b82c36749aba38c927546, .done 2 0x45ba2678c93569a8bc7324, .done 2 0xab35c276489a9258476c3b, .done 2 0x43b8976c2a5c78b96532a4, .done 2 0x6b28457c93a27c8635a94b, .done 1 0x3784b5a9c26, .done 1 0x3c549b628a7, .done 1 0x5328b9a746c, .done 1 0x435289ca7b6, .done 1 0x8623a7bc495, .done 1 0x632a4c7589b, .done 1 0x3b28a7c4596, .done 1 0xb87a95c3462, .done 1 0xc56382b947a, .done 1 0x3c495b7a826, .done 1 0xa5b37c68429, .done 1 0xb496352c8a7, .done 1 0x5679843b2ac, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 644], .node 0x8008008008008008000000000000000 [.done 3 0x7683bc4952aa27956bc84342587bc69a3, .done 3 0x963485c27ba247a83c6b9526397b84c5a, .done 3 0x37859bac624c68972a4b35c34627ba985, .done 2 0x72a54b68c93b5ac3869472, .done 2 0x7ac5398b26442c358ab967, .done 2 0x953b47ac2866b947c32a58, .done 2 0x96c372a584b6597a42c3b8, .done 2 0x5b3794a268c745b3c9826a, .done 2 0xa9b5c68237494365cb82a7, .done 1 0x56729483acb, .done 1 0x9ac367285b4, .done 2 0x43c87b5269a7ab492658c3, .done 1 0xb39c864a275, .done 1 0x736c2b598a4, .done 1 0xbc89627354a, .done 1 0xc73b52984a6, .done 1 0x542869ac3b7, .done 1 0x54b3c6928a7, .done 1 0xa3c597b6842, .done 1 0x267a3b894c5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 656], .node 0x8008008008008008008000000000000000 [.done 2 0x25b647a8c9398b73645ac2, .done 3 0xb6a74c859232976bca34585936ba28c74, .done 2 0x63547ab98c274629a5bc83, .done 2 0xc6b4297a85367c3b4a9258, .done 2 0xa29c54786b365384c2b9a7, .done 2 0x2794c8ab365452b86ac379, .done 1 0x62cb3a75894, .done 1 0xab92875634c, .done 1 0x857b3ac9264, .done 1 0x472b3859ac6, .done 1 0x7ab263845c9, .done 1 0x836ca59247b, .done 1 0xa3759824b6c, .done 1 0x5c243879b6a, .done 1 0x736b4ca8925, .done 1 0x54a87269cb3, .done 1 0xa27cb849653, .done 1 0x74b83259ac6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 672], .node 0x7e3000000000000000000008008008008008008008008000000000000000 [.done 3 0x2465ab978c3c3ab846795263ab72895c4, .done 2 0xb7ca356928432475ab698c, .done 3 0x79b3c25684abc9468725a39645b382c7a, .done 2 0x839a5c6b724983abc42567, .done 2 0xa8b534269c7297ca53648b, .done 1 0xb327c548a96, .done 1 0x379c45b8a26, .done 1 0x3862a4b57c9, .done 1 0x92c536a748b, .done 1 0x69ac7b24385, .done 1 0x579bac64238, .done 1 0x65c937b824a, .done 1 0x8254ba37c69, .done 1 0x452b6c7398a, .done 1 0x7a36c98b524, .done 1 0xab74236c598, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 770], .node 0x8008008008008008008008008 [.done 1 0x5a67b9284c3, .done 1 0x49a32b6587c, .done 1 0x28cb54a9637, .done 1 0x76cba428539, .done 2 0x257b83c469aa678934cb25, .done 1 0x2b6a387459c, .done 1 0xa8c5647b239, .done 1 0x4ca796b8352, .done 1 0xc7324ab5896, .done 1 0x273a9864cb5, .done 1 0x5a4987623cb, .done 1 0x2b4357c968a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p8 : ∀ c ∈ keys t8, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t9 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 200, 772], .node 0x8008008008008008008008008008 [.done 1 0xa9c572b3468, .done 1 0xca9584b7263, .done 1 0x625487acb39, .done 1 0xb576829ca34, .done 1 0x84259b73c6a, .done 1 0x273598bc6a4, .done 1 0x784a93256cb, .done 1 0x76958c3ba42, .done 1 0x7b98a42653c, .done 1 0x2ba79845c63, .done 1 0x7c54293a86b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 776], .node 0x8008008008008008008008008008008 [.done 1 0x9324bc5a768, .done 1 0xb2956843a7c, .done 1 0x2a7538c4b96, .done 1 0x32c6ab74589, .done 1 0xb483c675a92, .done 1 0xa973cb62845, .done 1 0x95b324c8a67, .done 1 0xc49b275836a, .done 1 0xc796b54a238, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 784], .node 0x8008008008008008008008008008008008 [.done 1 0x5b62c398a74, .done 1 0x9a5364b872c, .done 1 0x6729b5a34c8, .done 1 0xac795862b43, .done 1 0x2a956834b7c, .done 1 0x2867c5a34b9, .done 1 0x6493c8b2a57, .done 1 0x9c354a82b76, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 800], .node 0x7e3000008008008008008008008008008008008008008 [.done 1 0x89bc2563a74, .done 1 0x87c25946a3b, .done 1 0xc8a46257b93, .done 1 0x472c8b65a93, .done 1 0x82b56a34c97, .done 1 0xc5b796a2384, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 832], .node 0x7e3008008008008008008008008008008008008008008 [.done 1 0x9b76a34c825, .done 1 0x78265bc9a43, .done 1 0x78a3c5692b4, .done 1 0x8b46c753a29, .done 1 0x268459ac3b7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2192], .node 0x8008008008000000000000000000000 [.done 1 0x3285c9a647b, .done 1 0x5c9b34867a2, .done 1 0x75b3a92c864, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2208], .node 0x8008008008000000000000000000000 [.done 1 0x23a67c9b845, .done 1 0xc79258463ba, .done 1 0x68a532c4b79, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2312], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2320], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2336], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2368], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2568], .node 0x0 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2576], .node 0x8 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2592], .node 0x8008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2624], .node 0x8008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 52, 200, 2688], .node 0x8008008008 [.done 0 0x0]),
(1, [42, 52, 642, 772], .node 0x100100000100100100000000100100305305305100000000000000305000100100100100100100100100100100008008008008008008 [.done 1 0x7c648359b2a, .done 1 0x384c256a7b9, .done 1 0x7c5b624839a, .done 1 0x57342b96ca8, .done 1 0xa2367b9854c, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p9 : ∀ c ∈ keys t9, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t10 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 642, 776], .node 0x290000000000000000000000000000000000000000000000000000000000000000000000000000010008008008008008008 [.done 2 0x8ab6723c95428c734a6b59, .done 2 0x862357a9b4c87a24635bc9, .done 2 0x46b372589ac368c279ba45, .done 2 0x529a3c4b7685cb78496a23, .done 2 0x83b5a647c2978a523cb946, .done 2 0x945acb86273ca8569342b7, .done 1 0x38b5a694c27, .done 1 0x7854acb9362, .done 1 0x5972bc6843a, .done 1 0x35c79ba6284, .done 1 0xa37b5c48926, .done 1 0x28c65b3a497, .done 1 0xa2b5483679c, .done 1 0x2b58ca39647, .done 1 0x89ca357246b, .done 1 0x378249bac56, .done 1 0x2b57c438a69, .done 1 0xa853924b6c7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 784], .node 0x29000000000000000000000000000000000000000000000000000000000031d000000000000010010008008008008008008 [.done 2 0xca247389b565ac6b738294, .done 2 0x7a2b64c93853784926bc5a, .done 2 0x574ba329c86a24b93768c5, .done 2 0x46583279cbac2b76348a95, .done 2 0xba8254c9763a8526c37b94, .done 1 0x287b6ca3495, .done 1 0x5c68b4a7923, .done 1 0x48a69c327b5, .done 1 0x439acb26578, .done 1 0xb38642a9c57, .done 1 0x57326acb498, .done 1 0x83c679425ab, .done 1 0x76bc28a5349, .done 1 0xb8754a923c6, .done 1 0xa795cb32486, .done 1 0xb8c5a469372, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 800], .node 0x2900000000000000000000000000000000000000000000001e0000000000000000000000010010010008008008008008008 [.done 2 0xa5bc27439688692c437b5a, .done 2 0x3985c276ba49ba7c362485, .done 2 0x78593bc26a465abc829347, .done 2 0x7ab4c59286348cb2a63579, .done 1 0x5c7946238ab, .done 2 0x974cba32568786354c92ab, .done 1 0x8a3259c6b74, .done 1 0x4bc38a29765, .done 1 0x6347ac8b925, .done 1 0xc8249ba5376, .done 1 0x237cba69548, .done 1 0x3475cab6289, .done 1 0xc86a423597b, .done 1 0x34a6592c7b8, .done 1 0x76b4923c58a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 832], .node 0x2920000000000000000000000000000000000000000000001e0000000000000000000010010010010008008008008008008 [.done 2 0x82a946cb75373628a9b4c5, .done 1 0xc9748b3526a, .done 2 0x398c6b75a4237bc6524a98, .done 1 0xac3b9427856, .done 1 0x7a96bc28354, .done 1 0x385b4ac2679, .done 1 0xc53897ba624, .done 1 0xa6c4b279358, .done 1 0x39785cab426, .done 1 0xb26857a3c49, .done 1 0x6a5b78c2349, .done 1 0x63ba94857c2, .done 1 0x26ba9c85347, .done 1 0x492ca58b673, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 1282], .node 0xc00c00c00c00c28001001001001000c00c00c00c000000000000000000 [.done 1 0x538b7c26a49, .done 1 0xc3a6987b524, .done 1 0x9b42586c3a7, .done 1 0x64bca387592, .done 1 0x48bc295a376, .done 1 0xa2b8c639574]),
(1, [42, 52, 642, 1284], .node 0x1001001001001000001001001001030d30d30d30d00000000000030d000 [.done 1 0x6375a2c498b, .done 1 0x243ab5968c7, .done 1 0xa76b239458c, .done 1 0x295c674ba38, .done 1 0xa367cb84295, .done 0 0x0]),
(1, [42, 52, 642, 1288], .node 0x10010010010280010010010010000000000000000000000000000 [.done 1 0x568a974b23c, .done 1 0x725a934b68c, .done 1 0x9ca425783b6, .done 1 0xbc73845a629, .done 1 0xba892463c57, .done 1 0xc5483796ba2, .done 1 0x98c5264b7a3, .done 1 0xab23967c458, .done 1 0xc654ba72893]),
(1, [42, 52, 642, 1296], .node 0x10010010010280010010010010000000000000000000000000000 [.done 1 0xc362847a9b5, .done 1 0xc7964b2853a, .done 1 0x835a6b49c72, .done 1 0x329b8657ca4, .done 1 0xbc2693758a4, .done 1 0x7865394acb2, .done 1 0xc9357648b2a, .done 1 0xb29563ca874, .done 1 0xb73a842c659]),
(1, [42, 52, 642, 1312], .node 0x100100100102800100100100100000000000000000000000001e0 [.done 1 0x9568c4372ba, .done 1 0xb6358ca4297, .done 1 0x4cb5237968a, .done 1 0x6c59ba48723, .done 1 0xa28c396b754, .done 1 0x5c2897b63a4, .done 1 0x68a42bc9753, .done 1 0xc952b376a84]),
(1, [42, 52, 642, 1344], .node 0x100100100102800100100100100000000000000000000000001e0 [.done 1 0xa347b86c952, .done 1 0x2c365b479a8, .done 1 0x4a732b96c58, .done 1 0x23ca478b965, .done 1 0x2c869745a3b, .done 1 0x3a984625c7b, .done 1 0xb236798a45c, .done 1 0x6c5a847239b]),
(1, [42, 52, 642, 2128], .node 0x10010010280010010661661661661 [.done 0 0x0]),
(1, [42, 52, 642, 2184], .node 0x280000000000000000000 [.done 1 0x4396cb2a875, .done 1 0xb29c587463a, .done 1 0x5b2768c4a93, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p10 : ∀ c ∈ keys t10, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t11 : List (Nat × List Nat × Tree) := [
(1, [42, 52, 642, 2192], .node 0x280000000010000000000 [.done 1 0xc378524a6b9, .done 1 0x6b245938a7c, .done 1 0x568934ab72c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 2208], .node 0x280000010010000000000 [.done 1 0x4327b6a589c, .done 1 0x4986a25b3c7, .done 1 0x46235a89bc7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 2240], .node 0x280010010010000000000 [.done 1 0x47a592c36b8, .done 1 0x475a83c926b, .done 1 0x2956c7a834b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 2312], .node 0x290000000000010010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 2320], .node 0x290000000010010010010 [.done 0 0x0, .done 0 0x0]),
(1, [42, 52, 642, 2336], .node 0x290000010010010010010 [.done 0 0x0]),
(1, [42, 52, 648, 784], .node 0x30500000000030500000000030530530500000000030500030530530500c00c000000000008008008008008008008008 [.done 2 0xb9c43a8572683ab9275c46, .done 2 0x47c3b68a9252734bc89a56, .done 1 0x49687ab3c25, .done 1 0x35279c64b8a, .done 1 0xc37856ba942, .done 1 0x753b298a6c4, .done 1 0x97b5a84632c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 800], .node 0xc00c000000010008008008008008008008008 [.done 1 0x72a984c6b53, .done 1 0x7842539cba6, .done 1 0xab5924786c3, .done 1 0x9684b7c253a, .done 1 0x97c832a564b, .done 1 0x74b82c5963a, .done 1 0x4b2c659738a, .done 1 0x895c7a436b2, .done 1 0x67b4532ca89, .done 1 0x53a9b2468c7, .done 1 0x82a9b4675c3, .done 1 0x439b856a27c, .done 1 0x78b46325a9c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 832], .node 0x4e600000000000c00c000010010008008008008008008008008 [.done 2 0x7935bc4268aa9287b634c5, .done 1 0x5792a4638cb, .done 1 0x439c72a5b86, .done 1 0x2a386b75c49, .done 1 0x83972cab465, .done 1 0xa478bc26935, .done 1 0x4357abc8962, .done 1 0x32b79a84c65, .done 1 0xac68b527943, .done 1 0x582abc94376, .done 1 0xc9246ab3857, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 1288], .node 0xc00c00c00c00001001001000c00c00c000000000000000 [.done 1 0xca23b497856, .done 1 0x524b7c963a8, .done 1 0x6b27a9c8453, .done 1 0xc829a37b456, .done 1 0xba43c578926, .done 0 0x0]),
(1, [42, 52, 648, 1296], .node 0x1001001001000001001001030d30d30d00000000030d000 [.done 1 0x8b247c369a5, .done 1 0xc63a2b89745, .done 1 0x93462cb8a57, .done 1 0xb249ca37865, .done 0 0x0]),
(1, [42, 52, 648, 1312], .node 0x10010010010000010010010000000000000000000000000 [.done 1 0x49c687532ba, .done 1 0xb397ca56824, .done 1 0xca6482593b7, .done 1 0xab29476358c, .done 1 0x7269ba83c54, .done 1 0xa76582c394b, .done 1 0x3278596ca4b, .done 1 0x87cba629345, .done 0 0x0]),
(1, [42, 52, 648, 1344], .node 0x100100100100000100100100000000000000000000004ee [.done 1 0x754836bc92a, .done 1 0x9b682a45c73, .done 1 0x25ab79483c6, .done 1 0x698c37b4a25, .done 1 0x5a23bc64879, .done 1 0xb5c376428a9, .done 1 0x4ba639752c8, .done 0 0x0]),
(1, [42, 52, 648, 2192], .node 0x0 [.done 1 0x76894c325ba, .done 1 0x43bc57629a8, .done 1 0x6b795c8432a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2208], .node 0x10000000000 [.done 1 0x4895b362ac7, .done 1 0xc7a59362b84, .done 1 0x9ca43867b52, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2240], .node 0x10010000000000 [.done 1 0xb9c7a846523, .done 1 0xb54ac862739, .done 1 0x4b639782ac5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2312], .node 0x10010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2320], .node 0x10010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2336], .node 0x10010010010 [.done 0 0x0, .done 0 0x0]),
(1, [42, 52, 648, 2368], .node 0x10010010010010 [.done 0 0x0]),
(1, [42, 52, 648, 2816], .node 0x10010010010 [.done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p11 : ∀ c ∈ keys t11, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t12 : List (Nat × List Nat × Tree) := [
(2, [42, 52, 672], .node 0x100100100100100000100100100000003010000003010003011e000000000c00c00c00c010008008008008008008008008008008000004004004004 [.node 0x3010003010000003010000003010003011e000000c00c00c00c000008008008008008008008008008008 [.done 2 0x6c3845b7a92673482c5ba9, .done 1 0x83956ba47c2, .done 1 0x745c2b968a3, .done 1 0xca8b9542637, .done 1 0x8a7b23954c6, .done 1 0x9c435b86a72, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0xc00c00c00c00001001001000c00c00c0003010003011e0 [.done 1 0x56c8ba23479, .done 1 0x38a4b976c52, .done 0 0x0], .node 0x100100100100000100100100003010000003010003011e0 [.done 1 0xa8b7436c925, .done 1 0x54793ba86c2, .done 1 0xb839a47526c, .done 1 0xa3845b76c92, .done 0 0x0], .node 0x0 [.done 1 0x972c5634a8b, .done 1 0x976b28c53a4, .done 1 0x3972a5b68c4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x301000000010010000301000 [.done 1 0xa25876bc493, .done 1 0x8cb6927354a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010010010010 [.done 0 0x0, .done 0 0x0], .node 0x10010010010010 [.done 0 0x0], .node 0x10010010010 [.done 0 0x0], .node 0x0 []]),
(2, [42, 52, 704], .node 0x100100100100100000100100100000003010000003010003011e000000c00c00c00c00c008008008008008008008008008008008004004004004004 [.node 0xc00c00c00c00001001001000c00c00c0003010003011e0 [.done 1 0x263a4bc7985, .done 1 0xbc3895a2467, .done 0 0x0], .node 0x0 [.done 1 0x6ca7538924b, .done 1 0xa462b5c7389, .done 1 0xb53c749a268, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x301000000010010000301000 [.done 1 0x856329b47ca, .done 1 0x23654cb9a87, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010010010 [.done 0 0x0, .done 0 0x0], .node 0x10010010010010010 [.done 0 0x0], .node 0x10010010010 [.done 0 0x0], .node 0x0 []]),
(2, [42, 52, 2184], .node 0x8008008008000000000000000000000 [.node 0x8008000000 [.done 0 0x0, .done 0 0x0], .node 0x8008000000 [.done 0 0x0, .done 0 0x0], .node 0x8008000000 [.done 0 0x0, .done 0 0x0], .node 0x311311 [.done 0 0x0], .node 0x8 [.done 0 0x0, .done 0 0x0], .node 0x8008 [.done 0 0x0], .node 0x8008008 []]),
(2, [42, 52, 2208], .node 0x8008008008000000010010000004004 [.node 0x8008010010 [], .node 0x8008 [.done 0 0x0], .node 0x8008008 []]),
(1, [42, 82, 140, 176], .node 0x8008008008008008000000000000000000000000000620000180008008008008008008008008008008008008000000000000000000000000000000000000000000000000 [.done 3 0xb8593742ca659a3c246b8789b3ac74256, .done 2 0xa798b5c62346b952ca8473, .done 3 0x54b9c3a7862685942ac7b32b95c876a43, .done 3 0x92cb867a543a9483627bc5b9a5347c628, .done 3 0xb32948ac576653a8c2479b8536a94b2c7, .done 3 0xc53b824a796c5362978ba487b423a569c, .done 2 0x9b584736ca24795862c3ba, .done 3 0x86273ba594cb7425c3689ab7629c4835a, .done 3 0x7ba3c458296c8a6b524397c879654b2a3, .done 3 0x9b673c4528a8c59763b4a272b5a34c869, .done 2 0xbc637a89452359b4286ac7, .done 3 0x48bc39a576292bc438a76564583c97ab2, .done 3 0xa5423b896c768cb529a37476ab958342c, .done 3 0xac5798462b3927a43586bc84cb3a76259, .done 2 0x649ba3c75828759b6c324a, .done 2 0x98cba2764534c82a76935b, .done 1 0x6c835b9427a, .done 1 0x5cb39a27846, .done 1 0xbc4859726a3, .done 1 0x4c7b825a693, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 276], .node 0x7008007008007008007320007000007000007007007000000320007180007007007007008008008008007007008008007007007007000000320320007007000000007 [.done 2 0xcb67452839ab278a59c634, .done 3 0xb3a5769284c4b23c57a8963a7bc829564, .done 3 0xa9246c5738b7ca45b3629837bc9a56428, .done 3 0x392b6c57a48689ba472c5348329ca675b, .done 1 0xc63b845297a, .done 1 0xc93427a685b, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 292], .node 0x80080080080080080640000640640000000640640640006c4620064180008008008008008008008008008008008008064064064064000000000000064064000000064 [.done 3 0x4a597326bc853697acb48242a795386cb, .done 3 0x3795ca4b2867b4a9c832564853c2ab769, .done 3 0x428379a56cb583bc964a72328c79ab654, .done 3 0x28a67349bc5b368c25a9477a38c2569b4, .done 3 0x976c328a5b4329b8567a4c2c47895a36b, .done 3 0x96b24587c3a5487c9b6a23ab58427c639, .done 1 0xa3579c2846b, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 304], .node 0x80080080080080080000000000000000001e7184000000620180008008008008008008008008008008008008000000000000000000000000000000000000000067 [.done 3 0xa4876953bc2b3c6a4572893ab78c52946, .done 3 0xb2753a8c649a738c6954b2c37a64b8295, .done 3 0x842b6a57c3976a482b935c964823bca75, .done 3 0x926cb3847a52a96c834b75364cb89275a, .done 2 0x4b2573c96a89a5b34c8726, .done 3 0xc4769538b2aac798562b43873529cb64a, .done 2 0x43a58697bc26578bc2493a, .done 3 0xbc9a6754823472b639a85c3b74852c6a9, .done 3 0xa4639827bc52a594b7c83625387ab49c6, .done 2 0x89ba43c6257894b23ca765, .done 2 0x783c4a29b652379bc65a48, .done 3 0x26ca3b48597c6a53b92748259c6748ba3, .done 3 0xc28473ab965ac54986723ba956c7284b3, .done 1 0x34bca965278, .done 1 0x35b948a26c7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 324], .node 0x80080080080080080670000670670000000670670676c6000620180180008008008008008008008008008008008008067067067067000000000000000000067000 [.done 2 0xb894a6325c778a4952c3b6, .done 3 0xc659a84723bb253897c46acb65a734982, .done 3 0x5ba63c98472283ac65794b65b94873c2a, .done 3 0x92734c6b8a5ac52b397648723ba6985c4, .done 3 0xc7832ab649547a2b9658c3cb9674a5328, .done 2 0x2834b59ca675468b9c37a2, .done 3 0xba9724c68357839c562a4b7a8b3954c26, .done 1 0xb2734c5698a, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p12 : ∀ c ∈ keys t12, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t13 : List (Nat × List Nat × Tree) := [
(1, [42, 82, 140, 328], .node 0x80080080080080080000000000000000001e41870001e0183180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 2 0x467ca89b253328bc49a765, .done 3 0x493c67b58a2b378ac542697958362a4cb, .done 3 0x26a459c83b784b96c57a328a637b9542c, .done 3 0xab639c528479852634bac7749c26a583b, .done 3 0x27cb4698a53bc798a3426567bc58429a3, .done 3 0x4cb795a86236c8497b5a32452983ba67c, .done 3 0x74a93258c6b829476c53ab83b94a6c725, .done 3 0x45ab729c863692478cba35bc24a875369, .done 3 0xab873526c49598a62bc7349b23c85a476, .done 2 0x78536b2ac492ba5c367984, .done 2 0xa724c3695b8b493268a7c5, .done 2 0x9b87243ca56a28b7963c45, .done 1 0x84b7693ca52, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 532], .node 0x13013013013013000000013013013000000000620000000620013180013000013000000000013013013013013013013013000000000000013000000013 [.done 3 0xbc245a78936b432a85c9674c95b628a37, .done 3 0x2b98674ca35b7c56a42893749a6528cb3, .done 3 0x284965a73bc42b6893ac7524c5386ab97, .done 2 0x49a5672b3c8592bc37a846, .done 3 0xc9a428b653754973a62c8b284c5b36a97, .done 3 0x9862c57ba34632c7a45b896359ac847b2, .done 2 0x86a5c2974b3a7683b529c4, .done 2 0xbc97326548a35b4c27689a, .done 2 0x9ba72483c567c9268a543b, .done 2 0x769b82c43a55a42c763b98, .done 1 0xa84b62597c3, .done 1 0xc9874a3b625, .done 1 0x3b4596a7c82, .done 1 0xc4a687b9352, .done 1 0x27a9645b83c, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 548], .node 0x70070070070070000000070070070000000000620000000620070180070070000000000000070070070070070070070008000000000000070000000070 [.done 3 0x462c9753ab882ca36957b4479a6c2835b, .done 2 0x5496c3a78b2273cb4965a8, .done 2 0x27689bc4a53c2879b63a54, .done 2 0x7a359b68c24b2859a4c376, .done 2 0x7893cba6425c294a38756b, .done 3 0x47a8c923b56267ca534b98524ca7b9368, .done 2 0x52ca69847b347a59628c3b, .done 2 0x63785bca94249b37c5a268, .done 2 0x73856ab924c5b9a6c87324, .done 2 0x23987bac54669245abc873, .done 1 0x2b453a6c789, .done 1 0x59b3786c24a, .done 1 0x286cb4953a7, .done 1 0x349c7a5628b, .done 1 0xb6c295a8473, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 560], .node 0x1fb1f819b1980000001f319000000000062000000062018000000000000000000000000000000000007b008008000000000000000000000073 [.done 2 0xc8956324b7a723956ab8c4, .done 3 0x9253bc768a473c569b48a253b8a92647c, .done 2 0x36458acb97295a3bc26487, .done 3 0x6c83a59b47263759bac824bc86a579423, .done 3 0x7639b4258ca67cb3254a98984ab52673c, .done 2 0xa564cb987235698473a2bc, .done 3 0x234765c9a8b82bc74a3965b3897c5a264, .done 2 0x3cb92a4875685473cba296, .done 2 0x685239bc4a77328b94c65a, .done 2 0x247cba58936b6798ca5423, .done 2 0x49ac36827b5342c6ba5789, .done 2 0x8746b235a9c83a92754b6c, .done 2 0x34cb26875a9654c23a8b97, .done 2 0x54ac7b93826b4a3c265798, .done 1 0x2a3c98b7456, .done 1 0x9a765348b2c, .done 1 0x84956ca7b23, .done 1 0x432b8a95c67, .done 1 0x78b9a6352c4, .done 1 0x96b4c57328a, .done 1 0x6257384ac9b, .done 1 0x9732c8a46b5, .done 1 0x69b347528ca, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 580], .node 0x73073073073073000000073073073000000000620000000620180180073073000000000000073073073073073008008008000000000000073000000 [.done 2 0x7932b4ca6855463a97c8b2, .done 3 0x73a62b98c4548a23567c9b8b94c6253a7, .done 2 0x5a3279486cb29a76b345c8, .done 2 0x25b948637cac835b7a2649, .done 3 0x96bca285743c8a3267945b985b3627ca4, .done 2 0x893b427a6c549b7c6238a5, .done 2 0x5647a328bc9296c8a3b475, .done 2 0x3a7285b6c94b9c267384a5, .done 2 0x3a426b78c95a942386b7c5, .done 1 0x8a7b356294c, .done 1 0x7b593286ac4, .done 1 0x352b876ac49, .done 1 0x8427c63b95a, .done 1 0xa2798cb4563, .done 1 0x93c462875ab, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 584], .node 0x1fb1f819b1980000001f01930001e41876200001e0183180000000000000000000000000000000008008008008000000000000000000000 [.done 3 0xb83a25679c44965b3c2a78546b7c9a382, .done 3 0x5cb72a9346846a52378bc9a5c983742b6, .done 2 0x6b4782c539a465b89273ca, .done 3 0x94c6a52b83748a732c65b9387a246b5c9, .done 3 0x5782b9a34c6328975a46cb68bc597a423, .done 3 0x7845ab392c6534a72869bcb28596a74c3, .done 2 0xac82956b7433a74859c6b2, .done 2 0x3b94a68527c5cb23a69748, .done 2 0x9b548c3762a2935bca4768, .done 2 0x5978a6c3b2478b94c5a623, .done 2 0x8b93a5642c7b458ac67932, .done 2 0x92b63ca587473a8b9624c5, .done 1 0x39cb275846a, .done 1 0x3672ba48c95, .done 1 0x38576942cba, .done 1 0x38592b4a6c7, .done 1 0x59b6c78324a, .done 1 0x86a7234bc95, .done 1 0xcb67438a925, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 642], .node 0x280000000000000280000000000000000000000620000000620180180000000000000000000000000000008008008008008000000000000100 [.done 3 0x8a325c6b74989ca726b34529548ba7c63, .done 3 0x65b298c347a9ca756b832423984a6b7c5, .done 3 0x5b7a2c98463963742ab85c53896cba247, .done 3 0x489a5b367c2285ac6b73493287b496a5c, .done 2 0x8b3ca6574924379b58a26c, .done 2 0x5b38ca7926453a9c7268b4, .done 2 0x4582c37ba9676a832b549c, .done 2 0x4a6c258739b43b6c57a892, .done 2 0x24583b6ac97cb7859324a6, .done 2 0x7a3c49b86252859a364c7b, .done 1 0x62c58b7a493, .done 2 0x62b39ca748527495cb863a, .done 1 0xa7245b398c6, .done 1 0x78a3942bc65, .done 1 0x9648abc7235, .done 1 0xb98647325ac, .done 1 0x3b86974a5c2, .done 1 0x3c495a82b67, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p13 : ∀ c ∈ keys t13, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t14 : List (Nat × List Nat × Tree) := [
(1, [42, 82, 140, 656], .node 0x620000000180180000000000000000000000000008008008008008008000000000000000 [.done 2 0xc79b42a385642983c76ab5, .done 2 0xbc8a29374562c853a4796b, .done 3 0x23ca5874b6962c37a4b5986794b5283ca, .done 2 0x62c74ab35989bc634825a7, .done 3 0xb849c6275a3368275bac499248bc3675a, .done 2 0x97cb58236a489362bc47a5, .done 2 0x2b685a749c39c2846a37b5, .done 1 0x92b438ac756, .done 1 0x7a53b269c84, .done 1 0x523cab84976, .done 1 0xca5b4923687, .done 1 0x876b23495ac, .done 1 0x76cb95a8423, .done 1 0x38c69ba5427, .done 1 0x5a673c8924b, .done 1 0x8a349527b6c, .done 1 0x2436c5a7b98, .done 1 0xab78c594263, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 672], .node 0x1f30000000000000006201e3620180180000000000000000000000008008008008008008008000000000000000 [.done 2 0x4a78b93c265492b3c75a68, .done 2 0x32ba489c567653487ac92b, .done 3 0xa89b3c52476a425c67983b85cb496a723, .done 2 0x87a95426cb337a429b85c6, .done 3 0x4a9b286375c9653b4ca278cb6a7958243, .done 2 0x35c268b9a47683725ab4c9, .done 2 0x95c276b48a3c8a574362b9, .done 2 0x3892c5a674ba245cb79386, .done 1 0x987352ac6b4, .done 2 0x3b59628a4c7284b967ca53, .done 1 0xba98246c753, .done 1 0xbc6235847a9, .done 1 0xc8369457ab2, .done 1 0x8529a73b4c6, .done 1 0x542abc63987, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 704], .node 0x1f01930000000000006201e0183180180000000000000000000008008008008008008008008000000000000000 [.done 3 0x9843bc65a723c98b47a265482ca3b7956, .done 2 0x46795a328bcbc95864273a, .done 3 0x592486a7cb337268b549ac84926c7b5a3, .done 2 0x6324c7b589a28c437a65b9, .done 3 0x9a25cb734684b2c7a9583634c7a82695b, .done 1 0x4a3987b52c6, .done 2 0xabc68257934b83ca756249, .done 1 0x58a3796c24b, .done 1 0xc6382b7a495, .done 1 0x73b2ca89645, .done 1 0xb4c2597a638, .done 1 0x2ab374c8659, .done 1 0x627a8b935c4, .done 1 0x9243675ac8b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 770], .node 0x2840000000000000002841f71f41971941e71e4187184000000620180180000000000000104008008008008008008008008008 [.done 2 0x68ba5c2497369c583472ab, .done 2 0x9458b27c63a963c28457ba, .done 1 0x3c897452a6b, .done 2 0x62a734b9c58379ca5b8246, .done 1 0x26ab385947c, .done 1 0x564bac92837, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 772], .node 0x704000000000000000704000000000000000000000620000000620180180000000000000008008008008008008008008008008 [.done 1 0x53629b4c8a7, .done 1 0xab34927865c, .done 1 0xa596b328c74, .done 2 0x67c23594ba865b29ca7384, .done 1 0x368a9524c7b, .done 1 0x6ac5b732849, .done 1 0x3468b9ca257, .done 1 0x28a39b564c7, .done 1 0x9c734b2658a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 776], .node 0x1f71f41971e71e4187000000620180180000000000008008008008008008008008008008008 [.done 1 0x563842ab97c, .done 1 0x76a543bc928, .done 1 0x9cb3685a247, .done 1 0x2b4c7563a98, .done 1 0xa4328c5769b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 784], .node 0x19f0000001f71f41941e71e4184000000183180180000000008008008008008008008008008008008008 [.done 2 0xb9a564c238753694c728ab, .done 2 0x3b245a6c78975a36829bc4, .done 1 0x79b468c2a35, .done 1 0x9c3645b728a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 800], .node 0x1ff1fc0000000001f71971941e71871841e31e0620180180000008008008008008008008008008008008008008 [.done 1 0x4627b8c5a39, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 832], .node 0x1ff1fc19f0000001f41971941e41871841e31e0183180180008008008008008008008008008008008008008008 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 82, 140, 2688], .node 0x8008008008 [.done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p14 : ∀ c ∈ keys t14, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t15 : List (Nat × List Nat × Tree) := [
(2, [42, 82, 176], .node 0x8008008008008008180180063063180180063063180180063180180008008008008008008008008008008008008008008008063063000000000000063000000000000013010010010000007004004004000003 [.node 0x8008003008003008180180003060003180003060003180003008003008008008008008003008003008003060003000000000000000003010003010003004003004 [.done 3 0x6582c9437ab2c495863a7b287ab6c3549, .done 2 0xc37ab64258952798a463cb, .done 2 0xa694c3872b55943c76b2a8, .done 2 0xc36578a9b42c896547b23a, .done 2 0x975b2a38c649a36825b47c], .node 0x7008007008007008007180007063007180007007063180007007007007008008008008007008007008007007007007063000000000007010007010 [.done 2 0x83c7a65492b853629cab74, .done 2 0x792c5a463b8b289ac75463, .done 2 0x5c3628947baab29473568c], .node 0x180013013013013013180180013013063063180180063180013063013000000000013013013013008008008008063000000000000000 [.done 2 0x436c598b7a2ba968c52437, .done 2 0x452bc93a768284c396ab57, .done 2 0x742a56cb3899b4a5c87236, .done 2 0x39c8254ba76439a5c87b62, .done 3 0x4b23c758a6978b4563c9a2b398a47c265, .done 2 0xab9876235c4427859c6a3b, .done 1 0xa987b2c4365, .done 1 0x3852964c7ba], .node 0x180180063063180180180063063180180063063180180063180180063063000000000000063000100008008008008008063063000000100 [.done 3 0x736ba94c285b3964a7c8253284657b9ca, .done 2 0xa69b72345c8b9a742c5638, .done 2 0x564a9c283b7b597a862c34, .done 1 0xbc53267a894, .done 2 0x236c47ba895425c7a3b869, .done 1 0x586ac9372b4, .done 1 0x486293bac75], .node 0x700063063188188700063063180180063063180180063180180063063000000000000063000008008008008008008063063000000104 [.done 2 0xc632b4a95877ab9826c543, .done 2 0x486c7a3529b529a8c47b36, .done 2 0x53c97b264a856b9a2c4378, .done 1 0xa5b4c738629, .done 2 0xc473a68b52929c874b6a35, .done 1 0x7b48c9a6532, .done 1 0x6532a7b49c8, .done 0 0x0], .node 0x180180180180180180180180180180180180180180180180000000000000000000000008008008008008008008000000000000000 [.done 2 0xa78b3524c96348759bca62, .done 2 0x5397cb48a264b597c6a823, .done 3 0x9a673b24c583c7a9b284562ba74389c56, .done 2 0x5a4683cb279539c7b4a682, .done 2 0xac9b7458263b52c7a34689, .done 1 0x5372468c9ba, .done 1 0x9ab732458c6, .done 2 0x9a2864c735b36c28a579b4, .done 1 0xa974c652b83, .done 1 0x679c5a834b2, .done 1 0x2b847a5c369, .done 1 0xa2839c74b56], .node 0x180180063063180180180063063180180063063180180063180180063063000000104008008008008008008008008008 [.done 1 0x57c6a3982b4, .done 2 0xb5467a93c824b82697ca35], .node 0x704188063063188188180063063180180063063180180063180180063063000000008008008008008008008008008008 [.done 1 0x2b8a473c596, .done 1 0x3ab798c6542], .node 0x180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008 [.done 1 0xa4528396bc7, .done 1 0x94362cab578, .done 1 0x845c9b2673a], .node 0x18018018018018018018018018018018018018018018018006b000008008008008008008008008008008008008 [.done 1 0xab78564c932]]),
(2, [42, 82, 642], .node 0x180010003010003010180003010003010003060003180003060003180003180003060003000000000003010003010010003003008008003008003060003000100 [.node 0x180180180180180180180180180180180180180180180180180180000000000000100000000000000010008008008008008008 [.done 2 0x76924bc8a5385692c34ab7, .done 2 0x64a57c3892bc39428a756b, .done 2 0xb42c9736a58bca67935284, .done 1 0x863a529b47c, .done 2 0x8352a467cb9ab34257689c, .done 1 0xbc6a4879253, .done 1 0xbc8634952a7, .done 1 0xc257698ab34], .node 0xc00300c00300c10000301000301000300c00300c003060003180003180 [], .node 0x10003010003010180003010003010003060003180003060003180003180 [], .node 0x10010010010180010010010010180180180180180180180180180 []]),
(2, [42, 82, 644], .node 0x1000301000301070000301000301000306000318000306000318000318000306000300000000c003010003010008003003008008003008003060003000004 [.node 0x70018818818818818018018018018018018018018018018018000000000040000c000000000000008008008008008008008 [.done 2 0xab52873c469874c5b2a369, .done 2 0x975b264c3a884536ab927c, .done 2 0x87b692435aca4c8b396752, .done 2 0x9a2463bc8578c6759b42a3, .done 1 0x49b28a73c56, .done 1 0x8ac9574623b, .done 1 0x8372c96b4a5, .done 0 0x0], .node 0xc00300c00300c40000301000301000300c00300c003060003180003180 [], .node 0x10010010010184010010010010180180180180180180180180180 [], .node 0x0 []]),
(2, [42, 82, 648], .node 0x18001001001001001018001001001018018018018018018018018018000000000000000c00c010010010008008008008008008008008000000000004004 [.node 0x7180007180007180007180007007007180180180007180007007007007007000000000008008007007008008007008 [.done 2 0x89524ac736bab347268c59, .done 1 0x3729ac485b6, .done 1 0x69c27a5b384], .node 0x6418006406418018006418006406406418018018006418006406406400c00c000000010008008008008008008008008 [.done 2 0xba238c97564b97ac268345, .done 1 0xa469b857c32], .node 0x6718006706718018006718006706706718018018018018006701f06700c00c000010010008008008008008008008008 [.done 2 0xba7845c2396b79c86a5234], .node 0xc00c00c00c18001001001000c00c00c180180180180180 [], .node 0xf00f00f00f18001001001000f00f00f18018018000f180 [], .node 0x1001001001018001001001006c06c06c18018018006c180 [], .node 0x1001001001018001001001006f06f06f180180180180180 []]),
(1, [42, 84, 140, 176], .node 0x8008008008008008000000000000000000000000000620000180008008008008008008008008008008008008000000000000000000000000000000000000000000000000000 [.done 3 0x9b526a7438cc367a5942b8a69574b3c28, .done 2 0x9685cb2437a76592cab438, .done 3 0x3528a967c4b375a2cb6984c27a5964b83, .done 3 0x39725a6bc847b5a963482c23a769b4c58, .done 3 0x5b64978c2a32b473ac85963a76b982c54, .done 2 0xca7348629b5237986a4bc5, .done 3 0x2863c5b7a498759cab64234963b5ca278, .done 3 0x48a357269cb32769a4c8b58934c6a2b75, .done 3 0xab754362c98849bca6253728b96c45a37, .done 3 0xa276439cb8557439ca28b627a4b395c68, .done 3 0x956a87c234b76592cab4383a8c674259b, .done 2 0x4a632579b8c3b94ca85762, .done 2 0x954267cb83a3c5867924ba, .done 2 0x2ba9538c74684296ca357b, .done 2 0x6843ba592c769c85327ba4, .done 2 0xc7b23a5946847b38c5692a, .done 2 0xc9ab6582734c7954a3862b, .done 1 0x75b24698c3a, .done 1 0x9278b3ca465, .done 1 0x32a7bc64598, .done 1 0xba46239578c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 194], .node 0x8008008008008008000000363363000000242363000620242620180180008008008008008008008008008008008008363363000000363000363000000000363000000000363000 [.done 3 0x957ab364c288a3679542bc938265b7c4a, .done 2 0x7c59863b4a24258c67ba93, .done 3 0x2c6b943a7585398726acb426a583497cb, .done 2 0x8ca6493275b4298a753b6c, .done 3 0xac8574b62939837cb5a426948356b2ac7, .done 3 0x593c7a42b6865283a7cb947359862c4ab, .done 3 0x7b63295c4a82a8c3547b96268435b7c9a, .done 3 0x87a6b9c542336245c7a98b834bca57926, .done 3 0x823a6475bc9438926ca57bc759b423a86, .done 2 0x3724c56b98a3925c674b8a, .done 1 0x68a472c935b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 274], .node 0x8008008008008008027027307000027000027307027000000027180180008008008008008008008008008008008008027307027027000000027027307307000000027064 [.done 2 0x67a53b4c2987c3a85942b6, .done 3 0x967ac85b32493a72b468c5c9832b47a65, .done 3 0xc7ab5932648c42a38b5679427a35b96c8, .done 2 0x647a2389bc5657a38b924c, .done 1 0x273a649b5c8, .done 1 0xac2473b6985, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 292], .node 0x80080080080080080640000640640000000640640640006c4620064180008008008008008008008008008008008008064064064064000000000000064064000000064064 [.done 3 0xc4968b2573a36875a29cb4a4238cb9657, .done 3 0xc8674392a5bcb9a8274536526987b4a3c, .done 2 0x386a7954c2b8b7c4a95236, .done 2 0x58b34ca7692235ba7869c4, .done 3 0x967b42538ac28495673abc793cb8245a6, .done 3 0xb658a934c72a25c3486b976258a3c79b4, .done 1 0x7c863a9245b, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 304], .node 0x8008008008008008000000000000000000000620000000620180008008008008008008008008008008008008000000000000000000000000000000000000000367 [.done 3 0xca89b253746876ba593c42283ab745c69, .done 3 0x54c36ba7298564c7b832a998cb25a3467, .done 3 0xb84269c7a3527a98c563b4c65a9b48372, .done 3 0x3b496c52a87b2873c69a5495b23a8c746, .done 3 0x72b685c439aa57b9c68432594c2a673b8, .done 3 0xc3a924b6875a86b74c9352284c7539ba6, .done 3 0x597c82b364aa97823b4c56bc97a568423, .done 2 0x23b96a4c8572b7a895c436, .done 2 0x35c896a7b2448a592cb367, .done 2 0x52a6c87493b57b9826ca34, .done 3 0x574a8329c6b36ac247b58976a8c495b32, .done 2 0xc759384ab62b986a723c45, .done 2 0xac3649758b2328a9b74c65, .done 1 0xab456928c73, .done 1 0xc285b976a34, .done 1 0x32b859a647c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p15 : ∀ c ∈ keys t15, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t16 : List (Nat × List Nat × Tree) := [
(1, [42, 84, 140, 322], .node 0x8008008008008008367000367367000000246367367246000620180180008008008008008008008008008008008008367367367367000000000000000000367000 [.done 3 0xc4368ab2957a763285b4c9546b9a832c7, .done 3 0xc96872a5b34529b7ca36845327b68a49c, .done 3 0x27b35c69a846423abc7598475ac3b2968, .done 3 0x853649cb2a76472bc8935a97a5b642c38, .done 3 0x34a98c2b576673a5b42c896425bca9387, .done 3 0x68925a34cb7342b5ca7986273bc8465a9, .done 3 0xa763c529b482953c46b7a89c2578a34b6, .done 1 0x43b9587c62a, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 328], .node 0x80080080080080080000000000000000000007a7000000620180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0x427ab36598c3987c2b465abca39728456, .done 3 0x932b48a65c7b4c5236a9878b3627ca954, .done 2 0x249658a7c3b29386cb5a47, .done 3 0x428b6ac9573653abc92874c67b523a489, .done 3 0xcb986a54237ba8579243c6759c8a246b3, .done 3 0x924bca67385a674935c2b87c249568a3b, .done 2 0x9572438cba653476a829bc, .done 3 0x86a4c3297b538a54b6c927b7283c965a4, .done 3 0x5b27839a64ca2857943cb6bc53249768a, .done 3 0x9bc856347a238a4952c67b95b27ac6483, .done 3 0x743b9c625a8983a4bc6572487532c9b6a, .done 2 0x78c6b943a2585b7694ac32, .done 1 0x9b4a827635c, .done 1 0x76b283a459c, .done 1 0x2a859bc6347, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 530], .node 0x3133133131b13130000003133131b1000000000620000000620180180313000313000313000313313313313313313313078000000000000313000313070 [.done 3 0x59a4b7c638264382ba97c5825c4b3a679, .done 3 0x9bc786a453229a7465c3b8b9c67824a35, .done 3 0xa4b73958c26c985a27b3646c382495ba7, .done 3 0x97a5b862c34345c8a29b674593b2c768a, .done 3 0x3684c7a29b572bc86439a5497a6823cb5, .done 2 0xa76b984235c49ac7286b35, .done 1 0x59b342c76a8, .done 2 0xa495b6823c78b95c67243a, .done 1 0xac5b6342897, .done 1 0x3c462a87b95, .done 1 0x5a9467b328c, .done 1 0x6a73b95248c, .done 1 0xba7624935c8, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 548], .node 0x70070070070070000000070070070000000000620000000620070180070070000000000000070070070070070070070008000000000000070000000070070 [.done 3 0xb68539742ca46b729a358c85643bca297, .done 3 0x26a38c97b452c4376b5a98324c8b975a6, .done 3 0xc5b237a64983b46259c78a927a46cb538, .done 3 0x7a34c982b5673c6b4a92857cb93456a28, .done 2 0xc6b25839a4735a8c6b4972, .done 3 0x2486a5937cb652ac3b49872a4c53b8769, .done 2 0x2b7549368ca46385b792ca, .done 1 0x25b37a9c846, .done 2 0x23c687b5a949c2465378ab, .done 2 0xc3a958b62743296a58b74c, .done 1 0x78ab453c962, .done 1 0xc4b9368725a, .done 1 0x79b64382ca5, .done 1 0xbc3458a9276, .done 1 0x748536abc29, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 560], .node 0x62000000062018000000000000000000000000000000000037b008008000000000000000000000373 [.done 2 0x5467a98bc32ab745982c63, .done 3 0x843729c6a5b9b5c37a842642a59687cb3, .done 2 0x826ac47593b84c726a5b39, .done 2 0x6b8397425cabc96a834572, .done 2 0x3a6b59827c423a9b6c7485, .done 3 0x795b4a2c3682498cab576378a96523c4b, .done 3 0x3c9524b867a2c78a5b6934593b486c72a, .done 2 0x6c84752b3a99c754238a6b, .done 2 0x7a2bc498635587ab429c63, .done 2 0x46b2a5c8379349b7ac6825, .done 2 0x3758c29a4b6a76892b45c3, .done 2 0xc69578432baa75692cb834, .done 1 0x2435bca7986, .done 2 0xa63759b2c48547b698ca23, .done 1 0xca42836b975, .done 1 0x59a24c8b376, .done 1 0x72ba6c93485, .done 1 0x5ba67c39428, .done 1 0xa267b3c9458, .done 1 0x9a675cb8234, .done 1 0x5ab329c4876, .done 1 0x3b5428a96c7, .done 1 0x942b568ca73, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 578], .node 0x373252373373373000000252373373000000000620000000620180180373373000000373000373373373373373008008008000000000000373000 [.done 3 0x27ba365948cca346b852795938a47c2b6, .done 3 0x8a23b97c654a8b63475c2948a653c729b, .done 2 0x783c6ab24958497ca35b62, .done 2 0x39b4a5728c6b3c48952a76, .done 3 0xa6b73542c985432c697b8a426b578c9a3, .done 2 0xa6592473cb875cab496283, .done 2 0x5a984362bc7abc28397546, .done 2 0xc4235a8b9679ba634c8572, .done 1 0xc67ab392854, .done 1 0x94c263785ba, .done 1 0xb6a97c42538, .done 1 0xac678b59342, .done 1 0x576ac28394b, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 584], .node 0x620000000620180000000000000000000000000000000008008008008000000000000000000000 [.done 3 0x2b7865a39c44b28c7a5396b2a7c459638, .done 3 0x4a39287cb656c3829457ab9c7658243ba, .done 3 0xc85b46279a35b267a4983c23798a46cb5, .done 3 0xb62a9c45378c69b73a5428b6235a874c9, .done 3 0x8263b9a4c5738ba7c69452327c895ab64, .done 3 0x49bc25a7368a28437b956c27ac9453b68, .done 3 0x2863b5a794cb3956ca7824a642b59c837, .done 2 0x7463ba285c93475bc98a26, .done 2 0xc4a39b5628738b624a7c59, .done 2 0x7b2c493a568349c6ba8275, .done 2 0x476ab3c25892cb95a83476, .done 1 0x72b689543ac, .done 2 0xa2c6b93485729ca785b364, .done 1 0x427a5b8396c, .done 2 0x7a9268c45b37c8694a352b, .done 1 0x67293c54ba8, .done 1 0x5384792cab6, .done 1 0x9837c45b62a, .done 1 0xc9b624a8735, .done 1 0xb6974253ac8, .done 1 0xb7863245ca9, .done 1 0x824cb367a59, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p16 : ∀ c ∈ keys t16, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t17 : List (Nat × List Nat × Tree) := [
(1, [42, 84, 140, 642], .node 0x280000000000000280000000000000000000000620000000620180180000000000000000100000000000008008008008008000000000000100 [.done 3 0x983bac2457629b3867ac4593a65b847c2, .done 2 0xc358a7629b4a7953286bc4, .done 2 0x28a6593b4c75c4b9a83726, .done 3 0x4ac98523b677b6ac529384382c964ba57, .done 2 0x45a93c6728ba56237cb489, .done 2 0x27ca356498ba9b35248c67, .done 2 0x953acb6247862ca748935b, .done 2 0xa73cb45629849b8632a7c5, .done 2 0xc3ab6948725563c4b9872a, .done 1 0x9487a263cb5, .done 2 0xa3c2584b9769b6852c43a7, .done 2 0xb87a2c36594c548a679b23, .done 1 0xb8967345c2a, .done 1 0x6a95b37842c, .done 1 0x4569a7b832c, .done 1 0x7826cba4953, .done 1 0x54926ca87b3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 656], .node 0x7a7620000000180180000000000000000000000000008008008008008008000000000000000 [.done 3 0x37b4569c2a863287954bca4c89a76b325, .done 3 0x68c43297ba58b7c264a953635a829b7c4, .done 3 0xc685247b3a99362748b5aca245b69837c, .done 3 0x657ab2c9348c7495ba2836a78492b563c, .done 3 0x5983bc72a46529ba8c67342a638cb7594, .done 2 0xb6ac324798525b3a698c74, .done 2 0x9365a87cb42735962ac8b4, .done 2 0x43a528796bcca95b368274, .done 2 0x5a287c9346b89a72b5463c, .done 1 0x67438295cab, .done 1 0x63957c284ab, .done 1 0x3869cba5742, .done 2 0x39a68cb472586a592b73c4, .done 1 0x539a6c24b78, .done 1 0x436ab7c8295, .done 1 0xa23b89675c4, .done 1 0x38756b29a4c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 672], .node 0x620000620180180000000000000000000000008008008008008008008000000000000000 [.done 3 0x7834c692ab5628794cba357ab859c4326, .done 2 0x2b476c93a587b592c48a63, .done 2 0x367b8924c5ab3267ac5849, .done 3 0x35ab7c82649472c59836ba32b7a9584c6, .done 3 0x74bc238659a3c89765a42b2ba57c89364, .done 2 0xa7c485b69327c634a8529b, .done 2 0xc57b4a29638532648ca9b7, .done 1 0x276c9a34b58, .done 1 0xab98342756c, .done 1 0x736a2b4895c, .done 1 0xba68794c253, .done 1 0x7623c9ab845, .done 1 0x62738459cab, .done 1 0x3628795bca4, .done 1 0x3c7ab629548, .done 1 0x75cb9846a23, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 704], .node 0x620000620180180000000000000000000008008008008008008008008000000000000000 [.done 2 0x5c9b32478a629c48b536a7, .done 3 0xca942586b7332897ac546b634b5ca8297, .done 3 0x492ba583c76a5b276948c3653a8b92c47, .done 3 0x45368ab2c792c3658479abb25973648ac, .done 2 0x3c5684972abc384569b7a2, .done 2 0x496ac37b285426c78b59a3, .done 2 0x52864c3a9b7ab95427836c, .done 1 0x7a2935468cb, .done 1 0x497a3586bc2, .done 1 0x2a987c3b465, .done 2 0x864592b3c7ab98632c754a, .done 1 0x2584967ab3c, .done 1 0xa75932cb486, .done 1 0x87b5423ac96, .done 1 0x269c83a5b74, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 770], .node 0x284000000000000000284000000000000000000000620000000620180180000000000000104008008008008008008008008008 [.done 2 0x7c853a6429b92cb743a568, .done 1 0x5923bc4786a, .done 1 0xc8a6592437b, .done 2 0x9ac53b268744659b872a3c, .done 1 0x68cb93a7245, .done 1 0xcb36a548972, .done 1 0x5294ab836c7, .done 1 0x5832c67a49b, .done 1 0x896b4723ac5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 772], .node 0x7040000000000000007040000000000000000007a7620000000620180180000000000000008008008008008008008008008008 [.done 2 0xc835927ba642ab7839c456, .done 1 0xa547b96c238, .done 2 0x43678295acb4589cb72a36, .done 2 0xa57bc4986323586b749ca2, .done 1 0x267849b53ac, .done 1 0x6578a43cb29, .done 1 0xa759428c3b6, .done 1 0xb53c4682a79, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 776], .node 0x7a7000000620180180000000000008008008008008008008008008008008 [.done 1 0xbc75a643829, .done 1 0x246375ac9b8, .done 1 0x2683a5bc749, .done 1 0x27ab3c48956, .done 1 0xac7946b2583, .done 1 0x286a9735c4b, .done 1 0x2c36a8945b7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p17 : ∀ c ∈ keys t17, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t18 : List (Nat × List Nat × Tree) := [
(1, [42, 84, 140, 784], .node 0x620000000620180180000000008008008008008008008008008008008008 [.done 1 0x72b84635ca9, .done 1 0x4685bc273a9, .done 1 0x47582b369ca, .done 1 0x4923b5ac687, .done 1 0xb56c3a74298, .done 1 0x276c4a385b9, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 800], .node 0x620000000620180180000008008008008008008008008008008008008008 [.done 1 0xc75a3962b48, .done 1 0x3a624c579b8, .done 1 0xac83952b647, .done 1 0x4759ac2683b, .done 1 0xb57632ac948, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 832], .node 0x7a7620000000620180180008008008008008008008008008008008008008008 [.done 1 0x3b8c97256a4, .done 1 0x9476c523ab8, .done 1 0xbc253679a48, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2208], .node 0x8008008008000000000000540680620 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2240], .node 0x8008008008000000000000542682620 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2336], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2368], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2568], .node 0x4b0 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2576], .node 0x8 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2592], .node 0x550008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 84, 140, 2624], .node 0x8008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 200], .node 0x8008008008008008000000060060303000060060303000008008008008008008008008008008008008060060303000303000303000060010010010060004004004 [.done 3 0xa3b892c56743b4286ca795ab89567243c, .done 2 0x7c6823a594bbc4279a5863, .done 2 0xbc5468372a96b23c957a84, .done 1 0x842c7539ab6, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 328], .node 0x8008008008008008064000064064307000064064363000008008008008008008008008008008008008064064064064363000363000064010010010 [.done 2 0xb79582a3c64ab43765298c, .done 2 0x6a5b49c2873286943bc5a7, .done 1 0x2b863497c5a, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 584], .node 0x70070070070070000000070070363363000000363000070070313000313000070070070070008008008008363000363000313000 [.done 3 0x7a23985bc6427a6894c5b3279485acb36, .done 3 0xab4c275896375964cba283a4c2963b587, .done 3 0xab27c35648946cba25879357c6b328a94, .done 1 0x8594b3ac726, .done 1 0xc74b596823a, .done 1 0x2a85b463c79, .done 1 0x5c6b4972a38, .done 1 0x465b782c3a9, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 642], .node 0x280000000000000280000000000000000000000000000000180000000000000000100000000100008008008008008000000000000100 [.done 2 0x427ab5c63893648b29a5c7, .done 2 0x394acb78265928c476a5b3, .done 3 0x2894a3b675c6a7842b395c296c87b34a5, .done 3 0x56493a28c7b8a36c5b92475637a8b49c2, .done 2 0xb5c2346a87962479b5c83a, .done 2 0x358724c6ba932a78965cb4, .done 2 0x6a23cb958479528a74b3c6, .done 2 0x2854ba7c639a58b32476c9, .done 2 0x2c58349b76a8536b92c47a, .done 1 0x6c79458a32b, .done 1 0x49a38c2b765, .done 1 0x7823a465bc9, .done 1 0x95cb738642a, .done 1 0xac35948b762, .done 1 0xab983754c62, .done 1 0xb94a5783c26, .done 1 0xb62c857a943, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 648], .node 0x180000000000000000000000008008008008008008008000000000000000 [.done 3 0x8a3924c6b7576952c3b4a8629b5c47a83, .done 3 0x36c74298ab572965c8b43a3b594862a7c, .done 2 0x364279b85ca3b829c475a6, .done 2 0x43a7c2968b5ac2b7954368, .done 2 0x53c8a74962b6b8a425c379, .done 2 0x628a3c94b577a59864c23b, .done 1 0x349ab5c2786, .done 1 0x46c79583b2a, .done 1 0x485293ac7b6, .done 1 0x4986ba7c325, .done 1 0xa62b78934c5, .done 1 0x85b37a49c62, .done 1 0x7ab694583c2, .done 1 0xa458b769c23, .done 1 0x3278c9ba456, .done 1 0x2c795ba4836, .done 1 0x9c286b574a3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p18 : ∀ c ∈ keys t18, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t19 : List (Nat × List Nat × Tree) := [
(1, [42, 84, 176, 770], .node 0x284000000000000000284000000000000000000000000000000180000000000000104008008008008008008008008008 [.done 1 0x3b7ac429856, .done 1 0xa94735c82b6, .done 1 0x9b35287ca64, .done 1 0xac462789b53, .done 1 0x427bc5a9836, .done 1 0x9a358742bc6, .done 1 0x3b826ac4957, .done 1 0x239ca74b865, .done 1 0x927648a3cb5, .done 1 0x46328b75c9a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 776], .node 0x180000000000008008008008008008008008008008008 [.done 2 0x86a5b2c9347ca7653829b4, .done 1 0xabc63794258, .done 1 0xa452cb68379, .done 1 0x496a2c3b785, .done 1 0x42857acb936, .done 1 0x935a84b627c, .done 1 0x7b3a298546c, .done 1 0x7c594a382b6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 784], .node 0x18036b000008008008008008008008008008008008008 [.done 1 0x2c3679548ba, .done 1 0x54c9736a82b, .done 1 0x536894c7ab2, .done 1 0x526839bca74, .done 1 0x9a624873b5c, .done 1 0x7c382a954b6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 2184], .node 0x80080080080000000000000000004a0 [.done 1 0x57b429ac386, .done 1 0xa457382cb96, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 2312], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 2320], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 2568], .node 0x4b0 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 84, 176, 2576], .node 0x36b000008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(2, [42, 84, 642], .node 0x10010010010010280010010010010060060000000060060000000060180060060000000000100010010010010010008008008008008008060060000000100 [.node 0x280280000000000000000000000000000000000000000000180180000000000100100000000000000010008008008008008008 [.done 2 0xb732a64985c2835a46cb97, .done 2 0x4c3695b782a2835ab6c947, .done 2 0x962345bac7874836cba592, .done 2 0x7b43652c8a935c74698b2a, .done 1 0xb6ca2857349, .done 1 0xa7b589c6234, .done 2 0x5648ba97c2339ca46287b5, .done 1 0xc5439768ab2, .done 1 0x973a826b45c, .done 1 0x5c3a492687b, .done 1 0x56b7823ca94, .done 1 0x3c6925ab487, .done 1 0x67a48953cb2, .done 1 0x5284a963b7c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x280280000000000000000000000000000000000000000000180180000000000100100000070000010010008008008008008008 [.done 2 0x2694a3bc5873c4726a589b, .done 2 0x72b5846ca39452bc96837a, .done 1 0x45829cab763, .done 1 0x3849a65c72b, .done 1 0x32ca69458b7, .done 1 0x652b478ac93, .done 1 0x728ab563c49, .done 1 0xac469532b78, .done 1 0x8c974a3652b, .done 1 0x8697b4a52c3, .done 1 0x56bca389247, .done 1 0x763c425a89b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1001001001001010001001001001006006030f100060060000000060180 [.done 1 0xb75a83942c6, .done 1 0x4376ab95c28], .node 0x10010010010280010010010010000000000000000000000180180 [.done 1 0x78c256a43b9, .done 1 0x3426579b8ca, .done 1 0x4863acb9725, .done 1 0x5ba6792483c, .done 1 0x4a26953b78c, .done 1 0x9463a78b25c, .done 1 0x3a956b47c82], .node 0x10010010010280010010010010000000000000000000000180180 [.done 1 0x79bc35426a8, .done 1 0x24a58c637b9, .done 1 0xa8264397bc5, .done 1 0x459b83c2a76, .done 1 0x6732594cba8, .done 1 0xca5b3926487, .done 1 0x3b6c947a852], .node 0x2800000000002800000000000000004a0 [.done 1 0x7bc24369a85, .done 1 0x7694acb5328, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x2800000000002800000700100000004a1 [.done 1 0xac5396247b8, .done 1 0x57639c824ba, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x280000000000010010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x280000070010010010010 [.done 0 0x0], .node 0x0 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p19 : ∀ c ∈ keys t19, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t20 : List (Nat × List Nat × Tree) := [
(2, [42, 84, 648], .node 0x1001001001001000001001001000000000000000000000018018000000000000000c00c010010010008008008008008008008008000000000004004 [.node 0x30700030700030700030700030730730700000000018018030730730700c00c000000000008008008008008008008008 [.done 2 0x5b278c46a9349cb68a7235, .done 2 0xb93ac65287456249cb7a38, .done 1 0x24b8936ca57, .done 1 0x387ab452c69, .done 1 0x86723c95ba4, .done 1 0x389546ac2b7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6400006406400000006400006406406400000000006418006406406400c00c000000010008008008008008008008008 [.done 2 0x2a5cb7643894b79283ca56, .done 1 0xc6324978ab5, .done 1 0xa35b94c8267, .done 1 0x4537abc6982, .done 1 0x623894a57bc, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x36700036736700000036700036736736700000000018018007c31f36700c00c000010010008008008008008008008008 [.done 2 0x9285b74ac63638957acb24, .done 1 0x485a926b3c7, .done 1 0xac86943b725, .done 1 0x75c348b926a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0xc00c00c00c00001001001000c00c00c000000000180180 [.done 1 0x6a98753b42c, .done 1 0x6897c34a2b5, .done 1 0x27ac689354b, .done 0 0x0], .node 0x1001001001000001001001030f30f30f000000000180180 [.done 1 0xac628597b43, .done 1 0xc2594a873b6, .done 1 0x62a3847b95c, .done 0 0x0], .node 0x1001001001000001001001006c06c06c00000000006c180 [.done 1 0xb97a5c83246, .done 1 0x86a92c7534b, .done 1 0x72b58a9364c, .done 0 0x0], .node 0x1001001001000001001001036f36f36f000000000180180 [.done 1 0x263c5b874a9, .done 1 0x9476a2583cb, .done 1 0x56ba23784c9, .done 0 0x0], .node 0x4a1 [.done 1 0x524763ab9c8, .done 1 0x7b5c4a89236, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10540000000 [.done 1 0x89b354ac762, .done 1 0x95734a682bc, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010542000000 [.done 1 0x2a943b65c78, .done 1 0xca9748b6253, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010010 [.done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x10010010010 [.done 0 0x0, .done 0 0x0], .node 0x10010010010010 [.done 0 0x0], .node 0x584010010010010 [], .node 0x0 []]),
(2, [42, 84, 2184], .node 0x80080080080000000000000000004a0 [.node 0x8008064000 [.done 0 0x0], .node 0x8008367000 [.done 0 0x0], .node 0x313078 [.done 0 0x0], .node 0x70008 [.done 0 0x0], .node 0x8008 [.done 0 0x0], .node 0x8008008 []]),
(1, [42, 140, 176, 194], .node 0x80080080080080080000000000000000002422426206201801800080080080080080080080080080080080080000000000000000000000000000000000000000000c20c2320025 [.done 3 0x3c68274a9b53859a27cb46c28475936ba, .done 3 0x74b638c295a632875a49cb6c48b97a523, .done 3 0x842c3ab95762859c743ba63498b7c625a, .done 3 0xcb583a679428b52c69a7344723bc9586a, .done 3 0xc5a4923b6788523b4c967a74b8a352c69, .done 3 0x3752894bac6437a95c286ba32c47b9856, .done 3 0xb69435c827a32b45a7968c2394c67a5b8, .done 3 0x368c2957ab4a3857946c2b2894bc365a7, .done 3 0xb342596c7a85c43289ab67539c67b428a, .done 2 0x43865ba792c936a5b874c2, .done 3 0x2a835cb9476a6b4c793528892bc4a7365, .done 3 0x2954c6b738a43c6a7958b29723486bc5a, .done 3 0x35b7a9c46285b982ac3674b684c29537a, .done 2 0xb284c756a937a285496bc3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 322], .node 0x80080080080080080000000000000000001e4620620246180180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0x4a82b76953c2659a473bc89b86a732c45, .done 3 0x2b356497ac8cb9a3546782368a9254b7c, .done 3 0xbac3298765434a72985c6ba7942bc5836, .done 3 0x4952863a7cbbc49a876532926b47a5c38, .done 3 0x295b37c6a4848b96a5c3272b3695a7c48, .done 2 0x3b7a829c564267a4953c8b, .done 2 0x7b6c32a4589427a98b6c53, .done 3 0x94bc728a365b452ca9836723a6847c9b5, .done 2 0x47c296583bab94a5632c78, .done 2 0x487c95b236a7a35486c2b9, .done 2 0xb895ac4362769357b42c8a, .done 3 0x6a9537c4b283842a79b6c5a584cb93276, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 328], .node 0x8008008008008008320320000000000000320320000180008008008008008008008008008008008008320320320320000320000000000000320000 [.done 3 0x2374ac5b69876b9ac43825a9c5623748b, .done 2 0x7695c324ab82a874cb9365, .done 2 0xc85b7a942367b59c624a83, .done 2 0x36c2894b75a283597c6a4b, .done 2 0x675a23bc498427cb58a639, .done 3 0x7c694532ba89b7c58264a3b983a65c724, .done 1 0x943b7c256a8, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 336], .node 0x8008008008008008320320000000000000320320000180008008008008008008008008008008008008320320320320000320000000000000320000 [.done 3 0x564a8b923c75372984ac6b695ca4382b7, .done 3 0x6389bca25477c8532a469b38a549bc672, .done 2 0x5b472ca398636287ac954b, .done 2 0x4326b798a5c48235b6ac79, .done 2 0xc4a95b2683764259abc837, .done 2 0x3ba49c256788436b2a7c59, .done 1 0x25cb73a6984, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p20 : ∀ c ∈ keys t20, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t21 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 176, 530], .node 0x1b11b1000000000000190000000620620000180180000000000000000000000000000000000000000031000000000000000000000000 [.done 3 0x4c87392b6a53a82c5974b679ac432586b, .done 3 0x43562c8b9a7573ab948c266c957a4b832, .done 2 0x38c2796b5a4b92c7a86435, .done 3 0x9378ca6524bc9a72345b68283497c5ba6, .done 3 0xa862cb97345437c5b62a982c9ba857436, .done 3 0xb29a3546c78a6cb5283479ac5398247b6, .done 3 0x326ca4985b7b4635a9728c3c2458769ab, .done 3 0xa694b83c57236ac8942b5743625a7c9b8, .done 2 0x9c43a285b76abc73569428, .done 2 0xa59b746328cb6539782c4a, .done 2 0xcb69723548a29c58b4a673, .done 2 0x69b327584cac64b9a25837, .done 2 0x7c389a4b5268974352ba6c, .done 2 0x49732a6b5c8698753bca24, .done 2 0x8795ac3b64228b534c6a79, .done 2 0x5972683a4bc427a5c6b983, .done 1 0x2b948736ca5, .done 2 0x3b6ca7495824738a59b62c, .done 1 0x3b52a74c896, .done 1 0xca832b64579, .done 1 0x8967c45ba32, .done 1 0x49a7325bc86, .done 1 0x8972c63a5b4, .done 1 0xa2473bc6985, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 548], .node 0x6d06d00000000000006d00000000000006206200001801800000000000000000000000000000003d00da008008000000000000000000000000070 [.done 2 0x9a7b32864c582a7b645c39, .done 3 0x92bc3654a783b274ac859638965abc247, .done 3 0x354b7c2869a82574cb63a9349b8a526c7, .done 3 0x4c8a396572b2589473a6bc425b3c8a976, .done 3 0x4237685a9bc4b6a59327c887ab653294c, .done 2 0xa2b9854c6734823cb69a57, .done 3 0x483a7b6c5922a375b89c46739bc4586a2, .done 2 0xb9c8236457ab397c45286a, .done 2 0x78abc45936262b49a873c5, .done 2 0x47598bc623a657328ac9b4, .done 3 0x4a9cb865237928a7c3654b2a368945c7b, .done 2 0x6a3c5b84297b783c5a9246, .done 2 0x84b2c536a79a538b6c4729, .done 2 0x7ac493b58263b96874ca25, .done 1 0x26493abc758, .done 1 0x5a796384b2c, .done 2 0x495276bca83b4257698c3a, .done 1 0x968432b7ac5, .done 1 0x7694a8b532c, .done 1 0x76ab928c543, .done 1 0x32789b6a54c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 578], .node 0x2522520000000000001f00000000000006206200001801800000000000000000000003280000000d2008008008000000000000 [.done 3 0x397a86245cb24536c8a9b74c95683b7a2, .done 2 0xa7b5c86923452364a79bc8, .done 2 0x425639b8a7ca538b2c9476, .done 3 0x26c54b379a8ac9b76328457ab94368c25, .done 2 0x25c6389b74a2648a5cb793, .done 2 0x789465a32cb3b52874c96a, .done 2 0x654832bac7964859b3ca27, .done 2 0xc9a657b348238b6c79a425, .done 1 0x7a3895642bc, .done 1 0x7a98b56342c, .done 1 0x8b2a56493c7, .done 2 0x65a379c482b796ba458c23, .done 1 0x24365b7c9a8, .done 1 0x96c3b8472a5, .done 1 0x43cab275896, .done 1 0x9ab68457c23, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 580], .node 0x6d26d20000000000006d2000000000000620620000180180000000000000328000000328000000008008008008000000000000320 [.done 3 0x967b42ca835497b3582ca6ac42635798b, .done 2 0x634bac752982b79a4568c3, .done 3 0x58946abc7326a759832bc4249abc57863, .done 2 0x32a489c7b56683a4c79b52, .done 1 0x47cba596238, .done 2 0xc52a8769b43ca54892637b, .done 2 0xc6523a89b477c95863b4a2, .done 1 0xc67ba928543, .done 1 0x348b25c6a97, .done 1 0xc82b56943a7, .done 1 0x792c834a6b5, .done 1 0x589ac67234b, .done 1 0x95a62837cb4, .done 1 0xb832c9a7654, .done 1 0x5439b76c28a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 584], .node 0x620620000180000000000000328328000328000008008008008008000000320320320 [.done 2 0xb2943786ac5273bc48956a, .done 2 0xc64785b2a3928a54b3c697, .done 2 0x68597a34bc229867abc345, .done 2 0x542867cb9a39267bca8534, .done 1 0x2684a7cb593, .done 1 0x5346b9a728c, .done 1 0x297c8634ab5, .done 1 0x85c32674b9a, .done 1 0x29345b7c6a8, .done 1 0x459c287a6b3, .done 1 0xcb9a4237568, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 592], .node 0x620620000180000000000328328328000328008008008008008008000320320320320 [.done 2 0x7b632ac5894537986c24ab, .done 2 0x532678a49cb6c32b9758a4, .done 1 0xac974b35682, .done 1 0x58649c327ab, .done 1 0xa568b92c473, .done 1 0x7435629b8ca, .done 1 0x842593c7b6a, .done 1 0x82b7ca54396, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p21 : ∀ c ∈ keys t21, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t22 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 176, 704], .node 0x620620180180000000328328328328008008008008008008008008000320320320320 [.done 2 0x36cb9a478523795bc24a86, .done 1 0xbca45692837, .done 1 0x795c26ab384, .done 1 0x249b8a53c67, .done 1 0x95a748c362b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 832], .node 0x320320000000000000320000000000320320320000180180008008008008008008008008008008008008008008 [.done 1 0xb284576a39c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2240], .node 0x8008008008000000000000542320320 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2368], .node 0x8008008008320000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2568], .node 0x3203200000004b0 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2576], .node 0x320320000000008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2592], .node 0x550008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 176, 2624], .node 0x328008008008 [.done 0 0x0]),
(1, [42, 140, 194, 304], .node 0x80080080080080080000000000000000002421841e06201801800080080080080080080080080080080080080000000000000000000000000000000000000e20c2 [.done 3 0x3468c5ab27934a7c59b28627a5c6b4398, .done 3 0x4b3a859726c48259c673ba2859b46c3a7, .done 2 0x98365274bca437a985c6b2, .done 2 0xc8b69a25437b7958ac2634, .done 2 0x49c7a36258b92b537c4a68, .done 3 0x8a2475b396c67bc5482a39327a459c86b, .done 3 0x2ac8634b59726954b837ca93bc765a482, .done 3 0x5b9476c283a4c26983b7a55968742c3ba, .done 2 0x94c5783ba627a3c6b95842, .done 3 0xc286475a3b989c6a354b2743586c97ab2, .done 2 0x4a836c729b55c24b37a869, .done 2 0xb2a367549c8b7238c5a964, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 530], .node 0x1b11b10000000000001902422426206201e0620180180180000000000000000000000000000000000000000031000000000000000000000000 [.done 3 0xb4a7c65923898c346a725b8a9346725bc, .done 3 0xca9384b7256b295c8734a62c948576a3b, .done 3 0x37c89a4b652348927c5b6aca746b53982, .done 2 0x9ac853264b727a684cb359, .done 3 0x89427b356ac48237a56cb9784cb63a259, .done 2 0x65b298ca47348a5cb69237, .done 3 0x837c29ab5648327495cab6a5bc7823946, .done 3 0xb3c864952a7bc75386a492529ba87c463, .done 2 0x839675acb244298a7b6c53, .done 2 0x5a473b986c2c7283596ba4, .done 3 0x6b5a2873c497a5382c9b464398a72b56c, .done 2 0x964ab825c37386ba7542c9, .done 2 0x26597b384ac697a2bc5384, .done 2 0xb825674ac39ca9832654b7, .done 2 0xca35498276b62cb453798a, .done 2 0x5c6a243987b6c538274a9b, .done 1 0x3624598a7bc, .done 2 0x7a6c832b594c97a2538b64, .done 1 0xab9753264c8, .done 2 0xb96c835a742ac9b6538472, .done 2 0x93ab465728cba48c372695, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 532], .node 0x6316310000000000006312422426206201e06201801801800000000000000000ea0000000000000000000000080000000000e2000000 [.done 3 0xb3c9586a274429a6b83c755962cab3478, .done 3 0x9b6c527a3844259b37a86c32a68579cb4, .done 3 0x6c875932ba4392ca4b7685b8c69a73254, .done 2 0x8359bac2476724b965a3c8, .done 3 0xb5687c294a33684cb2a795a56c728b439, .done 3 0x9a3267c4b85a863b45792c83cb6a54972, .done 2 0x6c34785ab928759b3c2a46, .done 2 0x3729c54b86a2384b59ca76, .done 2 0x32a95b648c77382cb54a96, .done 2 0xc6b43572a894a9b856c237, .done 3 0x6938c752b4ac967853b42ab2674358a9c, .done 2 0x387a2cb4659b9a847623c5, .done 2 0x592a6bc3487b9c4235786a, .done 2 0x45c68927ba3349a8cb6275, .done 2 0x2c487b59a63653a7428cb9, .done 2 0xca5b679823474bc3a58962, .done 2 0x6b28ca53947c427a65b839, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 548], .node 0x6d06d00000000000006d00000002422426206201e06201801801800000000000000ea0ea0000000000003d00000080080000000000e2000000070 [.done 3 0x5ca943287b678562c349ba35b9a8c6472, .done 2 0xc698b53a2474759862cb3a, .done 2 0x5c964a782b3b724965a3c8, .done 2 0x9c237a4658b2a8479b5c36, .done 3 0x94b82c736a576495c23a8bc3847a2956b, .done 2 0xca946327b58472b5a963c8, .done 2 0x6284b573a9cc63827a594b, .done 2 0x9ba563c82749c7a462583b, .done 2 0x2b7a635984c279ba568c34, .done 2 0xb87543a29c68cb3762a945, .done 2 0x46723ab589ca259b4768c3, .done 2 0x378c5a42b699b24c75836a, .done 1 0x8b547a9c236, .done 2 0xc7a8b2356498bc59a34276, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 560], .node 0x1902422426206201e06201801800000000000000ea0ea0000000000000ea0080080080000000e20e20000e2 [.done 3 0xc4689b735a2a5c6b82749346328b5c97a, .done 3 0x5a984cb672373284659bac674b9835ca2, .done 3 0x8cb925a647348a5cb362975894c27a6b3, .done 2 0xc62a89543b73b279845ca6, .done 2 0x74823a6c5b9c697ab23548, .done 2 0x6c7ba325984a34c789526b, .done 2 0x5986c23a4b72c763a5849b, .done 1 0x67b493ac582, .done 1 0x9378a65b2c4, .done 1 0x596723c84ba, .done 1 0x9c3a28547b6, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p22 : ∀ c ∈ keys t22, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t23 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 194, 584], .node 0x1f00002422426206201e06201801800ea0000000000ea0ea0000000000080080080080080000000e20e2000000 [.done 3 0xab9c3675248c7682395ba4483756c2ab9, .done 3 0x382b9547ca6897ab342c6534b6895ca72, .done 3 0x6b7c9528a34a9c254368b77389624cab5, .done 3 0x65b92c8347a673a9b5842c42a7986bc53, .done 2 0x892ab54c673623a597b4c8, .done 2 0x867542bc93a8ab245967c3, .done 2 0x98cb574326a467c3529b8a, .done 2 0x23a6bc748955c43928ab67, .done 1 0x6395c847ba2, .done 1 0x52b46c7a983, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 592], .node 0x2422426206201e06201801800ea0000000000ea0ea0ea0000080080080080080080000000e20e20e2 [.done 2 0x38a7b954c62652bc89347a, .done 3 0x3c96a8b75424a72835c9b6923a87c4b56, .done 2 0xb6c84253a79cb83495726a, .done 2 0xa58394c627b35a784bc269, .done 1 0x76b2a538c49, .done 1 0x5348cb27a96, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 656], .node 0x6402422426206201e01801801800ea0ea0000000ea0ea0ea0080080080080080080080e20e20000e20e2 [.done 3 0x92c64b7a358a3c2895476b427a58369cb, .done 1 0x2ba6789543c, .done 1 0xa48b5c69237, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 784], .node 0xe20e20e20000000000e20e20000000e20e20e20e26201801801800e20e2008008008008008008008008008008008008 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 2568], .node 0x4b04b0 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 194, 2576], .node 0xea000000008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 304], .node 0x8008008008008008320320000000000000000184000180008008008008008008008008008008008008000320320320000320000000000000320000000320000 [.done 3 0x574c623b98a7824acb3659c58927a3b46, .done 2 0xb6952c3a7485a63cb87249, .done 2 0xb8c723a549626597c4a3b8, .done 3 0x67b48a32c953b957c24a86983a64b5c27, .done 2 0xc86b973452a759b864ca23, .done 3 0x36ab829c547bc946a5872334857a6b92c, .done 3 0xc289367b54ac37a926584b79a543862cb, .done 2 0x75ac296b4835427b8963ca, .done 2 0xa324c86b7598b63572c9a4, .done 1 0x65a32b8c479, .done 1 0xb276a8594c3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 322], .node 0x80080080080080080000000000000000001e42671841e0180180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 2 0x49a36c8b257387a5c62b49, .done 3 0x624759a3cb87a8c632b495834967ca25b, .done 2 0x96287ca345b3c2578a49b6, .done 2 0x3245ab76c98274598bca36, .done 3 0x8c274b93a658c7a365924b572c63b984a, .done 2 0x492bac768357c9536b48a2, .done 3 0xc2a8473596ba69b472835cb8629543c7a, .done 2 0x387b659c4a2287a345c6b9, .done 2 0x47a5c9326b826389c547ab, .done 2 0xb895a6432c7486957a3c2b, .done 3 0xc2789a3564bc8634597ba23658b74ac29, .done 2 0x9b472a85c63b859743ca26, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 324], .node 0x80080080080080080000000000000000006c66206206c6180180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0xb49a835672c6bc5347298a83b94762ac5, .done 2 0x9c24583b76a42a789c5b63, .done 3 0x96c2a5b8347ab47639852c672c9ba4835, .done 2 0x32b894a76c5697bca23845, .done 3 0x96c4a2538b76c9453a78b29468cb3a752, .done 3 0xc684a9723b5726abc53498c76b453298a, .done 2 0x5297a4c638b32856b47c9a, .done 3 0x36a84c5729b67c85ab42936c298ba7435, .done 3 0x74a98c23b566c54b9a7382bc972468a35, .done 2 0xa639754bc2882c6b9345a7, .done 2 0x265a349b87c57b9a8236c4, .done 2 0x268495c37ab23b5c9468a7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 328], .node 0x80080080080080080000000000000000001e46201e0180008008008008008008008008008008008008000000000000000000000000000000000000 [.done 3 0x28c79b53a64b6ac8295734acb52394678, .done 2 0xab5c62349872a574bc9368, .done 2 0x4b792c63a586729cb5a438, .done 2 0x6b239c574a8574b8a93c26, .done 3 0x95b2c4837a6c7953ab84266523b79c84a, .done 3 0xa3b79642c8549a8cb25736b49a63852c7, .done 3 0x983c42b5a67823abc574963749c68b25a, .done 2 0xb6a37452c9868c529a734b, .done 3 0x2a953847b6c5b3689a724c3687c2a459b, .done 2 0x9a763c5248b95638cb2a74, .done 2 0xc698b2437a563c95a7248b, .done 2 0x76c2b5a4839562a8b473c9, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 530], .node 0x1b11b10000000001f0190000000620620000180180000000000000000000000000000000000000000031000000000000000000000070 [.done 3 0xba6378c2495a46c35b9827c6a743295b8, .done 3 0xb9c687a324585c92634b7ab298435ca76, .done 3 0x386a792cb5473c59468ab278cb23a5469, .done 3 0xb73c46a8295b8924567ca33496ca8b725, .done 3 0x69cb24a738592a7c5b346837942568cba, .done 2 0x34a7c5269b8759b8624ca3, .done 2 0x26a5c348b79462ca8b7593, .done 2 0x68a375cb294a53b687c429, .done 2 0xc687253a9b4c39b78654a2, .done 2 0xc3a7482965b468c95ba237, .done 2 0x495abc36872c84369b52a7, .done 2 0x387a5c24b694b985a6723c, .done 2 0x72c459a863bc7a532894b6, .done 2 0x34ac9265b8772483ac6b95, .done 1 0xa4c36752b98, .done 2 0x2c4a358769b48a6937b2c5, .done 1 0xc6a5728b943, .done 1 0x3c5928a47b6, .done 1 0x79b3c2a4568, .done 1 0x378ab924c65, .done 1 0x98bc7a23546, .done 1 0x8943a2b576c, .done 1 0x35b9a68427c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p23 : ∀ c ∈ keys t23, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t24 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 208, 532], .node 0x6316310006a00000006310000006206200001801800000000000000000000000000000000000000000080000000000000003a0000000 [.done 2 0x98a37cb62544526c3b897a, .done 2 0x3b89645ac27b63c27458a9, .done 3 0x86a9452c3b76a92b38c475793cb4258a6, .done 2 0x3a5cb6978247c98234a6b5, .done 2 0x452a38b967c3c768b9425a, .done 2 0x483abc95762b63582c479a, .done 2 0x9b265ca73843a8bc459276, .done 2 0x37a96b4825c458b7c6392a, .done 2 0x6c825974ab3a578b962c43, .done 2 0xc9a57432b86826ca37459b, .done 2 0x43a756c298b428c7ba5963, .done 2 0xa579b326c84cb24365798a, .done 2 0x846a37cb29524b5a63897c, .done 2 0x673954a2bc867859ac3b24, .done 2 0x9584367abc24a956c2837b, .done 1 0xb98645237ca, .done 1 0x429385bac76, .done 1 0xbc5389246a7, .done 1 0x6a4c87239b5, .done 2 0x5394b768ca2a4638b925c7, .done 1 0x857a9246b3c, .done 1 0x4b52ca83967, .done 1 0x37b9c48a256, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 548], .node 0x6d06d00000000000006d00000000000006206200001801800000000000000000000000000003d00da000008008000000000000000070070 [.done 3 0xc3b279584a652a3b49687c635c9a4278b, .done 3 0x7b83c26549a397ac625b849684372c5ba, .done 2 0x89ac6b735422a3c598b764, .done 2 0xcb86352497aa72c68b3594, .done 2 0x5923ba6c4788b4a5927c63, .done 2 0x4ab78c69235632458a79cb, .done 2 0x379ab4865c23465a78b2c9, .done 2 0x8457b92ac3658b924a63c7, .done 2 0x9c8b267354a49328b75c6a, .done 2 0x563c27a98b434c6298ba75, .done 2 0xac326578b49c27b8365a94, .done 1 0x857b3962ac4, .done 2 0x95a7b428c365b49a76238c, .done 1 0x27385a94c6b, .done 1 0x7945382ca6b, .done 1 0x726c4ba8935, .done 1 0x73a546982bc, .done 1 0x7a26b83c549, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 560], .node 0x190000000620620000180000000000000000000000000000000000008008008000000000000000000000000 [.done 2 0x57a9c48b263765b3248a9c, .done 2 0xc734895ab628a394c72b56, .done 3 0x532867ab94cc287b563a947a8642593cb, .done 3 0x5847b6c9a2343a798265cb32978b5ac64, .done 2 0x423ac87b659cb72849a536, .done 3 0x3b587942ca6a236cb857945c34679ba82, .done 2 0x7425ac8b3963a89b742c56, .done 2 0x89b65c42a737a6c834b592, .done 2 0x9652738ba4cc36b7a84295, .done 2 0x26b4a835c978b472359a6c, .done 2 0xb9a687542c3c572a38b496, .done 2 0xb9c6748a53242379b56c8a, .done 2 0x294b5ac68372a985b6c347, .done 1 0x92ab7c63548, .done 1 0xb4c79a58623, .done 1 0x9b2584c73a6, .done 1 0x2536c8ba479, .done 1 0x7268c45b9a3, .done 1 0xac6728495b3, .done 1 0x7896bca2453, .done 1 0x62b354a879c, .done 1 0x7c324b9865a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 578], .node 0x2522520000000000001f00001900000006206201e01801800000000000000000000000000000d2008008008008000000000000000 [.done 2 0xab953827c64c694853ba27, .done 2 0x42bc5936a78325b7c864a9, .done 2 0xa3c5296874bb7a56942c38, .done 3 0x32c5ab874967b263c5a9844c597ab8362, .done 2 0xc8b63a59472435c976b8a2, .done 2 0x5897bc4632a6578239c4ba, .done 2 0x2c5793a846b4c3279a568b, .done 2 0x4ba37c589263782a94bc65, .done 1 0x485b9a2367c, .done 2 0x96345cab287859c2b637a4, .done 1 0x7b635c4a829, .done 1 0x92b5746ac83, .done 1 0xa456328b7c9, .done 1 0x48a3b57926c, .done 1 0x38a6cb42597, .done 1 0x8b59276c3a4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 580], .node 0x6d26d20000000000006d2000000000000620620000180180000000000000000000000000000008008008008008000000000000000000 [.done 2 0xb56c72a834975c286b3a49, .done 3 0x567849a3cb29b28437ac56a8253cb4967, .done 3 0x463a52cb7989c4a582376b4253a79b8c6, .done 2 0x37549b628ca48a65923bc7, .done 3 0x8379ab25c46ca236849b5739b457ac286, .done 3 0x279ab83c5647ba5698c324a26c954783b, .done 2 0xa67c83549b2a7b396c2548, .done 2 0x4576ab8c3925674a3829bc, .done 2 0x8a7b62395c48942a5b6c73, .done 2 0xa25897c34b6385c62b74a9, .done 1 0x38a275b946c, .done 2 0x8397ca25b4685b3a79462c, .done 1 0x675c9a8342b, .done 2 0x9bc2465873a69a23847bc5, .done 2 0x9c427a385b67ac694238b5, .done 1 0x6a8935c4b27, .done 1 0x47269acb385, .done 1 0xc782a563b49, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p24 : ∀ c ∈ keys t24, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t25 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 208, 584], .node 0x1f00000000006206201e0180000000000000000000000000008008008008008008000000000000000000 [.done 3 0x48b57c9a2369b468732ac55637c4b98a2, .done 2 0xc7659ab4328792c6843ab5, .done 2 0x5793ba628c4527b48c6a93, .done 2 0x246bc9837a5324b56897ac, .done 3 0xb68a7294c53928a5467bc3497c2a3b586, .done 2 0x3ba4527c8964a7b2c39865, .done 2 0x3ca67582b948a7642c359b, .done 1 0x28bc346a759, .done 1 0x5794ca2b386, .done 1 0x8736cb592a4, .done 1 0x6b2798c3a54, .done 1 0x52c6b743a98, .done 1 0xc836a7b4952, .done 1 0x627ba43c598, .done 1 0x367ba528c94, .done 1 0x52c768a93b4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 642], .node 0x2802800000000000002800000000000000000006206200001801800000000000001001000000080080080080080080080000003a0100100 [.done 2 0xa72c8395b6487543ca6b92, .done 3 0x7bc2385a649cb3a5987462246c83ab597, .done 2 0xb952ca3876438c975462ab, .done 1 0x62a794b3c58, .done 1 0xc876a95342b, .done 1 0xa2497b83c65, .done 1 0x4c2a65b3798, .done 1 0x48a367b59c2, .done 1 0x532a4c9786b, .done 1 0xca675b24839, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 672], .node 0x620620180180000000000000000000008008008008008008008008000000000000000 [.done 2 0x6a948375c2b95b27863ac4, .done 2 0x546b9a283c754b76392a8c, .done 2 0xa2b7694385c872cb3a9456, .done 2 0x348ac697b52873a492b5c6, .done 2 0x8675924a3cb84b7c32596a, .done 1 0xb95c472a836, .done 1 0x9c285ab3746, .done 1 0x459ba837c62, .done 1 0x39b6a57c824, .done 1 0x2c98374ba56, .done 1 0x34a7968b2c5, .done 1 0x397856c24ab, .done 1 0x7a3596842bc, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 770], .node 0x284284000000000000284000000000000000000620620000180180000000000000104008008008008008008008008008 [.done 2 0x4ac7569328b534687c92ab, .done 1 0x3a879652c4b, .done 2 0x6b592748ac34c3697b582a, .done 1 0xab25394687c, .done 1 0x9632a58c4b7, .done 1 0x2394b658c7a, .done 1 0x24987b356ca, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 772], .node 0x7047040000000000006a0000000000640000000620620000180180000000000000008008008008008008008008008008 [.done 2 0x3b5a862c947478bc35a269, .done 1 0xc934b25687a, .done 1 0x27bc5836a94, .done 1 0x7ca4583962b, .done 1 0x2496c8a75b3, .done 1 0x58632ca4b79, .done 1 0x564b38a2c97, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 776], .node 0x6a0000000000000000620000180180000000000008008008008008008008008008008008 [.done 1 0x7295a4836bc, .done 1 0x7b8c2369a54, .done 1 0x8a7b965342c, .done 1 0x7869432ca5b, .done 1 0x658c943a72b, .done 1 0x845c27a6b93, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 784], .node 0x6a2000000642000000620000180180000000008008008008008008008008008008008008 [.done 1 0xc967453b82a, .done 1 0x958a42c67b3, .done 1 0xc5326ab8974, .done 1 0x348a7659c2b, .done 1 0x429b63a857c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 800], .node 0x6206201e0180180000008008008008008008008008008008008008008 [.done 1 0x364a89c2b57, .done 1 0xb4236c987a5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 832], .node 0x6206201e0180180008008008008008008008008008008008008008008 [.done 1 0x6b59a43c827, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 2336], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 2368], .node 0x8008008008000000000000 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 2568], .node 0x7d00004b04b0 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 2576], .node 0x8 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25 : ∀ c ∈ keys t25, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t26 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 208, 2592], .node 0x550008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 208, 2624], .node 0x8008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 530], .node 0x1b11980000000001f01901e46201842461e0620180180180000000000000000000000000000000000000000031000000000000000000000070 [.done 3 0xac4795b28365498ab673c2348b2957a6c, .done 3 0xa7b38495c6258ab6c4392754ab23679c8, .done 3 0x52634897cbab468357c9a287493256cba, .done 2 0xc4a39b5278692acb836547, .done 3 0x7495cb3862ac78a9b536247a8c23b9654, .done 3 0x3c9a58b62744a2b89c3657a783b965c24, .done 2 0x328597a6bc4b89c2a34576, .done 2 0x249b68ca753843b57a6c29, .done 2 0x83a5c76492b7948c32a6b5, .done 2 0x2794a3c658b67c3524ba98, .done 2 0xc5427b683a9896bc2a3745, .done 2 0x5c389b76a24597a26cb348, .done 2 0x7bc3569248a3245897acb6, .done 2 0x39c67ba4528ac472835b96, .done 2 0x36cb247a859c8a6579324b, .done 2 0x95a23bc487689c756b3a24, .done 2 0xb642937ca58327a6b5489c, .done 2 0xc93ab4786257c9a652843b, .done 2 0x4528c93ab67ac28479563b, .done 2 0x28954bac637ac47362598b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 532], .node 0x6316310006a00000006311e46201842461e06201801801800000000000000000000003aa000000000000000008000000000000100000 [.done 3 0x5783b42ac96264a9783c5bc5872436b9a, .done 3 0xcb29a573864735984c2ab642c936b8a75, .done 3 0xac9476538b2736c948a5b28259bac4673, .done 3 0x3495276bac85c7689a324bac9b2435786, .done 2 0x2b84a9376c524835b796ac, .done 2 0x67cb4a835922798b6c534a, .done 2 0xc82ba3546979b54238c7a6, .done 2 0x392467cba85a7952c86b34, .done 2 0xa6329bc4875c9a758326b4, .done 2 0x28a36b54c79b9a87c53624, .done 2 0x92a3c4b5687765923b8a4c, .done 2 0x749653b2ac8ab748c95236, .done 2 0x7952a34cb869bc6283547a, .done 2 0x9b42a7583c62695a378bc4, .done 2 0xacb396275487632594acb8, .done 2 0xa73b9658c243a2cb586497, .done 2 0x8b3c425697aa7bc8952634, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 548], .node 0x6d06d00000000000006d00000001e46201842461e062018018018000000000046e000000000000000070070000008008000000000000000070070 [.done 2 0xcb43982a67523984a5c6b7, .done 3 0x2758ab4639c94a73c2b568347a859c26b, .done 3 0x45bc9378a2658673ac24b9839b746c5a2, .done 3 0x2943ca6b578935a427bc86734a5c28b69, .done 2 0x362548b7ca9427bac59863, .done 2 0x8bc359a4627564a3827c9b, .done 2 0x4b37a6c52985ac8b734269, .done 2 0x9ac572864b332897a5c6b4, .done 2 0xc26579438babac29463785, .done 2 0x59c8b463a27672b54a93c8, .done 2 0xa4985c62b379c4ab635782, .done 1 0x43985bc27a6, .done 2 0x548a2c793b623b89745c6a, .done 2 0x839ac6452b75672a9b3c84, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 560], .node 0x1980000000001901e46201842461e0620180180000000000000000000000000000000000008008008000000000000000000 [.done 3 0xb37c689a254b6c93a45728623a45897bc, .done 3 0xb357c26a894245c9ab73869786cba4235, .done 3 0x738524c9a6b9c2573a486ba498b6253c7, .done 2 0x38c79a54b26b9c634287a5, .done 3 0xc4a379628b5546cb7a892376a29583b4c, .done 2 0x364ab2c9587b3c652a4798, .done 2 0xa973b4c8562ac85429736b, .done 2 0x6c7a53928b45863b92ca74, .done 2 0x7ac532968b4623b457a9c8, .done 2 0x3b679c542a84732b869c5a, .done 1 0x7c956b8a243, .done 2 0x38642cb5a798b7a94c2563, .done 2 0x4587b92c36a792ca35b486, .done 2 0x438b796c2a5843b6a25c79, .done 1 0xca6392857b4, .done 1 0xc8b2a964753, .done 1 0x48c253a697b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 580], .node 0x6d26d20000000000006d20000001e46201842461e0620180180180126000000126000000000126000000008008008008126000000126000126 [.done 3 0x562c49ba387457b8a23c6976a52b384c9, .done 3 0x3a9b2c76845425a867bc9347c23b5986a, .done 2 0xb74ac529683425b63a897c, .done 2 0x43c279a65b875b24c69a83, .done 2 0x862c549b37a46a932875cb, .done 2 0x62ba7c43598c4926873ab5, .done 2 0x43c68a275b92c693458a7b, .done 2 0x3864a7c25b9283c9b46a57, .done 1 0x96b28453a7c, .done 1 0x2a6b4c78539, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 584], .node 0x1f80000000000001f00001e46201842461e0620180180000000000000000000000000000008008008008008000000000000000000 [.done 3 0x7cb9846a523b45a367c829947568b32ca, .done 2 0x6a8b975423c742bc53a869, .done 3 0x4c62539a7b83429bc85a7698b42ac6375, .done 3 0x2c7a65b98433a7256c84b9bc9758342a6, .done 2 0x237a596cb84652387c9b4a, .done 3 0x5b97362a8c47568ba342c9cba24583679, .done 2 0xb73c854926a3627a8c4b95, .done 2 0x675ac8924b3b92ac573468, .done 2 0x467c58b2a93425b78ac639, .done 1 0x37cb9852a46, .done 2 0x8975c3642ba293b6c8a745, .done 2 0x9286a35bc747ba56c49283, .done 2 0x468ab2973c5bc79a523468, .done 1 0x43c9ba28576, .done 1 0xa298bc75346, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p26 : ∀ c ∈ keys t26, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t27 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 322, 592], .node 0x1f01901e46201842461e0620180180000000000000000000000000008008008008008008000000000000000 [.done 3 0x4c9268357ab7458a93c26b459a3bc6872, .done 3 0xc27b9a458366284975ba3cc37856924ab, .done 3 0x8649c7b532a5842bac7963c24a738965b, .done 2 0x3c5976a284b6c87b4a5293, .done 2 0x82b95c4a6738346a72b95c, .done 2 0x6958234ca7b5376c4a298b, .done 2 0xbc789543a26435a98c6b72, .done 2 0x458b9c6723a754ac26b893, .done 2 0x295a8c6b734453a9782bc6, .done 2 0x5a2cb973684c29a846b735, .done 1 0x7b468925a3c, .done 1 0x5ab867942c3, .done 1 0x59cb742a638, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 642], .node 0x2802802ae0000000002802a60000000001e42671842461e0620180180180000000100100000000000008008008008008008008000100100100 [.done 3 0xa38b5247c696832ab57c49b27a843659c, .done 2 0x4a839c2b5672948b367ca5, .done 2 0x4ac5872369b9648a5c2b73, .done 2 0xa2c6b89743546b832ca795, .done 2 0x37924bc6a8579a26cb3485, .done 2 0x876c49b253a897b3524c6a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 656], .node 0x6480000000006401e46201842461e0180180180000000000000000000008008008008008008008008000000000 [.done 3 0x5b689723a4cac2b34679583b8259476ca, .done 2 0x27c48536ba96235b78c94a, .done 3 0x3c948657ba263ab89475c26c9ba523748, .done 1 0xc8b7956a243, .done 2 0x6374ca2b5986ca4897253b, .done 2 0x28a5764c9b3497bc3256a8, .done 1 0x94b3a2586c7, .done 2 0x8425a9b36c7368425ca9b7, .done 1 0x29c7836a4b5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 672], .node 0x2c62a60000001e4267184246620180180180000000000000000008008008008008008008008008000000146 [.done 2 0x892bac7634527596a8cb34, .done 2 0x32b648a95c789324a65cb7, .done 2 0xa4b862c73597648529b3ca, .done 2 0xbc892547a6373a2896cb45, .done 1 0x43765b82a9c, .done 1 0x86c2475a9b3, .done 1 0x5cb96a74832, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 704], .node 0x2ce0000000000000002c60000000001e42671841e062018018018000000000014e008008008008008008008008008008000000000146 [.done 3 0x6259c834ba7658a32479bca46b957c832, .done 3 0x24bca976538546c9823ba7295c63a4b78, .done 2 0xbc59276843a3a29bc86457, .done 2 0xb74a269835cc6432b57a98, .done 1 0x3cb79a42586, .done 1 0x7a6c834b592, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 772], .node 0x7046a80000000000006a00000000006401e46201842461e0620180180180000000000008008008008008008008008008008008 [.done 2 0x3ba649587c29b6a384527c, .done 2 0xc92748b356aa3b5842c976, .done 2 0x635984b2a7c736b9ca5842, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 776], .node 0x6a80000000000006a00000000001e46202461e0620180180180000000008008008008008008008008008008008008 [.done 1 0xa6837b954c2, .done 1 0x7ac356b8924, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 784], .node 0x6a00000006401e41842461e0620180180180000008008008008008008008008008008008008008 [.done 1 0x294ba75c368, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 800], .node 0x2ae0000000000002a60000002671842461e0620180180180008008008008008008008008008008008008008008 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 2568], .node 0x6404b0190190 [.done 0 0x0]),
(1, [42, 140, 322, 2576], .node 0x558008 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 322, 2592], .node 0x5ee0001f0008008 [.done 0 0x0]),
(1, [42, 140, 328, 530], .node 0x1f81b11980000002131f01901e46206821e06201801800000000000000000000001080000000000000780310000b5000000093070 [.done 3 0x5c7a2498b638395ca74b26256a39c847b, .done 2 0x2675489bac3b236c457a98, .done 2 0xc2a6b8753948749a2c5b63, .done 2 0x83c427ab9652a6b8c35479, .done 2 0x2ba6379c5843b68a5c4972, .done 2 0x82cb76453a927b9a65c483, .done 2 0xbc76a83459287bca352496, .done 2 0x64ca593827b43786a5c9b2, .done 2 0x69a285cb4733ba547982c6, .done 2 0xc76b8342a59ab23958647c, .done 2 0xc793a5b24869b36a5c2874, .done 2 0x4273a98b65c84cb76923a5, .done 2 0x73b82c6a594786259a4c3b, .done 1 0xa2358b4c697, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p27 : ∀ c ∈ keys t27, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t28 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 328, 548], .node 0x6d06d00000000000006d00000001e46206821e0620180180000000000000000000000000000070070000008008000000000000000070070 [.done 2 0x356274a8cb929a7bc64538, .done 3 0x28694c7a35b825ab6c4397583694cb27a, .done 3 0xb2c549a8736825a6c97b43c6a59b23748, .done 2 0x32596ba7c48382ab5674c9, .done 2 0x4ba67c8253924a8b96c537, .done 2 0x85bc624937a98b7ac43652, .done 2 0xca82b67395447539acb286, .done 2 0x246a58b37c9892ab3c7564, .done 2 0xb32c49a768587492b3c5a6, .done 2 0x859ab3762c4ab84659c237, .done 2 0x23b98476a5cc983762a4b5, .done 1 0xc9847b2a365, .done 2 0xc5834a29b6737a569bc248, .done 1 0x534c698a27b, .done 1 0x9cb425376a8, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 560], .node 0x1980000000001901e46206821e0620180000000000000000000000328000000000008008008000000000320000000 [.done 2 0x2ba654c7839c28b5936a74, .done 3 0x72985b6a4c35c89247a6b3a273954b68c, .done 2 0x46235c879ab835764c9ba2, .done 3 0x5827ab36c499ca3427856b53a698b4c27, .done 2 0x3985c64a27b27b43c965a8, .done 2 0x27653c4a9b8ab52c498736, .done 2 0x69b2c48357a34659bc2a87, .done 2 0x82c35647ba9492357c8b6a, .done 1 0x4b2a93675c8, .done 1 0x376b94c285a, .done 2 0xca342697b856c82957b4a3, .done 1 0xc863975b4a2, .done 2 0xca978435b6297563c842ab, .done 1 0x63c27b598a4, .done 1 0x463a589bc27, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 578], .node 0x2521f80001980000001f02731901e46206821e06201801800000000000000000003283280000d2008008008008000000000000320 [.done 3 0x2b5836794cabc852439a67683b594ca27, .done 2 0x6723cb589a4326b85a749c, .done 2 0x3658294ba7cc26b948375a, .done 3 0xc459a3268b768397b254ca7b58c63a492, .done 2 0xc936b85724a596ba2378c4, .done 2 0x7c2463a958bc8a3654b792, .done 2 0x9c8643257ab7a48cb32965, .done 2 0x5248cab76935a87b6c4329, .done 2 0x9ba238c654779c24a836b5, .done 2 0x89cb327a6459a35c47826b, .done 1 0xab39258c764, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 580], .node 0x6d26d20000000000006d20000001e46206821e0620180180000000328000000000328328000008008008008008000000000000320320 [.done 2 0xab247963c58375a69bc248, .done 2 0x3a6c25748b934928ba56c7, .done 2 0x8a732b59c64367a9c4285b, .done 3 0x36527bac894324b9768c5a624ba35798c, .done 2 0x2758439bac6639c74a285b, .done 2 0xa823c49b7653a7bc264859, .done 2 0x6839524cab72ac3b469785, .done 2 0xa37895c46b26cb94a27358, .done 2 0x93675a42cb8bc4a6359278, .done 1 0xa4c2b876935, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 592], .node 0x1f01901e46206821e0620180000000328328000000328328008008008008008008000320320000320 [.done 2 0x379a5c826b4326a48759bc, .done 2 0xcb286a75943a9b78c42536, .done 1 0xb4a8962c735, .done 2 0x64ab8c5792385b6492c73a, .done 1 0xc2b683947a5, .done 1 0x7359bc2a864, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 672], .node 0x3203200000000000003200000000001e4320682320180180320320320320000008008008008008008008008008320320320 [.done 2 0x2b45a89763c89c4b32a765, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 704], .node 0x1e46201e0620180180000328328328008008008008008008008008008008000320320320 [.done 2 0x6283975b4ca3a79bc42856, .done 1 0x5b278a369c4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 2576], .node 0x3203200001f8008 [.done 0 0x0]),
(1, [42, 140, 328, 2592], .node 0x1f0008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 328, 2624], .node 0x328008008008 [.done 0 0x0]),
(1, [42, 140, 336, 530], .node 0x1f81b11980000002131f01901e41846820006201801800000000000000000000001080000000000000780310000000b5000000000093070 [.done 3 0x9a7853cb462983cba6547254689b7a3c2, .done 2 0x569a4b2c387ca693875b42, .done 3 0xc6a9b8547323c5872a964b5ab73c29648, .done 2 0xa258b43679c36c4852ab79, .done 2 0x426cba5987326a54bc3879, .done 2 0x89547a632bc87439a2c5b6, .done 2 0x2b6a74983c5c7958342a6b, .done 2 0x6c93a4582b7632c7a9458b, .done 1 0x4ba73258c96, .done 2 0x743b5986a2cac42957638b, .done 2 0x6254a3b789c492a85bc376, .done 2 0xc6a8329b547b75a89326c4, .done 1 0x9273c68b45a, .done 2 0x364c5ab7289357a862c9b4, .done 1 0x56b294ca873, .done 2 0x5c83b92746a4395a7b826c, .done 1 0x9b5c367a482, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p28 : ∀ c ∈ keys t28, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t29 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 336, 548], .node 0x6d06d00000000000006d00000001e4184682000620180180000000000000000000000000070070070070008008000000000000000070070 [.done 3 0x3c845a9276b2436879ba5c3c47289b5a6, .done 2 0x53b926847ac425b93a687c, .done 3 0x45c7a38269b372b84ac5968b43c6a7295, .done 3 0x6a92457c8b3a752864c93b3896a5bc427, .done 2 0x968c37b42a527a5c34b968, .done 2 0x923758bac462938c46b7a5, .done 2 0x5968c42b37ac86ab295347, .done 1 0x79a43562bc8, .done 2 0x5b47689ca2342938ba765c, .done 2 0x723ba9658c428346c9ba57, .done 2 0xb47c38a5962894a3267bc5, .done 1 0x7ab56c92834, .done 2 0x73ba648259c2983674bac5, .done 1 0xa483cb26795, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 560], .node 0x1f80001980000000001901e4184682000620180000000000000000000000328000000000008008008000000000000320000000000 [.done 3 0x42ac869573b23867a94bc55b8a746932c, .done 2 0x36cb48a92574258a9b7c63, .done 2 0x95c632a87b458246c3a97b, .done 2 0x76ba853c4296759432cab8, .done 3 0x49b8326ac57b8c532a76495c869a7234b, .done 2 0xa62c79b43589c3457a628b, .done 2 0x245a6c9b8373c28794ab65, .done 2 0x3276a8b59c4a7c8693524b, .done 2 0x2c9578b346a438b567a92c, .done 2 0x2a7c8435b6923cb8a74965, .done 1 0x3b65c47a289, .done 2 0x67bc9a354282845937cba6, .done 2 0x4a839576c2bba973528c46, .done 1 0x25b8a76c439, .done 2 0xba987346c52862b3c5a974, .done 1 0x8a75b94326c, .done 1 0x92546c7ab83, .done 1 0x47859b6c2a3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 578], .node 0x2521f80001980000001f02731901e41846821e06201801800000000000000000003283280000d2008008008008000000000000320 [.done 3 0xa46785c29b3a284b75c963627cb8a4953, .done 3 0x983c526ab4768cb3942a57a4b532869c7, .done 2 0x26b97a34c8532a6975b4c8, .done 2 0x25b69a7c834a5746cb3829, .done 2 0x5c6a3872b49724bac96583, .done 2 0xc479835b62a2378a9b6c54, .done 2 0xc7495a8b3265cab8742396, .done 2 0xa47c6289b535239a7486bc, .done 1 0x7645cb2938a, .done 2 0x4b8659c3a72672c48b593a, .done 1 0xcba57683249, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 580], .node 0x6d26d20000000000006d20000001e4184682000620180180000000328000000000328328000008008008008008000000000000320320 [.done 3 0x8692435bc7a4ba2657c398a7328bc5469, .done 2 0x2759c6a4b38538ab9c4672, .done 2 0x236a5748c9b34256abc879, .done 2 0x32854acb7968b29c3745a6, .done 2 0x68b53a7c429b3495a2c768, .done 2 0xb43ac897265437ca5b6982, .done 2 0x378ab5926c4975bc483a62, .done 2 0xb2c6a498753ca5b4326978, .done 1 0x89675234acb, .done 1 0x29386ab5c47, .done 1 0x4723b6c85a9, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 584], .node 0x1f80001980000001f00001e41846821e0620180000000328328000000328328008008008008008008000320320000320320 [.done 2 0x439b7c8a65296b247358ca, .done 2 0x9c73b56824a425c678b9a3, .done 2 0xb4a87c5923684c2b37659a, .done 2 0x39c54a6b7825b2783a649c, .done 1 0xb9358a64c27, .done 1 0x7c46a98b235, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 672], .node 0x3203200000000000003200000000001e4184682320180180320320320320000008008008008008008008008008320320320 [.done 2 0x79b536ac42894bc5728a63, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 704], .node 0x1e41841e0620180180000328328328008008008008008008008008008008000320320320 [.done 2 0xbc928567a43297c4b863a5, .done 1 0x2b76a3c5849, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 2576], .node 0x3203200001f8008 [.done 0 0x0]),
(1, [42, 140, 336, 2592], .node 0x1f0008008 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 336, 2624], .node 0x328008008008 [.done 0 0x0]),
(1, [42, 140, 530, 584], .node 0x1f81b11980000001f00000006206200000006201801800000000000000000000000000001080000000000000780310000b5000 [.done 3 0xa5c342986b7a89b5c7623473462a985cb, .done 3 0x23748a95bc67c94286b3a58942c3ba765, .done 2 0xb94a35c8627682ca39b475, .done 2 0xa6cb7429835a4b378c6529, .done 2 0x9a5b246738cb846a7c2359, .done 2 0x932b785a64c58c26a34b79, .done 2 0x6a3cb98247556493b87c2a, .done 2 0xc6b89524a7327456bc938a, .done 2 0x5934bc2678a42c3a56978b, .done 1 0xac59384276b, .done 2 0x2a968cb745328a36549c7b, .done 1 0xc97a8b63245, .done 1 0x4b82957a6c3, .done 1 0xc29ba846375, .done 1 0x48c25973b6a, .done 1 0xabc63482957, .done 1 0x7a83c2b9654, .done 1 0x74a9625b83c, .done 1 0x368ab4927c5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p29 : ∀ c ∈ keys t29, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t30 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 530, 672], .node 0x1f81b11980002131900000006206200006201801801800000000000000000000000001080000000000000000780310000000b5 [.done 3 0x6ba539248c7cb7842a3659b592876c43a, .done 3 0x5642a78c3b9c325647a9b8634927c58ab, .done 2 0xb62859c7a4336298b7c5a4, .done 2 0x54a3c968b2782695ac3b47, .done 2 0x69453c27b8ab746ca52398, .done 2 0x26493bc758a32a7b69845c, .done 2 0x4865abc2973cb576a98324, .done 2 0xa63594cb278bca79534826, .done 2 0x573c9a4b28682b5374ca69, .done 1 0xb96872c534a, .done 1 0x632b78c45a9, .done 1 0x47ab9c65238, .done 1 0x47bc685a239, .done 1 0x486cb2a7359, .done 1 0x4357ca6829b, .done 1 0x384c75b62a9, .done 1 0xc6b85a47329, .done 1 0x95684cb37a2, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 704], .node 0x1f81b11980001f01900000006206200006201801801800000000000000000000000001080000000000000000780310000000b5 [.done 2 0x963b457c82ab52478c396a, .done 3 0x2785abc3946728c5b396a42c8ba597346, .done 2 0x84573b9a2c6436c9ab7852, .done 2 0x52a63b48c79a473cb25986, .done 3 0xb58297463ac526b4ac7398472b5a8c693, .done 2 0x5847cba2369857a264cb93, .done 2 0x4578a3c629b9a36825c4b7, .done 2 0x38ab57c9642578bca96234, .done 2 0x37a45c6982b96c5a384b72, .done 2 0xac49537628bbca34689257, .done 2 0x2678b349ca5b7c65329a84, .done 1 0x496a7c532b8, .done 1 0x792486cb53a, .done 1 0x36cab549728, .done 2 0x78b4ca952363824ac597b6, .done 1 0xab4783c2596, .done 1 0x3762548bac9, .done 1 0x3b7a426859c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 776], .node 0x6a80001f81b11982312131f00000001d50000001d1180180180000000000000000000000000108000000000000000078031 [.done 2 0x73a8265cb94ac59827346b, .done 2 0x6b8c2549a736a7c238459b, .done 2 0x67a945c3b282b7859463ca, .done 2 0x4ba2967835c27c68a43b59, .done 2 0x59b37ca4682985b7a6c432, .done 2 0x75a692bc83458c7b269a43, .done 2 0x579b8346ac27c9324856ab, .done 2 0xca953b27684795bc2a4638, .done 2 0x8b37a45926c493ca28b765, .done 2 0x6a79bc25834a2cb8743569, .done 1 0x42cb938a756, .done 1 0x72386c4a9b5, .done 1 0x53b987a64c2, .done 1 0x59ab63842c7, .done 1 0x6857329cab4, .done 1 0xb32a768495c, .done 1 0xb94c572a863, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 800], .node 0x1f81b11980002131900001d5184000000620180180180000000000000000000000000108000000000000000078031 [.done 2 0x982c6a5b3472968c73a4b5, .done 2 0x5862c79a34bc837a65b924, .done 2 0xbc3a728495642837b5a96c, .done 2 0xa6c2947b3587ac6582943b, .done 2 0x83a49b762c563527b98ca4, .done 2 0x7a852cb9364436cb97852a, .done 2 0xb789324a65c38465acb927, .done 2 0x5a4863cb7928642a9cb375, .done 2 0x69a72384cb58ca4739b256, .done 1 0x376b42c8a59, .done 2 0x396b475ac2845b7a9386c2, .done 1 0xa9c2b843567, .done 2 0x9b38a5647c26c7ba234985, .done 1 0x7659834a2cb, .done 1 0x34b97c86a25, .done 1 0x6c8329a457b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 832], .node 0x1f81b11980001f0190000620184000000620180180180000000000000000000000000108000000000000000078031 [.done 2 0x52ac794683b932c5a6b487, .done 2 0x354a689bc2743ab879c652, .done 2 0xa37bc896542b428ac93756, .done 2 0xbc47329568a637cab25984, .done 2 0x293465c7ba8c98372a65b4, .done 2 0x87a53629b4c5897b2634ac, .done 2 0x497c52a86b352bc843a679, .done 2 0x37845ab29c63b245ac7986, .done 2 0xc42a98673b5587429cb36a, .done 2 0x2a953bc47869832b7c54a6, .done 1 0x75348bc629a, .done 2 0xc6378524ba9327a859b64c, .done 1 0x645b78c9a23, .done 1 0x5c87a23964b, .done 1 0xb29a34857c6, .done 1 0x9a8236b754c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1072], .node 0x1980000002131f01900000001d56200000001d1180180000000000000000108000000000 [.done 2 0x3b5c84296a782c654a9b73, .done 2 0x43ab6579c8253a7b9862c4, .done 2 0x8a9c57b42639587b24c6a3, .done 2 0x5a394c2786b5a2c493b687, .done 1 0x682ca534b79, .done 2 0x4683c7b29a5675a92b4c38, .done 1 0x8ba7635492c, .done 1 0x46b29875c3a, .done 1 0xbc9486273a5, .done 1 0xcb7496825a3, .done 1 0x8567a93cb24, .done 1 0x9ca6b435278, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1090], .node 0x1f81b11982372332131f0190000000620620000000620180180180000000000000000000 [.done 2 0x3a9582c64b7c2a9458b673, .done 2 0x7a3bc542968437958c6ab2, .done 2 0x85c64732a9b95c8472b63a, .done 1 0x4a6c59b8237, .done 2 0x9a23b54c786c6a3b875294, .done 1 0xc26a3985b74, .done 1 0x37a9c58b624, .done 1 0x793a24c86b5, .done 1 0x4682a95b37c, .done 1 0x726c958a43b, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1092], .node 0x1f81b11980000002131f0190000000620620000000620180180180000000000000000000108 [.done 2 0xa92735486bc37482c569ba, .done 2 0xa2547398c6bb5749c28a63, .done 2 0xb2946ca8537329ba78465c, .done 2 0x7c36a95482b85b67ca2349, .done 2 0x93b27a684c55a264837b9c, .done 2 0xba79c5863428c2a35967b4, .done 1 0x7a6495bc283, .done 1 0x7c5849a362b, .done 1 0x95236c784ba, .done 1 0xc628b3549a7, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1096], .node 0x1f81b10000002131f0190000000620620000000620180180000000000000000000108 [.done 2 0x957263acb844237b56c9a8, .done 1 0x2ca4583796b, .done 2 0x48b56a372c9794ba865c23, .done 2 0x4abc5928367692a4c8375b, .done 2 0x7a6359b2c84786b5492ca3, .done 1 0x82a39b74c65, .done 1 0x46293a7c58b, .done 1 0x2c97865a43b, .done 1 0xc3a892567b4, .done 1 0x564c928b37a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p30 : ∀ c ∈ keys t30, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t31 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 530, 1104], .node 0x1f81980000002131f01900000001d56200000001d1180180000000000000000108 [.done 2 0x72c8b6349a528b473c9a56, .done 1 0xac8b5926437, .done 2 0x574869b23ca5c3486972ab, .done 2 0x6a8c4953b274537a9628cb, .done 1 0x25ab4836c79, .done 1 0x49b38765ca2, .done 1 0x358a2c67b94, .done 1 0x3b827a54c96, .done 1 0xc46ba578923, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1168], .node 0x1f81982352312131f01900000001d5620000000180180180000000000000000 [.done 2 0x7b4c5968a23a4859b632c7, .done 2 0x952c7348b6a4c9578b3a62, .done 1 0x364b2978a5c, .done 1 0x5c637a4928b, .done 1 0x9a836745cb2, .done 1 0x9543b78a26c, .done 1 0x24bc38a7569, .done 1 0x462cba85793, .done 1 0xb3248c659a7, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1184], .node 0x1b11980000002131f01900000001d56200001d1180180180000000000000000 [.done 2 0x67cb9a34852ba286c49357, .done 2 0x79a8c6324b59b43ac78526, .done 2 0x4a35968cb729635a2c87b4, .done 1 0x2a7c9864b53, .done 2 0x5623c498a7ba783b259c46, .done 1 0x43a89c2576b, .done 1 0x3a89b76452c, .done 1 0xcb264983a75, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1216], .node 0x1f81b11980000002131f0190000000620620000620180180180000000000000000 [.done 2 0x793b56a42c882b736549ca, .done 2 0x9743526bac852c947368ab, .done 1 0x9ba4673258c, .done 1 0x462387a9cb5, .done 1 0x7689bc254a3, .done 1 0x362c478ab95, .done 1 0x248ba69537c, .done 1 0x986a5b4c327, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1282], .node 0x28c0001f81b11982352312131f01900000001d51840000001d1180180180 [.done 1 0x78bc64a2359, .done 1 0xbc8357694a2, .done 1 0x285ba943c67, .done 1 0xc4837ba5629, .done 0 0x0]),
(1, [42, 140, 530, 1284], .node 0x6a80001f81b119870c6a02131f0190000000620620000000620180180180 [.done 1 0x93c6b72a845, .done 1 0x3674a5289cb, .done 1 0x39c285a64b7, .done 1 0x639b48a72c5, .done 0 0x0]),
(1, [42, 140, 530, 1288], .node 0x6a80001f81b12352312131f01900000001d50000001d1180180180 [.done 1 0x3a42cb67958, .done 1 0xb783692ac54, .done 1 0x87c23b94a56, .done 1 0x94a532cb678, .done 0 0x0]),
(1, [42, 140, 530, 1296], .node 0x6a80001f81982352312131f01900000001840000001d1180180180 [.done 1 0xc73654ba892, .done 1 0xa357b6924c8, .done 1 0x57983c246ab, .done 1 0xab246598c37, .done 0 0x0]),
(1, [42, 140, 530, 1312], .node 0x1b11980000002131f01900001d51840000001d1180180180 [.done 1 0x726834ab9c5, .done 1 0x9438c5726ab, .done 1 0xb65a2743c98, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 1344], .node 0x1f81b11980000002131f01900001d5184000000620180180180 [.done 1 0x5346a9b27c8, .done 1 0xa5824c639b7, .done 1 0x76a9835b42c, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 2208], .node 0x5481b11980002131901e01d5184 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 2240], .node 0x1f81b11980001f01901e41d5184 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 2336], .node 0x54c1b1198000213190 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 530, 2368], .node 0x1f81b11988821f0190 [.done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p31 : ∀ c ∈ keys t31, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t32 : List (Nat × List Nat × Tree) := [
(2, [42, 140, 548], .node 0x70070070070070000000070070070000000620620000000620180070180070070000000000000070070070070070070070070070008008000000000000070000000070070070 [.node 0x100070070070070070100070070070000170320100000000320180070180070070100100100100070070070070070070070070008008170100100 [.done 1 0x482c7365b9a, .done 1 0x9257b68ca34, .done 1 0x92ab36c7548], .node 0x6a86d06d00006480006d0640000000620620000000180180180000000000000000000000000108070070070070070008008000000000 [.done 3 0x429b3a5c8763697825b4ca95a638c27b4, .done 3 0x43678a92c5bb6842c793a59426c37ab58, .done 3 0x85749ac263ba346c79b8252396b548a7c, .done 2 0x93ab47286c5429756b38ac, .done 2 0x92635874bac9c245a6378b, .done 2 0xc927a84b65342685b3ca97, .done 2 0x7b56c984a236ca54b72389, .done 1 0xab7863524c9, .done 2 0x2687bc3945aab8c6752439, .done 1 0x7946c52ab38, .done 1 0x5b9c6a37428, .done 1 0xac29576834b, .done 1 0x2a964c58b73, .done 1 0x9423bc687a5, .done 1 0x687b2c9a354, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x2842844544540004542844540000004544546206200000006201801801801741744543d4104174174000104070070070070070008008 [.done 2 0x253749c86ba576a34b829c, .done 1 0x52463b7c9a8, .done 1 0x2b53a76c984, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a86d06d00006486a06d0000000000620000860620180180180000000000000000000000000070070070070070070008008 [.done 2 0x584729bca3628469a5cb37, .done 2 0x7283a96bc548ab6324975c, .done 2 0x8256a9bc473ac36497528b, .done 1 0x482a5b963c7, .done 2 0x4c36a95b82742c539a768b, .done 2 0x839a426b57c457a3c2b896, .done 1 0x47325ca68b9, .done 1 0x9c3648257ab, .done 1 0x63b957482ca, .done 1 0x687b9a543c2, .done 1 0xc35b672a498, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a86d06d00006486a06d0640000000620000000620180180180000000000000000000070000070070070070070070008008 [.done 2 0x528bca4763978bc49352a6, .done 2 0x9265b387c4aa324c69758b, .done 2 0x387b956a4c2b3c86a94725, .done 1 0x2a4c86953b7, .done 1 0x78394256bca, .done 1 0x9836b754ca2, .done 1 0x9c43b8257a6, .done 1 0x436ab57298c, .done 1 0x97cb6825a34, .done 1 0xba65724c389, .done 1 0x7256b94a8c3, .done 0 0x0, .done 0 0x0], .node 0x6d06d0000000750000000734620620000730620180180180000000000000000070070000070070070070070070008008 [.done 1 0x4b6257a8c93, .done 1 0xab7823c6954, .done 2 0x25a6c798b3428c653ba479, .done 1 0x23c94b87a65, .done 2 0xc5682397b4a6c9a87b5243, .done 1 0xcb57826a493, .done 1 0x527a36b84c9, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x7007007007007028c28c070070070000000620620000000620180070180 [.done 1 0x3789bc2645a, .done 1 0xbc5a6497328, .done 1 0x3a79bc68425, .done 1 0xab23865497c], .node 0x7007007007007070c6a007007007076e73462062068a688620180070180 [], .node 0x6a86d06d00000006a06d0000640000000620000860620180180180 [.done 1 0x29a38b564c7, .done 1 0x8b45936a72c, .done 1 0x4a7236b589c, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a86d06d06480006a06d0000640000000620000000620180180180 [.done 1 0xc37ab542986, .done 1 0x287a5493cb6, .done 1 0x695a4b3c278, .done 1 0x36827a594bc, .done 0 0x0, .done 0 0x0], .node 0x6881e88606486800706f16401e01e0184 [], .node 0x68a1f800064a6820000701e4620184 [.done 0 0x0, .done 0 0x0], .node 0x6a80700000006a0070070070 [.done 0 0x0, .done 0 0x0], .node 0x6aa0700000706a2070070 [.done 0 0x0], .node 0x580070070070070 [], .node 0x584070070070070 [], .node 0x0 []]),
(1, [42, 140, 560, 578], .node 0x2521f80001980000001902b61e46206202b21e06201801800000000000000000000000000003280000000d2008008008000000 [.done 3 0x85a7b2c6943b398457a2c6ab63527849c, .done 3 0x6874ba32c5953bc9678a247ac38269b54, .done 2 0x34826c795baca97328564b, .done 2 0x8ca4639b752b6c582497a3, .done 2 0x58ab734926c3ba962c4758, .done 2 0x89a243b7c65428cb93a657, .done 2 0x79ca32b46858745932bca6, .done 2 0x8a325c69b479c34625a78b, .done 2 0x47c625b398a567328ab94c, .done 2 0x5bac38792469b84a7265c3, .done 2 0x654c27ba398ba5c4826973, .done 1 0xa43267c89b5, .done 1 0x3ac4897b265, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 580], .node 0x6d21f80001980008821900000006206208620006201801800000000000000000000000000003280000000da008008008000000102 [.done 3 0xa2c47b859366a375cb8249563872ab49c, .done 3 0x274c89ba536563872ab49c4b76c952a83, .done 2 0xc36487ab9252b3ca578496, .done 2 0x72ca4b93856875ab3c9426, .done 2 0x2456b8a379c84976cba253, .done 2 0xb567492ca38c53b9a76482, .done 2 0x7952b8a4c633c2754689ba, .done 2 0x4725c6a83b9437ba926c58, .done 2 0x32894ca5b764927b36ac58, .done 1 0xa2b68c95734, .done 1 0x75c64928ab3, .done 1 0xa895b4627c3, .done 1 0x79a8c3246b5, .done 1 0x47ac39b6528, .done 1 0x5c8297b64a3, .done 1 0x3c429ba6857, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 584], .node 0x1f8000198000000000000620620000000620180000000000000000000000000000328000000000008008008000000320 [.done 2 0xbc385a276496c7a5943b82, .done 2 0x4869532b7ca72a495683bc, .done 2 0x832c49b56a73c7584b96a2, .done 2 0xb2a749856c397a82c46b35, .done 1 0x546ca9b3728, .done 2 0xac529837b46b359ca82764, .done 1 0x583ab9c6427, .done 1 0x5b8c7a46932, .done 1 0x36457b8c29a, .done 1 0xb2736859a4c, .done 1 0x84a5bc72396, .done 1 0x62b7ca84593, .done 1 0xc73a2684b59, .done 1 0x7a8b534926c, .done 1 0xa7b6594382c, .done 1 0x68b4c27a539, .done 1 0xc3b4a295876, .done 1 0xba8c4327596, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p32 : ∀ c ∈ keys t32, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t33 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 560, 704], .node 0x1f8000198000190000000620620000620180180000000000000000000000000328000000000000008008008000000000 [.done 3 0x3b6c475982a52b6749c3a87a4625839cb, .done 3 0x398b627ac54c7a589b4326a28c9475b63, .done 2 0x297468ab3c59623c847a5b, .done 2 0xa5974632cb8672c593a4b8, .done 2 0x9c768b42a5375c4ab36298, .done 2 0x53ab46978c2a792b5436c8, .done 2 0xab3c52794866b95248a73c, .done 2 0x3498c765b2a94c25a63b87, .done 2 0x6758b2a943c32ab984765c, .done 1 0x9237ab8c654, .done 1 0x83b25976a4c, .done 1 0xa9c86372b45, .done 1 0x78326c4ab59, .done 1 0xc86ba923754, .done 1 0x623b4578a9c, .done 1 0x9c7a326b548, .done 1 0x6953cb742a8, .done 1 0xb3c628a7495, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 770], .node 0x2842840001f8000198284000190000544620184000000620180180000000000000104000000000104000000000000008008008 [.done 2 0x6b2954a783c9c5287a643b, .done 2 0x742658bc93a597c3ab2864, .done 2 0x974b32c56a85ac4637b829, .done 2 0x784ba53c269a53c8749b26, .done 2 0x9834a567bc248b2c7593a6, .done 2 0x347b9a5c628a5762c39b84, .done 2 0x4835c2679ba325896ba74c, .done 1 0x82bca346579, .done 1 0x596c3482ba7, .done 1 0x84b659a273c, .done 1 0x84ac756b293, .done 1 0x7c385a2649b, .done 1 0x726a9cb5384, .done 1 0xb7a9c685432, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 772], .node 0x7046a80001f80001986a000019076676462062068268062018018000000000000010c000000000108000000000000008008008 [.done 2 0x386a7594bc2745c23a9b86, .done 2 0x5cb83a46792389b56a42c7, .done 2 0x5a89c637b24839c4a75b26, .done 2 0x398c62ba4754378cb956a2, .done 2 0x483a5c6279b467a23bc985, .done 2 0x693c75a28b42a8b79356c4, .done 1 0x3875294cba6, .done 1 0x6b7a59348c2, .done 1 0x82563749cba, .done 1 0x368b4ca9725, .done 1 0x83c79ba5642, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 776], .node 0x6a80001f80001986a0000000000620000680620180180000000000000000000000000108000000000000008008008 [.done 2 0x9325a6c7b48687c345ba29, .done 2 0x7a9564b2c38ac29684573b, .done 2 0x2b48c5a7936ab68253c497, .done 1 0x47a62985c3b, .done 1 0xc97b385a462, .done 2 0x7ac69283b45746832a9cb5, .done 1 0x48369c5ba72, .done 1 0xc68532749ab, .done 1 0x378459a62cb, .done 1 0x5482b9673ca, .done 1 0x7c48293b5a6, .done 1 0xc82b96a3745, .done 1 0x925b8a64c37, .done 1 0xb59c86432a7, .done 1 0x5b962873c4a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 832], .node 0x1f8000198000190544620184000000620180180000000000000000000000000328000000000000008008008 [.done 2 0x45387cb692a5469a728b3c, .done 2 0x3c42ba9586743ba672598c, .done 2 0x38427bc5a695362978ac4b, .done 2 0x7389b6c45a24ac8396257b, .done 1 0xa4278b3c695, .done 2 0x9a8c5643b27275a3c96b48, .done 2 0x32b7a59864cc69b4a25837, .done 2 0x342c76a598b7a96b35842c, .done 1 0x49382b7ca65, .done 1 0x2749ba35c68, .done 1 0x4c89ba75362, .done 1 0x82635cb4a97, .done 1 0x327a9b846c5, .done 1 0x3b6a489572c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1090], .node 0x1f827b19800000025a1902be1ec6206202ba1e8620180180000000000000000328 [.done 2 0x386459ca2b7b267493ca85, .done 1 0xa58bc436279, .done 2 0x283976c54ab9a437b2c856, .done 1 0x9ba6375248c, .done 1 0x7a395486b2c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1092], .node 0x88a1f86fb1980000006da19000000062062086a00062018018000000000000000032810a [.done 1 0x74b826935ca, .done 1 0xac8534b9762, .done 1 0x9786b32c5a4, .done 1 0x67c359a24b8, .done 1 0x3854c7ab926, .done 1 0x2873a4b56c9, .done 1 0x493872b65ac, .done 1 0x3c9872ba456, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1096], .node 0x1f8000000000000190000000620620000000620180000000000000000328328 [.done 1 0x23b9468a7c5, .done 1 0xbc857a24369, .done 2 0xc379425a86bb463c5a8279, .done 1 0xbca49368752, .done 1 0xc53b84a6279, .done 1 0x4b956873c2a, .done 1 0x75bc462a893, .done 1 0xb2843a6c957, .done 1 0x9c2a73658b4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1104], .node 0x1f8198000000000190000000620620000000620180000000000000000328 [.done 1 0x5b96234a87c, .done 1 0xa62758cb349, .done 1 0xc48a72b9536, .done 1 0x48cab953627, .done 1 0x28c734695ab, .done 1 0xb2943a8765c, .done 1 0x638c5a724b9, .done 1 0x823bc47956a, .done 1 0x57cba398624, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1168], .node 0x3283281f81980006a0000190000328328328000000180180328328328328328 [.done 1 0x2ab3c549786, .done 1 0x3b8952ca647, .done 1 0x6b95348c27a, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1184], .node 0x198000000000190000000620620000620180180000000000000000 [.done 1 0xb635a872c49, .done 1 0x2478acb6593, .done 1 0x79a624c38b5, .done 1 0x64b935ca827, .done 1 0x38c9a627b45, .done 1 0x279ab34c856, .done 1 0x5b82a9647c3, .done 1 0x95c62748ab3, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p33 : ∀ c ∈ keys t33, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t34 : List (Nat × List Nat × Tree) := [
(1, [42, 140, 560, 1216], .node 0x1f8000198000000000190000000620620000620180180000000000000000 [.done 2 0x63bc275948a576bac39248, .done 1 0x8ca7462395b, .done 1 0x769c38ab425, .done 1 0x6b845a3c972, .done 1 0x693847b25ca, .done 1 0x5ac43978b26, .done 1 0xac2b4759368, .done 1 0x72638ac49b5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1282], .node 0x28c0001f853d19828c28c00019000054c620184000000620180180 [.done 1 0x73854ca29b6, .done 1 0x9c3ba784256, .done 1 0x5837ba9c462, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1284], .node 0x6a80001f871d19870c6a000019076e76c62062068a688620180180 [.done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1288], .node 0x6a80001f80000006a0000190000000620000688620180180 [.done 1 0xca3b2748659, .done 1 0xa3c49278b56, .done 1 0x2735a689cb4, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1296], .node 0x6a80001f81980006a0000190000000184000000620180180 [.done 1 0x2394a87b6c5, .done 1 0x6c9b2473a58, .done 1 0x9a36827b4c5, .done 1 0xc952a467b38, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1312], .node 0x888000000198000000000190000620184000000620180180 [.done 1 0x9b52738a4c6, .done 1 0x78c24b5a963, .done 1 0x82a4b76c359, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 1344], .node 0x1f800019800000000019054c620184000000620180180 [.done 1 0x75c438962ab, .done 1 0x4279853a6cb, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 2208], .node 0x6881e80001986801e01901e01e0184 [.done 0 0x0]),
(1, [42, 140, 560, 2240], .node 0x68a1f80001986821901e4620184 [.done 0 0x0]),
(1, [42, 140, 560, 2336], .node 0x6a81ec0001986a01e4190 [.done 0 0x0]),
(1, [42, 140, 560, 2368], .node 0x6aa1f80001986a2190 [.done 0 0x0]),
(1, [42, 140, 560, 2624], .node 0x1f8000198 [.done 0 0x0, .done 0 0x0, .done 0 0x0]),
(1, [42, 140, 560, 2688], .node 0x5800001f86a0198 [.done 0 0x0]),
(1, [42, 140, 560, 2816], .node 0x5840001f8000198 [.done 0 0x0, .done 0 0x0]),
(2, [42, 140, 578], .node 0x2521f80001980000001f02731902b61e46206202b21e06201801801800000000000000000000000003283280000000d2008008008008000000000000000320 [.node 0x2521f80001982d62731902b61e46206202b26201801801800000000000000000000003283280000000d2008008008008000000156 [.done 3 0xa2976c3b85492437ab65c87c4ab659283, .done 2 0x7b59843c62ac72549386ba, .done 2 0xb24ac37985627ba6c53849, .done 2 0x4269853ac7bac4827b6935, .done 2 0x364957cb82ab259437a6c8, .done 1 0x2b8c753649a, .done 2 0x26ac85b97439b4c826735a, .done 2 0xb6c347825a98453a9b762c, .done 2 0xc9b5742a368b598476c23a, .done 1 0xc643975b82a, .done 1 0x34c75a6829b, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1561561561560001561561562731901561563203202b21e032018018018015615615615610c1561563201081561560d2008008008008 [.done 0 0x0], .node 0x6a82521f80001986a01f02732b61e46202b21e06201801801800000000000000000000003281080000000d2008008008008 [.done 2 0x584c672a39b48a65b723c9, .done 2 0x734acb529867942c86ba35, .done 2 0xca35b264897a5864392cb7, .done 1 0x5ca9426738b, .done 2 0x34985b27c6a4652398ab7c, .done 2 0xab4925678c3764892ba35c, .done 2 0x2a6583c479b6a59c38472b, .done 1 0x3427ac89b65, .done 1 0x6abc7824953, .done 0 0x0, .done 0 0x0], .node 0x6a82521f80001986a01f01902b61e41842b21e06201801801800000000000000000000003281080000000d2008008008008 [.done 2 0x8ca79b24356a285673b94c, .done 2 0x3b297a4c658b2856c93a74, .done 2 0x357a86cb294a6c27459b83, .done 1 0x24a58367bc9, .done 1 0x56bc92a7438, .done 2 0x7a2693c45b8398b67c25a4, .done 1 0x4596b28a7c3, .done 1 0xab98327645c, .done 2 0x63579b42ac82834a7c6b59, .done 0 0x0, .done 0 0x0], .node 0x2521f80001982d22731902b66201842b21e06201801801800000000000000000000003283280000000d2008008008008 [.done 2 0x9a72485c3b624c6b9a8537, .done 2 0x93425b7ac689c5a462873b, .done 2 0x63947a5cb8239ca426b785, .done 2 0x63b4872c5a952873a4c69b, .done 1 0x78653acb249, .done 2 0x39a2b5c74682894753ca6b, .done 1 0x3c27b84a956, .done 2 0x2935a68b47c6243ac597b8, .done 1 0x768349ba25c, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f80002d62d21f02731902b61e46206202b21e062018018000000032800000032810a [.done 2 0x3c57486b9a24856a792b3c, .done 2 0x9b832c64a75632a795c4b8, .done 2 0xb5c34728a69684acb93527, .done 1 0x4b597a8c236, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f81982d62d21f02731902b61e46206202b21e062018018000000032800000010a [.done 2 0xa289b5736c4a548b6c7329, .done 1 0x3248795b6ac, .done 2 0xa5b3746c8927a98263bc45, .done 1 0x23687a94cb5, .done 0 0x0, .done 0 0x0], .node 0x2520001982d62d21f02731902b61e46206202b2620180180180000000000328000 [.done 2 0x834ba526c7948bc6a37259, .done 1 0x8b36257c49a, .done 1 0x239b46a587c, .done 1 0x5436b8729ac, .done 0 0x0, .done 0 0x0], .node 0x1f80001982d62d21f02731902b61e46206201e0620180180180000000000328000 [.done 1 0xcb86a574239, .done 1 0x9482a753bc6, .done 1 0x4759c86b23a, .done 1 0x52a879b64c3, .done 0 0x0, .done 0 0x0], .node 0x28c2521f829f19828c28c1f02731902b61e46201842b21e0620180180180 [], .node 0x3282521f832819870c6a01f02731902b61e43283282b21e0328180180180 [], .node 0x6a82521f80002d62d21f02731902b61e46202b21e0620180180180 [.done 0 0x0], .node 0x6a82521f81982d66a01f02731902b61e41842b21e0620180180180 [], .node 0x8882520001982d62d21f02731902b66201842b21e0620180180180 [.done 0 0x0], .node 0x88a1f80001982d62d21f02731901e46201842b21e0620180180180 [.done 0 0x0], .node 0x2d22521f82d2198 [], .node 0x2d62521f82d6198 [], .node 0x0 [], .node 0x0 [], .node 0x0 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p34 : ∀ c ∈ keys t34, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t35 : List (Nat × List Nat × Tree) := [
(2, [42, 140, 580], .node 0x6d26d20000000008826d28137d2000000620620862000620180180180000000000000328000000000328328000000008008008008008000000000000000320102 [.node 0x6d26d20000007560007d2736000620620732620180180180000000000000328000000328328000000008008008008008000000176 [.done 3 0x297a583bc46825abc4369762859a7cb43, .done 2 0x5c763824a9b2c79a58b634, .done 2 0x8b674923ca5364b79c285a, .done 2 0xb59627a84c34b625938a7c, .done 2 0x89c6752a3b438bca295647, .done 1 0xa829357b6c4, .done 1 0x56a249cb783, .done 2 0x24597638bac4576ab823c9, .done 2 0x645a32c789b9c23467b58a, .done 1 0xb8a4c523967, .done 1 0xa895326cb47, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1761761761760001761761760004b4176320320320862000320180180180176176176176104176176176104456176008008008008008 [.done 1 0xcb7a9538642, .done 0 0x0, .done 0 0x0], .node 0x6a86d26d20006486a06d20008a6000620682680620180180180000000000328000000000328108000000008008008008008 [.done 2 0xb9c6837245a89b6ac37542, .done 2 0x246ca973b8587236abc495, .done 1 0x52679c3ab48, .done 2 0x34b58a729c6427b89a3c56, .done 2 0xab8296573c45c4a837926b, .done 1 0x49b537a26c8, .done 2 0x8276a5c4b3982b6397ac54, .done 1 0x4b97c53682a, .done 1 0x3a87c2b9654, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a86d26d20006486a06d24b40000004a4862000620180180180000000000328000000000328108000000008008008008008 [.done 2 0x475a8bc926364398275bca, .done 2 0x5684bc92a735c9467a382b, .done 2 0xa8b92c64357a94b3258c76, .done 1 0xc65ab749328, .done 2 0xb67c385a2496c543928a7b, .done 1 0x3952bc4786a, .done 1 0x92b75684a3c, .done 1 0x8c2594637ba, .done 1 0x5847ac23b96, .done 1 0x49875b23c6a, .done 1 0xb852c734a96, .done 0 0x0, .done 0 0x0], .node 0x6d26d20000007520007d2736620620732860620180180180000000000328000000000328328000000008008008008008 [.done 2 0x2a938c7b654529a84c637b, .done 2 0x679bc238a45b4c9832a765, .done 2 0x79ac86243b529ac6b74538, .done 2 0xc3725b869a465837abc249, .done 2 0x76abc83924543bc786529a, .done 2 0x5c7a689432b934675c8ba2, .done 2 0xc43729658ab43268a579cb, .done 1 0x42a38cb6579, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x88a1f80007567521f06f31908a61ec6206208621e862018018000000032832800032810a [.done 1 0xc8ba6352794, .done 1 0x3476528bac9, .done 1 0x3ac28497b56, .done 0 0x0, .done 0 0x0], .node 0x88a1f81987577531f06f319000000062062086200062018018000000032832800010a [.done 2 0x867ab92354c49a278c6b35, .done 1 0xc9a586237b4, .done 2 0x5269ab374c89ca7435b286, .done 1 0xa7392b568c4, .done 1 0x5764938a2cb, .done 1 0x7ca4629835b, .done 0 0x0], .node 0x6d20000007567526d28137d2736000620620732620180180180000000000328328 [.done 1 0x723c98564ba, .done 1 0xbc57429836a, .done 1 0xbc8736a5249, .done 1 0x98436a5bc27, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x5580007da7567526d26f36f2736000620620548620180180180000000000328328 [.done 1 0x794652acb38, .done 1 0xb98267c34a5, .done 1 0x78396542abc, .done 1 0x6389247ca5b, .done 0 0x0, .done 0 0x0], .node 0x28c32832832832828c28c6d20007d2000328328328862000328180180180 [.done 1 0x239bc6785a4, .done 1 0x7468bc29a35, .done 0 0x0], .node 0x6a86d26d20008f66a06d28136408a600062068a688620180180180 [.done 1 0x35bac742689, .done 0 0x0], .node 0x6a86d26d24bc8f66a06d28136400000004ac862000620180180180 [.done 1 0x9c46ab35827, .done 1 0xb897c236a45, .done 1 0x394267acb85], .node 0x8886d20000007567526d28137d2736620620732860620180180180 [.done 0 0x0, .done 0 0x0], .node 0x88a55c0007da7567526d26f76f654c620620732860620180180180 [.done 0 0x0], .node 0x5481e86881985406801901e01e0184 [], .node 0x54c1ec00019c5446f7194 [.done 0 0x0], .node 0x6aa1fc73764a6a21f46f7194 [], .node 0x5846d255c7574bc [], .node 0x0 [], .node 0x0 [], .node 0x0 [], .node 0x0 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p35 : ∀ c ∈ keys t35, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t36 : List (Nat × List Nat × Tree) := [
(2, [42, 140, 584], .node 0x1f80001980000001f00000001e46206200001e0620180180000000000000328328000000328328000008008008008008008000000320320000320320 [.node 0x1f80001980000000001e4620620000620180180000000000000328328000328108000008008008008008008000320320 [.done 2 0x734b9a6c285b967c8a5432, .done 1 0xa5b39c27486, .done 2 0x9c64b75382a3462587c9ab, .done 1 0x479ab8325c6, .done 1 0x64a59c83b72, .done 1 0x9b3ca587624, .done 1 0x489ab6235c7, .done 1 0x78abc269345, .done 1 0x73269c8ab45, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a80001f80001986a01f00001e41840001e0620180180000000000328328000000328108000008008008008008008 [.done 2 0x47c35a29b68c964b783a25, .done 1 0x37846a5c29b, .done 2 0x6359a287cb475b3c86a429, .done 1 0xb8629ca3754, .done 1 0x48ac69537b2, .done 1 0x85b694ca273, .done 1 0x9a2c6834b75, .done 1 0x9b5a7c83426, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f80001988800000006201840001e0620180180000000000328328000000328328000008008008008008008 [.done 2 0x9a675b248c3739465a8bc2, .done 2 0x632795ca48b9684c52ba37, .done 1 0xa6c3825947b, .done 1 0x36b2584c79a, .done 1 0x49ca8b25736, .done 1 0x364c958a72b, .done 1 0x3568724bc9a, .done 1 0x3875ca4629b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f81980000001f00000001e46206200001e0620180000328328328000328 [.done 2 0x83427b9ac565c4678a293b, .done 1 0xca3487b6592, .done 1 0xb29a5c38476, .done 1 0x7c863ab4529, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1980000001f00000001e4620620000620180180000000328328328 [.done 1 0x6a4b397c825, .done 1 0x895a432bc76, .done 1 0x973b56842ac, .done 1 0xb9586ac2734, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f80001980008821f00000001e46206201e0620180180000000328328328 [.done 1 0xa7926b4538c, .done 1 0x476a2b538c9, .done 1 0xc76b43a9258, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x3283281f83280006a01f00000001e432868a1e0328180180 [.done 1 0x8c327a6b945, .done 0 0x0, .done 0 0x0], .node 0x6a80001f81980006a01f00000001e41840001e0620180180 [.done 1 0x7ba42863c59, .done 1 0x4c7a32b5869, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x8880000001980000001f00000006201840001e0620180180 [.done 1 0x8279b3c65a4, .done 1 0xc73b948256a, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x88a1f80001980000001f00001e462018486a1e0620180180 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x68a1f868a1986821f06821e4620184 [], .node 0x6aa1f80001986a21f0000 [.done 0 0x0, .done 0 0x0], .node 0x6a80001f8198 [.done 0 0x0, .done 0 0x0], .node 0x5808821f86a0198 [], .node 0x5840001f8000198 [.done 0 0x0, .done 0 0x0], .node 0x0 [], .node 0x0 [], .node 0x0 [], .node 0x0 []]),
(2, [42, 140, 592], .node 0x1f80001980000001f0190000000620620000000620180180000000000328328328000000328328008008008008008008008000320320320000320 [.node 0x8880001f8000198000190000544620620862620180180000000000328328328000328108008008008008008008008320320320 [.done 2 0x3c2674958ab396c857b24a, .done 1 0x45367982bca, .done 1 0xa846b73c259, .done 1 0xa4257c83b69, .done 1 0xb37894c62a5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f80001988801900006201840001e0620180180000000328328328000000328108008008008008008008008 [.done 2 0x745ab82396cc5769ba2843, .done 2 0xc3284a7b9567839425cba6, .done 1 0xa82569bc437, .done 1 0x458927c3ba6, .done 1 0x4b7a56c8329, .done 1 0x53796a842bc, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1980008801f019000054c62062086a620180180000328328328328 [.done 1 0x5cb8426a379, .done 1 0x546cba78392, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f80001980008821f01900000006206201e0620180180000328328328328 [.done 1 0x4ba63529c87, .done 1 0x2a9b548c367, .done 1 0x36b84c279a5, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x3283281f81980006a01f01900001e418468a000328180180 [.done 1 0xb74c35968a2, .done 1 0x2a7b345698c, .done 0 0x0], .node 0x8880000001980000001f01900006201840001e0620180180 [.done 1 0xb5286397ca4, .done 1 0x2a3c9b56874, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x88a1f80001980008821f01901e462018486a1e0620180180 [.done 0 0x0, .done 0 0x0], .node 0x1e01e01e01981e01901e01e0184 [], .node 0x68a1f868a1986821f01901e4620184 [], .node 0x1e41e41e41981e4190 [], .node 0x6aa1f80001986a21f0190 [.done 0 0x0], .node 0x5808821f86a0198 [], .node 0x5840001f8000198 [.done 0 0x0, .done 0 0x0], .node 0x0 [], .node 0x0 [], .node 0x0 [], .node 0x0 []]),
(2, [42, 140, 672], .node 0x320320000558000000320000000000000320320320862320180180180000320320320320320000008008008008008008008008008008000320320320320 [.node 0x3203200005580000000000001e4320320682320180180180320320320320320000008008008008008008008008008008 [.done 2 0xca297b463855a236cb8794, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x1f8000000000000000190000544620620620180180180000320320320320 [.done 1 0x3785bc4629a, .done 1 0x87ca532964b, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x3201fc0000003200000000001ec32032068a320180180180 [.done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x3201fc00019c000190 [.done 0 0x0, .done 0 0x0], .node 0x190190190190190 [], .node 0x3203200001f8198 [.done 0 0x0], .node 0x8881f8000198 [.done 0 0x0, .done 0 0x0], .node 0x0 [], .node 0x0 [], .node 0x0 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p36 : ∀ c ∈ keys t36, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t37 : List (Nat × List Nat × Tree) := [
(2, [42, 140, 704], .node 0x88a0005580000000001f00006420005446206201e0620180180180000000328328328328008008008008008008008008008008008000320320320320 [.node 0x3203200005580000000001940003201841e0320180180180000320320320320008008008008008008008008008008008 [.done 1 0x52c76394ba8, .done 1 0x928463ba57c, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x32832832819c0001f000064200032818c1e0328180180180 [.done 1 0x852bc39467a, .done 0 0x0, .done 0 0x0], .node 0x6aa1fc00064a0001f00006421ec6206201e0620180180180 [.done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6aa1fc00019c1f0000190 [.done 0 0x0, .done 0 0x0], .node 0x6a80001f8198 [.done 0 0x0, .done 0 0x0], .node 0x5840005580004bc [.done 0 0x0, .done 0 0x0], .node 0x0 [], .node 0x0 [], .node 0x0 [], .node 0x0 []]),
(2, [42, 140, 832], .node 0x3203200001fc0000003201f40001941e43201846821e0320180180180008008008008008008008008008008008008008008008008008 [.node 0x3203200001f8198 [.done 0 0x0], .node 0x0 [], .node 0x0 [], .node 0x0 []]),
(1, [42, 146, 200, 304], .node 0x8008008008008008021021180180021180180021180180008008008008008008008008008008008008000021021021000021000000000070021010000000 [.done 2 0xca34957862b2a8349b5c76, .done 2 0xa23867cb594695c8a4b372, .done 2 0xa354792c86b396bca72548, .done 2 0x34a7b8965c253a746982cb, .done 3 0x4b52a67c389a5b983274c6683ac9754b2, .done 2 0x5a7384b62c9297a5c6b348, .done 2 0x2b73ca48596432b59c68a7]),
(1, [42, 146, 200, 322], .node 0x80080080080080080830830c60c61801800830830830c61801800080080080080080080080080080080080080830830830830c60830000c6000070041010 [.done 2 0xa72c98b563432a7c659b84, .done 3 0x87b32a6c549c87a926b5437a54b6c9283]),
(1, [42, 146, 200, 324], .node 0x80080080080080087462217261f01c11901801801801801801800080080080080080080080080080080080080000000001660000a1000136000070041010 [.done 2 0x8c2a3b659477a5836249bc, .done 2 0x8b29a7654c3793ba64c825, .done 2 0xa2679583bc463597bca482, .done 2 0x5a832b769c467b952ca348, .done 2 0x72953486baca5749c62b38, .done 2 0x82437cba5692a7b69c3584]),
(1, [42, 146, 200, 336], .node 0x80080080080080081801801801801801801801801801800080080080080080080080080080080080080000000000000000a1000000000070041010 [.done 2 0xba3c68472952c7653948ab, .done 2 0x8349c2657aba398b67c254, .done 2 0x9b365284ac736875942cba, .done 2 0xc687a325b94683a4c5927b, .done 2 0x42cb68937a552b893a6c74, .done 2 0x7586c3a4b294278cb695a3, .done 2 0x6732b94a5c82c4837965ba, .done 2 0x267a58cb39424ac6897b53]),
(1, [42, 146, 200, 560], .node 0x1801801801801801801801801801801801801801801801800000000000000000000000a90000000000080080080000000000000a1000000 [.done 3 0x9a6847b2c5338a729bc564c4976b5328a, .done 3 0xb5364a7829cb423c5a6987486ca3b9572, .done 2 0xa6497c832b569a573c842b, .done 3 0x32c64b75a989236a7458cb76a294c853b, .done 3 0x69bc48a37256958ba47c325a92384bc76, .done 2 0x3a89742b5c628b43c6a795, .done 2 0xa376bc59428b8c2693a574, .done 2 0x49bca825376c89b526a473, .done 2 0x3a2765b49c852bc68a7934, .done 2 0x8342c56a79b69345c27ba8, .done 1 0x7935468bc2a, .done 1 0x3a268c7b549, .done 1 0x247b538ac96, .done 1 0x26358cb947a, .done 1 0x247a6398cb5, .done 1 0x837ca9425b6]),
(1, [42, 146, 200, 578], .node 0x1801801801801801801801801801801801801801801801801801800000000000000000000000a90000d20080080080080000000001560000a1 [.done 2 0x43ba98725c638749a2b5c6, .done 3 0xb79268a5c3494c65ab78234b27a5c9683, .done 3 0x7c985b462a3b73689a245c39bca675284, .done 2 0x4ba7c2958363ca78b92456, .done 2 0x76534ac298b26b5c47398a, .done 2 0xa824367bc95475ac693b82, .done 1 0xab78632954c, .done 1 0x8c427a6b593, .done 1 0xc68ab374259, .done 1 0x8624a739b5c, .done 1 0x385c672a49b, .done 1 0x863a79b245c]),
(1, [42, 146, 200, 580], .node 0x2296d21881881887562211801801801801801801801801801800000000000000000000000a9000008008008008008000000000176000 [.done 3 0x6ac397458b238952ca6b47c69b7432a58, .done 2 0x792386c54ab452bc37869a, .done 2 0x874cb953a26945a27cb638, .done 3 0x596234a8b7c74b289c365a439bca87562, .done 2 0x328b47a59c67824cba3659, .done 2 0x6845bc39a2774ca2b96385, .done 2 0x758c92b634a42ab758c963, .done 2 0x73a5862bc9443897a6b25c, .done 1 0x42783bc56a9, .done 1 0xcba56724389, .done 1 0x86b4c39a275, .done 1 0x4387c59b26a, .done 0 0x0]),
(1, [42, 146, 200, 592], .node 0x1801801801801801801801801801801801801801801801800000000000000000000000a90080080080080080080000000000000000a1 [.done 2 0x652ca4873b95b34897ac62, .done 3 0x2ba3496758c3c782549ba6a2c946375b8, .done 2 0x7b65ac23894345c69a278b, .done 2 0x8b497c362a556a37284b9c, .done 2 0xc526b48397a86492ac735b, .done 2 0x4a79cb3586236c92b5a748, .done 1 0x42893abc576, .done 1 0x9cb42568a37, .done 1 0xcb7469253a8, .done 1 0x6254bca3978, .done 1 0x6a8c57324b9, .done 1 0xb785c93426a]),
(1, [42, 146, 200, 672], .node 0x180180180180180180180180180180180180180180180180000000000000000000008008008008008008008008000000000000000 [.done 2 0x368a7c59b425c947a238b6, .done 2 0x6ab42c39785576c9a8b234, .done 2 0x832cb5794a65b9a3c76284, .done 2 0x8a7c3b95462ca8b9534726, .done 2 0x64b9a2c78535a7c324b689, .done 1 0x47c5b632a98, .done 1 0x2ba74c38596, .done 1 0x746c9ba8523, .done 1 0x879c3a42b65, .done 1 0x7452a86c3b9, .done 1 0xc85a47b6329]),
(1, [42, 146, 200, 770], .node 0x180180180180180180180180180180180180180180180180180180000000000000104008008008008008008008008008 [.done 2 0x96a25843bc795847b26c3a, .done 1 0xc67ab528943, .done 1 0x94a3bc28657, .done 1 0xc687b3a5942]),
(1, [42, 146, 200, 772], .node 0x704188188188188188180180180180180180180180180180180180000000000000008008008008008008008008008008 [.done 1 0xb2846ca3579, .done 1 0xb63584c792a, .done 1 0x25478ca63b9, .done 1 0x3a789b546c2]),
(1, [42, 146, 200, 776], .node 0x180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008 [.done 1 0x5846a93c72b, .done 1 0xab2874536c9, .done 1 0x5c7863b2a94]),
(1, [42, 146, 200, 784], .node 0x180180180180180180180180180180180180180180180180000000008008008008008008008008008008008008 [.done 1 0x829b5ca7634, .done 1 0x7c85a3629b4]),
(1, [42, 146, 200, 800], .node 0x180180180180180180180180180180180180180180180180000008008008008008008008008008008008008008 [.done 1 0xcb493a57268]),
(2, [42, 146, 322], .node 0x80080080080080080210210640640211800210210210830c60211800641800080080080080080080080080080080080080080080080210210210210830c6021021000064064000064021010 [.node 0x1801801801801801801801801801801801801801801801801801800ce00000008b00000000002900000006c008008008000083000000021000064 [.done 2 0x4c3a87295b6425c897ba63, .done 2 0x79c23b4a8654632b58c97a, .done 3 0x84c62a9b573c92365ba4788c5947362ab, .done 2 0x396b2a874c52634ba897c5, .done 1 0x27bc593486a, .done 2 0xb42563c8a7972a6839c54b, .done 2 0x62c37458ba9a378b2c6954, .done 2 0xbc8543a7926b7a923c4586, .done 2 0xac8b43297567953c6824ab, .done 1 0xb29a4c86375, .done 2 0xc3a965b28743547869bac2], .node 0x641800640641801800641800641800640640641801801800641800640290640290ce000029029008008008008008008064064021000021021 [.done 2 0x7c6b958432a52a9378cb64, .done 2 0xb83962c4a75a862bc43957]])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p37 : ∀ c ∈ keys t37, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t38 : List (Nat × List Nat × Tree) := [
(2, [42, 146, 324], .node 0x80080080080080080210217261f0021190021021021180180021180180180008008008008008008008008008008008008008008008021021021021000000021021000000136000070021010 [.node 0x74e22972e1f81c919874622172619018018018018018018018018000000000016e00000000002900000013e008008008000166000000021000070 [.done 3 0x6598ab2c374c592874ba367ab2438c596, .done 3 0x792c3854a6b938cab675426379a2bc854, .done 3 0x2a457bc93863b7c4289a5626579a83b4c, .done 3 0x836927ba45ca54238bc769ba95286c437, .done 2 0xcb432a965787bc358246a9, .done 2 0x3586b47c2a9365c842a7b9, .done 2 0x2c7b684395a59c7632b48a, .done 2 0xb45a82736c97683ac4529b, .done 2 0x7285a394c6bb87a359642c, .done 1 0xbc47a359268, .done 1 0x49c6378ab52, .done 2 0xb897a3425c68c24739b5a6], .node 0x74e22972e1f81c91987462211f01c1180180180180180180180180000000000029000000029029000008008008008008000000021000021 [.done 3 0x3cba9852476b7365942ca87695cb4283a, .done 2 0xca679283b54c7583a2b946, .done 3 0xb342758c69a459b73c82a6543827b96ca, .done 2 0x8cb945263a786c4925a3b7, .done 2 0x7ca493682b584952376bca, .done 2 0x824bc3a9675429875a63bc, .done 2 0x2c7b359a84663489c5a2b7, .done 1 0x3c8659247ba, .done 1 0x853a7b4c269], .node 0x74e22972e1f81c91987462211f0190180180180180180180180180000029000029000000029029008008008008008008000000021000021021 [.done 2 0x326c7ba98544a2b369c857, .done 2 0x3274a8bc69596a538b24c7, .done 3 0x46a85732c9b72b45a963c88749cb36a52, .done 2 0x42a7836c95b34a865c729b, .done 2 0xa6b94c257833758c9a642b, .done 1 0x9467bac3582, .done 1 0x6b283945ca7], .node 0x2102172e1f8021198021726021190021021021180021180180180021021021021000008008008008008008008008008021021021 [.done 2 0x4b5932a8c768623c4975ba], .node 0x74e22972e1f81c91987461f01c1190180180180180180180180180000029029029008008008008008008008008008008000021021021 [.done 3 0x46a2958b7c33925a764cb8a85936cb472, .done 2 0xb72368c4a5957c2b96a483]]),
(2, [42, 146, 328], .node 0x80080080080080081801801801801801801801801801801801801800080080080080080080080080080080080080080080080000000000000000000000a1000000000000070041010 [.node 0x1801801801801801801801801801801801801801801801800000000000000000000000a90000000000080080080000000000000a1000070 [.done 2 0x4952386cab7286a4c75b39, .done 2 0x428ba96735c38675a4bc29, .done 2 0x4a6587b92c3592c37ab468, .done 3 0xc7496ba85238bc652a7349759a38b462c, .done 3 0xb795a2c48635943b62a7c8849b75326ca, .done 1 0x965384ab72c, .done 2 0xc57a98423b69348a27b56c, .done 2 0xb6a782c354959cb64732a8, .done 1 0x2a7635849bc, .done 2 0xa5b297364c857632a9c8b4, .done 2 0x57a6b9243c8379ba58c246, .done 1 0xa4c6b293785, .done 1 0x97ca82365b4, .done 1 0x65c243789ba, .done 1 0xbc3968475a2], .node 0x1801801801801801801801801801801801801801801801801801800000000000000000000000a90000700080080080080000001560000000a1 [.done 3 0x732c9a4b5685789ba426c32836b5c94a7, .done 3 0xa6b395c4782287a46cb359923cb647a58, .done 2 0x732b945a86c958274abc63, .done 2 0xb5c28a93746738a64b9c52, .done 2 0x238c6a59b47a436cb59827, .done 2 0x326847ca59b48a567c23b9, .done 2 0x946c8a53b7283c47a5b926, .done 2 0x78643c9ab523c5987a642b, .done 1 0x4c8279365ba, .done 2 0x287c65ba94327ac94b3568, .done 1 0xac7853b4962, .done 1 0x83792b4ac65], .node 0x2296d21881881887562211801801801801801801801801801800000000000000000000000a9000008008008008008000000176000000 [.done 3 0xa5783c462b92c876ba549385b96a472c3, .done 2 0x5a7c986342b4758c23a96b, .done 3 0x86532abc49749827bac635865a493b72c, .done 2 0x3b42a75c8969425637abc8, .done 2 0x7563c28ab49847623cba95, .done 2 0x6835a97cb246548329b7ca, .done 2 0x287a3c46b5939bc862475a, .done 2 0x786b3c9a54267958bac234, .done 2 0x3962b874c5ac5273ba4986, .done 2 0xb69c5432a8785c49b6732a, .done 1 0x9b52a84673c, .done 1 0xc9864b2735a, .done 0 0x0], .node 0x1801801801801801801801801801801801801801801801800000000000000000000000a90080080080080080080000000000000000a1 [.done 2 0x56cb32894a74cb68a39527, .done 2 0x729ac5643b8593bc72648a, .done 3 0x6c8a3b79245a28bc7695432b5a897346c, .done 2 0xc7a495236b8936ab8c7542, .done 2 0x3b6c2a497584b3576c29a8, .done 2 0x49675b8ac325c789ba3246, .done 1 0x9b574c3a826, .done 2 0xb8c7465a9324b32c956a78, .done 1 0xa7984c5b326, .done 2 0x3b47c65a82996c2387b45a, .done 1 0x43b2c7958a6, .done 1 0x83256c4ab79], .node 0x1801801801801801801801801801801801801801801801800000000000a90000000080080080080080080080080000000000a1 [.done 3 0xa9c2b584637492c6ab873539852b47c6a, .done 2 0x439cba65872526ca849b73, .done 3 0x4a6528b37c938a92bc4576853b2649c7a, .done 2 0x324a986b75c97b238c5a64, .done 1 0xa7b8245c936, .done 1 0x7c3658ab249, .done 1 0x3b4ac625789, .done 1 0xa46c529b378], .node 0x180180180180180180180180180180180180180180180180000000000000000008008008008008008008008008000000000 [.done 2 0xb67954ac23852479b836ac, .done 2 0x397b84a6c52459b76a8c23, .done 2 0x874936cb2a5bc9a5286374, .done 1 0x54acb378296, .done 1 0x4b895c237a6, .done 1 0x64ac9b72385, .done 1 0x42c963ab587, .done 1 0x6953cb82a47], .node 0x180180180180180180180180180180180180180180180180000000000000008008008008008008008008008008000000000000 [.done 2 0xc97463ab52878569b4ac32, .done 2 0x5a943627b8cc284b75a369, .done 3 0xc43968a725b98b743c6a52a956c2347b8, .done 2 0x7b3a654982c385c247ba69, .done 1 0xba874c62395, .done 1 0xa89725c36b4, .done 1 0xab67328954c, .done 1 0x65928b34c7a], .node 0x1801801801801801801801801801801801801801801801801801800000a10a1008008008008008008008008008008008 [.done 1 0xa6725b8934c], .node 0x704188188188188188180180180180180180180180180180180180000000008008008008008008008008008008008008 [.done 1 0x39bc25a4867, .done 2 0xb587a92463c5469a283c7b], .node 0x180180180180180180180180180180180180180180180180000008008008008008008008008008008008008008 [.done 1 0x4365987ac2b], .node 0x180180180180180180180180180180180180180180180180008008008008008008008008008008008008008008 []]),
(1, [42, 146, 560, 580], .node 0x1a96d21881881887561a1180180180180180180180180180180000000000000000000000000000029000000078008008008000107000 [.done 3 0xac36584972b692c78a43b5542396a8cb7, .done 2 0xc6479328ab59b87a23c465, .done 2 0x2b895ca437639647a2c5b8, .done 2 0x9b53c72a864427c5a89b63, .done 2 0x297c5486b3a32a6897b5c4, .done 2 0x8c96b5a342743a798b65c2, .done 2 0x9bc3a2478659acb7468325, .done 2 0xa72b348569c4823c6759ab, .done 1 0x3b285a9c476, .done 1 0x28b9356c4a7, .done 2 0xa9638542bc738562b9c7a4, .done 1 0x8c25634ab79, .done 1 0x38cba627954, .done 0 0x0]),
(1, [42, 146, 560, 584], .node 0x180180180180180180180180180180180180180180180180000000000000000000000000000029000000078008008008000000021 [.done 3 0xb746352c89a5c873694ab2ab52986c374, .done 2 0x257cb36a48943826c75b9a, .done 2 0x9c643528ab7529c4b37a68, .done 2 0x6b875ca29436c84925a37b, .done 1 0x29687ab3c45, .done 1 0xa96c7824b35, .done 2 0x3952a74b68cc57486a39b2, .done 1 0x2874b63c5a9, .done 1 0x4c5a329678b, .done 1 0x8647a3592bc, .done 1 0x75463c8b92a, .done 1 0x59ca3874b26, .done 1 0x67b493c825a]),
(1, [42, 146, 560, 648], .node 0x21021180180021180021180180021021021180180180180000021021021021021000000021000000000078008008008000021021 [.done 2 0x53c7964ba82b973ca26845, .done 2 0x42895736abc8c5b96347a2, .done 2 0xa6b7325c489298a6c473b5, .done 2 0x259c8a736b436a785c24b9, .done 2 0x2597a384b6c49c27a3b865, .done 1 0x7832ab95c46, .done 1 0xa265cb79483]),
(1, [42, 146, 560, 704], .node 0x180180180180180180180180180180180180180180180180000000000000000000000000029000000000078008008008000000000 [.done 3 0x3a759b642c854986b3ca2726395ba47c8, .done 3 0x8b625a7c4934365b8a97c2b94257386ca, .done 2 0x397b6c24a853b59a74682c, .done 2 0x3b5a4892c762784b6395ac, .done 2 0xa63925b7c4838a7c459b26, .done 2 0x79c6a3245b85478cb639a2, .done 2 0x43c85a269b7965b873c42a, .done 2 0x864ba9725c365372bc948a, .done 1 0x85b9a23c674, .done 1 0x2653ac74b98, .done 1 0x2836a5b7c49, .done 1 0x983c4ba2576, .done 1 0x4b827c5a639, .done 1 0x75239cba846])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p38 : ∀ c ∈ keys t38, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t39 : List (Nat × List Nat × Tree) := [
(1, [42, 146, 560, 770], .node 0x1801801801801801801801801801801801801801801801801801800000000a10a10a10000000a1029000000000078008008008 [.done 2 0x6ca78b2439595362bc8a74, .done 2 0x635b8a4c972b7245a38c96, .done 2 0x259a8367b4c32c97b4a568, .done 1 0xc9274b6a835, .done 1 0x567932cb8a4, .done 1 0x473529b8ac6, .done 1 0x76a5c2b9483]),
(1, [42, 146, 560, 772], .node 0x7041a90001881881881801801801801801801801801801801801800000000000000a9000000000029000000000078008008008 [.done 2 0xcb96524a3879cb678453a2, .done 2 0x94c68a37b25ab6c9834257, .done 2 0x658c7ab39245cb4639278a, .done 2 0xc896ab5237456948327abc, .done 2 0xb26738a549c9c24365a78b, .done 1 0x749b6c28a35, .done 1 0x348b6c9a275, .done 2 0x7b5428ca39648a6c2b5739, .done 2 0x78c5492a6b3394b7c2a865, .done 1 0x56c724ab893, .done 0 0x0]),
(1, [42, 146, 560, 776], .node 0x1801801801801801801801801801801801801801801801800000000000000a9000000000029000000000078008008008 [.done 2 0x47839ba25c632a7c86b954, .done 2 0x3b6a72c985496b843a52c7, .done 2 0x289a4b6c3759ab5634827c, .done 1 0x7824a3c965b, .done 2 0x65abc327849ca6b9435278, .done 1 0x79a54268c3b, .done 1 0x36245987abc, .done 1 0x9a56283c7b4, .done 1 0xbc48963a752, .done 1 0xab892654c73]),
(1, [42, 146, 560, 832], .node 0x180180180180180180180180180180180180180180180180000000000000000000000000029000000000078008008008 [.done 2 0x4627a598c3bb645ca93728, .done 2 0x382594c7b6a24ab5c73869, .done 2 0x239567c84ab9587ba42c36, .done 1 0x34ba5c87296, .done 1 0x37a965cb428, .done 2 0x5978ca4b2636c357b9a482, .done 1 0x6a573cb2984, .done 1 0x7c8a632459b, .done 1 0x42c6a597b83, .done 1 0x8ba9725436c, .done 1 0x3872cb45a96]),
(1, [42, 146, 560, 1092], .node 0x75e1a918018018018018018018018018018018018018018018018000000000010f000029 [.done 1 0xbc7389a5642, .done 1 0x5b43a769c28, .done 1 0x2879356ca4b, .done 1 0x376b528ac94]),
(1, [42, 146, 560, 1096], .node 0x180180180180180180180180180180180180180180180180000000000000000029 [.done 1 0x65c328a49b7, .done 1 0x568b9a32c47, .done 1 0x679b5a238c4, .done 1 0x5b6374c28a9, .done 1 0x43a7569cb82]),
(1, [42, 146, 560, 1104], .node 0x180180180180180180180180180180180180180180180180000000000000000029029 [.done 1 0x398c7ab4526, .done 2 0xc7b4a856239cba75689243, .done 1 0x4593c82b67a, .done 1 0x958673bc42a, .done 1 0x6b854379a2c]),
(1, [42, 146, 560, 1184], .node 0x18018018018018018018018018018018018018018018018000000000000010d [.done 2 0x24b59763ac82b954a8763c, .done 1 0xc3485ba6297, .done 1 0x63c92748a5b, .done 1 0x284a6cb9357]),
(1, [42, 146, 560, 1216], .node 0x180180180180180180180180180180180180180180180180000000000000000 [.done 1 0xbc35a768429, .done 1 0x98567a43c2b, .done 1 0x69c247b583a, .done 1 0x4ca59826b73, .done 1 0x9b23845ca67]),
(2, [42, 146, 578], .node 0x1800700700700700701801800700700701801801801801801801801800701800700700000000000000700700290290700700700080080080080d60000000d6070021021 [.node 0x1801801801801801801801801801801801801801801801801801800000000000000a9000000029029070070070008008008008 [.done 2 0x237b98a65c428b7c6a5349, .done 2 0x9b2c543786a97365cb82a4, .done 1 0xcb4958267a3, .done 1 0xbc85a293476, .done 1 0x526b748a93c, .done 1 0x792b86a4c35], .node 0x1801801801801801801801801801801801801801801801801801800000000000000a9000070029029070070070008008008008 [.done 2 0xb67c2984a355897c2ba463, .done 2 0xc9b568374a2427a3b9865c, .done 1 0x597c3a428b6, .done 1 0xba2c5943687, .done 1 0xa42c639875b], .node 0x290290290290290a90a9070070070156029029029180180029180070180 [], .node 0x70070070070070180180070070070180180180180180180180180070180 [], .node 0x180180180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180180180 []]),
(2, [42, 146, 580], .node 0x1a96d21881881887561a1180180180180180180180180180180180180180000000000000000029000000029029000000008008008008008000000000021000021 [.node 0x1a96d2188188188756180180180180180180180180180180180000000000000456029000029029000000008008008008008000000021 [.done 3 0xc29b36745a85289a74c36b4b57a38c269, .done 3 0x342b9a675c89428a3cb7652b4759a38c6, .done 2 0x6c3a8b7549242c89a567b3, .done 2 0x48cb3a752695c9376ab482, .done 2 0x7a689b4c52338ca724569b, .done 1 0x53648297bac, .done 1 0xa62758cb493, .done 1 0x429568a37cb, .done 1 0x29ac684375b, .done 0 0x0], .node 0x1a96d21881881881a1180180180180180180180180180180180000000000456029000000029029000000008008008008008 [.done 2 0x2b3a685749c53a6cb79842, .done 1 0xc6a59b28347, .done 2 0x3a82b6c9547756982bac34, .done 1 0x3ca6497258b, .done 1 0x29534a76bc8, .done 1 0xcab27635849, .done 2 0xb245a8c369759b64a7c328, .done 0 0x0], .node 0x1a96d21881881881a118018018018018018018018018018018000000000047f029000000029029000000008008008008008 [.done 2 0xc8a459b7632ac798b36452, .done 2 0x57cb639842aab95426738c, .done 2 0x9a48b56c3277598a362cb4, .done 2 0x3685b7a29c4ac735428b69, .done 1 0x42a6957b38c, .done 1 0x36582acb479, .done 1 0x49b783c625a, .done 0 0x0], .node 0x1a96d21881881881a1180180180180180180180180180180180000000000456029000000029029000000008008008008008 [.done 2 0x987c52b634a59a76c4832b, .done 2 0x84b6ca237596c9238745ab, .done 2 0x6ca58394b27cb87693a524, .done 2 0xa584cb236799ca4562387b, .done 1 0x5249abc6378, .done 1 0x47c8a9526b3, .done 2 0x3ca94876b25576943bc82a, .done 0 0x0], .node 0x1a91a91881887561a1180180180180180180180180180180180180000000029029000029 [.done 1 0x52a8b367c94, .done 1 0x796b43825ca, .done 2 0x95872bc4a638927cab3546], .node 0x1a91a91881887561a1180180180180180180180180180180180180000000029029000029029 [.done 2 0x4a359b6872c7a896c435b2, .done 1 0x975428cba63, .done 2 0x76453a2b9c84c95b378a26], .node 0x1a91881881887561a1180180180180180180180180180180180180000000000029029 [.done 1 0x2bca7843956, .done 1 0x435a26bc987, .done 1 0x649ba287c35], .node 0x1a91881881887561a1180180180180180180180180180180180180000000000029029 [.done 2 0x69a7c25348b9a28b7c3564, .done 1 0x3ca956748b2, .done 1 0x78953a24cb6], .node 0x290290290290294561a1180180180180029029029180180029180180180 [], .node 0x1a91881881881a11a1180180180180180180180180180180180180 [], .node 0x1a91881881881a11a1180180180180180180180180180180180180 [], .node 0x1a91881881881a11a1180180180180180180180180180180180180 [], .node 0x1a91881881887561a1180180180180180180180180180180180180 [], .node 0x0 []]),
(2, [42, 146, 584], .node 0x180180180180180180180180180180180180180180180180180180180000000000000029029000000029029000008008008008008008000000021021000021 [.node 0x180180180180180180180180180180180180180180180180000000000000029029000029029000008008008008008008000021021 [.done 2 0x6835a4c297b8c947b32a56, .done 2 0x9c8b546a7235672abc4839, .done 2 0xc5ab28937646b5934c782a, .done 1 0x5c76382b94a, .done 1 0x2784935cab6, .done 1 0xb6439a58c27, .done 1 0x46a78392cb5], .node 0x21021180180021180021180180021021180180021180180000021021021021000000021021000008008008008008008 [.done 2 0x2b368a4579c729486a3b5c, .done 2 0x9a7265cb4386ab9527c438, .done 2 0x8b94a3c5726564c982a37b, .done 1 0x379548acb26], .node 0x180180180180180180180180180180180180180180180180000000000029029000000029029000008008008008008008 [.done 2 0x873b56249ca423acb69857, .done 2 0x93b87c42a563974b86c52a, .done 1 0x78a9234c65b, .done 1 0x462379a8bc5, .done 1 0xc58a2b36479, .done 1 0xba7542c8396], .node 0x180180180180180180180180180180180180180180180180000000029029000029029 [.done 1 0xba6283c5947, .done 1 0x452b9837c6a, .done 1 0xc6947a825b3], .node 0x180180180180180180180180180180180180180180180180000029000029029 [.done 1 0x467892a5c3b, .done 1 0x37cb458296a], .node 0x180180180180180180180180180180180180180180180180000029000029029 [.done 1 0x46a3578b92c, .done 1 0x24cb9678a35], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x29029029029180180180180180029029180180029180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 []]),
(2, [42, 146, 592], .node 0x180180180180180180180180180180180180180180180180180180180000000029000029029000000029029008008008008008008008000000021021000021021 [.node 0x180180180180180180180180180180180180180180180180000000029000029029000029029008008008008008008008000021021 [.done 3 0x3bc2957a684528b63794ac8b596a7432c, .done 2 0x5a7c3986b24a94258c7b36, .done 1 0xba7684325c9, .done 1 0x5a69b2c3487, .done 1 0x92b84756a3c], .node 0x21021180180021180021180180021021180180021180180000021021021021000000021021008008008008008008008 [.done 1 0xc57a82b3469, .done 1 0xa78593bc246, .done 1 0x4bc756239a8], .node 0x180180180180180180180180180180180180180180180180000029000029029000000029029008008008008008008008 [.done 1 0xc68b752934a, .done 1 0x379b86c2a54, .done 1 0x56832ca4b97, .done 1 0x3295764ba8c], .node 0x180180180180180180180180180180180180180180180180000029029029029 [.done 1 0xa8976c5324b], .node 0x180180180180180180180180180180180180180180180180000029029029029 [.done 1 0x4ab97352c86], .node 0x29029029029180180180180180029029180180029180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 []]),
(2, [42, 146, 672], .node 0x21021180180021180021180021180180021021021180021180180180000021021021021021000008008008008008008008008008008000021021021021 [.node 0x21021180180021180021180021021021180021180180180021021021021021000008008008008008008008008008008 [.done 2 0x5b79463a28c64a7c239b58], .node 0x180180180180180180180180180180180180180180180180000021021021021 [.done 1 0xac594b36728], .node 0x21180021180021180021180021021021180021180180180 []]),
(2, [42, 146, 704], .node 0x180180180180180180180180180180180180180180180180180180180000000029029029029008008008008008008008008008008008000021021021021 [.node 0x21021180180021180021180180021021180021180180180000021021021021008008008008008008008008008008008 [.done 1 0xb647c9a2853], .node 0x29029029029180180180180180029029180029180180180 [], .node 0x180180180180180180180180180180180180180180180180 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p39 : ∀ c ∈ keys t39, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t40 : List (Nat × List Nat × Tree) := [
(2, [42, 148, 200], .node 0x80080080080080080006a10001f06411900001e46211841e01801800080080080080080080080080080080080080080080080000000000003a1000000101000000070000070010010000383064000064004004 [.node 0x80080080080080083213210001f03211900001841e0180008008008008008008008008008008008008000321321321000101000000070070010010321064 [.done 3 0x7ba9825463c7839465abc25243986cab7, .done 3 0x65978c34b2ab863c57a924a597c8623b4, .done 2 0xa2859c746b389632ac47b5, .done 2 0x7285c3469baa7954823bc6, .done 1 0x4ba36257c98, .done 0 0x0], .node 0x80080080080080080006a10001f06411901e41841e01800080080080080080080080080080080080080000003a1000000101000070000070010010 [.done 3 0x97bc32854a64b6795238ca37246c9ab58, .done 2 0x2b9537a864c9a84b7c3526, .done 3 0x9c4b268375ab9274836c5a3b78c5a9246, .done 2 0x869275b4a3c63bc4789a52, .done 2 0xb7523968ac47a45c62893b, .done 2 0x5387a4926cb2895467abc3, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491980006a10001900001e46211841e01800000000000003a90000001090000000780080080080000003a1000101000070 [.done 3 0x582376c9ab4c68439b275a289a7456b3c, .done 3 0x39528746acb7c5a26948b33724a986cb5, .done 2 0x72a596c38b4ab526c39784, .done 2 0x89cb26a7345b285c6479a3, .done 2 0x83a794562cba2638c597b4, .done 2 0x47392b65a8c38942c6a57b, .done 2 0x793a425b6c869c735842ba, .done 1 0xcb284a39765, .done 1 0x39b87ca6245, .done 1 0xc543ab68729, .done 1 0x9267ca45b38, .done 1 0x8c23b94756a, .done 1 0x9ca4786b235, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a96d21f86491987566a11f06411907361e46211841e01801800000000000003a9000000109000008008008008008000000000176000101 [.done 3 0xc743a25698b8275b634ca9c68b375492a, .done 2 0xb396245a87c92b48c3a576, .done 3 0x3c285a7b946a7952c3b68423a75c684b9, .done 2 0x7483c592a6b36248975cab, .done 2 0xb29657c4a38425c96ba873, .done 2 0x4698325cba746ca952b837, .done 2 0x5c49a6738b2c6b2837594a, .done 2 0x35642987acb68b479a3c52, .done 1 0x6c5873a49b2, .done 1 0x8ac6b542397, .done 2 0x329784cb65a9527bc6348a, .done 0 0x0], .node 0x6a90001f86491980006a11f01900001e46211841e01800000000000003a90000001090080080080080080080000003a1000000101 [.done 3 0x5bac73428694c27598ba634973a285bc6, .done 2 0xc72b346859a928bc4765a3, .done 2 0x639b584a27c8b495732ac6, .done 2 0xa87c65394b23c86b7952a4, .done 2 0xa79bc246835589ab47c362, .done 1 0x89a54276cb3, .done 1 0xc78a52963b4, .done 1 0xc9723b48a65, .done 1 0x4c7968352ba, .done 1 0x89673ba2c45, .done 1 0x9b78a56324c, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491980000006411905461e46211841801800000000000003a90000080080080080080080080080000000003a1000 [.done 2 0x6a32cb47985bc9a7486532, .done 3 0x8375a964cb22b7a49c356832b98564a7c, .done 2 0x69a83c27b4547528a369cb, .done 2 0xb93528c746a972c658ab43, .done 1 0xc7429ab5386, .done 1 0xab78c942563, .done 1 0xc82ba356947, .done 1 0x42c6ba35897, .done 1 0x29c78a364b5, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x2842840001f86491982842f61f02951902e61e42851841e0180180000000000000104008008008008008008008008008 [.done 1 0x48a795236cb, .done 1 0xcab76824395, .done 1 0x7c94b65283a, .done 1 0x489a53267cb, .done 0 0x0], .node 0x6a90001f86491986a10001f06415461e46211e0180180000000000008008008008008008008008008008008 [.done 1 0x56249acb387, .done 1 0x452c687b93a, .done 1 0x9b5267843ac, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491986a10001f01906831e41841e0180180000000008008008008008008008008008008008008 [.done 1 0x28b9547a6c3, .done 1 0x7c6b85329a4, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491986a10006411905466211841e0180180000008008008008008008008008008008008008008 [.done 1 0xca975b23648, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491986a11f06411901e46211841e0180180008008008008008008008008008008008008008008 [.done 0 0x0, .done 0 0x0], .node 0x80080080085461f0546190 [], .node 0x5d65d2008008008 [], .node 0x8008008008008 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p40 : ∀ c ∈ keys t40, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t41 : List (Nat × List Nat × Tree) := [
(2, [42, 148, 328], .node 0x80080080080080080006a10001f06411901e41841e01e01801801800080080080080080080080080080080080080080080080000003a1000000000000101000000070000070010010 [.node 0x6a90001f81981980006a11f01901e41841e01e01801800000003a90000000000001090000000780080080083a1000000000101070070 [.done 3 0xb49ac568273c759a642b383b28c954a76, .done 2 0x3782c6b49a57c63289ba45, .done 2 0x58473cab26968329b74c5a, .done 2 0x94b72c36a8527a3c65849b, .done 2 0x89b54c3762a7c68b94325a, .done 2 0x472acb9853637c95b826a4, .done 1 0x435c769ba82, .done 1 0x4c523a978b6, .done 1 0x9a3824765bc, .done 1 0x574ba9836c2, .done 1 0x26b9a5783c4, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a96d21f86491987566a11f06411901e41841e01e01801801800000003a9000000000000109000008008008008008000000176000000101 [.done 3 0x5c3ba9672843492a8c657b2c978b3546a, .done 2 0x245b6a9783c49265c3ba78, .done 2 0xca638b497254278a5c6b93, .done 2 0xb2673a4985ca27849cb653, .done 2 0xb63827c495a89637bac425, .done 2 0x239784ba65c479c68a352b, .done 1 0x42893ca6b75, .done 2 0x4b2385ca97653649a28cb7, .done 2 0x492b375ac86638a4c529b7, .done 1 0x5362a7b948c, .done 1 0xcba68972534, .done 0 0x0], .node 0x6a90001f86491980006a11f01901e41841e01e01801800000003a90000000000001090080080080080080080003a1000000000101 [.done 2 0xc63ab2845975c864ab2793, .done 2 0x48bc672a35993bc4a68572, .done 3 0xa3486c97b259628bc543a7ab76259c483, .done 2 0x647a89b2c3556ac327b894, .done 2 0x49237cba85627a6935cb48, .done 1 0x7348c6b5a92, .done 2 0xbac7263489538249576cab, .done 2 0x64b3a279c8523a7496b8c5, .done 1 0x8a59b327c64, .done 1 0x6b9452a8c73, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6ab6a90001f86491986a10001f06411e41841e01e01801800000003a93a90000000080080080080080080080080000003a1105 [.done 2 0xb49823c657a9c6358742ab, .done 2 0xb37a8c9654275624a3c9b8, .done 1 0x7c398a465b2, .done 1 0x798bc2a3465, .done 1 0x2a86cb57439, .done 1 0x4a6c2b93875, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491980000006411901e41841e01801801800000003a90000000080080080080080080080080080003a1000 [.done 2 0xb647c295a83278a6b4c539, .done 2 0x3962b7ca5844683bc7529a, .done 2 0xc537849ba62574cb69a382, .done 1 0x74c326589ba, .done 1 0x39b74c5862a, .done 1 0x47b9325ca86, .done 0 0x0, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491980001f06411901e41841e01801801800000003a90000080080080080080080080080080080000003a1000 [.done 3 0x76932ab5c488b4a673259ca6b32459c87, .done 2 0x94a7c62385b2c586379a4b, .done 2 0x6297cb385a49a7386bc245, .done 1 0x6c4259a738b, .done 1 0x4286a793b5c, .done 1 0x63594a7c82b, .done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x2842840001f86491982842f61f02951901e41841e01e0180180180000105104008008008008008008008008008008008 [.done 2 0x6a8935c2b74b273a896c54, .done 0 0x0], .node 0x6a96a90001f86491986a10001f01901e41e01e0180180180000008008008008008008008008008008008008008 [.done 1 0x567ab8234c9, .done 0 0x0, .done 0 0x0], .node 0x6a90001f86491986a10006411901841e01e0180180180008008008008008008008008008008008008008008 [.done 0 0x0, .done 0 0x0, .done 0 0x0], .node 0x5d65d2008008008 [], .node 0x8008008008008 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p41 : ∀ c ∈ keys t41, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t42 : List (Nat × List Nat × Tree) := [
(2, [42, 148, 560], .node 0x6a91f81f81981980006a11f01900001e46211846831e01801801800000000000003a90000000000001090000000780780080080080000003a1000000000101000070070 [.node 0x6a91f81f81981980006a10001e46211846831e01801800000000000003a90000000000001090000780780080080083a1000101 [.done 3 0x672c849b5a39a4825b6c372346897acb5, .done 2 0x23786ca49b5ca856924b37, .done 2 0xc5b9742386a5649728ca3b, .done 2 0x582a6b934c78b59274ca36, .done 2 0x7c9236a485b5783c6a92b4, .done 2 0x49263b8c7a59b8725ac463, .done 1 0x8a3b26457c9, .done 1 0x5628739ba4c, .done 1 0x28a35b96c47, .done 1 0x8c5936b4a72, .done 1 0x7263c984ab5, .done 0 0x0, .done 0 0x0], .node 0x3213211f81f81981983211f00001e43211846831e018018000032132132132110d000000109000000078078008008008000321105 [.done 3 0x9ba6783425c3426a7bc8593589c2a7b64, .done 2 0x456238ba79c4ac6387b952, .done 2 0x72a496c8b3529a46873bc5, .done 2 0x694c357b28a27b48c965a3, .done 2 0x2a8c653b749ba3c2896754, .done 1 0x69b87c235a4, .done 0 0x0], .node 0x6a91f81f81981980001900001e46211841e01801801800000000000003a90000000001090000000780780080080080003a1000 [.done 3 0x69a54b7c832364ca75892b425b8a9c763, .done 2 0xab49827c536c384b76a952, .done 2 0x9374a685bc2c89ba375426, .done 2 0x4a8c95237b658ab79423c6, .done 2 0x329b6ca48577c598624ba3, .done 2 0x8a745c9b3268ac543b6972, .done 1 0x9865acb4237, .done 1 0xb9835c247a6, .done 1 0x835c4279ba6, .done 1 0x8b294365a7c, .done 1 0x45b7c69283a, .done 1 0xb6952c8347a, .done 0 0x0, .done 0 0x0], .node 0x2842841f81f81981982841f01902e61e41841846831e0180180180000000105105104000000105104000000078078008008008 [.done 1 0x29378b65c4a, .done 2 0x6cb3724a598bca73268459, .done 2 0x49c68b2a73549b7632ac58, .done 2 0x5936ca724b8568a943b27c, .done 1 0x8b275c93a64, .done 1 0x32b65c7a984], .node 0x6a96a91f81f81981986a11f00001e41846831e01801801800000000003a910d000000000109000000078078008008008 [.done 2 0xa48927563cb845962bac37, .done 2 0xab58367942c36cb72894a5, .done 2 0x5a6b3c48729746ba9528c3, .done 2 0x28365ab94c738a54b96c27, .done 1 0x6c5b283a479, .done 1 0x79832ca6b45, .done 1 0xbc34a926758, .done 1 0x9b457a283c6, .done 1 0x53ba69c4782], .node 0x6a91f81f81981986a11901e41841846831e01801801800000000003a9000000000000109000000078078008008008 [.done 2 0x648529b37ca8427a59b63c, .done 2 0x94a3c26b8578392cab5476, .done 2 0xa4c5b93826724cb953687a, .done 1 0xc96b8735a24, .done 2 0xa583c7942b66a42bc75398, .done 1 0x6a7c843529b, .done 1 0x7b8596c234a, .done 1 0x73958abc264, .done 1 0x67254bc389a, .done 0 0x0], .node 0x6a91f81980006a11f01900001e46211846831e01801800000003a9000000109 [.done 1 0x3a95872bc46, .done 1 0x728395c6ba4, .done 1 0x6bc43527a98, .done 1 0xa794cb36258, .done 1 0xb96387c524a, .done 0 0x0, .done 0 0x0], .node 0x6a91f81980006a11f01900001e46211846831e01801800000003a9000000329109 [.done 1 0x24679bc58a3, .done 2 0x536427a98bca8476c9532b, .done 1 0x28b6a39c745, .done 1 0x25b396a8c74, .done 1 0xb526ac74839, .done 0 0x0, .done 0 0x0], .node 0x3291f81f81986a16a11f01900001e43291846831e018018032932932932910d [.done 1 0xabc64597832], .node 0x88d1f81981980006a11f01900001e46211846831801801800000000003a910d [.done 1 0x7b5a248936c, .done 1 0xb38794265ac, .done 1 0x238a6549b7c, .done 1 0x2c89534b67a, .done 0 0x0], .node 0x1f81981980006a11f01900001e46211841e01801801800000000003a9000 [.done 1 0x49b586237ca, .done 1 0x8a649c3257b, .done 1 0xca4289b6537, .done 1 0xab35c628479, .done 1 0xa2934b5c768, .done 0 0x0, .done 0 0x0], .node 0x28c1f81f819819828c28c1f01902ee1e41841846831e0180180180 [], .node 0x6a91f81f81986a16a11f01900001e41846831e0180180180 [.done 1 0xca8692b4573], .node 0x6a91f81f81986a16a11f01900001e41846831e0180180180 [.done 1 0x8a952c673b4], .node 0x6a91f81981980006a11f019054e1841846831e0180180180 [.done 0 0x0], .node 0x6a91f81981980006a11f01901e41841846831e0180180180 [.done 0 0x0], .node 0x5ce1ec1981985c6190 [], .node 0x5841f81f8198198 [], .node 0x0 []]),
(2, [42, 148, 580], .node 0x700700700700707566a10700700707361e46211846831e01801800701800700700000003290000700700700700700700080080080080083d6000000107070321101 [.node 0x6a96a96d21f86491986a11f04b57361e44a56831e018018018018000000000032910d000000329070070070008008008008008 [.done 2 0x524a79b836c87b923ca456, .done 2 0x695a7438b2c897ab64c325, .done 2 0x68b25a4c937752b643c9a8, .done 1 0x56234a89b7c, .done 1 0x34769a28b5c], .node 0x6a96a96d21f86491986a11f01906831e41846831e018018018018000000000032910d000070329070070070008008008008008 [.done 2 0x8a29b4c3657279a485c3b6, .done 1 0x3857c4a62b9, .done 1 0x762ac458b93, .done 1 0x7b5243a689c], .node 0x7007007007007010f10f07007007017f1e410f1846831e0180180070180 [], .node 0x6a96d21f84bd6a16a11f06411907361e44ad6831e0180180180180 [], .node 0x6a96d21f81986a16a11f064119068b1e41846831e0180180180180 [], .node 0x0 []]),
(2, [42, 148, 584], .node 0x6a91f81f81981980006a11f01901e41e46211841e01e0180180180000000000000329329000000329109000008008008008008008000000321321000101 [.node 0x6a91f81f81981988851901e41e46211841e0180180180000000000000329329000329109000008008008008008008000321105 [.done 3 0x68745cb39a245b37a268c9749c65a2b83, .done 2 0x53692cba47882a495b673c, .done 2 0x9bc528764a348c52b6a793, .done 1 0x689a5c23b74, .done 1 0x79235bc6a48, .done 1 0x23547a68cb9, .done 1 0x286b35a9c74, .done 0 0x0], .node 0x3213211f81f81981983211f01e41e41841e01e018018018000032132132110d000000321109000008008008008008008 [.done 2 0x6c7a9b5483269a27c5b834, .done 2 0x425b69ca8734a6c89b7352, .done 2 0xc3a49b872657564ac82b39, .done 1 0x423865b97ac], .node 0x6a91f81f81981986a11901e41841841e01e018018018000000000032910d000000329109000008008008008008008 [.done 2 0x6983a274cb54c6a8275b93, .done 2 0xa6738594cb2c7524ab9386, .done 1 0xb3a5c874629, .done 1 0x29564ab37c8, .done 1 0x3792b45a86c, .done 1 0x623bc4875a9, .done 0 0x0], .node 0x6a91f81980006a11f01901e41e46211841e01e0180180000000329329000329109 [.done 1 0xab872c46953, .done 1 0x53b74692a8c, .done 1 0x37c895b2a64, .done 0 0x0, .done 0 0x0], .node 0x88d1f81981980006a11f01901e41e46211841e018018018000032900032910d [.done 1 0xca73b942856, .done 1 0x5a736bc9284, .done 0 0x0], .node 0x88f1f81981980006a11f01901e41e46211841e018018018000032900032910f [.done 1 0xc9a7b526384, .done 1 0x639ba825c74, .done 0 0x0], .node 0x6a91f81f81986a16a11f01901e41e41841e01e0180180180 [], .node 0x3291f81f81986a16a11f01901e41e41841e01e0180180180 [], .node 0x6a91f81981980006a11f01901e41841841e01e0180180180 [.done 0 0x0], .node 0x6a91f81981988876a11f01901e41841841e01e0180180180 [], .node 0x5841f81f8198198 [], .node 0x0 []]),
(2, [42, 148, 592], .node 0x6a91f81f81981980006a11f01900001e46211846831e0180180180000000329000329329000000329109008008008008008008008000000321321000321101 [.node 0x6a91f81f81981988851900001e46211841e0180180180000000329000329329000329109008008008008008008008000321105 [.done 3 0x4a7c9b83256ca5b3498276357a48b6c29, .done 2 0x9a43b52867c93547acb628, .done 1 0x84c67ba5932, .done 1 0xca4263b5978, .done 1 0x527a89bc634, .done 1 0x78b2a635c49, .done 0 0x0], .node 0x3213211f81f81981983211f01e41e41846831e018018018000032132132110d000000321109008008008008008008008 [.done 2 0x569a4382bc78346b9c572a, .done 1 0xbc795862a43, .done 1 0x5ab72368c94], .node 0x88d6a91f81f81981986a11901e41841841e01e018018018000032900032910d000000329109008008008008008008008 [.done 1 0x3b954a7c286, .done 2 0x7a835b962c47a6c892354b, .done 1 0x56732c9a4b8, .done 1 0x26c783ab594], .node 0x88d1f81981980006a11f01900001e46211841e018018018000032932932910d [.done 1 0x39c68754ba2, .done 1 0x7469cab3582, .done 0 0x0], .node 0x88f1f81981988876a11f019054e1e46211841e018018018000032932932910f [.done 1 0x5a86497b23c], .node 0x3291f81f81986a16a11f01901e41e41846831e0180180180 [], .node 0x6a91f81981988856a11f01901e41841841e01e0180180180 [], .node 0x6a91f81981988876a11f01901e41841841e01e0180180180 [], .node 0x1e41e41981981e41e4190 [], .node 0x5841f81f8198198 [], .node 0x0 []]),
(2, [42, 148, 672], .node 0x32132155a1f83211983211f03211905461e43211841e018018018018000032132132132110d000008008008008008008008008008008000321321321105 [.node 0x32132155a1f83211983211901e43211841e018018018018032132132132110d000008008008008008008008008008008 [.done 2 0xa32c87965b47492a35c86b], .node 0x6ab1f86491986a11f01901905461e462118418018018018000032132132110d [.done 1 0x59387b6a42c], .node 0x3211f83211983211f03211901e43211841e0180180180180 []]),
(2, [42, 148, 704], .node 0x88f6a955a1f86491986a31f06411905461e46211841e018018018018000000032932932910f008008008008008008008008008008008000321321321107 [.node 0x32132155a1f83211981941901e41841841e018018018018000032132132110d008008008008008008008008008008008 [.done 1 0x2a8c57b6394], .node 0x3291fc19c1986a31f06411901ec18c1841e0180180180180 [], .node 0x6a91f86491986a31f06411901e46211841e0180180180180 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p42 : ∀ c ∈ keys t42, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t43 : List (Nat × List Nat × Tree) := [
(2, [42, 176, 200], .node 0x8008008008008008180180060060180180060060180180180008008008008008008008008008008008008008008008060060000000000000000000000060060010010010010000060060004004004004 [.node 0x8008008008008008180180060060180180060180008008008008008008008008008008008008060000000000000000060060010010010010 [.done 2 0xa598c342b7638427c965ab, .done 2 0x7b954a63c82a9857243cb6, .done 2 0x5843c7b2a698b425793a6c, .done 2 0x29456c3b87ab6c492857a3, .done 2 0x63ab289c57495b26387ac4], .node 0x180180060060180180180180060180060060180180060060000000000000000000008008008008008008060000000000000000 [.done 2 0x79682c3b4a595b68c74a23, .done 3 0xc84a5379b26a5b27c834698b4c23657a9, .done 2 0xb9524a73c6895ba3c68724, .done 2 0x7c3a94582b6256ba438c79, .done 2 0xca52b8963742c58a37964b, .done 2 0xc48a72596b346378c95b2a, .done 2 0xb397c5268a4726b534a89c, .done 1 0x9b7854a6c23, .done 1 0x5346c297a8b, .done 1 0x458b962c37a, .done 1 0x65842bac739], .node 0x180180060060180180180060060180180060060180180180060060000000100100100008008008008008008008060060000000100 [.done 3 0x34a9bc2578672bc5486a933785b9c62a4, .done 2 0x28b96345ca734c5b79682a, .done 1 0x42c5ba87693, .done 1 0xb968a7c5234], .node 0x70070006006018818870006006018018006006018018018006006000000040010c008008008008008008008008060060000000104 [.done 3 0x5ac486739b253946ca87b2843a27bc659, .done 2 0x7ca462b98532c63798b54a, .done 1 0x6a235c9b748, .done 1 0x94a25763cb8], .node 0x180180060060180180180060060180180060060180180180060060000000104008008008008008008008008008 [.done 1 0x9ba53c42786, .done 1 0x4c798236a5b], .node 0x704188060060188188180060060180180060060180180180060060000000008008008008008008008008008008 [.done 1 0x9b45387a6c2, .done 1 0x39ba76c4258], .node 0x180180180180180180180180180180180180180180000000000008008008008008008008008008008008 [.done 1 0x96ca42b3875, .done 1 0xc65a897342b, .done 1 0x3a95847b26c], .node 0x180180180180180180180180180180180180180180000068008008008008008008008008008008008008 [.done 1 0x93526bc74a8]]),
(2, [42, 176, 328], .node 0x8008008008008008064180064064180180064064180180180008008008008008008008008008008008008008008008064064064064000000000000000064064010010010010 [.node 0x64180064064180180064180064180064064180180064064064064000000000000008008008008008008064064064000000000 [.done 2 0xab35798c26432a65bc9748, .done 2 0xb5876a9c423a72c956b384, .done 2 0xa86c943725ba37c945b286, .done 2 0x978a53c26b4467b52a3c89, .done 1 0xbc34a875962, .done 1 0x237a59648cb, .done 1 0x893a2b7c654], .node 0x180180180180180180180180180180180180180180180180000000100100000000100008008008008008008008000000100 [.done 2 0x6b9ca5724837239ab4c568, .done 2 0xb93825a764c4a7829365cb, .done 2 0xa24b368c97558ca3694b72, .done 2 0x85a7632b94cb62c3a87594, .done 1 0x926754bac38, .done 1 0x423acb86579], .node 0x70070018818818818870018018018018018018018018018000000040006c000000008008008008008008008008000000064 [.done 2 0x684a3297b5c2683594b7ca, .done 2 0x7c2a59b483663a54b8297c, .done 2 0xb582c739a6469a7543bc28, .done 2 0x39b624a7c58839bc25a476, .done 1 0x46932578bca, .done 1 0x896ab534c27], .node 0x18018018018018018018018018018018018018018000000006c06c000008008008008008008008008008000000064064 [.done 2 0x79586acb423b58c4a96723, .done 2 0xc389a6b57429b365a4728c, .done 1 0x3698bc42a57, .done 1 0xba356c87294, .done 1 0x6b8753249ac], .node 0x18018018018018018018018018018018018018018006c00006c06c008008008008008008008008008008064000064064 [.done 2 0x6a34982bc753978bc264a5, .done 1 0x8c79b452a63]]),
(2, [42, 176, 336], .node 0x8008008008008008180180180180180180180180180180180008008008008008008008008008008008008008008008000000000000000000000000000070070010010010010 [.node 0x180180180180180180180180180180180180180180000000000000000000000000008008008008008008000000000000000 [.done 3 0x83b79ac6452b9c4257386a2a783649cb5, .done 2 0xb75c269348a726ac4b3598, .done 2 0x596b7a3c428c9b34267a85, .done 2 0x9c873452b6aa798b5c2436, .done 2 0xa38c7b459266b3a2c57498, .done 1 0x4687592cba3, .done 2 0x843b9725c6a7cb9635a824, .done 1 0x925c84b7a63, .done 1 0x79b83c42a65, .done 1 0x467b98235ca, .done 1 0x9763a245cb8, .done 1 0x3728c65a9b4, .done 1 0x84c579326ab], .node 0x180180180180180180180180180180180180180180180180000000100100000000100008008008008008008008000000100 [.done 2 0xb74ca9825363c42a65798b, .done 2 0x6294758bc3a897342c6ab5, .done 2 0x39572bca6846a4382957cb, .done 1 0x5b3a27869c4, .done 1 0x4c289753b6a, .done 1 0xa785b23c694], .node 0x70070018818818818870018018018018018018018018018000000040010c000000008008008008008008008008000000104 [.done 3 0xa5728bc349643cba9258769738c25a4b6, .done 2 0x2a6743c85b929a4b36c875, .done 1 0x742ca58b936, .done 2 0xb267548a39c54987ca263b, .done 1 0xb35c824a697, .done 1 0x62cb7a35948], .node 0x180180180180180180180180180180180180180180000000000000000008008008008008008008008008000000000 [.done 2 0x834b9ac2765bc826795a43, .done 2 0x5b873a942c6378a56cb429, .done 2 0x358b7ac6429652b9ca8734, .done 1 0x4b823769a5c, .done 1 0xca75b342896, .done 1 0x3972b48a6c5, .done 1 0x4296a57c8b3, .done 1 0xb3754a9682c], .node 0x180180180180180180180180180180180180180180000000000000008008008008008008008008008008000000000000 [.done 2 0xa9567324cb8428c56ba739, .done 2 0x694ca37258b38b47ca6592, .done 2 0xc67b82459a34b238c5a976, .done 2 0x5a873c2964b2843ba67c59, .done 1 0xab3452c6978, .done 1 0xc6b853942a7, .done 1 0x5a763829c4b, .done 1 0xa586cb34279], .node 0x180180180180180180180180180180180180180180180180000000104008008008008008008008008008008008 [.done 1 0x984257bac63, .done 1 0x9b75a86c432], .node 0x704188188188188188180180180180180180180180180180000000008008008008008008008008008008008008 [.done 1 0x25c893ba674, .done 1 0xc75a32b8694], .node 0x180180180180180180180180180180180180180180000008008008008008008008008008008008008008 [.done 1 0xa79c245b386], .node 0x180180180180180180180180180180180180180180008008008008008008008008008008008008008008 []]),
(2, [42, 176, 584], .node 0x180070070070070070180180070070180180180180180180180070070000000000000070070070070070008008008008008008000000000000000000 [.node 0x180070070070070070180070070180180180180180180180070070000000100100070070070070008008008008008008000000100 [.done 2 0x4697325acb8326954a87bc, .done 3 0x8b7ac932546438275ac6b97893bc42a56, .done 1 0x253c678ba94, .done 1 0xa683c54b972], .node 0x70007007007007007070007007018018018018018018018007007000000040010c070070070070008008008008008008000000104 [.done 2 0x526cb8739a4c39b28a7645, .done 2 0x8b597ac24632573acb4869, .done 1 0xbc64539287a, .done 1 0x9b48362c75a], .node 0x180180180180180180180180180180180180180180180180000000000000104000000104104070008008008008008008 [.done 2 0xc372b4956a85367824acb9, .done 1 0x943ab6c7528, .done 1 0xa7386c5924b, .done 1 0xa62cb479853, .done 1 0x27453c869ba, .done 1 0x9324b67a5c8], .node 0x70470418818818818818018018018018018018018018018000000000000010c000000404070070008008008008008008 [.done 2 0x49c8a653b7236a47b258c9, .done 1 0x48c2b6537a9, .done 1 0xb98c742a635, .done 1 0x42c56378a9b, .done 1 0x485c2b3976a, .done 1 0x2a5984b3c67], .node 0x180180180180180180180180180180180180180180000000000000000000000070070070008008008008008008 [.done 1 0x86b7259a34c, .done 2 0x6cb7839425ab752c436a98, .done 1 0xb37a625984c, .done 1 0xac6459237b8, .done 1 0x4327689acb5, .done 1 0x7a3584629bc, .done 1 0x4a65bc23789], .node 0x180180180180180180180180180180180180180180000000000000000070000070070070008008008008008008 [.done 1 0x269cb53a748, .done 1 0x246739c8b5a, .done 1 0x72b3c9a8564, .done 1 0x752639a8bc4, .done 1 0x4cba6758293, .done 1 0x7538c246b9a], .node 0x70070070070070180180070070180180180180180180180 [], .node 0x70070070070070180180070070180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p43 : ∀ c ∈ keys t43, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def t44 : List (Nat × List Nat × Tree) := [
(2, [42, 176, 592], .node 0x180180180180180180180180180180180180180180180180180000000000000000000000000000000008008008008008008008000000000000000000000 [.node 0x180180180180180180180180180180180180180180180180000000000000100100000000100008008008008008008008000000100 [.done 2 0xa9cb82534765724693acb8, .done 2 0x493ba75c62838965a2cb47, .done 2 0x26b3894a5c743b9a5c7628, .done 2 0x6879a5b2c438326a794c5b, .done 1 0x8c765a2349b, .done 1 0x4783a62bc95, .done 1 0x5938cba4627, .done 1 0xac46732895b], .node 0x70070018818818818870018018018018018018018018018000000000000040010c000000108008008008008008008008000000104 [.done 2 0x5a632b89c47a28476cb593, .done 3 0xcb7935a6824973cb624a5868493c7a52b, .done 2 0x2ba8765493c2784c695b3a, .done 2 0x9524cb67a833659a7c248b, .done 1 0x693ab4c7258, .done 1 0x9243768bc5a, .done 1 0x28a63bc4579, .done 1 0xc23698a45b7], .node 0x180180180180180180180180180180180180180180000000000000000000000000000008008008008008008008000000000 [.done 2 0x6b78a24c3593896a524cb7, .done 2 0x92c743586ba7586bc42a93, .done 2 0x497ac23b8655b438962c7a, .done 2 0x6893c5a274b9a7842b356c, .done 2 0xa24597b68c32c3a587964b, .done 1 0x349ca82576b, .done 1 0x7bac4892365, .done 1 0x846c25a3b79, .done 1 0x7c632945a8b, .done 1 0x42b9a756c38, .done 1 0x24a89b3c765, .done 1 0x5c294b6387a], .node 0x180180180180180180180180180180180180180180180180000000000000104000000104104008008008008008008008 [.done 1 0x27945ab83c6, .done 2 0x5982a67cb34ba548793c26, .done 1 0x27983acb465, .done 1 0x2894abc5736, .done 1 0xb4a295368c7, .done 1 0x5286a4973cb], .node 0x70470418818818818818018018018018018018018018018000000000000010c000000404108008008008008008008008 [.done 2 0xb2456978ac3938a65c7b42, .done 1 0x9834c2a6b57, .done 1 0xb762c85a394, .done 1 0x5a96b2c3784, .done 1 0x84b59c7623a, .done 1 0x24ac8b56379], .node 0x180180180180180180180180180180180180180180000000000000000000000000000008008008008008008008 [.done 1 0x53294687acb, .done 2 0x865ba394c724675839b2ca, .done 1 0x9bc36825a74, .done 1 0x537a64c892b, .done 1 0x9b6a287c453, .done 1 0xc5349b7862a, .done 1 0x3c57a84b962, .done 1 0x7c3a589b426, .done 1 0x6958a27cb34], .node 0x180180180180180180180180180180180180180180000000000000000000000000000008008008008008008008 [.done 1 0x7826bac5493, .done 2 0x786b23c459a3a8c642957b, .done 2 0x5382c7ab46947ac9832b56, .done 1 0x25bc84679a3, .done 1 0x4b98526a73c, .done 1 0x8962c3a4b75, .done 1 0x7986a45bc23, .done 1 0x28a597364cb, .done 1 0x7a9235684bc], .node 0x180180180180180180180180180180180180180180180180000000000000108 [.done 1 0x97c48b2563a, .done 1 0xa57bc648293, .done 1 0xc698ab23745, .done 1 0x4a7c95b8326], .node 0x70818018018018018018018018018018018018018018018000000000000010c [.done 1 0x326a7cb5489, .done 1 0x6859a4b27c3, .done 1 0x84635ab72c9, .done 1 0xc52b3a47986], .node 0x180180180180180180180180180180180180180180000000000000000 [.done 1 0x3897b2c54a6, .done 1 0x3b247a8965c, .done 1 0x53478ab9c62, .done 1 0x65b724938ac, .done 1 0x4675932cab8], .node 0x180180180180180180180180180180180180180180000000000000000 [.done 1 0xa57b68329c4, .done 1 0x7b46c938a25, .done 1 0x6ca459783b2, .done 1 0x62b845c7a93, .done 1 0x543cb68972a], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []]),
(2, [42, 176, 648], .node 0x180180180180180180180180180180180180180180180180180000000000000000000000008008008008008008008008008008000000000404104 [.node 0x18018018018018018018018018018018018018018000000000041d11d000008008008008008008008008008008 [.done 1 0xa3cb9547862, .done 1 0x5bc4a362978, .done 1 0xb845c297a36, .done 1 0x76a328c49b5], .node 0x18018018018018018018018018018018018018018000000000047c17c000008008008008008008008008008008 [.done 2 0x328769a5b4c562bc34a897, .done 1 0x453ab89c762, .done 1 0x386b2a9c475, .done 1 0x4b63952a78c], .node 0x18018018018018018018018018018018018018018000000000047e17e000008008008008008008008008008008 [.done 1 0x4b937a825c6, .done 1 0xa95726c3b84, .done 1 0x9836ab25c47, .done 1 0x9723b4ac568], .node 0x18018018018018018018018018018018018018018000000000046e16e [.done 1 0x3842a75c6b9, .done 1 0x4a2bc786359, .done 1 0xc5b8963427a], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []]),
(2, [42, 176, 704], .node 0x180180180180180180180180180180180180180180180180180000000000000000000008008008008008008008008008008008000000000000000 [.node 0x180180180180180180180180180180180180180180180180166166115114104008008008008008008008008008008008 [], .node 0x70418818818818818818018018018018018018018018018046646641541410c008008008008008008008008008008008 [], .node 0x18018018018018018018018018018018018018018000000000041c11c008008008008008008008008008008008 [.done 1 0x7b493a528c6, .done 1 0x2684c395a7b, .done 1 0xb286c594a73], .node 0x18018018018018018018018018018018018018018000000000041d11d008008008008008008008008008008008 [.done 1 0x583427a9c6b, .done 1 0x37284c56b9a, .done 1 0x8794a53c2b6], .node 0x18018018018018018018018018018018018018018000000000047c17c008008008008008008008008008008008 [.done 1 0xc52a3786b94, .done 1 0x7b4c36a9258, .done 1 0xb5682a937c4], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []]),
(3, [42, 208], .node 0x8008008008008008180180060060180180060060180180060180060180008008008008008008008008008008008008008008008008008008060060000000000000060000000000010010010010010010010010004004004004004004004004 [.node 0x180180060060180180180060060180180060060180180060180060180060060000000100100060100100008008008008008008008008060060101100100 [.node 0x100180100100100180180100100180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 []], .node 0x70070006006018818870006006018018006006018018006018006018006006000000040010c060400008008008008008008008008008060060401400104 [.node 0x188188188188400180180180180180180180180180180180 [], .node 0x188188188188585180180180180180180180180180180180 []], .node 0x18018018018018018018018018018018018018018018018018000000000000040c10c000008008008008008008008008008008000000000404104 [.node 0x18018018018018018018018018018018018018018000000000040c10c000008008008008008008008008008008 [.done 1 0xbca95327468, .done 1 0x8927b654c3a, .done 1 0x35a9c4b8276, .done 1 0xb89365c724a], .node 0x18018018018018018018018018018018018018018000000000040c10c000008008008008008008008008008008 [.done 2 0x78a364bc5295362c48a97b, .done 1 0x693ba2c5748, .done 1 0xba9528c3746, .done 1 0xc649ba58237], .node 0x18018018018018018018018018018018018018018000000000040c10c000008008008008008008008008008008 [.done 1 0x52a3b4697c8, .done 1 0xa89b724536c, .done 1 0x73a56c4b829, .done 1 0x245ab9673c8], .node 0x68068068068180180180180068068180180068180068068068068068 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0x180180060060180180180060060180180060060180180060180060180060060105104104008008008008008008008008008008008008 [], .node 0x704188060060188188180060060180180060060180180060180060180060060405404008008008008008008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.node 0x180180180180180180180180180180180180180180 [], .node 0x68068068068180180180180068180068180068180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180180180000068008008008008008008008008008008008008008008008 [.node 0x68068068068180180180180068180068180068180 []]]),
(3, [42, 648], .node 0x18001001001001001018001001001018018018018018018018018018018000000000000000c00c010010010008008008008008008008008008008008000000000004004 [.node 0x18018018018018018018018018018018018018018018018018000000000000c00c000000000008008008008008008008008008008008 [.node 0x18001001001001001018018018018018018018018000000000000c00c [.done 1 0x7a35c689b24, .done 1 0x62579834acb, .done 1 0x423b7ca9658], .node 0x18018018018018018018018018018018018018018000000000c00c [.done 1 0x98723c4a65b, .done 1 0x82b37a4965c], .node 0x18018018018018018018018018018018018018018000000000c00c [.done 1 0xa6cb3249875, .done 1 0x93b5c642a78], .node 0x18001c01c01c01c01c180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0x6418006406418018006418006406406418018018018006418006406406400c00c000000010008008008008008008008008008008008 [.node 0x18001001001001001018018018018018018018018006400000000c00c [.done 1 0x4c82963b57a, .done 1 0x634c795b8a2], .node 0x18018018018018018018018018018018018018018000006400c00c [.done 1 0x36ac825497b]], .node 0x18018018018018018018018018018018018018018018018018007c00000000c00c000010010008008008008008008008008008008008 [.node 0x18001001001001001018018018018018018018018006c00000000c00c [.done 1 0x4ba25c76398, .done 1 0xc386b749a52], .node 0x18001c01c01c01c01c180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0xc00c00c00c18001001001000c00c00c180180180180180180 [], .node 0x10010010010180010010010180180180180180180180180180 [], .node 0x1001001001018001001001006c06c06c18018018018006c180 [], .node 0x10010010010180010010010180180180180180180180180180 []]),
(3, [42, 656], .node 0x18001001001001001018001001001018018018018018018018018018018000006c00000c00c00c010010008008008008008008008008008008008008000064004004004 [.node 0x6418006406418018006418006406406418018018018006418006406400c00c00c000010008008008008008008008008008008008008 [.node 0x18001001001001001018018018018018018018018006400000c00c00c [.done 1 0x49a273b68c5]], .node 0xc00c00c00c18001001001000c00c00c180180180180180180 [], .node 0x1001001001018001001001006c06c06c18018018018006c180 []]),
(4, [168], .node 0x8008008008008008020020060060180180060020020020060020180060180008008008008008008008008008008008008008008008008008008008008008060020020020020020060020020020000060012012000010010010010010010000060006006020004004004004004004000002002 [.node 0x8008003008003008180180003060003180003060003180003180003008003008008008008008003003003008008008003003008008003060003000044044040040003003003000010010003003010010003003003000004004003003004004 [.node 0x8008008008008008020020063063180180063020180008008008008008008008008008008008008008008008063020020020020020000012012010010010010010010000003003 [.node 0x5008003008003008005020003060003180005005008008003003008008003003008008005005020020003003010010003003010010 [], .node 0x180180063063180180180180063180063180063000028028028028008008008008008008008008020020020020 [.done 1 0x3bc865279a4]], .node 0x18018006306318018018018006318006306318018018006306300000004c04c04804800000b00b008008008008008008063000044044040040000003003 [.node 0x18001100301100301118018000306000318000306000300004c04c011011003003008008003003008008044044040040 [.done 1 0xb9635782ac4], .node 0x18018018018018018018018018018018018000000000004c04c04804800000b00b008008008008008008 [.done 1 0x92bc34576a8, .done 1 0xa326489c7b5, .done 1 0x4ab723968c5, .done 1 0xa5b3c492876], .node 0xb00b00b00b18018006318000b06300b18000b00b00b00b00b00b [], .node 0x180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.node 0xb00b00b00b05418018005400b18000b180 [], .node 0x68068068068180180180180068180068180 [], .node 0x6b06b06b06b18018018018006b180180180 []]], .node 0x7008007008007008007020007060007180007007060020007180007007007007008008008008007007007008008008007007008008007007007007060020020020007007007000010010007007010010 [.node 0x6718006706718018006718006718006706718018018006706702f02f00000002802800000f00f008008008008008008067027027000020020011007007 [.node 0xe70e70e71801801800e71800e71801801800e700002f02f00002802800000f00f008008008008008008000027027 [.done 2 0xc4b7965832ac3b58a76942, .done 1 0x2695b34ca87, .done 1 0xa37489b56c2, .done 1 0x73684a5c9b2], .node 0xf00f00f00f06718001101100f00f06818000f00f00f00f00f00f [], .node 0x28028028028180180180180028028180180028028028028 [], .node 0xef0ef0ef0ef1801801801800ef18018018006702f02f02f []]], .node 0x18001101101101101118018001101118018018018018018001118000000001108804c04c011011011011011011011011008008008008008008000080035035000020020011011011 [.node 0x18001101101101101118001118018018018018001118012212201100004c04c011011011011011011011008008008008008008000035035 [.node 0x800800c00c0180180080080080080180180080080035035035044011011011011011011008008008008008008 [], .node 0x180180180180180180180180180180180180 []], .node 0x1801801801801801801801801801801801801801801800d509500004c04c126011011011011011011011008008008008008008 [.node 0xac0d50ac0ac0ac0ac1800ac1800ac180180 []], .node 0x110110110110f514c0110110e81800e80e8180011180 [], .node 0x11011011011180180011011180180180180180011180 []], .node 0x180013013013013013180180013013060060180180060180013180013060013028028028013013013013008008008008008008008008008008060020020020020020 []])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p44 : ∀ c ∈ keys t44, Done c.1 c.2 := batch_spec _ (by decide +kernel)

def cuts : List (List Key) := [keys t0, keys t1, keys t2, keys t3, keys t4, keys t5, keys t6, keys t7, keys t8, keys t9, keys t10, keys t11, keys t12, keys t13, keys t14, keys t15, keys t16, keys t17, keys t18, keys t19, keys t20, keys t21, keys t22, keys t23, keys t24, keys t25, keys t26, keys t27, keys t28, keys t29, keys t30, keys t31, keys t32, keys t33, keys t34, keys t35, keys t36, keys t37, keys t38, keys t39, keys t40, keys t41, keys t42, keys t43, keys t44]

theorem cuts_done : ∀ g ∈ cuts, ∀ c ∈ g, Done c.1 c.2 := by
  simp only [cuts, List.forall_mem_cons]
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem complete : Done 5 [] := finish cuts cuts_done _ _
  (.node 0x4008002008001008004020002010001010002004001004002060001020001002001180002004001004004004002008001008008008001002002002001008008008001001008008002004001004004004002060001020020020001002002002001010010010001001010010001002002002001004004004001001004004001002002002001000060060001001020020001001002002001001300000 [.node 0x4008008008008008004180010010010010004004004004060060180180180060180004004004004004004008008008008008008008008008008008008008008008004004004004004004060060000000000000010010010010010010010010010004004004004004004004004004000060060060000060000000000000000060000 [.node 0x4008008008008008004000010010010010004004004004000000301000301000004004004004004004008008008008008008008008008008008008004004004004004004000000301000301000010010010010010010004004004004004004301000301000301000301000 [.node 0x4008008008008008004000010010010010004004004004060060000000000004004004004004004008008008008008008008008008004004004004004004060060000000000000010010010004004004000060000000 [.done 0 0, .done 0 1, .done 0 2, .done 0 3, .done 0 4, .done 0 5, .done 0 6, .node 0x4008008008004783010010004004060783 [], .done 0 7, .done 0 8, .done 0 9], .node 0x8008008008008008000000000000000000000000000000000000000000000008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000000000 [.done 0 10, .done 0 11, .done 1 0, .done 1 1, .done 1 2, .done 1 3, .done 1 4, .done 1 5, .done 2 0, .done 2 1, .done 2 2, .done 2 3, .done 3 0, .done 3 1, .done 3 2, .done 3 3, .done 3 4, .done 4 0, .done 4 1, .done 4 2, .done 4 3, .done 4 4, .done 4 5, .done 4 6, .done 4 7, .node 0x80080080087a17a17a16407a17a1620 [], .done 4 8, .done 4 9, .done 4 10, .done 4 11, .done 4 12, .done 4 13, .done 5 0, .done 5 1, .done 5 2, .done 5 3, .done 5 4, .node 0x8008008008008 []], .node 0x80080080080080080000000000000000000000000000002420000000001e0008008008008008008008008008008008008008008008000000000000000000000000000000000000000010010000000000004004 [.done 5 5, .done 5 6, .done 5 7, .done 5 8, .done 5 9, .done 5 10, .done 6 0, .done 6 1, .done 6 2, .done 6 3, .done 6 4, .done 6 5, .done 7 0, .done 7 1, .done 7 2, .done 7 3, .done 7 4, .done 7 5, .done 7 6, .done 7 7, .done 7 8, .done 7 9, .node 0x8008008008262262262262 [], .done 7 10, .done 7 11, .done 7 12, .done 7 13, .done 7 14, .node 0x8008008008008 []], .node 0x8008008008008008000000000000000000000000000000000000000008008008008008008008008008008008008008008008000000000000000000000000000000000010010010010000004004004004 [.done 7 15, .done 7 16, .done 8 0, .done 8 1, .done 8 2, .done 8 3, .done 8 4, .done 9 0, .done 9 1, .done 9 2, .done 9 3, .done 9 4, .node 0x80080080087e37e3671671665665661 [], .done 9 5, .done 9 6, .done 9 7, .done 9 8, .done 9 9, .done 9 10, .done 9 11, .done 9 12, .done 9 13, .done 9 14, .done 9 15, .node 0x8008008008008 []], .node 0x10010010010010000010010010010000000000000000000000000000000000000000000000000010010010010010008008008008008008000000000000000 [.done 9 16, .done 10 0, .done 10 1, .done 10 2, .done 10 3, .done 10 4, .done 10 5, .done 10 6, .done 10 7, .done 10 8, .done 10 9, .node 0x1e00100100101e00100101e01e01e01e0 [], .done 10 10, .done 10 11, .done 11 0, .done 11 1, .done 11 2, .done 11 3, .done 11 4, .done 11 5, .node 0x290010010010010010010 [], .node 0x280010010010010 [], .node 0x0 []], .node 0x1001001001001000001001001000000000000000000000000000000000000000000c00c010010010008008008008008008008008000000000004004 [.done 11 6, .done 11 7, .done 11 8, .done 11 9, .done 11 10, .done 11 11, .done 11 12, .node 0x1ec0100100101e40100101e01e01e01e0 [], .node 0x66d010010010665010661661661 [], .done 11 13, .done 11 14, .done 11 15, .done 11 16, .done 11 17, .done 11 18, .done 11 19, .done 11 20, .node 0x0 []], .done 12 0, .done 12 1, .node 0x40080080080041e00100100040041e01e0 [], .done 12 2, .done 12 3, .node 0x8008008008000010010010004004004 [.node 0x8008008 []], .node 0x8008008008 [.node 0x0 []]], .node 0x4008003008003008004180003010003010003004003004003060003180003180003004003004004004003008003008008008003003008008003008003004003004004004003060003000000000003003010010003010003003004004003004003003000060003000 [.node 0x8008008008008008000000000000000000000000000620000000620180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000 [.done 12 4, .done 12 5, .done 12 6, .done 12 7, .done 12 8, .done 13 0, .done 13 1, .done 13 2, .done 13 3, .done 13 4, .done 13 5, .done 13 6, .done 14 0, .done 14 1, .done 14 2, .done 14 3, .done 14 4, .done 14 5, .done 14 6, .done 14 7, .done 14 8, .node 0x80080080081e01e01931901e0187184 [], .node 0x80080080081e31e31931901e3187184 [], .node 0x8008008008187187187187 [], .node 0x80080080081e41e4193190 [], .node 0x80080080081e71e7193190 [], .node 0x190190190190190 [], .node 0x193193193193008 [], .node 0x1f01f01f0008008 [], .node 0x1f31f3008008008 [], .done 14 9, .node 0x8008008008008 []], .done 15 0, .done 15 1, .done 15 2, .done 15 3], .node 0x4008008008008008004000010010010010004004004004060060303000060180004004004004004004008008008008008008008008008008008008004004004004004004060060303000303000010010010010010010004004004004004004060060000060303000 [.node 0x8008008008008008000000000000000000000000000620000000620180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000000021 [.done 15 4, .done 15 5, .done 15 6, .done 15 7, .done 15 8, .done 16 0, .done 16 1, .done 16 2, .done 16 3, .done 16 4, .done 16 5, .done 16 6, .done 17 0, .done 17 1, .done 17 2, .done 17 3, .done 17 4, .done 17 5, .done 17 6, .done 18 0, .done 18 1, .done 18 2, .done 18 3, .done 18 4, .node 0x80080080086a07a77a7640 [], .done 18 5, .done 18 6, .done 18 7, .done 18 8, .done 18 9, .done 18 10, .node 0x580008008008008 [], .node 0x8008008008008 []], .node 0x8008008008008008000000363363000000363363000000363000180008008008008008008008008008008008008008008008363363000000363000363000363000000070010010010000064004004004000060 [.done 18 11, .done 18 12, .done 18 13, .done 18 14, .done 18 15, .done 19 0, .done 19 1, .done 19 2, .done 19 3, .done 19 4, .done 19 5, .done 19 6, .done 19 7, .node 0x580008008008008 [], .node 0x8008008008008 []], .done 19 8, .done 20 0, .done 20 1, .node 0x580008008008008 []], .node 0x8008008008008008320320000000000000000320320320000000320180180180008008008008008008008008008008008008008008008008008008000320320320320320000000320320000000000000000000320000000000320000320320320025000000000021 [.node 0x8008008008008008320320000000000000000320320320000180180008008008008008008008008008008008008008008008000320320320320320000320000000000000000320000000000320000320320025000 [.done 20 2, .done 20 3, .done 20 4, .done 20 5, .done 21 0, .done 21 1, .done 21 2, .done 21 3, .done 21 4, .done 21 5, .done 22 0, .done 22 1, .done 22 2, .done 22 3, .done 22 4, .done 22 5, .done 22 6, .done 22 7], .node 0x80080080080080080e20e20e20000000000e20e26200e20e26201801801800080080080080080080080080080080080080080080080e20e20000e20e20e20e20000000000e20000000000000e20e20c20000c2320025 [.done 22 8, .done 22 9, .done 22 10, .done 22 11, .done 22 12, .done 23 0, .done 23 1, .done 23 2, .done 23 3, .done 23 4, .done 23 5, .node 0xea0ea550008008 []], .node 0x8008008008008008000000000000000000000000620620000180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000320320025 [.done 23 6, .done 23 7, .done 23 8, .done 23 9, .done 23 10, .done 24 0, .done 24 1, .done 24 2, .done 24 3, .done 24 4, .done 25 0, .done 25 1, .done 25 2, .done 25 3, .done 25 4, .done 25 5, .done 25 6, .done 25 7, .done 25 8, .node 0x80080080081e01e01e01e01e01e01e0 [], .done 25 9, .done 25 10, .done 25 11, .done 25 12, .done 26 0, .done 26 1, .node 0x580008008008008 [], .node 0x8008008008008 []], .node 0x80080080080080080000000000000000001e46201842461e0620180180180008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000 [.done 26 2, .done 26 3, .done 26 4, .done 26 5, .done 26 6, .done 26 7, .done 27 0, .done 27 1, .done 27 2, .done 27 3, .done 27 4, .done 27 5, .done 27 6, .done 27 7, .done 27 8, .done 27 9, .done 27 10, .done 27 11, .node 0x2a65b6008008008 [], .node 0x2ce008008008008 [], .node 0x8008008008008 []], .node 0x80080080080080083203200000000000001e43206821e0320180180008008008008008008008008008008008008008008008320320320320000000320320000000000000000320000 [.done 27 12, .done 28 0, .done 28 1, .done 28 2, .done 28 3, .done 28 4, .done 28 5, .done 28 6, .node 0x320320190190190 [], .done 28 7, .done 28 8, .done 28 9], .node 0x80080080080080083203200000000000001e4184682000320180180008008008008008008008008008008008008008008008320320320320000000320320000000000000000320000 [.done 28 10, .done 29 0, .done 29 1, .done 29 2, .done 29 3, .done 29 4, .done 29 5, .done 29 6, .node 0x80080080081e01e01e01e0184 [], .node 0x320320190190190 [], .done 29 7, .done 29 8, .done 29 9], .node 0x1f81b11980000002131f01900000006206200000006201801801800000000000000000000000000001080000000000000000780310000000000b5000000000093070 [.done 29 10, .done 30 0, .done 30 1, .done 30 2, .done 30 3, .done 30 4, .done 30 5, .done 30 6, .done 30 7, .done 30 8, .done 31 0, .done 31 1, .done 31 2, .done 31 3, .done 31 4, .done 31 5, .done 31 6, .done 31 7, .done 31 8, .done 31 9, .done 31 10, .done 31 11, .done 31 12, .done 31 13, .node 0x2315931f81b1198 [], .node 0x2355971f81b1198 [], .node 0x0 [], .node 0x0 [], .node 0x0 []], .done 32 0, .node 0x1f8000198000000000190000000620620000000620180180000000000000000000000000000328000000000000008008008000000000000000320000000000 [.done 32 1, .done 32 2, .done 32 3, .done 33 0, .done 33 1, .done 33 2, .done 33 3, .done 33 4, .done 33 5, .done 33 6, .done 33 7, .done 33 8, .done 33 9, .done 33 10, .done 34 0, .done 34 1, .done 34 2, .done 34 3, .done 34 4, .done 34 5, .done 34 6, .done 34 7, .done 34 8, .done 34 9, .done 34 10, .done 34 11, .done 34 12, .done 34 13, .node 0x0 [], .node 0x0 [], .node 0x0 [], .node 0x0 []], .done 34 14, .done 35 0, .done 36 0, .done 36 1, .done 36 2, .done 37 0, .done 37 1, .node 0x80080080081e01e01e01901e01e0184 [], .node 0x80080080086821f06821901e4320184 [], .node 0x80080080083201f0000190 [.node 0x3201f8008 []], .node 0x190190190190190 [], .node 0x3203200001f8008 [.node 0x0 []], .node 0x1f01f01f0008008 [], .node 0x328008008008 [.node 0x0 []]], .node 0x8008008008008008021021180180021180180021021021180180021180180180008008008008008008008008008008008008008008008008008008000021021021021021000000021021000000000000000070021010021000000000021021021004000083060 [.node 0x80080080080080081801801801801801801801801801801801801800080080080080080080080080080080080080080080080000000000000000000000a1000000000000070041010000000000000021021004 [.done 37 2, .done 37 3, .done 37 4, .done 37 5, .done 37 6, .done 37 7, .done 37 8, .done 37 9, .done 37 10, .done 37 11, .done 37 12, .done 37 13, .done 37 14, .done 37 15, .node 0x180180180180180180180180180180180180180180180180008008008008008008008008008008008008008008 []], .done 37 16, .done 38 0, .done 38 1, .node 0x180180180180180180180180180180180180180180180180180180180000000000000000000000000000029000000000078008008008000000000000000000021000000070 [.done 38 2, .done 38 3, .done 38 4, .done 38 5, .done 39 0, .done 39 1, .done 39 2, .done 39 3, .done 39 4, .done 39 5, .done 39 6, .node 0x29029029029180180180180180029029029180180180180029029029029029 [], .done 39 7, .done 39 8, .node 0x180180180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 []], .done 39 9, .done 39 10, .done 39 11, .done 39 12, .done 39 13, .done 39 14, .node 0x21021180180021180021180021180021021021180180021180180180008008008008008008008008008008008008008008008008008 []], .node 0x80080080080080083213210001f03211900001e43211846831e0180180180180008008008008008008008008008008008008008008008008008008000321321321321321000000321101000000000070000070010010321000321064321064004004000060 [.done 40 0, .done 41 0, .done 42 0, .done 42 1, .done 42 2, .done 42 3, .done 42 4, .done 42 5, .node 0x3213211fc1f83211983211f01941901e41841841e01e0180180180180008008008008008008008008008008008008008008008008008 [], .node 0x80080080081e41e4190190 [], .node 0x1f01f0008008008 []], .node 0x8008008008008008180180180180180180180180180180180180180180008008008008008008008008008008008008008008008008008008000000000000000000000000000000000000070070010010010010000000064064004004004004000060060 [.done 43 0, .done 43 1, .done 43 2, .done 43 3, .done 44 0, .node 0x180180180180180180180180180180180180180180180180180180180000000000000100100000110100008008008008008008008008000000000000100 [.node 0x100100180100100100180180100180180180180180180180100100100100100100100100008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180103101101100100103101100008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180160161160100100160110100008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180162163162100100162110100008008008008008008008008 [], .node 0x180180180180180180180180180180180180180180180180172173172100100 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180180180 []], .node 0x70070018818818818870018018018018018018018018018018018018000000000000040010c000410008008008008008008008008008000000000000104 [.node 0x40040018818818818818018018018018018018018018018040040040040010c400400008008008008008008008008008 [], .node 0x70070018818818818818018018018018018018018018018040340140140010c403401008008008008008008008008008 [], .node 0x70070018818818818818018018018018018018018018018046046146040010c460410008008008008008008008008008 [], .node 0x70070018818818818818018018018018018018018018018046246346240010c462410008008008008008008008008008 [], .node 0x70018818818870018018018018018018018018018018018047247347240010c [], .node 0x188188188188594180180180180180180180180180180180 [], .node 0x188188188188700180180180180180180180180180180180 [], .node 0x1881881881885f4180180180180180180180180180180180 [], .node 0x188188188188700180180180180180180180180180180180 []], .done 44 1, .done 44 2, .node 0x180180180180180180180180180180180180180180180180180180180000174115114104008008008008008008008008008008008008 [.node 0x176176180176176176176180180180180180180180180180 []], .node 0x704188188188188188180180180180180180180180180180180180180000474415414008008008008008008008008008008008008008 [.node 0x188188188188180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008 [.node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180180180000000008008008008008008008008008008008008008008008 [.node 0x180180180180180180180180180180180180180180 [], .node 0x180180180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180180180000008008008008008008008008008008008008008008008008 [.node 0x180180180180180180180180180180180180180180 []], .node 0x180180180180180180180180180180180180180180180180180008008008008008008008008008008008008008008008008008 []], .done 44 3, .node 0x100010010010010010100010010010010060060180100060060180180180060180060060100100100100010010010010010008008008008008008008008008060060100100100 [], .node 0x40001001001001001040001001001001006006018018006006018018018006018006006040040040000c010010010010008008008008008008008008008008060060400400004 [], .done 44 4, .done 44 5], .done 44 6]) (by decide +kernel)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.close_zero StarPairSearch.complete
