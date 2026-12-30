import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1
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

def d208_0 : List (Nat × Nat × Nat) := [
(274, 43, 0x8759c6ba34245c2389ab677c48962ba535a7639bc28476c5a48239b2ca654839b735b6847a29c264a59bc378c6275b43a988a9734c5b628245736cab9c5348a6729b23947ab68c5c8a7562b349b845c367a92475829cba36b798a32c546463a8c5972b54b2c39a678469b3a8752cc3827a96b45ca592b6834748a3c759b265b287a9643c2b547a9683c2c953b86a47b93276c84a58b3a6c59274b259c34687aa453697c82b958c6b2473abc85346927ab2635794ac8648529abc738c5a3674b298759b346ac26827b349ca5cb275384a965a78296b3c47359a48b62cb75ac6983248257349c6aba65c9b43287)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_0 : ∀ m ∈ d208_0.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_1 : List (Nat × Nat × Nat) := [
(276, 37, 0x694a7528c3bc92637b85a4237a9bc486587b4a39c26586579bac3242acb6594873943c7628a5ba26735984cbc648a79b5327395842ba6c2794cb8a6357c3652498ba9453cb286a769a428cb375bac32857946a5c4b92367825c468a793b68b74ac2395762b548ca3983657ba2c49ba583c749263c245a7b8967859b42c6a37895b346ac293a5768b42c8736bc5a9428256b9a73c4a39c67b5428c4632897ba58247a36b9c5ab968c42357c5947b863a265b2347a89c7b245a693c88c6a37b2945648529abc73cb9435a2678)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_1 : ∀ m ∈ d208_1.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_2 : List (Nat × Nat × Nat) := [
(292, 41, 0x5b9673ac842b236a8c94755a268974b3c257c689ab34ab2c6493875392c87b546a67ab843c2594bc286a59379bc36754a28528ba3649c7865a29b37c4698734cba524738cb56a2947635ab982c52a6b349c878c64a2b7953396742a5cb8a63895c742b825ba3946c7954c3b762a8524a98bc3769876435a2cb6275ab348c9b78596a24c3295ca384b67a69b324c5785ac82496b37983a2567cb4a2987c546b3478ba5963c23426b79a58ca2597c64b388976cb253a45b2a7c964388b2573946ca7295ba846c33a869742c5ba784953cb62529738ac64b436c8597b2a382c6745b9a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_2 : ∀ m ∈ d208_2.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_3 : List (Nat × Nat × Nat) := [
(304, 43, 0x52748639bac7469bc235a87b952c84a36b6c3578a29473b2c5a4869a2756983b4cc8956ba3274726b85ac349c3475a9b862c5b2348a96775c3b9264a8843a597cb6286cb25743a9376cb9a5284b896a4352c77a95c82463b8c695a732b47c426a853b9286c3b45a79ca974b36852a8c54672b3958c4b3a679267ca832b5947938c624a5b82c69a754b38267459ba3c8c7a59b43268376cb92a54237a6b8c94557ab346c29896834a275cb975cb342a688c7a9b32546287bac356496783ab2459c459a326bc87725986ac43b32ab954786cc436a28b579896bc73254a8a32c64b9755c3ab2694785649a7bc382)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_3 : ∀ m ∈ d208_3.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_4 : List (Nat × Nat × Nat) := [
(322, 41, 0x478ab935c269ca673824b5a38465c27b95a76c48b392a4c392578b6986524cb73a8a5c946327b7a98c2b6453b74a83269c536a58947c2b947b2a568c3c63859a24b7749ab63285cc683274ab59239b846ac75a27638c54b97a592b3684c6b5923c487ac87a24356b9cb4258a9367b6492a875c328a7693bc54b542a3c7869b798a54c263b859746ca32c7832a6b459965a487cb239a6523c487ba39cb524867ba32c4756982b4c7a8953623458c9ab76bc498276a35b9a86c2435748a3c5b27968659cb437a27c5936b284a7289a45c6b356ba43987c2acb86347259425937bac68),
(324, 37, 0x38764ba592c58a64279c3b7a423968bc5597a62438cb485a273b96c7b5486a923c54927a3bc86ba4257839c6625ab9348c77249b3a658c8a6b475932c672c453a8b9654379cba82ba4368c2795b573c4968a273a842569bc87692c43ba567a8925bc34948526b7ca36c38b972a45c92b784635a79823645bacc6493582a7b53ac9b27468693b72ac548bc328547a6979c236854ab24b73685c9a68b472a953c9a6c852734bbc5432a68796ba7925834c3b245a8c7967356c9a284b976c835a24bb623a8945c7c649738ab52)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_4 : ∀ m ∈ d208_4.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_5 : List (Nat × Nat × Nat) := [
(328, 42, 0x634b5ac9872872bc645a936a789bc534285b62c73a494683a9c257bc2679543ab8bac8596247396b5243ca875b672398c4a725b48a36c9b395ac628475cb39a624875237c94b8a6b84ca53627947ab36289c5c52b394a867893724c5ba69758a43cb6257ba6c3849239c6b42875a9764532bca874ac3b89652789564acb3247ab69385c2acb7839652436c249ba758c75398ba264b732864ca95b73ac598426b359ac62847935c4ba276848b95c7a6328c9b56234a76a5924b783c6b59c832a7494a8bc65732ba965c874327b594a8c623b542c6a9387a8b9c56742393587ac264b83cba652947),
(530, 40, 0x8623745acb957326ab4c98693872a5b4c7b43a265c89c547362a89b298ba74635c9abc8726543b9863425c7aab42965378c39746b5ac287a832b9564c7923846ab5c36c8594b2a7c42b36789a55842b9a637ca29578c43b68623c4b975a6c238795b4aa25478b963cab428c593674c5896b23a7a43c598672b9768c35a24bc6742385ba9c5983a4b7265a8742bc693475c39a6b28b6593c7a2483967bc4528a268349bca7528a759c643b362ab98c54726389b4c75a37a294bc568b72954a86c32654c837b9a8243697b5ca47a8b5962c32648a73b9c52c7a5b84369)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_5 : ∀ m ∈ d208_5.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_6 : List (Nat × Nat × Nat) := [
(532, 38, 0x5487ac3b2694c36795ba2872b6c3498a5b76c24a359847ab6c5839285a3b962c473b95a28476cb75c3642a89354cb7869a278ab296354cba456c92387a478bc539626c539b7a284c28397a564ba6593c7824b7a95b2486c3a26b8c97534b784a5692c3562b3784c9a8c6a42b795345cb38769a25ac3b967248b2596a8c473b7a8453c26997ba643852c47a5b93628c8c79654ba23a65b483c279537c942b6a8356487ba92c7bc4a5268397ac9b32546839728465bacc54387b9a2687b6a54c29382b6a79c345ca2b3845967b687a539c24),
(548, 39, 0x24b78c69a5379a46b38c25b6947a2c5839a852c6473b3674982b5ca27b9854ac36897b34a5c26b294653ca7874c63b2985aa5c4869b27352ba6c7948362a483cb975b97a6c853426723b4985ac38b4759c2a6479c5832b6a4c8b657a329ab36485c29797c265b48a39b2367a548c54387ab96c287942c5a63b25bc69874a347c9a58236b594bc7a2386c248379b5a6ca69853427b8297a563cb4cb48253976aa735b24c689b2a36c59487923a86c45b77b9538624ca9cb35847a62749c6832b5ac6924ba753872a695843bc386c2b47a599b856a7c423)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_6 : ∀ m ∈ d208_6.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_7 : List (Nat × Nat × Nat) := [
(560, 41, 0x524ac6978b33295b4a86c7529b836a4c7b28a36574c9a3cb7846952435a9b7628c2368bc94a75b26875ac34952ba87936c4789ac645b329a8bc476352584bc937a6282596a7c34b5b24c368a97bc845973a6257a4c93862bca827b456934538b9ca2675c8697b243a52384ab79c68b6495a27c3ba9542867c3b659c3a7842c9738625ba4ac836b97524ca947b36852c6259b3a8745794ab3862c82637954bca79bc3628a45c64ba532978c3475896ab2237a5489cb68b69a5c27437263a95b8c46c38972b5a46375acb29487ca354692b85742c9a6b83b935248c67a87a5364c92b),
(578, 41, 0xb436795a28cc72453ba986a4b9c25637828ba59c6473249c67b53a895c6473ab82bc59827a63475ca26843b997a5c63b8425467ab8932c73952bc6a48425ac69738b47935c86b2aba76235984c9a23b5c8746c49582a376bc8673b42a59c25a4368b9792a78c3456b97c8263a54bab89c4532769284735c6ba6c9b8574a235c362a897b4c8972ba356428976cb43a5849a65c273bc73698b45a2763295ba84c2c563a897b424cb36987a552a4c8b3697b57a639824c46ac598372b4b836c72a598a24c563b7985cb24963a75987bc2436a34765a92bc8a37895c462b3567bc4a289)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_7 : ∀ m ∈ d208_7.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_8 : List (Nat × Nat × Nat) := [
(580, 37, 0xb52c693a487928a4b3c67543a5c2b6978874b9ac25636479cba23582a6395c478b9842b3756ca85964237bca76c2985ab435742963b8ac648b95a723ca8b73c59426c79536842aba7b3469c28584635ac9b7282a35b947c6cb4278a6539235c47a896bb7a3c5684298c36a4b7592ca69852437b98bc25473a62a8c9563b7474cb86329a5b682493ca7579b32a4568c837a62c594b6283ab9754c53769ba4c28b76c849a5327c689532b4a5c7a283b6942a9c4b6783527a6c3459b8b28a39547c66a8cb2793549a5b8c74623),
(584, 41, 0x4278b395ac63b46a9c2857a3692c4785b348a67925bc529736ac84bc783b264a595724c9b386a2738c95b4a6283ac6b7945a745c39268b54ba673c892384257b9ac6bc54679283a729c64a38b59ba46c7285392387c5a4b69873a65cb42b946c372a852a9578c643b762b9c485a329c4b375a867638c2ba9545a9b6374c82c2a763b5948743bc6892a57a8324c5b693ac69b852747a8593cb264b94c2a657834658923bca72a596347c8b7895b26c4a3ca387295b648c36429b5a782679ba5c3487a4b6359c2574ab698c327359bc86a42a6934587bc27c389562ab47c6a8532b49)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_8 : ∀ m ∈ d208_8.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_9 : List (Nat × Nat × Nat) := [
(642, 42, 0xc289b73654ab659a782c432398c74ba6537952ba486c36498a752cba78695c32b46c49352a7b873ac8492b65c759b64832a9c6b4372a584738ab9652ca259b36847c46ab392c758368a4bc257958b7c2a34962b3a6c459788ca796234b5b96c43a75822c83459a7b6b25a63948c7c5479b368a286bc3472a59b6453a872c95294863ba7c846a2cb7935479538c6a2ba6b397258c4a276958b34cc297a3b645846389ba257c8c536792b4ac9742a638b597b3a2568c43b27584c9a62574c836ba9548736bca928c63597a4b2872b3a546c974389acb625b9483c6572a5c362849ab7b5827c6a394),
(672, 41, 0x396c47b28a578362b4a5c9c84b59327a6782c3b45a9656c3b27489a5b7a42896c3a8679b34c52a7928c536b4b6847c259a3c5873b2a94675c968b432a479b38c6a25c7365824ba9684b57a9c23a279c65b48374b236a89c5ab67248c359753c98426ab73ac682b954583642c7a9b92c683ab4579758b43ca62238479bac65c35a46927b824956b83c7a94b625c783abca386579248a7924bc635a4793b68c528c4a679b523b73958c2a64c763b9842a5974568a3cb2893274b5ca62b487653a9c47b3c658a29c736b8945a279b3286a45cb9c827356a48769a2b5c3442395ab7c68)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_9 : ∀ m ∈ d208_9.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_10 : List (Nat × Nat × Nat) := [
(770, 35, 0x89b25c7643a528b49a736c38549acb2768c7a64593b26a5982b3c74a9b3c7852466a89473c52b8279a563cb437c658942ba45b873962ca7c3b62489a5642cb8a7539c964723a58b5c78632b49ab48a7c5962368b795a2c346253cb7948abc534a729684b528639ac7976c852a34b2a659847c3b8463a792bc59284735acb6564789b3ac2a65987c342b2849bc637a592bc765384aa7b69432c855c286a3b49745762a83cb9b5843a6972c8a3bc572964c6389b7a4528ba7423c5965c97a438b62),
(772, 34, 0x728ab4536c97a482cb63595ab96c24387b249ac57683b4a3527689c42a673b859c7a2b3598c46398ab42c675239b54678acb8234596ac7a95364872cb46c8b97a523b7c32a589648c7954632ba5c8326ab79468a5cb327942c7a56893b4865b397a42cb84c69a2375b4698372ac5c9a635b27849c7864235ab72a8b39c546b48395a27c6ab5238697c48ca5796432bcb97425836a3b7ac2586493b7a6c94582b25376c849a97a6b38c524ba278435c69ab638c957248276ab93c45),
(776, 35, 0x26a745b3c89364c8972b5a87954b632acc8635247ba9792cab85346c7a35b6842963498ac527b32957ca648b7659bac8432ab6c9284753c546b82379ac49536a72b85c8b736294a7c59864a2b3a73b862c4598c9b762345a52b3a98c4766c9b835a274c26ab839574c6a42b579383795ca264b8b9c36a28547b83a5c9742627c49865a3b2563ba7c984c7296834ba55726389cba4ab346c589272a6c859743b7c95ab3264838762bc5a49c796b83a5429cab42768534526a83b79cbc9524638a7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_10 : ∀ m ∈ d208_10.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_11 : List (Nat × Nat × Nat) := [
(784, 33, 0x278365a49bca8c4672b3599b38654a72c986a74352bc895a362cb476c58ba7392489732c654ba96a34528c7b3a84297bc56b632a48759cb9586c32a47c5389b4a76286a35b749c23786ba542c95ba684297c382bc94a63578a47392cb567256849ca3ba637582b94c8c567a493b2367ac549b28b73a5c4862947b53ac682964327cb589a82657ca3b497c5468b3a29923ab4c6578825b73649ca675842abc938c9b56a37243c4782b695a47a3b5968c2a9846bc3572),
(800, 36, 0xa928c54763ba285679c34b83bc9a7542669835a7b4c22783b46ca957895c4ab3623b458c2a976b5639482ca726c85437a9b987a54bc6328542b76c93a4ba36c892758b3a2c6457952b9834ca76426b83a957c476c2b95a38839b4c6a572c794a386b2575c9483ab6262759ca3b485ca786923b423847b65ca9b94c67852a37359a48b62c79b348c652a864b273a95cb9863a74c52b96a2c84357ba354c89726837b95426ca837bc954a62325a7b4869c276c94835ab5a76982c43bcab759468235c836749ab2),
(832, 32, 0x72a6cb53849487bc6a23955b98462c73a8ab943c27656537b942ca8564ab9c3278a35c72864b9b934c78265a4cb53a872693c289547b6a635a27c849b7c9583b264a596ab342c8797c6b38a5429a586c2437b978a3465bc27c596ab3428594cb6a2387cb9435278a6b8a539c26742b34c8975a65748a3c2b69b5a7c93468298a45c637b2924c735a6b8475abc963823572b49a86c8ca7b396524b987354ac26c5749386ba2728a94b6c534c5b3287a69),
(2068, 19, 0xa78465b93c2ca4b5982637a759c43b6282bc7a4958363ab27c5964889b3547ac625697ba3c42852abc864793b8524a973c624b573c9a6884367c29b5a9a6825b34c7a7968423b5c7a5c24b69388796a2b4c359c584a763b24cab8357962278b496ca536b2ca348957)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p208_11 : ∀ m ∈ d208_11.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

def d208_12 : List (Nat × Nat × Nat) := [
(2116, 19, 0x674c8a952b3ab63587c94262795a3b8c48c34572a69b7b895a3462cb7495a62c8376492835bac97b6a43852cb2598a476c3983a6c4725b84c27953a6b2648a7cb5937c596248ba39c568b43a2746bc53a7928c54782b69a339b48c2675a8b7c365a924c395a4b7268),
(2308, 18, 0x24a58c679b385bc274396a53827c4b96abc947625a385a83429c6b7b6493a2c58738654bc7a92524a3c689b74cb3a856279a54b6329c78a42b9786c359b4a6c85327c5732b6a89469435a72bc87a6b3825c9465ab834c279c9372b856a4a279b64853c),
(2320, 19, 0xb943c78265a4ba5c7862394cb9823756a83b6592a47c38762b495cac6b382457a9a284657bc397986a54b3c2429ab658c737c9683ab4253c4b58a69274a85293b7c6a26b4c978357a59428b63c37c94b268a57ca52b843693c529687ab4a76892b35c4a27c85b3649),
(2368, 20, 0x96b284c57a37c95362b4a8bc4935a6278cb5926a378439b45a8672c893c7b5a624475938a2c6b8b37264a5c9579268ba34ca78b9c564233a84752b96ca724593b86ccab382746595ba36924c78a563c9482b7524cba38796768452abc3984976a23c5bcab3587962479865a2bc34),
(2564, 18, 0x3b6742c8a5935286cb7a49ac869b724358c945367ab29b735c82a462a845c9b6374563a89b2c7a7839b6542c3784295b6cac6348795ba28325a46c9b76ba7c4253898ca7b9643259685c73a2b42a36b57c948ca683297b4583a2cb96745b6498257ac3),
(2576, 18, 0xbca689325472a947c6b8358b743692ac5a37b4c586926c8a9743b5235b2ca98746354abc8297662b75938a4cc759b63482a9b58427a63c7a36594b2c8c23b46a879572b358496acb63a59824c79b682c5a3478576a9c324b9c83a56b724c47ba835296),
(2624, 17, 0x3758ba2c4967824c9b6a35bc6348a7259a92b5c7684398a75c243b6926845b37ac5ba3c287946893abc56742745a3862bc926bc478395a5b96ac348725ba62934c78b2a368974c5b548a6273c957bc4a92368ba874529c6328c59a6b734),
(2688, 16, 0x4279a836b5c3a782945c6b385a94bc267bc56a389472b82795436ca874b396c25a8967c5ab43276c28a534b9429ac5863b784c37b62a59c52b86734a9cab53827946b2465c7a8937b9684ac523976b425ac387392bca6845),
(2816, 17, 0x79a824cb53623c47596a8ba9c756b24385348c27ba9645b378a9c62c6384b7a259256bc498a375c6ab24789345286ca9b373654a2bc9875a86329c47bba9523478c6287a9c5b6343678cb5a249732b659a48c625349b7ca82a9b86c3475),
(4114, 6, 0x92c87ba365435b4a92c6872cb9a748365924c867a5b35ac36742b984c95a63b827),
(4116, 5, 0x29385cb476a2a3b67985c49a38c24b567b75938a62c4b2c843697a5),
(4132, 7, 0xc4a796b5832892c6b457a358a47c9263ba26895b3c477548b329c6a36245a879cb9c3b64275a8),
(4144, 6, 0x75c346ab9825ba6487923c3b76a528c948b96a57c2349342c68ba7547b3ca82569),
(4162, 5, 0x2a95cb84637a89674bc25347835b96a2c2459a6b38c7c95a862b437),
(4164, 4, 0x4386b92a57c46823975cab693a87b425c475b6c39a28),
(4168, 6, 0xc98b273456a645a87bc32952c467a938bab968475c23376c9a4b5288b75463c9a2),
(4226, 4, 0xa7386b5c249c785496a2b3c8b92735a6423a84975bc6),
(4256, 3, 0x7248b6c35a93894c72ba56928a74b6c53),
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
theorem p208_12 : ∀ m ∈ d208_12.map Prod.fst, Done 4 ([140, 208] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c208 : Done 5 ([140] ++ [208]) := from_cover_form_goal 1 4 [140, 208] (d208_0.map Prod.fst ++ d208_1.map Prod.fst ++ d208_2.map Prod.fst ++ d208_3.map Prod.fst ++ d208_4.map Prod.fst ++ d208_5.map Prod.fst ++ d208_6.map Prod.fst ++ d208_7.map Prod.fst ++ d208_8.map Prod.fst ++ d208_9.map Prod.fst ++ d208_10.map Prod.fst ++ d208_11.map Prod.fst ++ d208_12.map Prod.fst)
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p208_0, p208_1⟩, p208_2⟩, p208_3⟩, p208_4⟩, p208_5⟩, p208_6⟩, p208_7⟩, p208_8⟩, p208_9⟩, p208_10⟩, p208_11⟩, p208_12⟩))

def d2192_0 : List (Nat × Nat × Nat) := [
(2308, 14, 0xc3b426a7598a78629c435b5b246a378c99b682c5a34797c62a3b8455746c3ba892bc5943276a87a6b3c852945389b7ac426c4279368a5b8c967a54b327348bc9526ab26ac359847a986c457b23),
(2368, 15, 0x9273bc68a455a6b3894c27b5782c436a993c8475a26b42b8a357c69a63b952c87482a39b7c5469b786c32a453586742abc9925b4a3786c7b2c8a63549b9368c425a7a2953cb64782a8c4b9763574cb638925a),
(2564, 14, 0xc64b8a5297393a5cb748629432c5a86b743a89bc276565b249ac873bc8243679a5a26c453b798843bc6a75297c859a62b34846957a3b2c8b7a635942c9b586c4a7324259b3a687c7a36498b2c5),
(2624, 16, 0x584bca32796a39bc275468bc72635a948c687b349a255738b92a4c638a796c25b4a5c967382b4b2349a578c684b7693ac25465ca92738b7c89ab63542c4b296378a5863ab524c797c362b5498a5b628947ca393c82456b7a),
(2816, 15, 0x9b763248ca587bc2a36495c9b8a75426349c37a2586bba763c5984297283465cba753b824ac698ba725c3946894a65327bc24c8ab67539a2389567bc48a74536b9c2843a596c7b2265347a9cb876295ba4c38),
(4114, 7, 0xacb429768533976cba458275649b83c2a5347c298ab6574a69bc823c8b45a79326c9738b5a264),
(4116, 5, 0x624a758cb93ab8543967c23895c627a4b785924bac632798c54a63b),
(4132, 5, 0xb85ca2647397b8524ac69354b28367ac99235c6a748bb695c8724a3),
(4144, 6, 0x7c954a63b2848657ba3c92875c9b36a4229376845cab6497c328ab54693a5c2b78),
(4162, 3, 0x8259637cb4a976b845a23cba7c6952384),
(4164, 3, 0x8a43b97c65252a734b8c96c79236548ab),
(4168, 4, 0x45bc7638a29ac6845b2973b7938c26a45ca4b3825967),
(4176, 4, 0x85a49b72c633bc6a9825749bc684725a3826c9753b4a),
(4226, 2, 0x84659732acb8395a624b7c),
(4256, 3, 0x3b69ca5427828ca6459b37986724a5cb3),
(4288, 2, 0x8b6c325a749b8672ca4359),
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
(6208, 0, 0x0),
(6400, 0, 0x0),
(6656, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2192_0 : ∀ m ∈ d2192_0.map Prod.fst, Done 4 ([140, 2192] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2192 : Done 5 ([140] ++ [2192]) := from_cover_form_goal 1 4 [140, 2192] (d2192_0.map Prod.fst)
  [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2192_0))

def d2816_0 : List (Nat × Nat × Nat) := [
(4114, 5, 0xa57c42389b64328c9a67b5729c86a54b352864937bcab627893ac54),
(4116, 4, 0x8357a924cb625b684ac3798a9345726cbc5473986b2a),
(4132, 5, 0x4538b9c726a8c56247b39ab42c3a87695849b72a3c6597a2bc38465),
(4144, 5, 0x58679b42ac37a5b94c28639b3ca687524524a63b978c837629b4c5a),
(4162, 4, 0x3b59a42c7867495cb82a63c6594237ba87823456b9ca),
(4164, 4, 0x4689c3a572bc69b27354a8a4b235987c6c74ab328569),
(4168, 5, 0x845b732a96c7c9a8b5426362894a735bc3ab256489c738c54ba6927),
(4176, 2, 0x96c582a7b43543a862b7c9),
(4226, 4, 0x7ca4596b3825a8349b6c728923574c6ba795a6284bc3),
(4240, 3, 0x4b5c7638a29cb6a92583478ac475962b3),
(4256, 4, 0xa27c4653b892a54b9387c69b468275ac3a54c6b29783),
(4288, 3, 0x9c476352ab85827c34ba69c5634ba8729),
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
(7168, 0, 0x0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem p2816_0 : ∀ m ∈ d2816_0.map Prod.fst, Done 4 ([140, 2816] ++ [m]) := batch_spec _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c2816 : Done 5 ([140] ++ [2816]) := from_cover_form_goal 1 4 [140, 2816] (d2816_0.map Prod.fst)
  [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (cover_of _ _ _ (by
    exact p2816_0))

theorem complete : Classical.choose (cover_form_goal 1 5 [140] [208, 2192, 2816]) := cover_of _ _ _ (by
  simp only [List.forall_mem_cons]
  exact ⟨c208, c2192, c2816, by simp⟩)

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := StarPairSearch.complete
