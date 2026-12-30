import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R2
import Mathlib
namespace StarPairSearch

/- ### Evaluation helpers -/

def force {β : Type} (a : Nat) (k : Nat → β) : β := k a

theorem force_eq {β : Type} (a : Nat) (k : Nat → β) : force a k = k a := rfl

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

def compat (a b : Nat) : Bool :=
  force (Nat.land a b) fun x => Nat.beq (Nat.land x (Nat.pred x)) 0

def every (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun a _ ih => pick (f a) ih false) l

theorem every_eq (f : Nat → Bool) (l : List Nat) : every f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (every f l) false = _
    rw [pick_eq, ih, List.all_cons]
    cases f a <;> rfl

def sieve (f : Nat → Bool) (l : List Nat) : List Nat :=
  List.rec [] (fun a _ ih => pick (f a) (a :: ih) ih) l

theorem sieve_eq (f : Nat → Bool) (l : List Nat) : sieve f l = l.filter f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (a :: sieve f l) (sieve f l) = _
    rw [pick_eq, ih, List.filter_cons]

def pack (B : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.mul B ih) a) l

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

/- Numbers with many zero low digits are slow to look up in the cache of the kernel. Therefore
the packed number is carried together with its remainder modulo a prime, which is never read. -/

def tag (a : Nat) : Nat :=
  Nat.add (Nat.mul 18446744073709551616 a) (Nat.mod a 2305843009213693951)

def bare (X : Nat) : Nat := Nat.div X 18446744073709551616

theorem bare_tag (a : Nat) : bare (tag a) = a := by
  change (18446744073709551616 * a + a % 2305843009213693951) / 18446744073709551616 = a
  omega

/- Colors are stored in parallel for `L` labelings: bit `c*L+p` belongs to color `c` and
labeling `p`. -/

/-- Bit `p` of plane `c`. -/
def At (L X c p : Nat) : Prop := X.testBit (c*L+p) = true

theorem shift_plane (L x a c p : Nat) (hx : x < 2^L) (hp : p < L) :
    (Nat.shiftLeft x (Nat.mul a L)).testBit (c*L+p) = true ↔ c = a ∧ x.testBit p = true := by
  change (x <<< (a*L)).testBit (c*L+p) = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy c a with h | rfl | h
  · have : (c+1)*L ≤ a*L := Nat.mul_le_mul_right L h
    rw [Nat.add_mul, Nat.one_mul] at this
    constructor
    · rintro ⟨h1, -⟩; omega
    · rintro ⟨h1, -⟩; omega
  · simp
  · have : (a+1)*L ≤ c*L := Nat.mul_le_mul_right L h
    rw [Nat.add_mul, Nat.one_mul] at this
    constructor
    · rintro ⟨-, h2⟩
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
        at h2
      cases h2
    · rintro ⟨h1, -⟩; omega

def slice (L F X c : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul c L)) F

theorem slice_bit (L X c p : Nat) :
    (slice L (2^L-1) X c).testBit p = (X.testBit (c*L+p) && decide (p < L)) := by
  change ((X >>> (c*L)) &&& (2^L-1)).testBit p = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]

theorem slice_lt (L X c : Nat) : slice L (2^L-1) X c < 2^L :=
  lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos L) (by decide))

/-- `n` ones with distance `L`. -/
def comb (L n : Nat) : Nat := Nat.rec 0 (fun _ ih => Nat.add (Nat.mul (2^L) ih) 1) n

theorem comb_bit (L n e c p : Nat) (he : e < 2^L) (hp : p < L) :
    (Nat.mul e (comb L n)).testBit (c*L+p) = true ↔ c < n ∧ e.testBit p = true := by
  change (e * comb L n).testBit (c*L+p) = true ↔ _
  induction n generalizing c with
  | zero => change (e*0).testBit _ = true ↔ _; simp
  | succ n ih =>
    rw [show e * comb L (n+1) = 2^L * (e * comb L n) + e from by
      change e * (2^L * comb L n + 1) = _; ring, Nat.testBit_two_pow_mul_add _ he]
    cases c with
    | zero => rw [Nat.zero_mul, Nat.zero_add, if_pos hp]; simp
    | succ c =>
      have h1 : (c+1)*L+p = L + (c*L+p) := by ring
      rw [h1, if_neg (by omega), Nat.add_sub_cancel_left, ih]
      simp

/- Color `c < 13` is encoded by the five binary digits of `c+16`. -/

def mark (L F c : Nat) : Nat :=
  List.rec 0 (fun i _ ih => Nat.lor (Nat.shiftLeft (pick (bit (Nat.add c 16) i) F 0) (Nat.mul i L)) ih)
    [0,1,2,3,4]

theorem mark_bit (L c i p : Nat) (hi : i < 5) (hp : p < L) :
    At L (mark L (2^L-1) c) i p ↔ (c+16).testBit i = true := by
  have hz : ∀ b : Bool, pick b (2^L-1) 0 < 2^L := by
    intro b; have := Nat.two_pow_pos L; cases b
    · exact this
    · exact Nat.sub_lt this (by decide)
  have hb : ∀ b : Bool, (pick b (2^L-1) 0).testBit p = true ↔ b = true := by
    intro b; cases b
    · change (0 : Nat).testBit p = true ↔ _; simp
    · change (2^L-1).testBit p = true ↔ _; rw [Nat.testBit_two_pow_sub_one]; simpa using hp
  have key : ∀ l : List Nat, (List.rec 0 (fun i _ ih => Nat.lor (Nat.shiftLeft
      (pick (bit (Nat.add c 16) i) (2^L-1) 0) (Nat.mul i L)) ih) l : Nat).testBit (i*L+p) = true ↔
        i ∈ l ∧ (c+16).testBit i = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      change (_ ||| _ : Nat).testBit _ = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, shift_plane L _ a i p (hz _) hp, hb, bit_eq,
        List.mem_cons]
      change i = a ∧ (c+16).testBit a = true ∨ _ ↔ _
      constructor
      · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨h1, h2⟩
  have : i ∈ [0,1,2,3,4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact (key [0,1,2,3,4]).trans ⟨fun h => h.2, fun h => ⟨this, h⟩⟩

theorem code_inj : ∀ c < 13, ∀ d < 13, (∀ i < 5, (c+16).testBit i = (d+16).testBit i) → c = d := by
  decide

abbrev Marks := List (Nat × Nat)

def marksOf (L F : Nat) : Marks := thirteen.map fun c => (c, mark L F c)

theorem mem_marks (L F : Nat) (x : Nat × Nat) (hx : x ∈ marksOf L F) :
    x.1 < 13 ∧ x.2 = mark L F x.1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact ⟨(mem_thirteen c).mp hc, rfl⟩

/-- For every labeling the encoded number of some color in `E`. -/
def code (L F w E : Nat) (cs : Marks) : Nat → Nat :=
  List.rec (fun K => K) (fun c _ ih K => force (slice L F E c.1) fun e =>
    force (Nat.xor K (Nat.land (Nat.xor K c.2) (Nat.mul e w))) ih) cs

/-- The encoded number at labeling `p` is empty or a color in `E`. -/
def Codes (L E K p : Nat) : Prop := (∀ i < 5, ¬ At L K i p) ∨
  ∃ c < 13, At L E c p ∧ ∀ i < 5, (At L K i p ↔ (c+16).testBit i = true)

theorem code_spec (L E p : Nat) (hp : p < L) (cs : Marks) (hcs : ∀ x ∈ cs, x ∈ marksOf L (2^L-1))
    (K : Nat) (hK : Codes L E K p) : Codes L E (code L (2^L-1) (comb L 5) E cs K) p := by
  induction cs generalizing K with
  | nil => exact hK
  | cons c cs ih =>
    change Codes L E (force (slice L (2^L-1) E c.1) fun e =>
      force (Nat.xor K (Nat.land (Nat.xor K c.2) (Nat.mul e (comb L 5)))) (code L _ _ E cs)) p
    rw [force_eq, force_eq]
    apply ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    obtain ⟨h1, h2⟩ := mem_marks _ _ _ (hcs c List.mem_cons_self)
    have hb : ∀ i < 5, At L (Nat.xor K (Nat.land (Nat.xor K c.2)
        (Nat.mul (slice L (2^L-1) E c.1) (comb L 5)))) i p ↔
        (At L E c.1 p ∧ (c.1+16).testBit i = true ∨ ¬ At L E c.1 p ∧ At L K i p) := by
      intro i hi
      have e1 := comb_bit L 5 _ i p (slice_lt L E c.1) hp
      have e2 := mark_bit L c.1 i p hi hp
      rw [slice_bit, decide_eq_true hp, Bool.and_true] at e1
      rw [← h2] at e2
      unfold At at *
      change (K ^^^ ((K ^^^ c.2) &&& _)).testBit _ = true ↔ _
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
      by_cases hE : E.testBit (c.1*L+p) = true
      · rw [e1.mpr ⟨hi, hE⟩, ← e2]
        cases K.testBit (i*L+p) <;> cases c.2.testBit (i*L+p) <;> simp [hE]
      · rw [Bool.eq_false_iff.mpr (fun h => hE (e1.mp h).2)]
        simp [hE]
    rcases Classical.em (At L E c.1 p) with hE | hE
    · exact Or.inr ⟨c.1, h1, hE, fun i hi => by rw [hb i hi]; simp [hE]⟩
    · rcases hK with hK | ⟨d, hd, h3, h4⟩
      · exact Or.inl fun i hi => by rw [hb i hi]; simpa [hE] using hK i hi
      · exact Or.inr ⟨d, hd, h3, fun i hi => by rw [hb i hi]; simpa [hE] using h4 i hi⟩

theorem codes_zero (L E p : Nat) : Codes L E 0 p := Or.inl fun i _ => by simp [At]

/-- The labelings where `K` encodes the color of the mark `m`. -/
def same (L F K m : Nat) : Nat := force (Nat.xor K m) fun Y => Nat.xor (Nat.land
  (Nat.lor Y (Nat.lor (Nat.shiftRight Y L) (Nat.lor (Nat.shiftRight Y (Nat.mul 2 L))
    (Nat.lor (Nat.shiftRight Y (Nat.mul 3 L)) (Nat.shiftRight Y (Nat.mul 4 L)))))) F) F

theorem same_bit (L K m p : Nat) (hp : p < L) :
    (same L (2^L-1) K m).testBit p = true ↔ ∀ i < 5, (At L K i p ↔ At L m i p) := by
  rw [same, force_eq]
  change (((K ^^^ m) ||| ((K ^^^ m) >>> L ||| ((K ^^^ m) >>> (2*L) ||| ((K ^^^ m) >>> (3*L) |||
    (K ^^^ m) >>> (4*L))))) &&& (2^L-1) ^^^ (2^L-1)).testBit p = true ↔ _
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, decide_eq_true hp, Bool.and_true]
  have h5 : (∀ i < 5, (At L K i p ↔ At L m i p)) ↔ (At L K 0 p ↔ At L m 0 p) ∧
      (At L K 1 p ↔ At L m 1 p) ∧ (At L K 2 p ↔ At L m 2 p) ∧ (At L K 3 p ↔ At L m 3 p) ∧
      (At L K 4 p ↔ At L m 4 p) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
      interval_cases i <;> assumption
  rw [h5]
  unfold At
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  generalize K.testBit p = a0
  generalize m.testBit p = b0
  generalize K.testBit (L+p) = a1
  generalize m.testBit (L+p) = b1
  generalize K.testBit (2*L+p) = a2
  generalize m.testBit (2*L+p) = b2
  generalize K.testBit (3*L+p) = a3
  generalize m.testBit (3*L+p) = b3
  generalize K.testBit (4*L+p) = a4
  generalize m.testBit (4*L+p) = b4
  revert a0 b0 a1 b1 a2 b2 a3 b3 a4 b4
  decide

theorem same_lt (L K m : Nat) : same L (2^L-1) K m < 2^L := by
  rw [same, force_eq]
  have h := Nat.sub_lt (Nat.two_pow_pos L) (by decide : 0 < 1)
  exact Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_right h) h

/-- Unfold encoded colors to one plane per color. -/
def hot (L F K : Nat) (cs : Marks) : Nat :=
  List.rec 0 (fun c _ ih => Nat.lor (Nat.shiftLeft (same L F K c.2) (Nat.mul c.1 L)) ih) cs

theorem hot_bit (L K c p : Nat) (hp : p < L) :
    At L (hot L (2^L-1) K (marksOf L (2^L-1))) c p ↔
      c < 13 ∧ ∀ i < 5, (At L K i p ↔ (c+16).testBit i = true) := by
  have key : ∀ cs : Marks, (∀ x ∈ cs, x ∈ marksOf L (2^L-1)) →
      (At L (hot L (2^L-1) K cs) c p ↔ ∃ x ∈ cs, x.1 = c ∧ (same L (2^L-1) K x.2).testBit p = true) := by
    intro cs hcs
    induction cs with
    | nil => simp [At, hot]
    | cons a cs ih =>
      have ih := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
      unfold At at *
      change (_ ||| hot L (2^L-1) K cs).testBit _ = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, shift_plane L _ a.1 c p (same_lt ..) hp]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [eq_comm (a := c)]
  rw [key _ fun _ h => h]
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    obtain ⟨h1, h2⟩ := mem_marks _ _ _ hx
    refine ⟨h1, fun i hi => ?_⟩
    rw [(same_bit _ _ _ _ hp).mp h i hi, h2, mark_bit L _ i p hi hp]
  · rintro ⟨h1, h2⟩
    refine ⟨(c, mark L (2^L-1) c), List.mem_map.mpr ⟨c, (mem_thirteen c).mpr h1, rfl⟩, rfl, ?_⟩
    rw [same_bit _ _ _ _ hp]
    intro i hi
    rw [h2 i hi, mark_bit L _ i p hi hp]

theorem hot_unique (L K c d p : Nat) (hp : p < L)
    (hc : At L (hot L (2^L-1) K (marksOf L (2^L-1))) c p)
    (hd : At L (hot L (2^L-1) K (marksOf L (2^L-1))) d p) : c = d := by
  rw [hot_bit _ _ _ _ hp] at hc hd
  refine code_inj c hc.1 d hd.1 fun i hi => ?_
  rw [Bool.eq_iff_iff, ← hc.2 i hi, hd.2 i hi]

/-- Thirteen covered colors define a bijective labeling. -/
theorem labeling (R : Nat → Nat → Prop) (h1 : ∀ c < 13, ∃ x < 13, R x c)
    (h2 : ∀ x c d, R x c → R x d → c = d) :
    ∃ q : Nat → Nat, (∀ x < 13, q x < 13 ∧ R x (q x)) ∧
      ∀ x < 13, ∀ y < 13, q x = q y → x = y := by
  choose f hf hR using h1
  let F : Fin 13 → Fin 13 := fun c => ⟨f c.1 c.2, hf c.1 c.2⟩
  have hF : Function.Injective F := fun c d h => Fin.ext <| h2 _ _ _ (hR c.1 c.2) <| by
    have : f c.1 c.2 = f d.1 d.2 := congrArg Fin.val h
    rw [this]; exact hR d.1 d.2
  obtain ⟨G, hG1, hG2⟩ := Function.bijective_iff_has_inverse.mp
    (Finite.injective_iff_bijective.mp hF)
  have hq : ∀ x (hx : x < 13), R x (G ⟨x, hx⟩).1 := by
    intro x hx
    have := congrArg Fin.val (hG2 ⟨x, hx⟩)
    have h := hR (G ⟨x, hx⟩).1 (G ⟨x, hx⟩).2
    rwa [show f (G ⟨x, hx⟩).1 (G ⟨x, hx⟩).2 = x from this] at h
  refine ⟨fun x => if hx : x < 13 then (G ⟨x, hx⟩).1 else 0, fun x hx => ?_, fun x hx y hy h => ?_⟩
  · simp only [dif_pos hx]
    exact ⟨(G ⟨x, hx⟩).2, hq x hx⟩
  · simp only [dif_pos hx, dif_pos hy] at h
    exact congrArg Fin.val (hG2.injective (Fin.ext h) : (⟨x, hx⟩ : Fin 13) = ⟨y, hy⟩)

/- The sums of two labels. -/

def nth (l : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l

theorem nth_eq (l : List Nat) (i : Nat) : nth l i = (l[i]?).getD 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => change nth l i = _; rw [ih]; simp

theorem nth_map (f : Nat → Nat) (i : Nat) (hi : i < 13) : nth (thirteen.map f) i = f i := by
  rw [nth_eq]
  interval_cases i <;> rfl

def turn (L X a : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft X (Nat.mul a L)) (Nat.shiftRight X (Nat.mul (Nat.sub 13 a) L))

theorem turn_bit (L X a c p : Nat) (hp : p < L) (ha : a < 13) (hc : c < 13)
    (hX : ∀ d, At L X d p → d < 13) (h : At L (turn L X a) c p) : At L X ((c+13-a) % 13) p := by
  unfold At at *
  change (X <<< (a*L) ||| X >>> ((13-a)*L)).testBit _ = true at h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · by_cases hac : a ≤ c
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
      rw [show (a+d)*L+p - a*L = d*L+p by rw [Nat.add_mul]; omega] at h2
      rwa [show (a+d+13-a) % 13 = d by omega]
    · exfalso
      have : (c+1)*L ≤ a*L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · rw [show (13-a)*L + (c*L+p) = (13-a+c)*L+p by ring] at h
    have := hX _ h
    rwa [show (c+13-a) % 13 = 13-a+c by omega]

def turns (L X : Nat) : List Nat := thirteen.map fun a => turn L X a

def tabs (L F X : Nat) : List Nat := thirteen.map fun a => Nat.mul (slice L F X a) (comb L 13)

def dots (rs : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 0) (fun r _ ih ts => List.rec 0 (fun t ts _ => Nat.lor (Nat.land r t) (ih ts)) ts) rs

theorem dots_bit (l : List Nat) (f g : Nat → Nat) (n : Nat)
    (h : (dots (l.map f) (l.map g)).testBit n = true) :
    ∃ a ∈ l, (f a).testBit n = true ∧ (g a).testBit n = true := by
  induction l with
  | nil => simp [dots] at h
  | cons a l ih =>
    change (f a &&& g a ||| dots (l.map f) (l.map g)).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem dots_sum (L X Y c p : Nat) (hp : p < L) (hc : c < 13) (hX : ∀ d, At L X d p → d < 13)
    (h : At L (dots (turns L X) (tabs L (2^L-1) Y)) c p) :
    ∃ a b, At L X a p ∧ At L Y b p ∧ (a+b) % 13 = c := by
  obtain ⟨a, ha, h1, h2⟩ := dots_bit _ _ _ _ h
  have ha := (mem_thirteen a).mp ha
  rw [comb_bit L 13 _ _ _ (slice_lt ..) hp, slice_bit, Bool.and_eq_true] at h2
  exact ⟨_, a, turn_bit L X a c p hp ha hc hX h1, h2.2.1, by omega⟩

/- Colors of the fixed blocks. -/

def differ (r u : Nat) : Nat := Nat.xor r (Nat.land r u)

theorem differ_bit (r u n : Nat) :
    (differ r u).testBit n = true ↔ r.testBit n = true ∧ ¬ u.testBit n = true := by
  change (r ^^^ (r &&& u)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases r.testBit n <;> cases u.testBit n <;> decide

def choice (W : Nat) (f : Nat → Nat) (b : List Nat) : Nat :=
  List.rec W (fun i _ ih => Nat.land (f i) ih) b

theorem choice_bit (W n : Nat) (f : Nat → Nat) (b : List Nat) (h : (choice W f b).testBit n = true) :
    ∀ i ∈ b, (f i).testBit n = true := by
  induction b with
  | nil => simp
  | cons i b ih =>
    change (f i &&& choice W f b).testBit n = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

def fill (U : List Nat) (V m : Nat) : List Nat :=
  thirteen.map fun i => pick (bit m i) (Nat.lor V (nth U i)) (nth U i)

theorem fill_bit (U : List Nat) (V m i n : Nat) (hi : i < 13) :
    (nth (fill U V m) i).testBit n = true ↔
      (nth U i).testBit n = true ∨ i ∈ points m ∧ V.testBit n = true := by
  rw [fill, nth_map _ i hi, pick_eq, bit_eq, mem_points]
  by_cases h : m.testBit i = true
  · rw [if_pos h]
    change (V ||| nth U i).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true]
    simp only [hi, h, true_and]
    exact or_comm
  · rw [if_neg h]; simp [h]

def greedy (L F w W : Nat) (cs : Marks) (R : List Nat) (bs : List Nat) :
    List Nat → (List Nat → Bool) → Bool :=
  List.rec (fun U k => k U) (fun m _ ih U k =>
    force (choice W (fun i => differ (nth R i) (nth U i)) (points m)) fun E =>
      force (code L F w E cs 0) fun K => pick (Nat.beq (slice L F K 4) F)
        (force (hot L F K cs) fun V => forceList (fill U V m) fun U' => ih U' k) false) bs

theorem codes_of (L E K p : Nat) (hp : p < L) (h : Codes L E K p) (h4 : At L K 4 p) :
    ∃ c < 13, At L E c p ∧ At L (hot L (2^L-1) K (marksOf L (2^L-1))) c p ∧
      ∀ i < 5, (At L K i p ↔ (c+16).testBit i = true) := by
  rcases h with h | ⟨c, hc, h1, h2⟩
  · exact absurd h4 (h 4 (by decide))
  · exact ⟨c, hc, h1, (hot_bit _ _ _ _ hp).mpr ⟨hc, h2⟩, h2⟩

theorem greedy_spec (L W : Nat) (R bs U : List Nat) (k : List Nat → Bool)
    (h : greedy L (2^L-1) (comb L 5) W (marksOf L (2^L-1)) R bs U k = true) :
    ∃ V : List Nat, k V = true ∧ ∀ p < L, ∃ rs : List (Nat × Nat), rs.map Prod.fst = bs ∧
      (∀ i < 13, ∀ c, At L (nth U i) c p → At L (nth V i) c p) ∧
      (∀ r ∈ rs, r.2 < 13 ∧ ∀ i ∈ points r.1, At L (nth R i) r.2 p ∧ At L (nth V i) r.2 p ∧
        ¬ At L (nth U i) r.2 p) ∧
      rs.Pairwise fun r s => ∀ i ∈ points r.1, i ∈ points s.1 → r.2 ≠ s.2 := by
  induction bs generalizing U with
  | nil => exact ⟨U, h, fun p _ => ⟨[], rfl, fun _ _ _ h => h, by simp, List.Pairwise.nil⟩⟩
  | cons m bs ih =>
    change force (choice W (fun i => differ (nth R i) (nth U i)) (points m)) (fun E =>
      force (code L (2^L-1) (comb L 5) E (marksOf L (2^L-1)) 0) fun K =>
        pick (Nat.beq (slice L (2^L-1) K 4) (2^L-1)) (force (hot L (2^L-1) K (marksOf L (2^L-1)))
          fun V => forceList (fill U V m) fun U' =>
            greedy L (2^L-1) (comb L 5) W (marksOf L (2^L-1)) R bs U' k) false) = true at h
    simp only [force_eq, forceList_eq] at h
    rw [pick_eq] at h
    split_ifs at h with hall
    obtain ⟨V, hV, hall2⟩ := ih _ h
    refine ⟨V, hV, fun p hp => ?_⟩
    obtain ⟨rs, h1, h2, h3, h4⟩ := hall2 p hp
    set E := choice W (fun i => differ (nth R i) (nth U i)) (points m) with hE
    set K := code L (2^L-1) (comb L 5) E (marksOf L (2^L-1)) 0 with hK
    have hK4 : At L K 4 p := by
      have := congrArg (Nat.testBit · p) ((beq_iff _ _).mp hall)
      simp only [slice_bit, Nat.testBit_two_pow_sub_one, decide_eq_true hp, Bool.and_true] at this
      exact this
    obtain ⟨c, hc, c1, c2, -⟩ := codes_of L E K p hp
      (code_spec L E p hp _ (fun _ h => h) 0 (codes_zero ..)) hK4
    have hfree := fun i hi => (differ_bit _ _ _).mp (choice_bit _ _ _ _ c1 i hi)
    have lt : ∀ i ∈ points m, i < 13 := fun i hi => ((mem_points m i).mp hi).1
    refine ⟨(m,c) :: rs, by rw [List.map_cons, h1], fun i hi d hd => h2 i hi d ?_, ?_, ?_⟩
    · exact (fill_bit U _ m i _ hi).mpr (Or.inl hd)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hc, fun i hi => ⟨(hfree i hi).1, h2 i (lt i hi) c
          ((fill_bit U _ m i _ (lt i hi)).mpr (Or.inr ⟨hi, c2⟩)), (hfree i hi).2⟩⟩
      · obtain ⟨g1, g2⟩ := h3 r hr
        refine ⟨g1, fun i hi => ⟨(g2 i hi).1, (g2 i hi).2.1, fun hx => (g2 i hi).2.2 ?_⟩⟩
        exact (fill_bit U _ m i _ ((mem_points _ _).mp hi).1).mpr (Or.inl hx)
    · refine List.pairwise_cons.mpr ⟨fun r hr i hi hir heq => ?_, h4⟩
      refine ((h3 r hr).2 i hir).2.2 ((fill_bit U _ m i _ (lt i hi)).mpr (Or.inr ⟨hi, ?_⟩))
      rw [← heq]; exact c2

/- The remaining blocks. -/

def anyOf (f : Nat → Nat) (js : List Nat) : Nat := List.rec 0 (fun j _ ih => Nat.lor (f j) ih) js

theorem anyOf_bit (f : Nat → Nat) (js : List Nat) (n : Nat) :
    (anyOf f js).testBit n = true ↔ ∃ j ∈ js, (f j).testBit n = true := by
  induction js with
  | nil => simp [anyOf]
  | cons j js ih =>
    change (f j ||| anyOf f js).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp

def getRow (P : List (List Nat)) : Nat → List Nat :=
  List.rec (fun _ => []) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) P

theorem getRow_map (f : Nat → List Nat) (i : Nat) (hi : i < 13) :
    getRow (thirteen.map f) i = f i := by
  interval_cases i <;> rfl

/-- The possible colors of a further block. -/
def rooms (W : Nat) (P : List (List Nat)) (R U : List Nat) (b : List Nat) : Nat :=
  choice W (fun i => differ (Nat.lor (nth R i) (anyOf (nth (getRow P i)) b)) (nth U i)) b

theorem rooms_bit (W : Nat) (P : List (List Nat)) (R U b : List Nat) (n : Nat)
    (h : (rooms W P R U b).testBit n = true) (i : Nat) (hi : i ∈ b) :
    ((nth R i).testBit n = true ∨ ∃ j ∈ b, (nth (getRow P i) j).testBit n = true) ∧
      ¬ (nth U i).testBit n = true := by
  have := (differ_bit _ _ _).mp (choice_bit _ _ _ _ h i hi)
  refine ⟨?_, this.2⟩
  have h1 := this.1
  change (nth R i ||| anyOf _ b).testBit n = true at h1
  rwa [Nat.testBit_or, Bool.or_eq_true, anyOf_bit] at h1

/- Choosing the remaining blocks. A field of `L+1` bits belongs to every pair of further blocks:
the labelings which give them distinct colors, and a top bit if the blocks are compatible. -/

abbrev Item := Nat × Nat

def link (L F M : Nat) (a b : Item) : Nat := pick (compat a.1 b.1)
  (force (Nat.xor a.2 b.2) fun Y => Nat.lor (Nat.land (Nat.lor Y (Nat.lor (Nat.shiftRight Y L)
    (Nat.lor (Nat.shiftRight Y (Nat.mul 2 L)) (Nat.shiftRight Y (Nat.mul 3 L))))) F) M) 0

def self (L F M : Nat) (a : Item) : Nat := Nat.lor (slice L F a.2 4) M

theorem or_lt (L x : Nat) (hx : x < 2^L) : x ||| 2^L < 2^(L+1) :=
  Nat.or_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_succ L)))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))

theorem link_lt (L : Nat) (a b : Item) : link L (2^L-1) (2^L) a b < 2^(L+1) := by
  rw [link, pick_eq, force_eq]
  split_ifs
  · exact or_lt _ _ (lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos L) (by decide)))
  · exact Nat.two_pow_pos _

theorem self_lt (L : Nat) (a : Item) : self L (2^L-1) (2^L) a < 2^(L+1) := or_lt _ _ (slice_lt ..)

theorem link_top (L : Nat) (a b : Item) (h : compat a.1 b.1 = true) :
    (link L (2^L-1) (2^L) a b).testBit L = true := by
  rw [link, pick_eq, if_pos h, force_eq]
  change (_ ||| 2^L).testBit L = true
  rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]

theorem self_top (L : Nat) (a : Item) : (self L (2^L-1) (2^L) a).testBit L = true := by
  change (_ ||| 2^L).testBit L = true
  rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]

theorem self_bit (L p : Nat) (a : Item) (hp : p < L)
    (h : (self L (2^L-1) (2^L) a).testBit p = true) : At L a.2 4 p := by
  change (slice L (2^L-1) a.2 4 ||| 2^L).testBit p = true at h
  rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.or_false, slice_bit,
    Bool.and_eq_true] at h
  exact h.1

theorem link_bit (L p : Nat) (a b : Item) (hp : p < L)
    (h : (link L (2^L-1) (2^L) a b).testBit p = true) :
    ∃ i < 5, ¬ (At L a.2 i p ↔ At L b.2 i p) := by
  rw [link, pick_eq, force_eq] at h
  split_ifs at h
  · change (((a.2 ^^^ b.2) ||| ((a.2 ^^^ b.2) >>> L ||| ((a.2 ^^^ b.2) >>> (2*L) |||
      (a.2 ^^^ b.2) >>> (3*L)))) &&& (2^L-1) ||| 2^L).testBit p = true at h
    rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.or_false,
      Nat.testBit_and, Bool.and_eq_true] at h
    have h := h.1
    simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.testBit_xor] at h
    have key : ∀ x y : Bool, (x ^^ y) = true → ¬ (x = true ↔ y = true) := by decide
    rcases h with h | h | h | h
    · exact ⟨0, by decide, by unfold At; rw [Nat.zero_mul, Nat.zero_add]; exact key _ _ h⟩
    · exact ⟨1, by decide, by unfold At; rw [Nat.one_mul]; exact key _ _ h⟩
    · exact ⟨2, by decide, key _ _ h⟩
    · exact ⟨3, by decide, key _ _ h⟩
  · simp at h

theorem pack_append (B : Nat) (l m : List Nat) : pack B (l ++ m) = pack B l + B^l.length * pack B m := by
  induction l with
  | nil => change pack B m = 0 + 1 * _; omega
  | cons a l ih =>
    change B * pack B (l ++ m) + a = B * pack B l + a + B^(l.length+1) * _
    rw [ih, pow_succ]; ring

theorem pack_lt (B : Nat) (l : List Nat) (h : ∀ a ∈ l, a < B) : pack B l < B^l.length := by
  induction l with
  | nil => change 0 < 1; decide
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change B * pack B l + a < B^(l.length+1)
    calc B * pack B l + a < B * pack B l + B := by omega
      _ = B * (pack B l + 1) := by ring
      _ ≤ B * B^l.length := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [pow_succ]; ring

theorem pack_drop (B : Nat) (l m : List Nat) (h : ∀ a ∈ l, a < B) :
    pack B (l ++ m) / B^l.length = pack B m := by
  have h1 := pack_lt B l h
  rw [pack_append, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, Nat.zero_add]

theorem pack_land {α : Type} (s : Nat) (l : List α) (f g : α → Nat) (hf : ∀ a ∈ l, f a < 2^s)
    (hg : ∀ a ∈ l, g a < 2^s) :
    pack (2^s) (l.map f) &&& pack (2^s) (l.map g) = pack (2^s) (l.map fun a => f a &&& g a) := by
  induction l with
  | nil => change 0 &&& 0 = 0; rfl
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      fun x hx => hg x (List.mem_cons_of_mem _ hx)
    change (2^s * pack (2^s) (l.map f) + f a) &&& (2^s * pack (2^s) (l.map g) + g a) =
      2^s * pack (2^s) (l.map fun a => f a &&& g a) + (f a &&& g a)
    rw [land_split _ _ _ _ _ (hf a List.mem_cons_self) (hg a List.mem_cons_self), ih]

theorem pack_mul {α : Type} (B c : Nat) (l : List α) :
    c * pack B (l.map fun _ => 1) = pack B (l.map fun _ => c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change c * (B * pack B (l.map fun _ => 1) + 1) = B * pack B (l.map fun _ => c) + c
    rw [← ih]; ring

/-- All pairs in order. -/
def duos {α : Type} : List α → List (α × α)
  | [] => []
  | d :: l => l.map (fun e => (d,e)) ++ duos l

theorem duos_bound {α : Type} (P : α → Prop) (l : List α) (h : ∀ a ∈ l, P a) :
    ∀ x ∈ duos l, P x.1 ∧ P x.2 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons d l ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨h d List.mem_cons_self, h e (List.mem_cons_of_mem _ he)⟩
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) x hx

theorem mem_duos {α : Type} (l : List α) (d e : α) (h : [d,e].Sublist l) : (d,e) ∈ duos l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | cons _ h => exact List.mem_append_right _ (ih h)
    | cons_cons _ h =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e, h.subset List.mem_cons_self, rfl⟩)

/-- The field of the pair `x` after some choices, described by `w`. -/
def field {α : Type} (N : α → α → Nat) (w : α → Nat) (x : α × α) : Nat :=
  w x.1 &&& w x.2 &&& N x.1 x.2

theorem widen {L x : Nat} (h : x < 2^(L+1)) : x < 2^(L+2) :=
  lt_trans h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- Precomputed numbers for a block and the blocks after it. -/
structure Rec where
  P : Nat
  o : Nat
  S : Nat
  A : Nat
  O : Nat
  d : Nat
  top : Nat
  low : Nat

def across (B : Nat) : List Rec → Nat → Nat :=
  List.rec (fun _ => 0) (fun r _ ih Z => force (Nat.mod Z B) fun w => force (Nat.div Z B) fun Z' =>
    Nat.add (Nat.land (Nat.land (Nat.mul w r.o) Z') r.P) (Nat.shiftLeft (ih Z') r.d))

def packBy (B : Nat) (f : Item → Nat) (l : List Item) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.mul B ih) (f a)) l

theorem packBy_eq (B : Nat) (f : Item → Nat) (l : List Item) : packBy B f l = pack B (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => change B * packBy B f l + f a = B * pack B (l.map f) + f a; rw [ih]

variable {N : Item → Item → Nat}

/-- What the record of `a` followed by `l` has to contain. -/
def Fits (L : Nat) (N : Item → Item → Nat) (a : Item) (l : List Item) (r : Rec) : Prop :=
  r.P = pack (2^(L+2)) (l.map (N a)) ∧ r.o = pack (2^(L+2)) (l.map fun _ => 1) ∧
  r.S = (2^(L+2))^l.length ∧ r.A = pack (2^(L+2)) ((duos l).map (field N (N a))) ∧
  r.O = pack (2^(L+2)) ((duos l).map fun _ => 1) ∧ r.d = l.length * (L+2) ∧ r.top = 2^L * r.O ∧ r.low = (2^L-1) * r.O

def AllFit (L : Nat) (N : Item → Item → Nat) : List Item → List Rec → Prop
  | [], rs => rs = []
  | a :: l, rs => ∃ r rs', rs = r :: rs' ∧ Fits L N a l r ∧ AllFit L N l rs'

theorem field_lt {α : Type} (B : Nat) (N : α → α → Nat) (w : α → Nat) (x : α × α)
    (h : w x.1 < B) : field N w x < B :=
  lt_of_le_of_lt (Nat.and_le_left.trans Nat.and_le_left) h

theorem Fits.shift {L : Nat} {a : Item} {l : List Item} {r : Rec} (h : Fits L N a l r) (x : Nat) :
    Nat.shiftLeft x r.d = r.S * x := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := h
  change x <<< r.d = _
  rw [Nat.shiftLeft_eq, h6, h3, ← pow_mul, Nat.mul_comm l.length, Nat.mul_comm]

theorem across_eq (L : Nat) (l : List Item) (rs : List Rec) (h : AllFit L N l rs) (w : Item → Nat)
    (hN : ∀ a b, N a b < 2^(L+2)) (hw : ∀ a, w a < 2^(L+2)) :
    across (2^(L+2)) rs (pack (2^(L+2)) (l.map w)) = pack (2^(L+2)) ((duos l).map (field N w)) := by
  induction l generalizing rs with
  | nil => cases h; rfl
  | cons a l ih =>
    obtain ⟨r, rs, rfl, hf, hr⟩ := h
    obtain ⟨h1, h2, h3, -⟩ := id hf
    change force (Nat.mod _ _) (fun w' => force (Nat.div _ _) fun Z' =>
      Nat.add (Nat.land (Nat.land (Nat.mul w' r.o) Z') r.P)
        (Nat.shiftLeft (across (2^(L+2)) rs Z') r.d)) = _
    have e1 : Nat.mod (pack (2^(L+2)) ((a :: l).map w)) (2^(L+2)) = w a := by
      change (2^(L+2) * pack (2^(L+2)) (l.map w) + w a) % 2^(L+2) = _
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hw a)]
    have e2 : Nat.div (pack (2^(L+2)) ((a :: l).map w)) (2^(L+2)) = pack (2^(L+2)) (l.map w) := by
      change (2^(L+2) * pack (2^(L+2)) (l.map w) + w a) / 2^(L+2) = _
      rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (hw a), Nat.add_zero]
    rw [force_eq, force_eq, e1, e2, ih rs hr, hf.shift, h1, h2, h3]
    change (w a * pack _ (l.map fun _ => 1) &&& pack _ (l.map w) &&& pack _ (l.map (N a))) + _ * _ = _
    rw [pack_mul, pack_land _ _ _ _ (fun _ _ => hw a) (fun b _ => hw b),
      pack_land _ _ _ _ (fun b _ => lt_of_le_of_lt Nat.and_le_left (hw a)) (fun b _ => hN a b),
      duos, List.map_append, pack_append, List.map_map, List.length_map]
    rfl

/-- The records of all suffixes. -/
def recs (L B F M : Nat) : List Item → (List Rec → Bool) → Bool :=
  List.rec (fun k => k []) (fun a l ih k => ih fun rs =>
    force (packBy B (link L F M a) l) fun P =>
    force (List.rec 0 (fun r _ _ => Nat.add (Nat.mul B r.o) 1) rs) fun o =>
    force (List.rec 1 (fun r _ _ => Nat.mul B r.S) rs) fun S =>
    force (List.rec 0 (fun r _ _ => Nat.add r.o (Nat.shiftLeft r.O r.d)) rs) fun O =>
    force (List.rec 0 (fun r _ _ => Nat.add (Nat.add L 2) r.d) rs) fun d =>
    force (across B rs P) fun A => force (Nat.mul M O) fun top => force (Nat.mul F O) fun low =>
      k (⟨P, o, S, A, O, d, top, low⟩ :: rs))

theorem recs_spec (L : Nat) (l : List Item) (k : List Rec → Bool)
    (h : recs L (2^(L+2)) (2^L-1) (2^L) l k = true) :
    ∃ rs, AllFit L (link L (2^L-1) (2^L)) l rs ∧ k rs = true := by
  induction l generalizing k with
  | nil => exact ⟨[], rfl, h⟩
  | cons a l ih =>
    obtain ⟨rs, h1, h2⟩ := ih _ h
    simp only [force_eq] at h2
    refine ⟨_, ⟨_, rs, rfl, ⟨packBy_eq .., ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, h1⟩, h2⟩
    · cases l with
      | nil => cases h1; rfl
      | cons b l => obtain ⟨r, rs, rfl, hr, -⟩ := h1; change 2^(L+2) * r.o + 1 = _; rw [hr.2.1]; rfl
    · cases l with
      | nil => cases h1; rfl
      | cons b l =>
        obtain ⟨r, rs, rfl, hr, -⟩ := h1
        change 2^(L+2) * r.S = _
        rw [hr.2.2.1, List.length_cons, pow_succ]; ring
    · change across _ rs (packBy ..) = _
      rw [packBy_eq]
      exact across_eq L l rs h1 _ (fun a b => widen (link_lt L a b)) fun b => widen (link_lt L a b)
    · cases l with
      | nil => cases h1; rfl
      | cons b l =>
        obtain ⟨r, rs, rfl, hr, -⟩ := h1
        change r.o + Nat.shiftLeft r.O r.d = _
        rw [hr.shift, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, duos, List.map_append, pack_append, List.map_map,
          List.length_map]
        rfl
    · cases l with
      | nil => cases h1; exact (Nat.zero_mul _).symm
      | cons b l =>
        obtain ⟨r, rs, rfl, hr, -⟩ := h1
        change L + 2 + r.d = (l.length+1) * (L+2)
        rw [hr.2.2.2.2.2.1]; ring

/-- After the choice of the blocks before the last two, all pairs of last blocks are tested at once.
A field with a top bit and without labelings gives a carry-free sum with the top bit. -/
def lastTwo (B : Nat) : List Rec → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true) (fun r _ rest W X e => pick
    (pick (Nat.beq (Nat.mod W B) 0) true (Nat.beq (Nat.land (Nat.add (Nat.land
      (Nat.land (Nat.shiftRight X (Nat.add r.d e)) r.A) (Nat.mul (Nat.mod W B) r.O)) r.low) r.top) 0))
    (rest (Nat.div W B) X (Nat.add r.d e)) false)

def loop (B : Nat) (ih : List Rec → Nat → Nat → Bool) : List Rec → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true) (fun r rs rest W X e => pick
    (pick (Nat.beq (Nat.mod W B) 0) true (ih rs
      (Nat.land (Nat.land (Nat.div W B) r.P) (Nat.mul (Nat.mod W B) r.o))
      (Nat.land (Nat.land (Nat.shiftRight X (Nat.add r.d e)) r.A) (Nat.mul (Nat.mod W B) r.O))))
    (rest (Nat.div W B) X (Nat.add r.d e)) false)

/-- Choose `k+1` blocks and test all pairs of last blocks. -/
def select (B k : Nat) : List Rec → Nat → Nat → Bool :=
  Nat.rec (fun rs W X => force (tag X) fun X => lastTwo B rs W X 64)
    (fun _ ih rs W X => force (tag X) fun X => loop B ih rs W X 64) k

theorem drop_tag (X e : Nat) (h : 64 ≤ e) : tag X >>> e = X >>> (e-64) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.shiftRight_add]
  congr 1
  rw [Nat.shiftRight_eq_div_pow]
  exact bare_tag X

theorem test_fields (L : Nat) (l : List Nat) (hl : ∀ a ∈ l, a < 2^(L+1))
    (h : (pack (2^(L+2)) l + (2^L-1) * pack (2^(L+2)) (l.map fun _ => 1)) &&&
      2^L * pack (2^(L+2)) (l.map fun _ => 1) = 0) : ∀ a ∈ l, a ≠ 2^L := by
  have hs : 2^(L+2) = 2^L*4 := pow_add 2 L 2
  have hs1 : 2^(L+1) = 2^L*2 := pow_succ 2 L
  have hp : 0 < 2^L := Nat.two_pow_pos L
  induction l with
  | nil => simp
  | cons w W ih =>
    have hw := hl w List.mem_cons_self
    have hm : ∀ c, c * pack (2^(L+2)) ((w :: W).map fun _ => 1) =
        2^(L+2) * (c * pack (2^(L+2)) (W.map fun _ => 1)) + c := by
      intro c; change c * (2^(L+2) * pack (2^(L+2)) (W.map fun _ => 1) + 1) = _; ring
    rw [hm, hm, show pack (2^(L+2)) (w :: W) = 2^(L+2) * pack (2^(L+2)) W + w from rfl,
      show ∀ x y a b c : Nat, c*x + a + (c*y + b) = c*(x+y) + (a+b) from fun x y a b c => by ring,
      land_split _ _ _ _ _ (by omega) (by omega)] at h
    have h0 := Nat.add_eq_zero_iff.mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rintro rfl
      have h1 := congrArg (Nat.testBit · L) h0.2
      simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at h1
      rw [show 2^L + (2^L-1) = 2^(L+1)-1 by omega, Nat.testBit_two_pow_sub_one] at h1
      simp at h1
    · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        ((Nat.mul_eq_zero.mp h0.1).resolve_left (by omega)) a ha

theorem some_bit (L w : Nat) (hw : w < 2^(L+1)) (ht : w.testBit L = true) (hn : w ≠ 2^L) :
    ∃ p < L, w.testBit p = true := by
  by_contra hno
  push Not at hno
  apply hn
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_two_pow]
  rcases lt_trichotomy n L with h | rfl | h
  · rw [decide_eq_false (by omega)]; exact Bool.eq_false_iff.mpr (hno n h)
  · rw [ht]; simp
  · rw [decide_eq_false (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) h))

/-- The numbers after one more choice. -/
theorem next_state (L : Nat) (hN : ∀ a b, N a b < 2^(L+1)) (a : Item) (l : List Item) (r : Rec)
    (hr : Fits L N a l r) (w : Item → Nat) (hw : ∀ a, w a < 2^(L+1)) (W X : Nat)
    (hW : W = pack (2^(L+2)) ((a :: l).map w))
    (hX : X = pack (2^(L+2)) ((duos (a :: l)).map (field N w))) :
    Nat.mod W (2^(L+2)) = w a ∧ Nat.div W (2^(L+2)) = pack (2^(L+2)) (l.map w) ∧
    X >>> r.d = pack (2^(L+2)) ((duos l).map (field N w)) ∧
    Nat.land (Nat.land (pack (2^(L+2)) (l.map w)) r.P) (Nat.mul (w a) r.o) =
      pack (2^(L+2)) (l.map fun e => w e &&& N a e &&& w a) ∧
    Nat.land (Nat.land (pack (2^(L+2)) ((duos l).map (field N w))) r.A) (Nat.mul (w a) r.O) =
      pack (2^(L+2)) ((duos l).map (field N fun e => w e &&& N a e &&& w a)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr
  have hw' := fun a => widen (hw a)
  have hN' := fun a b => widen (hN a b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hW]
    change (2^(L+2) * pack (2^(L+2)) (l.map w) + w a) % 2^(L+2) = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hw' a)]
  · rw [hW]
    change (2^(L+2) * pack (2^(L+2)) (l.map w) + w a) / 2^(L+2) = _
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (hw' a), Nat.add_zero]
  · rw [hX, r6, Nat.shiftRight_eq_div_pow, Nat.mul_comm, pow_mul]
    have := pack_drop (2^(L+2)) ((l.map fun e => (a,e)).map (field N w))
      ((duos l).map (field N w)) (by
        intro b hb; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb; exact field_lt _ _ _ _ (hw' _))
    rw [List.length_map, List.length_map, ← List.map_append] at this
    exact this
  · rw [r1, r2]
    change pack _ (l.map w) &&& pack _ (l.map (N a)) &&& w a * pack _ (l.map fun _ => 1) = _
    rw [pack_mul, pack_land _ _ _ _ (fun b _ => hw' b) (fun b _ => hN' a b),
      pack_land _ _ _ _ (fun b _ => lt_of_le_of_lt Nat.and_le_left (hw' b)) fun _ _ => hw' a]
  · rw [r4, r5]
    change pack _ ((duos l).map (field N w)) &&& pack _ ((duos l).map (field N (N a))) &&&
      w a * pack _ ((duos l).map fun _ => 1) = _
    rw [pack_mul, pack_land _ _ _ _ (fun x _ => field_lt _ _ _ _ (hw' _))
      (fun x _ => field_lt _ _ _ _ (hN' a _)), pack_land _ _ _ _
        (fun x _ => lt_of_le_of_lt Nat.and_le_left (field_lt _ _ _ _ (hw' _))) fun _ _ => hw' a]
    congr 1
    refine List.map_congr_left fun x _ => Nat.eq_of_testBit_eq fun n => ?_
    simp only [field, Nat.testBit_and]
    cases (w x.1).testBit n <;> cases (w x.2).testBit n <;> cases (N a x.1).testBit n <;>
      cases (N a x.2).testBit n <;> cases (N x.1 x.2).testBit n <;>
        cases (w a).testBit n <;> rfl

/-- A labeling for the further blocks. -/
def Serves (L : Nat) (N : Item → Item → Nat) (w : Item → Nat) (m : List Item) : Prop :=
  ∃ p < L, (∀ a ∈ m, (w a).testBit p = true) ∧ m.Pairwise fun a b => (N a b).testBit p = true

theorem serves_cons (L : Nat) (w : Item → Nat) (a : Item) (m : List Item) (hm : m ≠ [])
    (h : Serves L N (fun e => w e &&& N a e &&& w a) m) : Serves L N w (a :: m) := by
  obtain ⟨p, hp, p1, p2⟩ := h
  have key : ∀ e ∈ m, (w e).testBit p = true ∧ (N a e).testBit p = true ∧
      (w a).testBit p = true := by
    intro e he
    have := p1 e he
    simp only [Nat.testBit_and, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨p, hp, ?_, List.pairwise_cons.mpr ⟨fun e he => (key e he).2.1, p2⟩⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · cases m with
    | nil => exact absurd rfl hm
    | cons b m' => exact (key b List.mem_cons_self).2.2
  · exact (key e he).1

/-- The common induction over the list for both kinds of loops. -/
theorem walk (L k : Nat) (hN : ∀ a b, N a b < 2^(L+1)) (w : Item → Nat) (hw : ∀ a, w a < 2^(L+1))
    (go : List Rec → Nat → Nat → Nat → Bool) (inner : Rec → List Rec → Nat → Nat → Bool)
    (hgo : ∀ r rs W X e, go (r :: rs) W X e = pick (pick (Nat.beq (Nat.mod W (2^(L+2))) 0) true
      (inner r rs W (Nat.shiftRight X (Nat.add r.d e))))
        (go rs (Nat.div W (2^(L+2))) X (Nat.add r.d e)) false)
    (hin : ∀ a l r rs W X', Fits L N a l r → AllFit L N l rs →
      W = pack (2^(L+2)) ((a :: l).map w) → X' = pack (2^(L+2)) ((duos l).map (field N w)) →
      inner r rs W X' = true → ∀ m : List Item, m.length = k → m.Sublist l →
        (∀ e ∈ m, (w e &&& N a e &&& w a).testBit L = true) →
        m.Pairwise (fun a b => (N a b).testBit L = true) →
          Serves L N (fun e => w e &&& N a e &&& w a) m)
    (hk : 0 < k) (l : List Item) (rs : List Rec) (hr : AllFit L N l rs) (W X e : Nat)
    (hW : W = pack (2^(L+2)) (l.map w)) (he : 64 ≤ e)
    (hX : X >>> e = pack (2^(L+2)) ((duos l).map (field N w)))
    (h : go rs W X e = true) (m : List Item) (hm : m.length = k+1) (hsub : m.Sublist l)
    (h1 : ∀ a ∈ m, (w a).testBit L = true)
    (h2 : m.Pairwise fun a b => (N a b).testBit L = true) : Serves L N w m := by
  induction l generalizing rs W e with
  | nil => cases hsub; cases hm
  | cons a l ihl =>
    obtain ⟨r, rs, rfl, hf, hr⟩ := hr
    obtain ⟨s1, s2, s3, -, -⟩ := next_state L hN a l r hf w hw W _ hW hX
    have s3 : X >>> (r.d + e) = pack (2^(L+2)) ((duos l).map (field N w)) := by
      rw [Nat.add_comm, Nat.shiftRight_add]; exact s3
    rw [hgo] at h
    cases hc : pick (Nat.beq (Nat.mod W (2^(L+2))) 0) true
        (inner r rs W (Nat.shiftRight X (Nat.add r.d e))) with
    | false => rw [hc] at h; cases h
    | true =>
    rw [hc] at h
    change go rs _ _ _ = true at h
    cases hsub with
    | cons _ hsub => exact ihl rs hr _ _ s2 (le_trans he (Nat.le_add_left ..)) s3 h hsub
    | @cons_cons m' _ _ hsub =>
    rw [pick_eq, s1] at hc
    by_cases h0 : Nat.beq (w a) 0 = true
    · have := h1 a List.mem_cons_self
      rw [(beq_iff _ _).mp h0] at this
      simp at this
    · have h3 := (if_neg h0).symm.trans hc
      rw [List.pairwise_cons] at h2
      have hm' : m'.length = k := by simpa using hm
      refine serves_cons L w a m' (by rintro rfl; simp at hm'; omega) ?_
      refine hin a l r rs W _ hf hr hW s3 h3 m' hm' hsub (fun e he => ?_) h2.2
      simp only [Nat.testBit_and, h1 e (List.mem_cons_of_mem _ he), h2.1 e he,
        h1 a List.mem_cons_self, Bool.and_self]

theorem select_spec (L k : Nat) (hN : ∀ a b, N a b < 2^(L+1)) (l : List Item) (rs : List Rec)
    (hr : AllFit L N l rs) (w : Item → Nat) (hw : ∀ a, w a < 2^(L+1)) (W X : Nat)
    (hW : W = pack (2^(L+2)) (l.map w))
    (hX : X = pack (2^(L+2)) ((duos l).map (field N w)))
    (h : select (2^(L+2)) k rs W X = true) (m : List Item) (hm : m.length = k+3)
    (hsub : m.Sublist l) (h1 : ∀ a ∈ m, (w a).testBit L = true)
    (h2 : m.Pairwise fun a b => (N a b).testBit L = true) : Serves L N w m := by
  have hX' : tag X >>> 64 = pack (2^(L+2)) ((duos l).map (field N w)) := by
    rw [drop_tag X 64 le_rfl]; exact hX
  have hlt : ∀ w' : Item → Nat, (∀ a, w' a < 2^(L+1)) → ∀ (a : Item) e, w' e &&& N a e &&& w' a < 2^(L+1) :=
    fun w' hw' a e => lt_of_le_of_lt Nat.and_le_right (hw' a)
  induction k generalizing l rs w W X m with
  | zero =>
    change force (tag X) (fun X => lastTwo (2^(L+2)) rs W X 64) = true at h
    rw [force_eq] at h
    refine walk L 2 hN w hw (lastTwo (2^(L+2))) (fun r rs W X' => Nat.beq (Nat.land (Nat.add (Nat.land
      (Nat.land X' r.A) (Nat.mul (Nat.mod W (2^(L+2))) r.O)) r.low) r.top) 0)
        (fun _ _ _ _ _ => rfl) ?_ (by decide) l rs hr W _ 64 hW le_rfl hX' h m hm hsub h1 h2
    intro a l r rs W X' hf _ hW hX hc m hm hsub h1 h2
    obtain ⟨s1, -, -, -, s5⟩ := next_state L hN a l r hf w hw W _ hW rfl
    obtain ⟨-, -, -, -, r5, -, r7, r8⟩ := hf
    rw [s1, hX, s5, r7, r8, r5, beq_iff] at hc
    obtain ⟨d, e, rfl⟩ := List.length_eq_two.mp hm
    set w' : Item → Nat := fun e => w e &&& N a e &&& w a with hw'
    have hb : ∀ x, field N w' x < 2^(L+1) := fun x => field_lt _ _ _ _ (hlt w hw a _)
    have h3 := test_fields L ((duos l).map (field N w')) (by
      intro a ha; obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact hb x)
        (by rw [List.map_map]; exact hc) _
          (List.mem_map_of_mem (f := field N w') (mem_duos l d e hsub))
    have hde := List.rel_of_pairwise_cons h2 (List.mem_cons_self (a := e) (l := []))
    obtain ⟨p, hp, hq⟩ := some_bit L _ (hb _) (by
      rw [field, Nat.testBit_and, Nat.testBit_and, h1 d (by simp), h1 e (by simp), hde]; rfl) h3
    rw [field, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hq
    refine ⟨p, hp, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hq.1.1
      · exact hq.1.2
    · simpa using hq.2
  | succ k ih =>
    change force (tag X) (fun X => loop (2^(L+2)) (select (2^(L+2)) k) rs W X 64) = true at h
    rw [force_eq] at h
    refine walk L (k+3) hN w hw (loop (2^(L+2)) (select (2^(L+2)) k)) (fun r rs W X' =>
      select (2^(L+2)) k rs (Nat.land (Nat.land (Nat.div W (2^(L+2))) r.P)
        (Nat.mul (Nat.mod W (2^(L+2))) r.o)) (Nat.land (Nat.land X' r.A)
          (Nat.mul (Nat.mod W (2^(L+2))) r.O)))
        (fun _ _ _ _ _ => rfl) ?_ (by omega) l rs hr W _ 64 hW le_rfl hX' h m hm hsub h1 h2
    intro a l r rs W X' hf hr hW hX hc m hm hsub h1 h2
    obtain ⟨s1, s2, -, s4, s5⟩ := next_state L hN a l r hf w hw W _ hW rfl
    rw [s1, s2, hX, s4, s5] at hc
    exact ih l rs hr _ (hlt w hw a) _ _ rfl rfl hc m hm hsub h1 h2
      (by rw [drop_tag _ 64 le_rfl]; rfl)

/-- As `loop`, but only the first `c` blocks may be the first choice. -/
def some_first (B : Nat) (ih : List Rec → Nat → Nat → Bool) :
    List Rec → Nat → Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ _ => true) (fun r rs rest c W X e => pick (Nat.beq c 0) true (pick
    (ih rs
      (Nat.land (Nat.land (Nat.div W B) r.P) (Nat.mul (Nat.mod W B) r.o))
      (Nat.land (Nat.land (Nat.shiftRight X (Nat.add r.d e)) r.A) (Nat.mul (Nat.mod W B) r.O)))
    (rest (Nat.pred c) (Nat.div W B) X (Nat.add r.d e)) false))

theorem first_spec (L k : Nat) (hN : ∀ a b, N a b < 2^(L+1)) (w : Item → Nat)
    (hw : ∀ a, w a < 2^(L+1)) (S : List Item) (a : Item) (l : List Item) (rs : List Rec)
    (hr : AllFit L N (S ++ a :: l) rs) (c W X e : Nat) (hc : S.length < c)
    (hW : W = pack (2^(L+2)) ((S ++ a :: l).map w))
    (hX : X >>> e = pack (2^(L+2)) ((duos (S ++ a :: l)).map (field N w)))
    (h : some_first (2^(L+2)) (select (2^(L+2)) k) rs c W X e = true) (m : List Item)
    (hm : m.length = k+3) (hsub : m.Sublist l) (h1 : ∀ b ∈ a :: m, (w b).testBit L = true)
    (h2 : (a :: m).Pairwise fun a b => (N a b).testBit L = true) : Serves L N w (a :: m) := by
  induction S generalizing rs c W e with
  | nil =>
    obtain ⟨r, rs, rfl, hf, hr⟩ := hr
    obtain ⟨s1, s2, s3, s4, s5⟩ := next_state L hN a l r hf w hw W _ hW hX
    rw [← Nat.shiftRight_add, Nat.add_comm] at s3
    change pick (Nat.beq c 0) true (pick (select (2^(L+2)) k rs
      (Nat.land (Nat.land (Nat.div W (2^(L+2))) r.P) (Nat.mul (Nat.mod W (2^(L+2))) r.o))
      (Nat.land (Nat.land (X >>> (r.d + e)) r.A) (Nat.mul (Nat.mod W (2^(L+2))) r.O))) _ false)
        = true at h
    rw [pick_eq, if_neg (fun h => by have := (beq_iff _ _).mp h; omega), pick_eq] at h
    split_ifs at h with h0
    rw [s1, s2, s3, s4, s5] at h0
    rw [List.pairwise_cons] at h2
    refine serves_cons L w a m (by rintro rfl; simp at hm) ?_
    refine select_spec L k hN l rs hr _ (fun e => lt_of_le_of_lt Nat.and_le_right (hw a)) _ _
      rfl rfl h0 m hm hsub (fun e he => ?_) h2.2
    simp only [Nat.testBit_and, h1 e (List.mem_cons_of_mem _ he), h2.1 e he,
      h1 a List.mem_cons_self, Bool.and_self]
  | cons b S ih =>
    obtain ⟨r, rs, rfl, hf, hr⟩ := hr
    obtain ⟨s1, s2, s3, -, -⟩ := next_state L hN b (S ++ a :: l) r hf w hw W _ hW hX
    rw [← Nat.shiftRight_add, Nat.add_comm] at s3
    rw [List.length_cons] at hc
    change pick (Nat.beq c 0) true (pick _ (some_first (2^(L+2)) (select (2^(L+2)) k) rs
      (Nat.pred c) (Nat.div W (2^(L+2))) X (r.d + e)) false) = true at h
    rw [pick_eq, if_neg (fun h => by have := (beq_iff _ _).mp h; omega), pick_eq] at h
    split_ifs at h with h0
    exact ih rs hr _ _ _ (by rw [Nat.pred_eq_sub_one]; omega) s2 s3 h

def forcePairs {β : Type} (l : List (Nat × Nat)) : (List (Nat × Nat) → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force a.1 fun x => force a.2 fun y =>
    ih fun as' => k ((x,y) :: as')) l

theorem forcePairs_eq {β : Type} (l : List (Nat × Nat)) (k : List (Nat × Nat) → β) :
    forcePairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    change force a.1 (fun x => force a.2 fun y => forcePairs as fun as' => k ((x,y) :: as')) = _
    rw [force_eq, force_eq, ih]

def finish (k c L F M : Nat) (items : List Item) : Bool :=
  force (2^(L+2)) fun B => recs L B F M items fun rs => force (packBy B (self L F M) items) fun Z =>
    force (tag (across B rs Z)) fun X => some_first B (select B k) rs c Z X 64

theorem finish_spec (k c L : Nat) (items : List Item)
    (h : finish k c L (2^L-1) (2^L) items = true) (S : List Item) (a : Item) (l : List Item)
    (hi : items = S ++ a :: l) (hS : S.length < c)
    (m : List Item) (hm : m.length = k+3) (hsub : m.Sublist l)
    (hc : (a :: m).Pairwise fun a b => compat a.1 b.1 = true) :
    ∃ p < L, (∀ b ∈ a :: m, At L b.2 4 p) ∧
      (a :: m).Pairwise fun a b => ∃ i < 5, ¬ (At L a.2 i p ↔ At L b.2 i p) := by
  subst hi
  rw [finish, force_eq] at h
  obtain ⟨rs, h1, h⟩ := recs_spec L _ _ h
  rw [force_eq, force_eq, packBy_eq, across_eq L _ rs h1 _ (fun a b => widen (link_lt L a b))
    fun a => widen (self_lt L a)] at h
  obtain ⟨p, hp, h2, h3⟩ := first_spec L k (link_lt L) _ (self_lt L) S a l rs h1 c _ _ 64 hS rfl
    (by rw [drop_tag _ 64 le_rfl]; rfl) h m hm hsub (fun a _ => self_top L a)
      (hc.imp fun {a b} h => link_top L a b h)
  exact ⟨p, hp, fun a ha => self_bit L p a hp (h2 a ha), h3.imp fun {a b} h => link_bit L p a b hp h⟩

/-- A labeling with a color for every block of `G`. A pair of points gets the sum of its labels. -/
def Painted (G : List Nat) : Prop := ∃ (q : Nat → Nat) (cs : List (Nat × Nat)),
  (∀ x < 13, q x < 13) ∧ (∀ x < 13, ∀ y < 13, q x = q y → x = y) ∧ cs.map Prod.fst = G ∧
  (∀ r ∈ cs, r.2 < 13 ∧ ∀ i ∈ points r.1, ∃ j < 13, (near i G).testBit j = true ∧
    (q i + q j) % 13 = r.2) ∧
  cs.Pairwise fun r s => ∀ i ∈ points r.1, i ∈ points s.1 → r.2 ≠ s.2

def digit (L F : Nat) (Xs : List Nat) (x : Nat) : Nat := Nat.lor (Nat.shiftLeft F (Nat.mul 4 L)) (nth Xs x)

def wide (k c : Nat) (base hs : List Nat) (L : Nat) (Xs : List Nat) : Bool :=
  force (Nat.sub (2^L) 1) fun F => force (2^L) fun M => force (Nat.sub (2^(Nat.mul 13 L)) 1) fun W =>
  force (comb L 5) fun w => forcePairs (marksOf L F) fun cs =>
  forceList (thirteen.map fun x => hot L F (digit L F Xs x) cs) fun Hs =>
  pick (Nat.beq (anyOf (nth Hs) thirteen) W)
    (forceLists (thirteen.map fun x => turns L (nth Hs x)) fun Rs =>
    forceLists (thirteen.map fun x => tabs L F (nth Hs x)) fun Ts =>
    forceLists (thirteen.map fun x => thirteen.map fun y => dots (getRow Rs x) (getRow Ts y)) fun P =>
    forceList (thirteen.map fun x => anyOf (nth (getRow P x)) (points (near x base))) fun R =>
    greedy L F w W cs R base (thirteen.map fun _ => 0) fun U =>
    forcePairs (hs.map fun h => (h, code L F w (rooms W P R U (points h)) cs 0)) fun items =>
      finish k c L F M items) false

theorem near_mono (i j : Nat) (l m : List Nat) (hs : ∀ b ∈ l, b ∈ m)
    (h : (near i l).testBit j = true) : (near i m).testBit j = true := by
  obtain ⟨b, hb, h1⟩ := (near_bit i j l).mp h
  exact (near_bit i j m).mpr ⟨b, hs b hb, h1⟩

theorem wide_spec (k c : Nat) (base hs : List Nat) (L : Nat) (Xs : List Nat)
    (h : wide k c base hs L Xs = true) (S : List Nat) (a : Nat) (T : List Nat)
    (hhs : hs = S ++ a :: T) (hS : S.length < c) (l' : List Nat) (hl : l'.length = k+3)
    (hsub : l'.Sublist T) (hc : (a :: l').Pairwise fun a b => compat a b = true) :
    Painted (base ++ a :: l') := by
  rw [wide, force_eq, force_eq, force_eq, force_eq, forcePairs_eq, forceList_eq, pick_eq] at h
  change (if _ then _ else false) = true at h
  split_ifs at h with hall
  rw [forceLists_eq, forceLists_eq, forceLists_eq, forceList_eq] at h
  obtain ⟨U, hU, hg⟩ := greedy_spec _ _ _ _ _ _ h
  rw [forcePairs_eq] at hU
  obtain ⟨l, hla⟩ : ∃ l, l = a :: l' := ⟨_, rfl⟩
  rw [← hla] at hc ⊢
  set H := fun x => hot L (2^L-1) (digit L (2^L-1) Xs x) (marksOf L (2^L-1)) with hH
  set P := thirteen.map fun x => thirteen.map fun y =>
    dots (getRow (thirteen.map fun x => turns L (nth (thirteen.map H) x)) x)
      (getRow (thirteen.map fun x => tabs L (2^L-1) (nth (thirteen.map H) x)) y) with hP
  set f := fun h => code L (2^L-1) (comb L 5) (rooms (Nat.sub (2^(Nat.mul 13 L)) 1) P
    (thirteen.map fun x => anyOf (nth (getRow P x)) (points (near x base))) U (points h))
      (marksOf L (2^L-1)) 0 with hff
  obtain ⟨p, hp, k1, k2⟩ := finish_spec k c L _ hU (S.map fun h => (h, f h)) (a, f a)
    (T.map fun h => (h, f h)) (by rw [hhs, List.map_append]; rfl) (by rw [List.length_map]; exact hS)
    (l'.map fun h => (h, f h)) (by rw [List.length_map, hl]) (hsub.map _)
    (by
      have : ((a :: l').map fun h => (h, f h)).Pairwise fun a b => compat a.1 b.1 = true := by
        rw [List.pairwise_map, ← hla]; exact hc
      exact this)
  have k1 : ∀ b ∈ l.map fun h => (h, f h), At L b.2 4 p := by rw [hla]; exact k1
  have k2 : (l.map fun h => (h, f h)).Pairwise
      fun a b => ∃ i < 5, ¬ (At L a.2 i p ↔ At L b.2 i p) := by rw [hla]; exact k2
  obtain ⟨rs, r1, -, r2, r3⟩ := hg p hp
  -- the labeling
  have hcol : ∀ x c, At L (H x) c p → c < 13 := fun x c hx => ((hot_bit _ _ _ _ hp).mp hx).1
  obtain ⟨q, q1, q2⟩ := labeling (fun x c => At L (H x) c p) (by
    intro c hc
    have hb := congrArg (Nat.testBit · (c*L+p)) ((beq_iff _ _).mp hall)
    change (anyOf _ _).testBit _ = (2^(13*L)-1).testBit _ at hb
    have hlt : c*L+p < 13*L := by
      have : (c+1)*L ≤ 13*L := Nat.mul_le_mul_right L hc
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hlt, anyOf_bit] at hb
    obtain ⟨x, hx, hb⟩ := hb
    have hx := (mem_thirteen x).mp hx
    rw [nth_map _ x hx] at hb
    exact ⟨x, hx, hb⟩) (fun x c d h1 h2 => hot_unique L _ c d p hp h1 h2)
  have hsum : ∀ x < 13, ∀ y < 13, ∀ c < 13, At L (nth (getRow P x) y) c p → (q x + q y) % 13 = c := by
    intro x hx y hy c hc h
    rw [hP, getRow_map _ x hx, nth_map _ y hy, getRow_map _ x hx, getRow_map _ y hy,
      nth_map _ x hx, nth_map _ y hy] at h
    obtain ⟨a, b, h1, h2, h3⟩ := dots_sum L _ _ c p hp hc (hcol x) h
    rw [hot_unique L _ _ _ p hp (q1 x hx).2 h1, hot_unique L _ _ _ p hp (q1 y hy).2 h2]
    exact h3
  have hR : ∀ i < 13, ∀ c < 13, At L (nth (thirteen.map fun x => anyOf (nth (getRow P x))
      (points (near x base))) i) c p → ∃ j < 13, (near i (base ++ l)).testBit j = true ∧
        (q i + q j) % 13 = c := by
    intro i hi c hc h
    rw [nth_map _ i hi] at h
    obtain ⟨j, hj, h⟩ := (anyOf_bit _ _ _).mp h
    obtain ⟨hj, hj2⟩ := (mem_points _ _).mp hj
    exact ⟨j, hj, near_mono i j base _ (fun b hb => List.mem_append_left _ hb) hj2,
      hsum i hi j hj c hc h⟩
  -- colors of the further blocks
  have hex : ∀ h ∈ l, ∃ c < 13, (∀ i ∈ points h, (∃ j < 13, (near i (base ++ l)).testBit j = true ∧
      (q i + q j) % 13 = c) ∧ ¬ At L (nth U i) c p) ∧
        ∀ i < 5, (At L (f h) i p ↔ (c+16).testBit i = true) := by
    intro h hh
    obtain ⟨c, hc, c1, -, c2⟩ := codes_of L _ (f h) p hp
      (code_spec L _ p hp _ (fun _ h => h) 0 (codes_zero ..))
        (k1 _ (List.mem_map_of_mem (f := fun h => (h, f h)) hh))
    refine ⟨c, hc, fun i hi => ?_, c2⟩
    obtain ⟨g1, g2⟩ := rooms_bit _ _ _ _ _ _ c1 i hi
    have hi13 := ((mem_points _ _).mp hi).1
    refine ⟨?_, g2⟩
    rcases g1 with g1 | ⟨j, hj, g1⟩
    · exact hR i hi13 c hc g1
    · obtain ⟨hj1, hj2⟩ := (mem_points _ _).mp hj
      exact ⟨j, hj1, (near_bit _ _ _).mpr ⟨h, List.mem_append_right _ hh,
        ((mem_points _ _).mp hi).2, hj2⟩, hsum i hi13 j hj1 c hc g1⟩
  choose! col g1 g2 g3 using hex
  refine ⟨q, rs ++ l.map fun h => (h, col h), fun x hx => (q1 x hx).1, q2, ?_, ?_, ?_⟩
  · rw [List.map_append, r1, List.map_map]
    exact congrArg (base ++ ·) (List.map_id l)
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2⟩ := r2 r hr
      exact ⟨h1, fun i hi => hR i ((mem_points _ _).mp hi).1 _ h1 (h2 i hi).1⟩
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
      exact ⟨g1 h hh, fun i hi => (g2 h hh i hi).1⟩
  · refine List.pairwise_append.mpr ⟨r3, ?_, ?_⟩
    · rw [List.pairwise_map] at k2 ⊢
      refine k2.imp_of_mem fun {a b} ha hb hab i _ _ heq => ?_
      obtain ⟨i, hi, hne⟩ := hab
      apply hne
      change At L (f a) i p ↔ At L (f b) i p
      rw [g3 a ha i hi, g3 b hb i hi]
      change _ = col b at heq
      rw [← heq]
    · intro r hr s hs i hi his heq
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hs
      exact (g2 h hh i his).2 ((show r.2 = col h from heq) ▸ ((r2 r hr).2 i hi).2.1)
/- ### Normal form of the blocks -/

/-- The four-point block `{3,6,9,12}`. -/
def quad : Nat := 4680

def glow (l : List Nat) : Nat := List.rec 0 (fun a _ ih => Nat.add (Nat.pow 2 a) ih) l

/-- `glow` after relabeling the points by `q`. -/
def shine (q : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.pow 2 (image q (points a))) ih) l

/-- `t` three-point blocks in decreasing order, pairwise with at most one common point, also with
`quad`, at most four blocks at a point, and largest among all relabelings which keep `quad`. -/
structure Shape (t : Nat) (l : List Nat) : Prop where
  len : l.length = t
  desc : l.Pairwise (· > ·)
  block : ∀ m ∈ l, m < 8192 ∧ (points m).length = 3 ∧ compat quad m = true
  linear : l.Pairwise fun a b => compat a b = true
  degree : ∀ i < 13, ((quad :: l).filter (·.testBit i)).length ≤ 4
  best : ∀ q, isPerm q = true → image q (points quad) = quad → shine q l ≤ glow l

theorem glow_eq (l : List Nat) : glow l = (l.map fun a => 2^a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem shine_eq (q : Nat) (l : List Nat) :
    shine q l = (l.map fun a => 2^(image q (points a))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem lt_of_bit (m i : Nat) (hm : m < 8192) (h : m.testBit i = true) : i < 13 := by
  by_contra hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by exact hm : m < 2^13)
    (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))] at h
  cases h

theorem points_nodup (m : Nat) : (points m).Nodup := by
  rw [points, pointsFrom_eq]; exact List.Nodup.filter _ (by decide)

theorem compat_of (a b : Nat) (h : ∀ i j, a.testBit i = true → b.testBit i = true →
    a.testBit j = true → b.testBit j = true → i = j) : compat a b = true := by
  rw [compat, force_eq, beq_iff]
  change (a &&& b) &&& ((a &&& b) - 1) = 0
  rcases Nat.eq_zero_or_pos (a &&& b) with h0 | h0
  · rw [h0]; rfl
  · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.pos_iff_ne_zero.mp h0)
    have he : a &&& b = 2^i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow, Bool.eq_iff_iff, decide_eq_true_eq]
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      constructor
      · intro hj
        rw [Nat.testBit_and, Bool.and_eq_true] at hj
        exact h i j hi.1 hi.2 hj.1 hj.2
      · rintro rfl; rw [Nat.testBit_and, hi.1, hi.2]; rfl
    rw [he]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj]


/- ### First blocks of a list in normal form -/

/-- All three-point blocks with at most one point of `quad`, in decreasing order. -/
def pool : List Nat := [7168,6400,6272,6176,6160,6148,6146,6145,5376,5248,5152,5136,5124,5122,5121,4480,4384,4368,4356,4354,4353,4256,4240,4228,4226,4225,4144,4132,4130,4129,4116,4114,4113,4102,4101,4099,3584,3328,3200,3136,3104,3088,3080,3076,3074,3073,2816,2688,2592,2576,2564,2562,2561,2432,2368,2336,2320,2312,2308,2306,2305,2240,2208,2192,2184,2180,2178,2177,2144,2128,2116,2114,2113,2096,2088,2084,2082,2081,2072,2068,2066,2065,2060,2058,2057,2054,2053,2051,1792,1664,1568,1552,1540,1538,1537,1408,1344,1312,1296,1288,1284,1282,1281,1216,1184,1168,1160,1156,1154,1153,1120,1104,1092,1090,1089,1072,1064,1060,1058,1057,1048,1044,1042,1041,1036,1034,1033,1030,1029,1027,896,800,784,772,770,769,672,656,644,642,641,560,548,546,545,532,530,529,518,517,515,448,416,400,392,388,386,385,352,336,324,322,321,304,296,292,290,289,280,276,274,273,268,266,265,262,261,259,224,208,196,194,193,176,168,164,162,161,152,148,146,145,140,138,137,134,133,131,112,100,98,97,84,82,81,70,69,67,56,52,50,49,44,42,41,38,37,35,28,26,25,22,21,19,14,13,11,7]

theorem mem_pool : ∀ m, m < 8192 → (points m).length = 3 → compat quad m = true → m ∈ pool := by
  have h : every (fun m => pick (Nat.beq (points m).length 3) (pick (compat quad m)
    (pool.any (Nat.beq m)) true) true) (List.range 8192) = true := by decide +kernel
  intro m hm h3 hc
  rw [every_eq, List.all_eq_true] at h
  have h := h m (List.mem_range.mpr hm)
  rw [pick_eq, pick_eq, if_pos ((beq_iff _ _).mpr h3), if_pos hc, List.any_eq_true] at h
  obtain ⟨a, ha, hma⟩ := h
  rw [(beq_iff _ _).mp hma]; exact ha

def some' (f : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun a _ ih => pick (f a) true ih) l

theorem some_iff (f : Nat → Bool) (l : List Nat) : some' f l = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [some']
  | cons a l ih =>
    change pick (f a) true (some' f l) = true ↔ _
    rw [pick_eq]
    by_cases h : f a = true
    · simp [h]
    · rw [if_neg h, ih]; simp [h]

def crowd (i : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => pick (bit a i) (Nat.succ ih) ih) l

theorem crowd_eq (i : Nat) (l : List Nat) : crowd i l = (l.filter (·.testBit i)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (bit a i) (Nat.succ (crowd i l)) (crowd i l) = _
    rw [pick_eq, bit_eq, ih, List.filter_cons]
    split_ifs <;> rfl

/-- `m` may follow the blocks of `P`. -/
def follows (P : List Nat) (m : Nat) : Bool :=
  pick (every (fun a => pick (Nat.blt m a) (compat a m) false) P)
    (every (fun i => Nat.blt (crowd i (quad :: P)) 4) (points m)) false

/-- A relabeling which keeps `quad`. -/
def valid (q : Nat) : Bool := pick (isPerm q) (Nat.beq (image q (points quad)) quad) false

def kills (P : List Nat) (bound m q : Nat) : Bool :=
  Nat.ble bound (Nat.add (shine q P) (Nat.pow 2 (image q (points m))))

/-- Every next block after `P` is listed or excluded by a relabeling of `W`. -/
def node (n : List Nat × List Nat × List Nat) : Bool :=
  pick (Nat.blt n.1.length 8) (pick (every valid n.2.1) (every (fun m => pick (follows n.1 m)
    (pick (some' (Nat.beq m) n.2.2) true
      (some' (kills n.1 (Nat.add (glow n.1) (Nat.pow 2 (Nat.succ m))) m) n.2.1)) true) pool)
        false) false

theorem glow_append (P r : List Nat) : glow (P ++ r) = glow P + glow r := by
  rw [glow_eq, glow_eq, glow_eq, List.map_append, List.sum_append]

theorem shine_append (q : Nat) (P r : List Nat) : shine q (P ++ r) = shine q P + shine q r := by
  rw [shine_eq, shine_eq, shine_eq, List.map_append, List.sum_append]

theorem glow_lt (b : Nat) (l : List Nat) (hl : l.Pairwise (· > ·)) (h : ∀ a ∈ l, a < b) :
    glow l < 2^b := by
  induction l generalizing b with
  | nil => exact Nat.two_pow_pos b
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have h1 := ih a hl.2 hl.1
    have h2 : 2^(a+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) (h a List.mem_cons_self)
    change 2^a + glow l < 2^b
    rw [pow_succ] at h2; omega

theorem shine_ge (q m : Nat) (l : List Nat) (h : m ∈ l) : 2^(image q (points m)) ≤ shine q l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    change _ ≤ 2^(image q (points a)) + shine q l
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem valid_spec (q : Nat) (h : valid q = true) :
    isPerm q = true ∧ image q (points quad) = quad := by
  rw [valid, pick_eq] at h
  split_ifs at h with h1
  exact ⟨h1, (beq_iff _ _).mp h⟩

theorem Shape.follows {t : Nat} {P r : List Nat} (hS : Shape t (P ++ r)) {m : Nat} (hm : m ∈ r) :
    follows P m = true := by
  have hd := List.pairwise_append.mp hS.desc
  have hc := List.pairwise_append.mp hS.linear
  rw [StarPairSearch.follows, pick_eq, if_pos]
  · rw [every_eq, List.all_eq_true]
    intro i hi
    obtain ⟨hi, hb⟩ := (mem_points m i).mp hi
    have h4 := hS.degree i hi
    rw [← List.cons_append, List.filter_append, List.length_append] at h4
    have : 0 < (r.filter (·.testBit i)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, hb⟩)
    exact Nat.blt_eq.mpr (by rw [crowd_eq]; omega)
  · rw [every_eq, List.all_eq_true]
    intro a ha
    rw [pick_eq, if_pos (Nat.blt_eq.mpr (hd.2.2 a ha m hm))]
    exact hc.2.2 a ha m hm

theorem Shape.mem_pool {t : Nat} {l : List Nat} (hS : Shape t l) {m : Nat} (hm : m ∈ l) :
    m ∈ pool := by
  obtain ⟨h1, h2, h3⟩ := hS.block m hm
  exact StarPairSearch.mem_pool m h1 h2 h3

/-- No relabeling makes the list larger. -/
theorem Shape.not_kills {t : Nat} {P r : List Nat} (hS : Shape t (P ++ r)) {m b q : Nat}
    (hm : m ∈ r) (hr : ∀ a ∈ r, a < b) (hq : valid q = true) :
    kills P (Nat.add (glow P) (Nat.pow 2 b)) m q = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h : glow P + 2^b ≤ shine q P + 2^(image q (points m)) := Nat.ble_eq.mp h
  obtain ⟨h1, h2⟩ := valid_spec q hq
  have h3 := hS.best q h1 h2
  rw [shine_append, glow_append] at h3
  have h4 := shine_ge q m r hm
  have h5 := glow_lt b r (List.pairwise_append.mp hS.desc).2.1 hr
  omega

theorem node_spec {t : Nat} (ht : 8 ≤ t) {l : List Nat} (hS : Shape t l)
    (n : List Nat × List Nat × List Nat) (h : node n = true) (hP : n.1 <+: l) :
    ∃ m ∈ n.2.2, n.1 ++ [m] <+: l := by
  obtain ⟨P, W, ms⟩ := n
  obtain ⟨r, rfl⟩ := hP
  rw [node, pick_eq] at h
  split_ifs at h with h0
  have h0 := Nat.blt_eq.mp h0
  rw [pick_eq] at h
  split_ifs at h with hW
  rw [every_eq, List.all_eq_true] at h hW
  cases r with
  | nil =>
    have := hS.len
    rw [List.append_nil] at this
    change P.length = t at this
    change P.length < 8 at h0
    omega
  | cons m r =>
    have hm : m ∈ m :: r := List.mem_cons_self
    have h := h m (hS.mem_pool (List.mem_append_right P hm))
    rw [pick_eq, if_pos (hS.follows hm), pick_eq] at h
    split_ifs at h with h1
    · obtain ⟨a, ha, hma⟩ := (some_iff _ _).mp h1
      rw [← (beq_iff _ _).mp hma] at ha
      exact ⟨m, ha, r, by simp⟩
    · obtain ⟨q, hq, hk⟩ := (some_iff _ _).mp h
      have hd := (List.pairwise_cons.mp (List.pairwise_append.mp hS.desc).2.1).1
      rw [hS.not_kills hm (fun a ha => ?_) (hW q hq)] at hk
      · cases hk
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hd a ha)

/-- One more block. -/
def nextKeys (data : List (List Nat × List Nat × List Nat)) : List (List Nat) :=
  data.flatMap fun n => n.2.2.map fun m => n.1 ++ [m]

theorem level {t : Nat} (ht : 8 ≤ t) {l : List Nat} (hS : Shape t l)
    (data : List (List Nat × List Nat × List Nat)) (h : data.all node = true)
    (hP : ∃ P ∈ data.map Prod.fst, P <+: l) : ∃ P ∈ nextKeys data, P <+: l := by
  obtain ⟨P, hP, hPl⟩ := hP
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hP
  obtain ⟨m, hm, h1⟩ := node_spec ht hS n (List.all_eq_true.mp h n hn) hPl
  exact ⟨_, List.mem_flatMap.mpr ⟨n, hn, List.mem_map.mpr ⟨m, hm, rfl⟩⟩, h1⟩

/- ### Labelings from their inversion tables -/

/-- For all labelings at once: the label of the next point is the unused label with number `r`.
`S` lists the labels, each with the set of the labelings which have not used it. -/
def scan (F : Nat) (S : List (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → (Nat → List (Nat × Nat) → Bool) → Bool :=
  List.rec (fun _ _ _ _ _ acc k => k acc []) (fun s _ ih r0 r1 r2 r3 n acc k =>
    force (Nat.land s.2 n) fun u =>
    force (Nat.land u (Nat.xor F (Nat.lor (Nat.lor r0 r1) (Nat.lor r2 r3)))) fun sel =>
    force (Nat.xor r0 u) fun r0 => force (Nat.land u r0) fun u =>
    force (Nat.xor r1 u) fun r1 => force (Nat.land u r1) fun u =>
    force (Nat.xor r2 u) fun r2 => force (Nat.land u r2) fun u =>
    ih r0 r1 r2 (Nat.xor r3 u) (Nat.xor n sel) (Nat.add acc (Nat.mul sel s.1))
      fun acc S => k acc ((s.1, Nat.xor s.2 sel) :: S)) S

def plane (L F D b i : Nat) : Nat :=
  pick (Nat.blt i b) (Nat.land (Nat.shiftRight D (Nat.mul i L)) F) 0

def decode (L F : Nat) (bs : List Nat) :
    Nat → List (Nat × Nat) → (List Nat → Bool) → Bool :=
  List.rec (fun _ _ k => k []) (fun b _ ih D S k =>
    scan F S (plane L F D b 0) (plane L F D b 1) (plane L F D b 2) (plane L F D b 3) F 0
      fun X S => ih (Nat.shiftRight D (Nat.mul b L)) S fun Xs => k (X :: Xs)) bs

theorem scan_some (F : Nat) (S : List (Nat × Nat)) (r0 r1 r2 r3 n acc : Nat)
    (k : Nat → List (Nat × Nat) → Bool) (h : scan F S r0 r1 r2 r3 n acc k = true) :
    ∃ X S', k X S' = true := by
  induction S generalizing r0 r1 r2 r3 n acc k with
  | nil => exact ⟨_, _, h⟩
  | cons s S ih => obtain ⟨X, S', h⟩ := ih _ _ _ _ _ _ _ h; exact ⟨_, _, h⟩

theorem decode_some (L F : Nat) (bs : List Nat) (D : Nat) (S : List (Nat × Nat))
    (k : List Nat → Bool) (h : decode L F bs D S k = true) : ∃ Xs, k Xs = true := by
  induction bs generalizing D S k with
  | nil => exact ⟨_, h⟩
  | cons b bs ih =>
    obtain ⟨X, S', h⟩ := scan_some _ _ _ _ _ _ _ _ _ h
    obtain ⟨Xs, h⟩ := ih _ _ _ h
    exact ⟨_, h⟩

/-- The labels `2,…,12`, written in four planes. -/
def spread (L F : Nat) : List (Nat × Nat) :=
  [2,3,4,5,6,7,8,9,10,11,12].map fun v => (Nat.add (Nat.mod v 2) (Nat.add
    (Nat.shiftLeft (Nat.mod (Nat.div v 2) 2) L) (Nat.add
      (Nat.shiftLeft (Nat.mod (Nat.div v 4) 2) (Nat.mul 2 L))
      (Nat.shiftLeft (Nat.div v 8) (Nat.mul 3 L)))), F)

/- ### All continuations of a prefix -/

/-- No `k` of the blocks are pairwise compatible. -/
def void (k : Nat) : List Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ ih => List.rec true (fun a l rest =>
    pick (ih (sieve (compat a) l)) rest false)) k

theorem void_spec (k : Nat) (hs : List Nat) (h : void k hs = true) (l : List Nat)
    (hl : l.length = k) (hsub : l.Sublist hs) (hc : l.Pairwise fun a b => compat a b = true) :
    False := by
  induction k generalizing hs l with
  | zero => cases h
  | succ k ih =>
    induction hs with
    | nil => cases hsub; cases hl
    | cons a hs ihs =>
      change pick (void k (sieve (compat a) hs)) (void (k+1) hs) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      cases hsub with
      | cons _ hsub => exact ihs h hsub
      | @cons_cons l' _ _ hsub =>
        rw [List.pairwise_cons] at hc
        refine ih _ h0 l' (by simpa using hl) ?_ hc.2
        rw [sieve_eq, ← List.filter_eq_self.mpr hc.1]
        exact hsub.filter _

def least (P : List Nat) : Nat := List.rec 8192 (fun a _ ih => pick (Nat.ble a ih) a ih) P

theorem lt_least (P : List Nat) (m : Nat) (h : ∀ a ∈ P, m < a) (h0 : m < 8192) : m < least P := by
  induction P with
  | nil => exact h0
  | cons a P ih =>
    change m < pick (Nat.ble a (least P)) a (least P)
    rw [pick_eq]
    split_ifs
    · exact h a List.mem_cons_self
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The blocks below `hi` which may occur after `P`. -/
def rest (P W : List Nat) (hi : Nat) : List Nat :=
  sieve (fun m => pick (Nat.blt m hi) (pick (follows P m)
    (every (fun q => pick (kills P (Nat.add (glow P) (Nat.pow 2 (least P))) m q) false true) W)
      false) false) pool

/-- Two blocks in `P`, the relabelings `W`, first blocks between `lo` and `hi`, `L` labelings. -/
structure Part where
  P : List Nat
  W : List Nat
  hi : Nat
  lo : Nat
  c : Nat
  L : Nat
  D : Nat

def part (k : Nat) (x : Part) : Bool :=
  pick (every valid x.W) (forceList (rest x.P x.W x.hi) fun hs =>
    pick (every (fun m => Nat.blt m x.lo) (hs.drop x.c))
      (pick (Nat.beq x.L 0) (void (k+4) hs) (force (Nat.sub (2^x.L) 1) fun F =>
        decode x.L F [4,4,4,3,3,3,3,2,2,1,0] x.D (spread x.L F) fun Xs =>
          wide k x.c (quad :: x.P) hs x.L (0 :: F :: Xs))) false) false

theorem sublist_of_sorted {l p : List Nat} (hl : l.Pairwise (· > ·)) (hp : p.Pairwise (· > ·))
    (h : ∀ m ∈ l, m ∈ p) : l.Sublist p := by
  induction p generalizing l with
  | nil =>
    cases l with
    | nil => exact List.Sublist.refl _
    | cons a l => exact absurd (h a List.mem_cons_self) List.not_mem_nil
  | cons b p ih =>
    rw [List.pairwise_cons] at hp
    cases l with
    | nil => exact List.nil_sublist _
    | cons a l =>
      have hl' := List.pairwise_cons.mp hl
      rcases List.mem_cons.mp (h a List.mem_cons_self) with rfl | ha
      · refine List.Sublist.cons_cons a (ih hl'.2 hp.2 fun m hm => ?_)
        rcases List.mem_cons.mp (h m (List.mem_cons_of_mem _ hm)) with rfl | hm'
        · exact absurd (hl'.1 m hm) (lt_irrefl _)
        · exact hm'
      · refine List.Sublist.cons b (ih hl hp.2 fun m hm => ?_)
        rcases List.mem_cons.mp (h m hm) with rfl | hm'
        · have h1 := hp.1 a ha
          rcases List.mem_cons.mp hm with rfl | hm
          · exact absurd h1 (lt_irrefl _)
          · exact absurd (h1.trans (hl'.1 m hm)) (lt_irrefl _)
        · exact hm'

def decreasing (l : List Nat) : Bool :=
  List.rec true (fun a l ih => pick (every (fun b => Nat.blt b a) l) ih false) l

theorem decreasing_spec (l : List Nat) (h : decreasing l = true) : l.Pairwise (· > ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    change pick (every (fun b => Nat.blt b a) l) (decreasing l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h1
    rw [every_eq, List.all_eq_true] at h1
    exact List.Pairwise.cons (fun b hb => Nat.blt_eq.mp (h1 b hb)) (ih h)

theorem pool_sorted : pool.Pairwise (· > ·) := decreasing_spec _ (by decide +kernel)

/-- All lists in normal form with the prefix `P` and next block between `lo` and `hi`. -/
def Between (t : Nat) (P : List Nat) (hi lo : Nat) : Prop := ∀ a r, Shape t (P ++ a :: r) →
  a < hi → lo ≤ a → Painted (quad :: (P ++ a :: r))

def Done (t : Nat) (P : List Nat) : Prop := ∀ l, Shape t l → P <+: l → Painted (quad :: l)

set_option maxRecDepth 20000 in
theorem part_spec (k t : Nat) (x : Part) (ht : t = x.P.length + (k+4)) (h : part k x = true) :
    Between t x.P x.hi x.lo := by
  intro a r hS hhi hlo
  rw [part, pick_eq] at h
  split_ifs at h with hW
  rw [forceList_eq, pick_eq] at h
  split_ifs at h with hdrop
  rw [every_eq, List.all_eq_true] at hW hdrop
  have hd := (List.pairwise_append.mp hS.desc)
  have hlin := (List.pairwise_append.mp hS.linear).2.1
  have hle : ∀ m ∈ a :: r, m ≤ a := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hd.2.1).1 m hm)
  have hsub : (a :: r).Sublist (rest x.P x.W x.hi) := by
    rw [rest, sieve_eq]
    refine sublist_of_sorted hd.2.1 (pool_sorted.sublist List.filter_sublist) fun m hm => ?_
    have hall : ∀ b ∈ a :: r, b < least x.P := fun b hb => lt_least _ _
      (fun c hc => hd.2.2 c hc b hb) (hS.block b (List.mem_append_right _ hb)).1
    rw [List.mem_filter, pick_eq, if_pos (Nat.blt_eq.mpr (lt_of_le_of_lt (hle m hm) hhi)), pick_eq,
      if_pos (hS.follows hm), every_eq, List.all_eq_true]
    refine ⟨hS.mem_pool (List.mem_append_right _ hm), fun q hq => ?_⟩
    rw [hS.not_kills hm hall (hW q hq)]
    rfl
  have hlen : r.length = k+3 := by
    have := hS.len
    rw [List.length_append, List.length_cons] at this
    omega
  rw [pick_eq] at h
  split_ifs at h with h0
  · exact (void_spec (k+4) _ h (a :: r) (by rw [List.length_cons, hlen]) hsub hlin).elim
  · rw [force_eq] at h
    obtain ⟨Xs, h⟩ := decode_some _ _ _ _ _ _ h
    have hex : ∀ p : List Nat, (a :: r).Sublist p → ∃ S T, p = S ++ a :: T ∧ r.Sublist T := by
      intro p hp
      induction p with
      | nil => cases hp
      | cons b p ih =>
        cases hp with
        | cons _ hp =>
          obtain ⟨S, T, h1, h2⟩ := ih hp
          exact ⟨b :: S, T, by rw [h1]; rfl, h2⟩
        | cons_cons _ hp => exact ⟨[], p, rfl, hp⟩
    obtain ⟨S, T, hST, hr⟩ := hex _ hsub
    refine wide_spec k x.c (quad :: x.P) _ x.L _ h S a T hST ?_ r hlen hr hlin
    by_contra hc
    have hm : a ∈ (rest x.P x.W x.hi).drop x.c := by
      rw [hST, List.drop_append_of_le_length (not_lt.mp hc)]
      exact List.mem_append_right _ List.mem_cons_self
    have := Nat.blt_eq.mp (hdrop a hm)
    omega

theorem Between.join {t : Nat} {P : List Nat} {a b c : Nat} (h1 : Between t P a b)
    (h2 : Between t P b c) : Between t P a c := fun m r hS ha hc =>
  (Nat.lt_or_ge m b).elim (fun h => h2 m r hS h hc) fun h => h1 m r hS ha h

theorem Between.done {t : Nat} {P : List Nat} (h : Between t P 8192 0) (ht : P.length < t) :
    Done t P := by
  rintro l hS ⟨r, rfl⟩
  cases r with
  | nil => have := hS.len; rw [List.append_nil] at this; omega
  | cons a r =>
    have h1 := (hS.block a (List.mem_append_right _ List.mem_cons_self)).1
    exact h a r hS h1 (Nat.zero_le _)

/-- Several prefixes, each with all next blocks. -/
def batch (k d : Nat) (l : List Part) : Bool :=
  List.rec true (fun x _ ih => pick (pick (Nat.beq x.P.length d) (pick (Nat.beq x.hi 8192)
    (pick (Nat.beq x.lo 0) (part k x) false) false) false) ih false) l

theorem batch_spec (k d t : Nat) (ht : t = d + (k+4)) (l : List Part) (h : batch k d l = true) :
    ∀ P ∈ l.map Part.P, Done t P := by
  induction l with
  | nil => intro P hP; cases hP
  | cons x l ih =>
    change pick (pick (Nat.beq x.P.length d) (pick (Nat.beq x.hi 8192)
      (pick (Nat.beq x.lo 0) (part k x) false) false) false) (batch k d l) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    rw [pick_eq, pick_eq, pick_eq] at h0
    split_ifs at h0 with h1 h2 h3
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · have h1 := (beq_iff _ _).mp h1
      have := part_spec k t x (by rw [h1]; exact ht) h0
      rw [(beq_iff _ _).mp h2, (beq_iff _ _).mp h3] at this
      exact this.done (by omega)
    · exact ih h P hP

/- ### The statement of the reduction -/

theorem points_card (m : Nat) :
    (points m).length = (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card := by
  rw [← List.toFinset_card_of_nodup (points_nodup m), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  rw [List.mem_toFinset, mem_points, Finset.mem_map]
  constructor
  · rintro ⟨h, hb⟩; exact ⟨⟨i,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, (Finset.mem_filter.mp hx).2⟩

theorem compat_card (a b : Nat) (ha : a < 8192) (h : (Finset.univ.filter fun i : Fin 13 =>
    a.testBit i = true ∧ b.testBit i = true).card ≤ 1) : compat a b = true := by
  refine compat_of a b fun i j h1 h2 h3 h4 => ?_
  have := Finset.card_le_one.mp h ⟨i, lt_of_bit a i ha h1⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) ⟨j, lt_of_bit a j ha h3⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩)
  exact congrArg Fin.val this

theorem exists_perm (q : Nat) (h : isPerm q = true) : ∃ σ : Equiv.Perm (Fin 13),
    ∀ m, image q (points m) = Nat.ofBits fun i : Fin 13 => m.testBit (σ i) := by
  let f : Fin 13 → Fin 13 := fun i => ⟨dig q i, isPerm_lt q h i i.isLt⟩
  have hs : Function.Surjective f := fun c => by
    obtain ⟨i, hi, he⟩ := isPerm_onto q h c c.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  let g : Equiv.Perm (Fin 13) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨g.symm, fun m => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < 13
  · rw [Nat.testBit_ofBits_lt _ _ hc, Bool.eq_iff_iff, image_bit]
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨hj, hb⟩ := (mem_points m j).mp hj
      have : g.symm ⟨c,hc⟩ = ⟨j,hj⟩ := by
        rw [Equiv.symm_apply_eq]; exact Fin.ext he.symm
      rw [this]; exact hb
    · intro hb
      refine ⟨g.symm ⟨c,hc⟩, (mem_points _ _).mpr ⟨(g.symm ⟨c,hc⟩).isLt, hb⟩, ?_⟩
      exact congrArg Fin.val (g.apply_symm_apply ⟨c,hc⟩)
  · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hc), Bool.eq_false_iff]
    intro hb
    obtain ⟨j, hj, he⟩ := (image_bit _ _ _).mp hb
    have := isPerm_lt q h j ((mem_points m j).mp hj).1
    omega

theorem shape_of (t : Nat) (l : List Nat) (h1 : l.length = t) (h2 : l.Pairwise (· > ·))
    (h3 : ∀ m ∈ l, m < 2^13 ∧ (Finset.univ.filter fun i : Fin 13 => m.testBit i = true).card = 3)
    (h4 : (4680 :: l).Pairwise fun a b =>
      (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1)
    (h5 : ∀ i : Fin 13, ((4680 :: l).filter fun m => m.testBit i).length ≤ 4)
    (h6 : ∀ σ : Equiv.Perm (Fin 13), (∀ i, (4680).testBit (σ i) = (4680).testBit i) →
      (l.map fun m => 2 ^ Nat.ofBits fun i : Fin 13 => m.testBit (σ i)).sum ≤
        (l.map (2 ^ ·)).sum) : Shape t l := by
  rw [List.pairwise_cons] at h4
  refine ⟨h1, h2, fun m hm => ⟨(h3 m hm).1, ?_, ?_⟩, ?_, fun i hi => h5 ⟨i,hi⟩, ?_⟩
  · rw [points_card]; exact (h3 m hm).2
  · exact compat_card quad m (by decide) (h4.1 m hm)
  · exact h4.2.imp_of_mem fun {a b} ha _ h => compat_card a b (h3 a ha).1 h
  · intro q hq hQ
    obtain ⟨σ, hσ⟩ := exists_perm q hq
    rw [shine_eq, glow_eq]
    simp only [hσ]
    refine h6 σ fun i => ?_
    have h := congrArg (Nat.testBit · i.val) ((hσ quad).symm.trans hQ)
    simp only [Nat.testBit_ofBits_lt _ _ i.isLt] at h
    exact h

theorem painted_out (G : List Nat) (h : Painted G) :
    ∃ (q : Equiv.Perm (Fin 13)) (c : ℕ → Fin 13),
      (∀ m ∈ G, ∀ i : Fin 13, m.testBit i = true → ∃ j : Fin 13, q i + q j = c m ∧
        ∃ a ∈ G, a.testBit i = true ∧ a.testBit j = true) ∧
      ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∀ i : Fin 13, a.testBit i = true →
        b.testBit i = true → c a ≠ c b := by
  obtain ⟨q, cs, q1, q2, rfl, h1, h2⟩ := h
  have hex : ∀ m : Nat, ∃ c : Fin 13, m ∈ cs.map Prod.fst → (m, c.val) ∈ cs := by
    intro m
    by_cases hm : m ∈ cs.map Prod.fst
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact ⟨⟨r.2, (h1 r hr).1⟩, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose c hc using hex
  let f : Fin 13 → Fin 13 := fun i => ⟨q i, q1 i i.isLt⟩
  have hf : Function.Injective f := fun a b h =>
    Fin.ext (q2 a a.isLt b b.isLt (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, c, ?_, ?_⟩
  · intro m hm i hi
    obtain ⟨j, hj, hn, he⟩ := (h1 _ (hc m hm)).2 i ((mem_points _ _).mpr ⟨i.isLt, hi⟩)
    exact ⟨⟨j,hj⟩, Fin.ext he, (near_bit _ _ _).mp hn⟩
  · intro a ha b hb hne i hia hib heq
    have hsym : Std.Symm fun r s : Nat × Nat => ∀ i ∈ points r.1, i ∈ points s.1 → r.2 ≠ s.2 :=
      ⟨fun r s h i hi hj => (h i hj hi).symm⟩
    exact List.Pairwise.forall h2 (hc a ha) (hc b hb) (fun h => hne (congrArg Prod.fst h)) i
      ((mem_points _ _).mpr ⟨i.isLt, hia⟩) ((mem_points _ _).mpr ⟨i.isLt, hib⟩)
      (congrArg Fin.val heq)

theorem prefix_of_take {l P : List Nat} {n : Nat} (h : l.take n = P) : P <+: l :=
  h ▸ List.take_prefix n l

/- ### Certificates -/

def data3 : List (List Nat × List Nat × List Nat) := [([7168,4480,4144],[0xc549ab6873102,0xcba9546783102,0xcab6879543210,0xcba6783549210,0xcba6879543120,0xcba9786543120,0xcba9876543102],[2816,2564,2336,2308,2054,518,7])]

theorem data3_ok : data3.all node = true := by decide +kernel

def data4 : List (List Nat × List Nat × List Nat) := [([7168,4480,4144,2816],[0xc879ba6453102,0xcba9873456102,0xcba9876543120,0xcba9876543102,0xcba9876453210],[2240,2208,2180,2144,2116,2084,2054,1664,1568,1540,1216,1184,1156,1120,1092,1060,1030,548,518,100,70,38,7]),
  ([7168,4480,4144,2564],[0xcba9543786201,0xcba9786543201,0xcba9873546201,0xc546ba9873210,0xc549ba6873210,0xcba9876543201],[2336,2306,2114,2051,1538,1312,1284,1282,1092,1090,1030,1027,770,515,324,322,292,290,262,259,70,67,7]),
  ([7168,4480,4144,2336],[0xc549ba6873102,0xcba9546873102,0xcba6879543120,0xcba6873549102,0xcab9876543210],[2192,2180,2054,1168,1156,1030,518,7]),
  ([7168,4480,4144,2308],[0xc879ba6453201,0xcba6879543201,0xcba6873549210,0xcab9786543210,0xcba9876453210,0xc879546ba3210],[2178,2082,2051,1156,1154,1060,1058,1030,1027,518,515,38,35,7]),
  ([7168,4480,4144,2054],[0xcba9546783120,0xcba9786543210,0xc879ba6543210,0xcab9876543210,0xcba6879543120,0xcba6873549210],[1029,517,261]),
  ([7168,4480,4144,518],[0xc549ba6873120,0xcba9873546210],[69]),
  ([7168,4480,4144,7],[],[])]

theorem data4_ok : data4.all node = true := by decide +kernel

def b1D : Nat := 0x4c669fa1fecc3206aff9cc483e72f92dd3fbd6287277ab2eff89f39f26c05a6de2be747e8b4e4f63a7b337dbab3d1aa41d318310fd8daf930960be12fcdf34542079bfbe5c55891c5a3401618624254931c204081e816004042410916115b323441a4d4e1580a2886225e401081d300009d894289a4c064d501942ab8416124481a0280120ba40d0064245289a2812000b00ec387214a1009872646802450db576021e1530c4811055c16443c43c928b393436050485914c880852ac8164f0005544520807c18b363c31a0d50888101be06125aa818018c3e1217aa0996e5a2875ca7ce8867e7afcc64df2b8b8e8d3030cbbdb540fc090d8279c9067c38a45ce8a999d231439a23dda243c1153780053b8676d9ef634889d52acb1e05a22be9e8516baf8e4b5b45a765b1981c8bd039f54465f94e073c75784cd8e587849932fa03b5189b001fd624935b6bd06c5ad37df34da862e835611141fba2edda2ee86263ba0081755f4100010008a1082c00020002082a6108823a4138100820000881001090018150281110002150145829064470030010a82b0104b0801088000894002604c2843eaa80069b904000300c15e8bf6e08430722d9376aca0109602b02248e8a268ce90431a3c882d85d422555c7950c49000c040125199974580a28251014ad4e2d8ea8c0628242781582280ba0485d60ca9a00ca83b019618209c544c6524c020399b0124900345b2ec5c55b82a48841a0a248a8396d129b06060ac4063001ecb50e4251ac0d5124da2e9dac7c62ec246d000455a11122bbd82af146814131a83844943257f44a416a44fc04b0567314d405521c18a435c096b22450403b13b35290155440f5200321017a12000163517980604c1052bc385178f30a4302461200a8116051040c0e0310c31110124a00083007941a010882447113844e869430820a335a510090084895d4506e15aea9a9d00199790900540c8a0927944801881c08114960015399deaf5d5cc4dc51176a4d978492e35c107f00659f4d65cf66f6c294ff7778c09972ffb75a819cbcafc8e3415027df37a67a6069a8fc0d32c0a888df1cfc628a586a4a7a95807f897a2b3ac046888fa6322bd5a7373191ae41421570666b388c7609030a290b9a95fe1d542e51a18a0d3860b40825ad63680382ca111aa6dfb253143d6a6210ecb400c2c8546c13a30550354223348e182291a5d011301d0221545a091ca3c809d14c41722801e2e9c080d95556348eba82be21972831018e70b47092fdc0a2723f52c091ca511897a10197a0c8af3028ced7031f7882eec8e81c20d8a0a694e0bede4c6ebaf22d99c7010ac9ad1c78806cc74972168f2344e904301f978cd6c016857ad33f152099018bf2c05c5f3e89acc4c4e6e280b375000b41ee54a4e29f06a128cf67a5b7dd1aa055269cb9253f13c6640934a15f87e37e57a6c6df08e49a03d6b29aaa253305f0ebb9b12a201672725e006b4e193aef3439f3157d5a3091feaea03daaeac97f04df8034b19d22c95d446a7d8c4650d5e273d9fffaac26710ff8bae2711ef20ee87575752f65491943b0114aa206039833e5b2543cda928da729b45d970d24ae217586733199fe937097a52d33fdbc11188144c530ab1098cf4f1019c1d26307267d5d447aff2add5493cbd750568a9d504c8421cddec3a86a97c729caf0ad1640920d3cde76a8762565000042000088041081022820a422b0498104002224040480202014426008000440020000810000000000200000a0000000400000000084000000181000800210050002c028010005673a107d8a85325265c92738b3b2192ca59655b9a457a0bc19b1040b3d0b0ab47aa1f0ccbc54b23344968c6038ba708a761ecfd8db64557bce4f4201e82698c3850422090f65ee25792a1643011dc80521120b316a2404c0a820777728852156090c0096155366620aa6178961833a00250b6506b16da704b8d7cf9144ade66b150d9cade138251841eb84a20369e2c297342d75503d4619e464023894824103829142c8d50ad3460a3848a43134f5442387f3f895389de598d662adea9f3e791994c0aa8da3ced73d9f392349136857569229b4b467369ac020002c112020088118245a0e0202000c306504200285618021340802901008410a1000010a43001080ab0000032048000000a18000020c206825106d1c0084200020b230008400212cb5230cae8d00c546250a2372ea5ae11811c42160d420e8a905a6008a4225698a0945d18828cc40020080125138272b8dfe98dfe1c865ac0e0145018418b08d9b049a189af4c0424f6c4b3a7c4441731f20810000240e4c2449c171608a49361205cb84ab2b00691606a0fa84f1ed912913a653936e12a85c85215757e7420815623e480f800a0c7975003e284d59b1accb088744d1d48fb8baa1f567d73f171ea69854a3b5ec91faa105a6ad5c298ae2abe4870225d6158482568cf24bc1d876ec3c854766b2827823eb412dd44abd91c494fd486e00802d08310528100a2324a4161083c61300a188200881c88000000011218209c485408244800061200888405000102031724a0d2404420285807abb01c1226c40000c108e46b8ba3893854005118840a1113420800aa01140048ca18b46280a0302c2391830e12050356431168111100a688e71128ec0130c0a0b00a4e439a090e202017018a304363881560212048138d0024deda92e4a4b901ffa608545635d6a12b089a80d32572c719178c5e8465ae5aa9bb180408206431f77f7107087ec9ad9e5c8cd80ac9d929b39d010cfa0549c8a23d5813710676c11d842133800660a0811462594a046c36b98b09d010b2cde4c7e16d129404330c00dd6e5f2f1c3f0e4ed205262b8742e499419ed26e2130ce18d548ccc9e45b732cb8dba3be

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_0 : Between 10 [7168,4480,4144,2816,2240] 8192 2088 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],8192,2088,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_1 : Between 10 [7168,4480,4144,2816,2240] 2088 2084 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2088,2084,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_2 : Between 10 [7168,4480,4144,2816,2240] 2084 2082 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2084,2082,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_3 : Between 10 [7168,4480,4144,2816,2240] 2082 2081 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2082,2081,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_4 : Between 10 [7168,4480,4144,2816,2240] 2081 2072 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2081,2072,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_5 : Between 10 [7168,4480,4144,2816,2240] 2072 2068 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2072,2068,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_6 : Between 10 [7168,4480,4144,2816,2240] 2068 2066 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2068,2066,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_7 : Between 10 [7168,4480,4144,2816,2240] 2066 2065 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2066,2065,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_8 : Between 10 [7168,4480,4144,2816,2240] 2065 2060 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2065,2060,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_9 : Between 10 [7168,4480,4144,2816,2240] 2060 2058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2060,2058,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_10 : Between 10 [7168,4480,4144,2816,2240] 2058 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2058,2057,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_11 : Between 10 [7168,4480,4144,2816,2240] 2057 2054 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2057,2054,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_12 : Between 10 [7168,4480,4144,2816,2240] 2054 2053 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2054,2053,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_13 : Between 10 [7168,4480,4144,2816,2240] 2053 2051 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2053,2051,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_14 : Between 10 [7168,4480,4144,2816,2240] 2051 1664 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],2051,1664,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_15 : Between 10 [7168,4480,4144,2816,2240] 1664 1568 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1664,1568,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_16 : Between 10 [7168,4480,4144,2816,2240] 1568 1552 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1568,1552,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_17 : Between 10 [7168,4480,4144,2816,2240] 1552 1540 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1552,1540,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_18 : Between 10 [7168,4480,4144,2816,2240] 1540 1538 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1540,1538,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_19 : Between 10 [7168,4480,4144,2816,2240] 1538 1537 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1538,1537,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_20 : Between 10 [7168,4480,4144,2816,2240] 1537 1344 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1537,1344,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_21 : Between 10 [7168,4480,4144,2816,2240] 1344 1312 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1344,1312,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_22 : Between 10 [7168,4480,4144,2816,2240] 1312 1296 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1312,1296,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_23 : Between 10 [7168,4480,4144,2816,2240] 1296 1288 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1296,1288,1,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_24 : Between 10 [7168,4480,4144,2816,2240] 1288 1282 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1288,1282,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_25 : Between 10 [7168,4480,4144,2816,2240] 1282 1184 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1282,1184,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_26 : Between 10 [7168,4480,4144,2816,2240] 1184 1160 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1184,1160,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_27 : Between 10 [7168,4480,4144,2816,2240] 1160 1154 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1160,1154,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_28 : Between 10 [7168,4480,4144,2816,2240] 1154 1120 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1154,1120,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_29 : Between 10 [7168,4480,4144,2816,2240] 1120 1092 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1120,1092,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_30 : Between 10 [7168,4480,4144,2816,2240] 1092 1089 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1092,1089,2,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_31 : Between 10 [7168,4480,4144,2816,2240] 1089 1058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1089,1058,3,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_32 : Between 10 [7168,4480,4144,2816,2240] 1058 1044 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1058,1044,3,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_33 : Between 10 [7168,4480,4144,2816,2240] 1044 1034 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1044,1034,4,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_34 : Between 10 [7168,4480,4144,2816,2240] 1034 672 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],1034,672,5,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_35 : Between 10 [7168,4480,4144,2816,2240] 672 532 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],672,532,8,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_36 : Between 10 [7168,4480,4144,2816,2240] 532 273 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],532,273,18,575,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_37 : Between 10 [7168,4480,4144,2816,2240] 273 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2240],[],273,0,45,575,b1D⟩ rfl (by decide +kernel)

def k1 : List (List Nat) := [[7168,4480,4144,2816,2240]]

def b1 : ∀ P ∈ k1, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((((((((((((((((((((((((((((((((b1_0.join b1_1).join b1_2).join b1_3).join b1_4).join b1_5).join b1_6).join b1_7).join b1_8).join b1_9).join b1_10).join b1_11).join b1_12).join b1_13).join b1_14).join b1_15).join b1_16).join b1_17).join b1_18).join b1_19).join b1_20).join b1_21).join b1_22).join b1_23).join b1_24).join b1_25).join b1_26).join b1_27).join b1_28).join b1_29).join b1_30).join b1_31).join b1_32).join b1_33).join b1_34).join b1_35).join b1_36).join b1_37) (by decide)

def b2D : Nat := 0x5ec4f8928c88bd50d0f767fa25abba745a829fc932819d4c17f35adb596e048034f8a47f5f49c627ac2bc77d71b100b26a584d28fdcf51d5f10fba62d5ccb40aba4009c80318288256c34c24488002044520a6f89ac13df4110007a4606000450086cc202080f024060e4406a170579002050108242210214206920048c480002a1982417d000934d092400901379a4a8aa5909010422020220d180080b953b30250103599b380d9879b122614c89206a58a84a201b506a06a500051a21212bf69582a2a0ffa534ffe51247315cf662fd8875c9d94a2ac8d06e1fe6b238a6bdb397a0f29c93082227f5e5178b1f7b3106a32294ba411e2a513abbf0ba63c0da5e57c225442a0f9c1c37166ea85bf3f9c48b966322f2d72cce3e6d600a871ae2251ed3be999363fca311d090e9e06417de4ff866d58deb5b37a3b8568a5a4ef9bc2c9000fa24a000008040300d2240a0a03a114810002811c01418080020910a2006400262c1202e06c02234840848608804020b8b024c740000195602a00000442000002009a5860d776258d601d8e0044058a146f65436e0e80e715a49b06011cf107ec810c1e00b116440103209719509b7df0400c9309866560887c4b27a58a0620428001a127e73498584620d2e5b41c06c26025497c605ca0291438866600091ae5c1d328701a93d550a0bd5938a65583ca030a1318a51e38281311fc5da295d1cd18156ea0f14eb82891835c50c4a483700c0ed3ee289a223833665beb07b120b2606845568b54c4c035042322112012331009500c38985011009e8201a080e4047654a81030ca040d00830010e3300300303a10810552591478c01a404584c88018690aa285421111508f0c804ccdb218c4606aaa08406abe6d1415cf4067000a0828a83cc7069d5efad42356345396d7fdbc638a63ad52b38bacce39f29ce6f6a1330e145704a496f48e2dc10224d906c777a86a95ed60a34b83f60d49efc75c17eb0a7ee552c2e662a0c83488c65d5e86afe43a9809d06541ceae0241f9d2722be459ccc06a04718790d458bc584200c2690156b087d9adc2009a300decbb1483464f34178992030e66e34414c60209b8d98d4797e9c07506d89902ebe103de6f403df81f0c7c986b46f23cd62a61028cc06321960e99b5e2dd6253d12140452c9a6c15871c83b39000cefc3f66822de039603005e332e0903c02400d574b648c1833263813bccd836acbeb9544ac8f86261a34eb1362465115fa824da1a2bda57a815cd3ac3caef6b3f7bff29f50846134a7cfdaab2d3ac1af428a8b71b13d3d7c328a3633ad2f68d6e3eab5c7bf37ea61a78600f40bca1e40b68d5cffeeee4bfea69a928794ea3b54a3f3715d30fc749f6ceedea2d330e2efdcc2af58d4ffd3fc7ddcd8c4dc6843b35c6af51bb551b871c6f41a11106dcc8512008d95a942ecf4fe69e3893c497e15b5989494a1416e58d624babf5c7830208c019b98a040e32bd1258c2582812bd166b5b0cdc58a22100e123e51f995d4db155844b4bfe00b5381db1011a080110404000015012010212000008091006804000200010844180000943005100000000000091202000182000018044100000084008008a021100102010814c0302eae38ae6fd8802ddc94a524bf2656ac207aa3e042fb4b1b280a63f2b0b8061bf1152433d442158106c0926d200490e7de44f13644756555226a67c3a44360100520432355e6c0d690c1481796205400d01450c1a8e966933160ac574bc8e026d83e4a301fd225b11d3458918747dab8c73b0331cc1c921252689805d821eac426c422aa264796aac07ca08074b405862d413c15eb8cd6eb181852eb86b48388e58095f0257108c5055004ca075069236233f47300628f51d88aa8c99d04700440540830008a011c000012052044008a0800000810807010100300901c004d2006134008600c460121884004382ad00041c203840aa040000010013040000bd43320b4205c4715e439931c46a9339f4316406a705cf5c02ac8f10a54ee29e008669a09f46883120e8d6539d310014247ab00ca80ac013a7ad0d4e1e858599c0ed99308e30eed21b4a122da041816a23a10e4bd56748d58864e87e4866ee3e1301fa9603295844011361a510beb87540867ac209c223104b10d14cfe209a86b20fe34219bd2309c1e235229aaccf587fdc322f4895167c547a78d42e2b2c96e20920e7ca1fb77371f193de43f32e58c2af162fbcf0833f24fe30c63a91d7cf5f33104c00e2ae0128314c09440816a1145058a3e508128430b6a085082904840149118204ac0c0400000009409940082108226400009a20401020ac4a500c0012230aaa1601c414017c0b03209c0215eea06a75c18036848c208183a210200314686a004580081d032f98694880629225a25d9912fe50482a4469100958ee2c1cd8042a6f110e2448c4423cc343d9c7ece15499ae988b689817d3e7057809dc52f714788057cdac91208a09036209e318260404f5be414c80827664f72b3af5494d810059135bc901b5591d0c41e16f04f4a20454c7410bf60a36159f07302f83f6465c21b192123554408e98aa642b836458de90aa77c5730bee15808816c91294998d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_0 : Between 10 [7168,4480,4144,2816,2208] 8192 2128 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],8192,2128,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_1 : Between 10 [7168,4480,4144,2816,2208] 2128 2116 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2128,2116,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_2 : Between 10 [7168,4480,4144,2816,2208] 2116 2114 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2116,2114,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_3 : Between 10 [7168,4480,4144,2816,2208] 2114 2113 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2114,2113,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_4 : Between 10 [7168,4480,4144,2816,2208] 2113 2072 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2113,2072,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_5 : Between 10 [7168,4480,4144,2816,2208] 2072 2068 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2072,2068,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_6 : Between 10 [7168,4480,4144,2816,2208] 2068 2066 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2068,2066,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_7 : Between 10 [7168,4480,4144,2816,2208] 2066 2065 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2066,2065,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_8 : Between 10 [7168,4480,4144,2816,2208] 2065 2060 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2065,2060,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_9 : Between 10 [7168,4480,4144,2816,2208] 2060 2058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2060,2058,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_10 : Between 10 [7168,4480,4144,2816,2208] 2058 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2058,2057,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_11 : Between 10 [7168,4480,4144,2816,2208] 2057 2054 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2057,2054,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_12 : Between 10 [7168,4480,4144,2816,2208] 2054 2053 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2054,2053,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_13 : Between 10 [7168,4480,4144,2816,2208] 2053 2051 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2053,2051,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_14 : Between 10 [7168,4480,4144,2816,2208] 2051 1664 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],2051,1664,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_15 : Between 10 [7168,4480,4144,2816,2208] 1664 1568 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1664,1568,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_16 : Between 10 [7168,4480,4144,2816,2208] 1568 1552 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1568,1552,1,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_17 : Between 10 [7168,4480,4144,2816,2208] 1552 1538 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1552,1538,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_18 : Between 10 [7168,4480,4144,2816,2208] 1538 1312 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1538,1312,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_19 : Between 10 [7168,4480,4144,2816,2208] 1312 1284 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1312,1284,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_20 : Between 10 [7168,4480,4144,2816,2208] 1284 1281 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1284,1281,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_21 : Between 10 [7168,4480,4144,2816,2208] 1281 1168 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1281,1168,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_22 : Between 10 [7168,4480,4144,2816,2208] 1168 1156 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1168,1156,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_23 : Between 10 [7168,4480,4144,2816,2208] 1156 1153 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1156,1153,2,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_24 : Between 10 [7168,4480,4144,2816,2208] 1153 1092 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1153,1092,3,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_25 : Between 10 [7168,4480,4144,2816,2208] 1092 1064 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1092,1064,3,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_26 : Between 10 [7168,4480,4144,2816,2208] 1064 1048 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1064,1048,4,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_27 : Between 10 [7168,4480,4144,2816,2208] 1048 1036 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1048,1036,4,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_28 : Between 10 [7168,4480,4144,2816,2208] 1036 1027 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1036,1027,5,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_29 : Between 10 [7168,4480,4144,2816,2208] 1027 530 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],1027,530,9,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_30 : Between 10 [7168,4480,4144,2816,2208] 530 138 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],530,138,33,516,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_31 : Between 10 [7168,4480,4144,2816,2208] 138 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2208],[0xc879ba6543210,0xc879ba3546210],138,0,29,516,b2D⟩ rfl (by decide +kernel)

def k2 : List (List Nat) := [[7168,4480,4144,2816,2208]]

def b2 : ∀ P ∈ k2, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((((((((((((((((((((((((((b2_0.join b2_1).join b2_2).join b2_3).join b2_4).join b2_5).join b2_6).join b2_7).join b2_8).join b2_9).join b2_10).join b2_11).join b2_12).join b2_13).join b2_14).join b2_15).join b2_16).join b2_17).join b2_18).join b2_19).join b2_20).join b2_21).join b2_22).join b2_23).join b2_24).join b2_25).join b2_26).join b2_27).join b2_28).join b2_29).join b2_30).join b2_31) (by decide)

def b3D : Nat := 0x3c0a4349bbb160d178c1f9836a3e82fc9afda5edef1cf0d7e1dfd1cdb00bd67deee2e6e8bbd50d74f72655ff888f0da541d01cfcd71152ae840921004d821884a00964a2098148494004496221601a3a48046acb9698200c0801480805b8b103c21a0217a7b0ab0a20000e4532460c0b1a9acf6207a00608780068320010e686cd1003b051f008800e72828428985404a916b4e50068518004a0080109aa16185a0e1650a328543376e9e407d176fa65bd6f273a59dc255e702a2d5bacff865faef65a910ab6e4bb614a9e62f3b31d5fcb2f94b651d0b8bb94c5cf5b4bd11869e5406fb75c5f7c3eae5aaf640d6a6383aa630261d5913c3a365cb7f6b1030b37fc755ed51eefd4c277a9e2f13ae8ee23581079d921e1d811001ae1050220108300c0000069000d00d104150040803112a6640040a04d8088440011421c0600800080084904881010000040200180c44f2483974b21550b0600bc1900ce1400c19564154022a9442b12544329d60d8cb3458906384c2e87f5e93252da403cedf995c1d3c4509f121b004b61a51b90c214291a224a36c25819e02b2290390030620030dd12004d4e8ad3229085231447f8140058ad96358f22029d55a2e0c414062498c2e5078374830ca6711d9941ec24b18c190885a59368a52519438807600285da00699802442d5e4809c4c58644012806088165505c0b6c65030e010009800b018804c4823a018c48c4cf010590e90110960c061344a1402ca2480a030a00121a43634817155a4e04f227a8d96d53b765031bc2f5a58cbc50603f726bba6cf9ddf0ec7bf448098dd758a7a74d3574eb682891088401618c5830f5ce6c9a1650229a0af603140235c80967fe0408a2442a051dea12362b880a386d1a093331d020d5f737950409247b117ccde590b3fbb05a41f7b4024a0120a89923851c3e98d8051007612b5472715a2156a3e213c27f16d006d633c6bacb1a1ac2869e8600267d0f221b2b8380c064c20663e7274ae03882e375c40c08e05845b800f15cd1692806a72450d6361266077b20250eb0243522030f722602901648800189985894d7830c455665c3c172ba7a7f4e50d75f3556b46311dd6a38141cada6f7e27231734e23ab369528b8ea3873b54be6348fa76c6afca1b8901ce829fbf6df3182e8bc29361d7033f1d7c41248e4f72cb61260a27f080e6178c48a923f2737be9e934a4440d0c706dec67dd05a600bee5a59f019b35b69d2111ef1efa3420244309a264ee45427b263e20c7ba725ca325db75944fc7c3330459b9d923113fac9f1f7400af8d5ef5c7d2437a77c000800800001064000040060400000900000068000008c00040001000008000a80000102a080000680a60400241000009a0040400800810122106b2aa9821089a766332577c308b96c140bd272a8566445b5029b40806cae1a5819ab686f752868263c4b647f64801496f3828c0505019674b6ab40807e0b24c47c62240813dc4ea4ee49118c9b694f2812404e2954f16d213031ba4d64786324116d38931105508adf429dd1233aaf2277e07419fd64438a0c4bfb36dc4d98966c6019bd958c7943e108a5aa03800676879a4f28308cfcb1a9d5efbb922f521d8a90ab46004a0a4245500368002a724d3c860802827024002041000000a880a121001402810840c8010ca040900051800000400008915040c4a010729082a7a4012e909b60b1b4586a0ce08231eb23ea4680fee6a028c8094bc5458ac48382661029c2e1cc3148438332602a4880c4c6290142464484b68a93700cc01012090984522400154ac04801fe4ca51154293b8c8ef0bbcc685c43017a81b37410fe387c53d710303ebc2426a6267df701aec96ad33ce9a09da385d21bb01732687e9b7029a42b5e9b5ea298865672cc8a24b18bcd585dc8b2d3f3f8117f545bb84ca29eca24402464c74912a0828f16b9018ea0002e0804215b232bb81c0008933e74c89304544102626224190708d4850dc0e4a000811c181080e00827306144029489e1a80120408429f2d20a901140099200947452a598002445034017ce33b01918cc0281610e01214a3a218c5cbd0a0053c6868620103381e5428b250d1a0ddc93580489b08d42612339674c55d9580124a8504fa878627602336e85ada04269407f6ead08a4c55d60fd203dcc109603812c9ad26d226ccd5484f3e93800a80bb1bdddf664c1b46273a1be18da70f430955bba62180fa33a1f88716cf28855

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_0 : Between 10 [7168,4480,4144,2816,2180] 8192 2144 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],8192,2144,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_1 : Between 10 [7168,4480,4144,2816,2180] 2144 2128 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2144,2128,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_2 : Between 10 [7168,4480,4144,2816,2180] 2128 2114 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2128,2114,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_3 : Between 10 [7168,4480,4144,2816,2180] 2114 2113 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2114,2113,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_4 : Between 10 [7168,4480,4144,2816,2180] 2113 2088 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2113,2088,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_5 : Between 10 [7168,4480,4144,2816,2180] 2088 2082 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2088,2082,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_6 : Between 10 [7168,4480,4144,2816,2180] 2082 2081 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2082,2081,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_7 : Between 10 [7168,4480,4144,2816,2180] 2081 2072 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2081,2072,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_8 : Between 10 [7168,4480,4144,2816,2180] 2072 2066 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2072,2066,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_9 : Between 10 [7168,4480,4144,2816,2180] 2066 2065 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2066,2065,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_10 : Between 10 [7168,4480,4144,2816,2180] 2065 2058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2065,2058,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_11 : Between 10 [7168,4480,4144,2816,2180] 2058 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2058,2057,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_12 : Between 10 [7168,4480,4144,2816,2180] 2057 2051 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2057,2051,1,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_13 : Between 10 [7168,4480,4144,2816,2180] 2051 1568 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],2051,1568,2,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_14 : Between 10 [7168,4480,4144,2816,2180] 1568 1540 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1568,1540,2,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_15 : Between 10 [7168,4480,4144,2816,2180] 1540 1537 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1540,1537,2,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_16 : Between 10 [7168,4480,4144,2816,2180] 1537 1282 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1537,1282,2,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_17 : Between 10 [7168,4480,4144,2816,2180] 1282 1184 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1282,1184,3,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_18 : Between 10 [7168,4480,4144,2816,2180] 1184 1154 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1184,1154,3,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_19 : Between 10 [7168,4480,4144,2816,2180] 1154 1104 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1154,1104,3,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_20 : Between 10 [7168,4480,4144,2816,2180] 1104 1064 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1104,1064,4,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_21 : Between 10 [7168,4480,4144,2816,2180] 1064 1044 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1064,1044,5,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_22 : Between 10 [7168,4480,4144,2816,2180] 1044 1030 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1044,1030,6,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_23 : Between 10 [7168,4480,4144,2816,2180] 1030 532 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],1030,532,10,443,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_24 : Between 10 [7168,4480,4144,2816,2180] 532 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2180],[0xc879ba6543210],532,0,62,443,b3D⟩ rfl (by decide +kernel)

def k3 : List (List Nat) := [[7168,4480,4144,2816,2180]]

def b3 : ∀ P ∈ k3, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((((((((((((((b3_0.join b3_1).join b3_2).join b3_3).join b3_4).join b3_5).join b3_6).join b3_7).join b3_8).join b3_9).join b3_10).join b3_11).join b3_12).join b3_13).join b3_14).join b3_15).join b3_16).join b3_17).join b3_18).join b3_19).join b3_20).join b3_21).join b3_22).join b3_23).join b3_24) (by decide)

def b4D : Nat := 0x28457f76697705717d70ab8c6871a78e713155ccea6bf433d8a6d813c608fcea5ac6d27b82a4475ff63b57c438b5cdae077ef1097d34d346e8d566c4508e5023164c284585a0e023102a0001328128a313550dc9e140a50896e80a12800ca51c0c2610c68007ab92120618e8980050444454043cd44a6a0460e1120c75a00e0242b22a112a50935ba1432822800800aac01590046d5115180208d850180011d401135074388050868bea88802e908031bc58bf71b6f88f7a75e6695f6b64cd430dba6c819ac126e0dde4fc9ba49f21d3f1b8afa7de546aab0d3544ec4db6ca4afaf61f61abf721c83b1a27dfe7c8f1b7968d14a522faf9267525438ea07611485ecf78a7b012b051c837afacac7eef32066d10b4d3d8140097ef719bf37f2159dfca96a243512003020c13450005280240102000040040120101820010204000550050a4891184000594006400e046124c110000420401a46804060200020502a3260d1c2906970881874a512377d6e268226e0e1f1ebb5201b920974192481018b7208a2be22a454e4224400b38a7463e92209496265985918ae4d6c31b1a0980fc253bd3ce8cde069e41e28322c404d48cf2d0302d10b1114863264fa49ca190318b005814ebd78a4f3621a95f188c9871d6514808c318031443400e30c00a4a48020042099092001be470c48920a0e381099658152211f2205a3de03800923715181002004040302c21f20248001547118b3ae628987246d12c4df914843501523c500081c6d41407811b0c0049aa1023022380008160ab5260180101527c25c4b20031031097b15469eb2208fdde0a616f4ee9e6d81e44c85fc4a764618e1fad215e28640dbd5e29c724f09073c188eab99075ab96018d286fa58f4028e1ed1663f6dc234f3dc25055c15e1d0f10e9e000f9be93d01b2846675ddd371bb4d80ac68b914a560e055a9691f750671308a102d742c7080134905f5a176e1a876dc26d63b83fb968a2ab85c3365c3e44679dd487102bbc5a21079b68cf8d593b52b108a8c882c2011e168b836ac94e44108272f1d83a7b40e3704d0503aba353eb8c5b0a81e45308a022c4380a02981830a978fc825b1e83ed0818c4af3a415ee66279bacb69450d23f94ed4c8245b39f355b0453ee9777ba44cb8b982f85a62c80389f544c2c37670751599a9d34c61b327fcaf298901165e6433d383d07406f49a08d58fa2304914f9d6dc3921f3d70d25f94122dc1400b008565d928c7cf2bc3bfcfec162a483afe19ea154c5681d7ea67b6b8571a4767e2f8cfbc6bd090dc02ae890ccfec2ab17c81b9cc04b9c368ed1017ff5841b0f9184c6f8c0bca74869f0b1b5463db8fc7092110fc65de4841393deefb227d770e3fdde5f182d400024000800440081008908004800030142020100920100001008008c000904000200014608800020000020057c040224000100000400200004435304534517aa6c96a900356a0d933718a9230c83db40a2f39924cc8828298e3d983ad828509381579e7707a080d46460f5349fce4a953445cc0004790d6146a8888584516b0d4a43104cc2d7186432d94813f28a792212fb20b0088f3f609472bd1434eb3d7d20010440a490c6206e9609af761222402ca798b2673d292c0807d29d50d3587024937d27ca1767a20d804ec640a6f9068310e6802c00791af72fe809813061ea431eee43f20e79cc90040ab4000820438048a41c420108004c0848800c600140814110038080410134000685081004892c028084084a8e9002ac4100d108a2caa04033fe3d50be9d06cc10c1d450215621ddac0105ced4a640855405a3b20c0e04b48013621c9932f40010c8588c54895019ba10680988bd91001129a289b810834541320109150a03cf2e00d33e0101f101c88284a260588011f101042a9514a02eed06600d05f40d4a470494412bedc08830535473fcbd68fbcab4509d6934b9841e71d16c77dd20a5c79a771b12a9c54dbb5b9758570286ccb7d5f9b62338e56bf17ccca260741b9b9567854c5aa11c701840d308c10108408390404519421314c084841308c526980055a28a090405025501241730c00001000ca011000408a864200002070029c1a2b700ef00384109bd63890007a4a0283b2283041c2a290830402d00101818b0309c20980468238f5ad8b7081589b80c3911a4938b4c3a1c408112428cb2d3a1b4405b8d12a3b118161f486e1c087af8bce029089d85a12084ed66372bd284e8d77e1201200efe1a0034520673722e7cfb961836648a644a0791ce244250757799a853aab99660b8ec6ca349070c8e9ab3578d10cc816729f74de9148c65c1b34408852f6e27140f1712b7bb8992d2b80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_0 : Between 10 [7168,4480,4144,2816,2144] 8192 2060 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],8192,2060,1,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_1 : Between 10 [7168,4480,4144,2816,2144] 2060 2058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],2060,2058,1,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_2 : Between 10 [7168,4480,4144,2816,2144] 2058 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],2058,2057,1,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_3 : Between 10 [7168,4480,4144,2816,2144] 2057 2054 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],2057,2054,1,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_4 : Between 10 [7168,4480,4144,2816,2144] 2054 2053 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],2054,2053,1,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_5 : Between 10 [7168,4480,4144,2816,2144] 2053 1664 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],2053,1664,2,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_6 : Between 10 [7168,4480,4144,2816,2144] 1664 1538 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1664,1538,3,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_7 : Between 10 [7168,4480,4144,2816,2144] 1538 1168 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1538,1168,3,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_8 : Between 10 [7168,4480,4144,2816,2144] 1168 1154 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1168,1154,3,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_9 : Between 10 [7168,4480,4144,2816,2144] 1154 1090 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1154,1090,4,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_10 : Between 10 [7168,4480,4144,2816,2144] 1090 1042 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1090,1042,4,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_11 : Between 10 [7168,4480,4144,2816,2144] 1042 1030 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1042,1030,5,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_12 : Between 10 [7168,4480,4144,2816,2144] 1030 548 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],1030,548,8,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_13 : Between 10 [7168,4480,4144,2816,2144] 548 274 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],548,274,19,466,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_14 : Between 10 [7168,4480,4144,2816,2144] 274 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2144],[0xc879ba6543210,0xc876549ba3210,0xcba6549873210],274,0,47,466,b4D⟩ rfl (by decide +kernel)

def k4 : List (List Nat) := [[7168,4480,4144,2816,2144]]

def b4 : ∀ P ∈ k4, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((((b4_0.join b4_1).join b4_2).join b4_3).join b4_4).join b4_5).join b4_6).join b4_7).join b4_8).join b4_9).join b4_10).join b4_11).join b4_12).join b4_13).join b4_14) (by decide)

def b5D : Nat := 0x173bbeb2b4a0b1cb913d5bdf7debdfd11043e6e656e2a55f90fbe2faf5fa012d892759fd9d254e90782328719541b9284d8205c0da3fd45c40c402412012322841a8d40254115c2011861c4910c5f1b42147d75e05d53707e0d7092849052ac16394404144467c443a7102030f50d7f8988c34a21a24154a9940033484b2085c11a20c111860190e32e0800600a0028040a1d1549168501a0126fe5864440e811619b0514280000d24e71ae1783a5f0089d7a4fd9c84536bf697f247757e98536c348196e3bf854c3668205e8169cd57df62270e0e18137a324516fe3ed2356aa24bbc241d5e4309dd70d2b86252d1400a448804aa17709a34ca486d5e51bbdb4e95dab7af77862cd17f67bed40f2e2f540f417a6aa4df50082881100140002962424091054c000429000a0280e8a04002107418b822a11295800e4405004004a4160074d90030682000004010c012834f482193e240eb0a20c02db0c8ca278d4a45c445981478edf5340f9412743b85a84cc62042f86f2548a50a2413832e5f215d68f524c5a2cd750240a8a10e350058d32480081f533c271715d3617423890a2898641885e0c0a247082601313fa09a8788126d4858011de3f908207401c0125d4b7d1025030070f92122c1a6a216403ce92a80089990caa3444c88530100d22cf141f080981818b12a0c29084052300c4a12951e78899080c00a8448f34604035b10416546009d0049002e1d9998c5000808d821393c224420182c28958f0d08530c5150e8052e4a84b58b00f65864de7733fe20d95e2ee709623ba882cff6926236c003b2e0ee2199f257013dc2a8cc574f0c53e826d6230686389eb28afbd0926a105d840109e3d405c76be34d87208b9a950f38075007033858854cd3c33a2113a0e12ae89993223320440d7fda018914802eb143a7961402205d6ed59060c17cdcc3f300b17469056340119202336797f81246d324e42350e2c0a0f5221243861da96c012baca740740158641040d80a50276ce659cc9d8a8550c91498c855fc6a900fb650a4acaa67b646a2c44e6e9814844c251121d10b40ec4ba21f8240845b3c1a0b3482b78b5b041c646921f87333a4c500012667b5c5bab7c4907e5d7c6e31efb185003981a5221a448ab0f55c507b764ae5aa2b83d60883e41129167dcef690b23f526b20a99f85ba492c5c007786e9e050e992a5a3ffda45d2c1aa3be48bace1ce457f043d2dee784f7b2e05748669c973b285720ccf9db84b635c1e774185a8539e540beb59bb205b0cfcd48dff111c19030b6207059522accaba90567f6ff62f46b5f248324d6489520b59002960040060c2000000008000001800034000100022498040009102148080814400220100400088000000080010200201000000424034050d581a486a28f341d6174517e0679dfd40459294a31201a6811c90810c198592e24e030160e609c33852a6dc0f3d74c0a1b5a7761056058cc8090d92f9f1d2284e2e367d128055144aa020024c0a029aa130e5ceb041b0cb98dd536528692112bb26654ddcc5f9cbaad1cc68538c8727a5807ad94785286122e5d78675c9111328d5f2b2d501802350d3ae28c51900a618a77e392a9e90302476d821012359220f75660864702678116a8150108004028000000f0021000081ec2040000002020d0605c0008d02ca0299002828000821401e004482500001c2800410500202080a5550bcbce968e0642b52831608b895384632f5645a14d30306403d60099013640374584c2e9a0089077ca464338860f010e93c8de7782ae050608080cf06d4aee86705ad4379c2002558bcb5975fc424072189a029920fc24ec51c59ba602a961881165a273c61516ab230010773323870f35db6548f1167b9773459c922664c7c73f4e12958fce0917c106299ae51c0027b253f0e1fe1d66f06e2a0becb30a7c545187e09c080b909420620024240d21095141b20429bf0005b06311b6b8284c783123a401c10b0a0ce04c705445cc5000480a01501c902444a6086a035c8129241c21f9056a0300589051274a1902ba800a719120045884072a2103e02191954864421ca228828792d44148088005048d4642534b9368051418e65d9e470246e9b5595a4c04517800a40ea8981031ba000d00389ee3d24b239118caac143d873bec9ae388828d9361290186e04e5188bb5d264fb06be11059ad88c6e526b0008447cd0448bbd1156e9aad3182adae4776f46155812d22c074997a40c49135503828c91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_0 : Between 10 [7168,4480,4144,2816,2116] 8192 2082 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],8192,2082,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_1 : Between 10 [7168,4480,4144,2816,2116] 2082 2081 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2082,2081,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_2 : Between 10 [7168,4480,4144,2816,2116] 2081 2066 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2081,2066,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_3 : Between 10 [7168,4480,4144,2816,2116] 2066 2065 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2066,2065,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_4 : Between 10 [7168,4480,4144,2816,2116] 2065 2058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2065,2058,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_5 : Between 10 [7168,4480,4144,2816,2116] 2058 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2058,2057,1,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_6 : Between 10 [7168,4480,4144,2816,2116] 2057 1664 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],2057,1664,2,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_7 : Between 10 [7168,4480,4144,2816,2116] 1664 1540 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1664,1540,3,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_8 : Between 10 [7168,4480,4144,2816,2116] 1540 1216 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1540,1216,3,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_9 : Between 10 [7168,4480,4144,2816,2116] 1216 1156 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1216,1156,4,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_10 : Between 10 [7168,4480,4144,2816,2116] 1156 1104 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1156,1104,4,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_11 : Between 10 [7168,4480,4144,2816,2116] 1104 1058 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1104,1058,5,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_12 : Between 10 [7168,4480,4144,2816,2116] 1058 1036 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1058,1036,6,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_13 : Between 10 [7168,4480,4144,2816,2116] 1036 641 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],1036,641,10,446,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_14 : Between 10 [7168,4480,4144,2816,2116] 641 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2116],[0xc879ba6543210,0xcba9873546210,0xc879ba3546210],641,0,62,446,b5D⟩ rfl (by decide +kernel)

def k5 : List (List Nat) := [[7168,4480,4144,2816,2116]]

def b5 : ∀ P ∈ k5, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((((b5_0.join b5_1).join b5_2).join b5_3).join b5_4).join b5_5).join b5_6).join b5_7).join b5_8).join b5_9).join b5_10).join b5_11).join b5_12).join b5_13).join b5_14) (by decide)

def b6D : Nat := 0xd46d3fdc0035e788c0aa36fed6e29cd7d6d74bc799093d70a1c16b0c9cadd3d2b2e997f2edce430a1a68bdc7f4d4b84e000018a0b4012c485297040518498020c92e0b01a88f1832d1444a654d065423404ba30e6ab9a60a84d082b00a14c71841548bad19288085010c0347a0f1041908a436006cd2098959a900922d434b404e0014249f57301610368b97ff069f1384f8796e7beaf8b498a5970f9d7ec17c1bf9a549071f00a44c6242ae6c496adccc50e9046a5fecad157012c4d39c4dee303fe79061a3deae999ec9ce958aaa038baed12387e000c688847c342e8bb20911f8070b00a024840a0c0008009c04004880c4044c045c008811014a000200d0184908020082ec00041098008d001851064a80f5032f42209922563b23fb65d3278931083be27827e215b0061268632921da135115d996007bf421b442ac84b941192bb473a665f100394715590ae901c020ba72e2eca496245305a292f1b0ef1901f613ab626972d107ae41c03a16057008a6018230380cc0331e0e896582148621024080900024ad5242890512a62a019869c35170099130e20c0e19a01834150590ac0c21fc440b1369879c859d879076a2d850b502090268249000528020624a68372440c12f50078f5a312c1afafba036d4e1b6d85ac237046e98bc876c99f506fd21c94c0baba45901df23edd307786ef7fb160c305da0991cc373500b2eb2458362b336dfbf0028a1ac44cb8650ac40b068080142a3100797888d726da92404f4ae3081a44e812808ef781c5f3f601a59e6046b4c89881956449167dfb4195741b984c5c84eb56bd0d02c4689610284131d56d78151b0d80558b21c145ee1bf4860875b1f210ebd8910992816a8481dbe44333c8c600ac913c925ad19a925483d5b2295fb47cdbba3a01d3521f4926570b7fe5096b1f25a461ef68e4bbfa246b0c4738d47385108a1a951fe62bb50baa91da5d60d002ac93c902ab97c3fa3e54e0f436b1f7140dca4846a1c45cf5ec7def44b68e694869dedb975e896e5fe10185bd4585de0f8e3725c45adf32c5b877c4961a0bf462b64e7dfc82e84a0f5731564a80024000003000120680a00000800000080088400000800000000090100000000204212184042001000800020103ae82d62c94aecc0c8114fd54f14a174f2cb268a99b410cc80497a00c09927b571ca181651590a84072642441c24cb00b2bcc483c0d080c410154053d03776d4429aa984f13862ca06b89dcd98ad11818ca39324b280c97b6dcf803f4925e3c1896949f85e1b940011466810f7342289bd5a6aab9cc001e8c06629e03bd60a3bc89b3e2313677d5ce3c00a24808c00800000b0226409911808000964820c010a2192b100811613508124544424b0660000048024000083c914a2363e714584705c412142c04646030925432a2d59a6c48d9722108ab344ba0289a49105670526f9b3ecd41ed1012f620a20daf24bd91b602025d011661918917654400d08026c608c2230508b19d1089086e5427541eccbe28ff97440f94697f2b5113a11adf16b4ee7d723bbf928956edffef062ce92d50b73954e5179cc29d84c69ee23f35b9a260000200b646c084465224484808828201355b0894a4300910280b00885429100000808350600070400c88a4244819ce1484901116b88a4ca8413436c41c28880b5494ac8c6069274e83021860b60721670088e4c05b50310e140d05f70cc1f7582607871df9c414b14b66d5c8027ce30a77fec2d88ae95fc19e35e732c4cc5426394716fb13286f4ff3df09d083519118186cf26e166bc410c8a39970ae58470fdb21169b61db34f62f8001d260c27908796d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_0 : Between 10 [7168,4480,4144,2816,2084] 8192 1664 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2084],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120,0xc789546ba3210,0xc786549ba3210,0xc786543ba9210],8192,1664,4,364,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_1 : Between 10 [7168,4480,4144,2816,2084] 1664 1184 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2084],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120,0xc789546ba3210,0xc786549ba3210,0xc786543ba9210],1664,1184,6,364,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_2 : Between 10 [7168,4480,4144,2816,2084] 1184 1090 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2084],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120,0xc789546ba3210,0xc786549ba3210,0xc786543ba9210],1184,1090,8,364,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_3 : Between 10 [7168,4480,4144,2816,2084] 1090 1029 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2084],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120,0xc789546ba3210,0xc786549ba3210,0xc786543ba9210],1090,1029,12,364,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_4 : Between 10 [7168,4480,4144,2816,2084] 1029 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2084],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120,0xc789546ba3210,0xc786549ba3210,0xc786543ba9210],1029,0,61,364,b6D⟩ rfl (by decide +kernel)

def k6 : List (List Nat) := [[7168,4480,4144,2816,2084]]

def b6 : ∀ P ∈ k6, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((b6_0.join b6_1).join b6_2).join b6_3).join b6_4) (by decide)

def b7D : Nat := 0x3dce8cb758ffddebb4f04ed1a185486c353819af4fd9f2f28f15254ac214f745e2b725d810f0c004d60460c7a88c064471f10346684cf850b000080800da92a209262a40ea887a68c00179601a102402026a356180860610a000002941983a974021a282431a24a2a07016d3a245bad2d23d7148b781c291d0a52ddf6db52420adfdb6be594bf19aa63a61cefbf374db912c615ecdd50bb875f8c813a14558a4e4583882468cb6a1b38c5a43690f717b6d00081000a82e4081c008004016100c10113004004802489a054224006a44312a0420069288993b426a268c8158594284319a396d99b20cd2f404642f01205ba093611abf41980d758d95a9194499e0e81aa209a212433d3103afc294565d02ead6283044c20955445d219608400984728436822890040c20808009390b6102012010244d0a83429031080408c10c34c48a405080212502217e503baccc7a9012000524889cd8221c011489d858687e2185c0d0b2c3440242db82695c076c970520d5715fa708add00491620a943dc4cab4cdfa8281f4ca88554204a6357040e24232a882c9470402240727430d3d3cc01a92da695040540589306286ba21f561310a41d0b520d46be0d522b32fa3261749c20c490d80f647a69c32be68447c2286a83378b29046b41c4c7653c2d416a42a285f4a4434e9cf6090360a8a098fd5fefdab0f56cce77cf82ddb4a1f486ca6caeb3d65d8f30d43450d88ea9d0540ad0059d21415e7a0c239f3c412eb82507cc08839025f848a0979b50aaee77bddb3b4bd08ace07a2ef7674772013e10b1c6cd1ad437b9cb21f90a202590fed5e5a55a3bfbc4427b0bd750008808680c400120005060241000000200800000000320000000400060003100100083146622425a27660b132413d24de844f596c434c2bada10f10d5a70b260b3c058a1ba660845501e0444780256c6b61c46ac4c20300094f33971202081471ce8f6571319ed9d8cc00c2088082886d66000068f447312c62adc3206c80342239d21f80577ce4e2342e259084a2230b002110400440c42c044580050062244890240c20400420920018a0400141011423b9081b1314915551c46836500d870971b0060c903a62e5ac78eda2ec8b64eed556d028124003775a2e634868cb4002e10b69580240c029088d300f8c69126e8d2c774a9372a2c50c0b34256a18952e4fadc3e61c79bbdd6553ebafc744d7fe687934aaf145e799e77109200c01620061011da253b1040e9104402cba59070a1042088d2609540010b03c4a9400801e1d532812cfc8028009817e0c1576b22090411a84620062182c8515d8a89834ad3fd91e04d297b81a372896b30cf8d13b40140926b112063f67f1ecc586a68b9493d64c81147b8382039dc60212e775336c6d096ba7bd407059d00fdffa4a06d873e3bd4e4418d02

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_0 : Between 10 [7168,4480,4144,2816,2054] 8192 1154 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2054],[0xc879ba6543210],8192,1154,12,283,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_1 : Between 10 [7168,4480,4144,2816,2054] 1154 530 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2054],[0xc879ba6543210],1154,530,29,283,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_2 : Between 10 [7168,4480,4144,2816,2054] 530 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2816,2054],[0xc879ba6543210],530,0,43,283,b7D⟩ rfl (by decide +kernel)

def k7 : List (List Nat) := [[7168,4480,4144,2816,2054]]

def b7 : ∀ P ∈ k7, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b7_0.join b7_1).join b7_2) (by decide)

def k8 : List (List Nat) := [[7168,4480,4144,2816,1664],[7168,4480,4144,2816,1568],[7168,4480,4144,2816,1540],[7168,4480,4144,2816,1216],[7168,4480,4144,2816,1184],[7168,4480,4144,2816,1156],[7168,4480,4144,2816,1120],[7168,4480,4144,2816,1092],[7168,4480,4144,2816,1060]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : ∀ P ∈ k8, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,4144,2816,1664],[0xcab9786543210,0xc879ba6543210,0xc789ab6543210],8192,0,999,48,0xad807c1b717a0283801364fbd40c44cc8900a0d97b42932cab253133366801048049f00030b95ea40ae4108173040d2318411e82c44281b8e07c013046bd6e0dbf8b1160c284ad474e65d4f13116cc9200570060710bdc64a0c587aba1dd4964973ace5ee86e002002a09001c759381d488ed9548c096e606a503c410ab2e420101b400119878260acb80a458d6010c41b07d6a11b8161022644c1381245d9932a44aac83fd2d3e4572b91132e89⟩,
    ⟨[7168,4480,4144,2816,1568],[0xcab9546873210,0xc879ba6543210,0xc789546ba3210],8192,0,999,67,0x204e39fdd9f9e0408a0b60048c02c480289883e50030056b5a98eca17cd9b1724cc6156ab48c5b05f92402300081000072a20f89280f8e4a61091f5014194a316c217285034d10192222080b45860084022b0cbae855f26e674b252dd42c15130506c12619823584085c5b4120c3dacb81bb801ce2dd8b1f071d9c63262e248db4aefeb81fca0861fa5ef6ef4533e120800820d8210011432352d9643a1e35cb017802208d2af42c2e337b0f12a06874101080c0c02800401d544c2321ea0867a2958194d4264140b4a79f84e742531a9ea3259084f01101082188086f6140985213006af20e4f46892b2df3b3ba901358e8b4⟩,
    ⟨[7168,4480,4144,2816,1540],[0xc879ba6543210,0xcab6789543210,0xcab6549873210,0xcab6549783210,0xcab6783549210,0xcab6543879210,0xcab6543789210,0x9b8ca56213740,0x9b8ca56213704],8192,0,999,203,0x5046e782d167b000ede7e3f06738dca1a167333b43041e8a3b70090c814108d8b3b002010253022645e4ac358217008d00702968c604040080c888c82dcb811e9837400a200c191ec65e4192d3af9f224c3f9a09606893145c2dd6dc2a214026983d0774c4be1de80037f0a4688db5c935ef8e26bfc7a6797f5bd4a8d74cf8060908401c4000c14084085040101100068800340240158232b03e56e2ec134b03076e026525f09c5cb808ebf07e838c0b988840d2483e028a1c80f80a5682f5abbb45c0c1eb00307920d2101602e0404450c078816621030e8cd409354cb084042708c3814407221722250620c2132a001828657c51124167205b0086094763c8308dd0fbed68518ab5425a6c57366570807503fa55ad7ae0c787d34d5194118e12d23a51f3d34a2d4d5ebd4e498e7f2efb3027165d183512c4acc5b4374671d400b10014c324042802cc954149a20a701b8fcc23f27835116110014b7c0a4b16e221e241fe0988f722cf312b18bffb8f972c1da02fe2d9d9d57eff095975f095a956554ac9afdeb7104d3f5c2f9ac114b08cde7d52394e3732bf5b7ea775773b66eadd8fb3d720dbfb3f9aeac14348600010f000820040040081001040000001004880600000001701a741c153008cc748290046f08378b04486962941d334f958064339381820205e90e0f442e0889023050a7e1054436d013a00fbf87507569cdd525d9e052fd15035500821ca9f4382ad41543a048020170223410231088211084000421000c0300040420000000f43b00309130039c42d041005a21595b021a1b13371221414e0494da35450aa342280c03248f55e869b009c25726842c7afa7959221b67f479e44539c9aa8d58ddc165519d91cf525b0a21698880001021484012812800b424d22260de011e080850a74232080b7951e38411802ccab0a1790538b284100c18fe20c9013832744112d014ca121cfc2dc44187974c050ed2e1b48dfc043d5221b1ea948355be0ace0a7312200296314886b2daef87ea0cc⟩,
    ⟨[7168,4480,4144,2816,1216],[0xc879ba6543210,0xcab6789543210,0xc786ab9543210],8192,0,999,47,0x400340d481d602a54c304185e224201e78d7e01db8c84242863a3e090ce0c00402080c1411a08089023c362f541d4bc15545044804684050d70147da555a34b1ef1b73849ad58b5d029066791a105a0710a81e6b55982f91baa19a374eebba0389e779408c0010000000c4b818fd804005a3113c07410ed77093dbc003f20922401d2010e093419a4022c814f4903ab6fb370484584900c060954721ca593405a3ee9c1fc8ec0d329770d⟩,
    ⟨[7168,4480,4144,2816,1184],[0xc879ba6543210,0xcab6459783210,0xc456ab9783210,0xcab6453789210,0xc456ab3789210],8192,0,999,165,0x17c330ab3af2c07037c3906b600ecf3c6e123dbfb508a8082a06884280a109800811f188a1063310438510849a83803161c86683279060329a02ca6078832f2034322bb2ceecf57485ba1cc1e4070571cb18a98a9b44b8ce1a090aa06e9ddd40fc7a94296400aa100040010807c094060f809000200010090142002423b4e9340501a21b440079267671af41a6f1442c50800d7538c806d2307802d157272b3b54802f37d6c8a0ab1358c93a011a2034080502998208a30426d03288850028800ef30e5c0731810003c598a656807ea3ba0f5d8dbfa2a7ce1faa9130929e5c41479bc0389a644000c90af550312849090f941602c51e544f350b5bd6dc974303386332345349f35699208e09065b87a84a40bc00e10395a938dc32066b04f865334ca197ce2e5f206f67bc95f3424660b32a3572ada9d5c807a8a0343c5df11ff35ed02f67aeb054db46c6be08b921cbb61876fca4cc7aee62b0857a7bd69500000010b4006000e0080408c20000002000000003d9f0917045b4e21838b44fb0e692dffca33fb00cb5d6f289124f66fe0418c26040311982b3ceb8bcf5dd5f368084541af00b6c10667beeca4da1fc1fe590b1b0e0b001021680084068800202250048f80080ea40306808c2a6081b254c3012c462555898048a1b0313c0c243135a0fc9204118310014068900534f0921db3f4cabf099094b76979625208f8d45e02066a04640002311240408a1890442428022c00008b3c010088804a0040d8d0011b7c501ca1861273112419bbed18a62a6d86468eebb452749e00cb46ca8bad81d6371c8329c89621eb00cc1be40dfa26b745eb96⟩,
    ⟨[7168,4480,4144,2816,1156],[0xc879ba6543210,0xcab6459873210,0xc456ab9873210,0xcab6459783210,0xc456ab9783210,0xcab6453879210,0xc456ab3879210,0xcab6453789210,0xc456ab3789210],8192,0,999,127,0x399d51a0dd8cadc71bd45510f824e06206ddcc05081436178e078c82ca251a48224466a1c10300d023a0e0426181c8686d2212c0103be90e330051b18f8f94a8c94b392dd5186fc4359666bf24e3f2e46402000c0131029484001222100013222150d0848d91509204e08328d31890240145e38b1b1915a88f34823000da1252881941002846800c10bac9024225464a6a052871854261a49c82642053a47146af31678cafbedfa9e81258c0dffb38c434a0a946aa002310a1b05ac403c26817901ea53899aa6efa118452d4e95fc389134a4ce005b7612dad6106fda0121b36cca75323c616987895165950449877ac378f0403908c2df84bea7f90d16084fcfdbb60d55c08e08eecebd12b722f40440540002018010000404c010400011c1651274cb285bca1247606288341e8c821ca05aa648331f27c7849d2e6c4f5e958855518fb2773e0997c1db5d06120008a008080068282080000004020001196608e82df50f86a68d0119e39837d669883e0a8d06491b25416a75eab540fc5c94f57003a7d1f0741222aaca9dcc50238c0108420f58643110989f0045b00ca803618f22600736950ccc4008140a1fdaed495ac97289cd9f595da156f79d86e39f105344178846b22b4ebb5bc2f4⟩,
    ⟨[7168,4480,4144,2816,1120],[0xc786549ba3210,0xc879ba6543210,0xcab6549873210],8192,0,999,38,0x2454aa1baa608000cdea2832980848f112d074c40c42664a54800448028cb6a48d50a34a325ec64b109d0100409c80121388ef10c6de4fa2047c97db14b11f3b92c210b172fdf0af382be5230bfa0248e50000a024026a25460d863950b593c648478636c08007400050d84262b290258321358d90c72882608880e93045c9f00ec217a607138688b600⟩,
    ⟨[7168,4480,4144,2816,1092],[0xc879ba6543210,0xc879ba3546210,0xcab3546879210,0xcab3546789210],8192,0,999,130,0x1691c8db2fcb1dc061da3da34c829e76f86a04258aaa8c0b90225f701210400784a120a00c01109800a56801c3412f921262772c56299c09ca99b208a988ffa407b7a7fb86ab592e8162d42bdd9d9525592002018c0800220242420104000002a0227e1b047092165e05023d3253057347007d4201227cadd49a91d96725a642d5bdd801c04008294cfc04a949602920180010c804a5487428c0d410a0a6e5a371577b1c02db755f3853f3cc9c6640339d3c1809838972cfd936e304d7121403e102e0a874374007045e909aaa2842c92078c3d1c5c665ce346002c3f42de75d57afc21a3dc06ebe7bcf051e50a1ca5b15b0da5a4cd753e398391a3ae96dd2131a9e0dc8559bd6d2d7beeb875513ca04053e7df33000008080002040420100020401008803d688dc850ca04a811c197312f703dd785c152064e04069d996c2b9d32862f0562d430c7008543e1ef0a88616c92b2912f080841449c0c0014a41080cc000800003c554420d85c859080484f4872283388717941aba21429e4253a14031eca5ed772ca306a5d55df388df22cc3fec8a0b0e60d14028007096828c10a00019012380864982f1eaa3921a10e2c7f8c020a3165e24d50450a3083407284a779bca0684e20c389fce7934b1e372f16d0b8e8d4f5b9⟩,
    ⟨[7168,4480,4144,2816,1060],[0xc879ba6543210,0xc879ba3546210,0xcba9873546120],8192,0,999,67,0x53578b2000e505c993991ad2928e81ba540010a1a0822440905c64b4d62912c62d45edb8927a4df52e10088e2084c2102051c42e096864883291469d454d8895817ea02a00443300008488aa8964109a6da948a38bc5bb1c5084d00605b8368888c5c4048e4179a86efc0d784f4e8964ce380aea9c84f3d796fa034e5d7bd0612124a55f925230eff8a7f11a8c6400a208100010000081431e4c2c9d40efcf2844431876b86b94fc240832cbc062e619810200a1200840480b92242b912ab09234a12648130a84588076a4a71c80691b2fb2068a510945825151af263508c2012194f06491246c21ae4617d46cc5322f580060⟩] (by decide +kernel)

def k9 : List (List Nat) := [[7168,4480,4144,2816,1030],[7168,4480,4144,2816,548],[7168,4480,4144,2816,518],[7168,4480,4144,2816,100],[7168,4480,4144,2816,70],[7168,4480,4144,2816,38],[7168,4480,4144,2816,7]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : ∀ P ∈ k9, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,4144,2816,1030],[0xc879ba6543210],8192,0,999,29,0x19e30b0132c461160188f7808b8cfdb67dd81400088648203a12f8400520104b20eb6d229f26adc06610c728d45900b371f928b46053e10134b3bfd1b7320003036804c6820f883b30e2d1b100802006cada95804977c8bd4756f0a0845528129855d1ffcde92a5450⟩,
    ⟨[7168,4480,4144,2816,548],[0xc879ba6543210],8192,0,999,12,0x6bfa75000864adb22415145a2c302858304c2b3a0aa342ac44a400847a2b05f60009a9840b0c5210d38a94d⟩,
    ⟨[7168,4480,4144,2816,518],[0xc879ba6543210],8192,0,999,4,0x150b728dd025c8d8f128801cf2d74⟩,
    ⟨[7168,4480,4144,2816,100],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2816,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2816,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2816,7],[],8192,0,999,0,0x0⟩] (by decide +kernel)

def b10D : Nat := 0x59f49e898d1e8125f0527c63d363eda985d98ddc9f770de3f4898de04ae2fc1bed1616dc5de6fb5304ee501c4b5bcb7060115b11564224008210201001e8204e424140040013210e80c0a2820520980240a2c04930e0890b0f405260c055314220e99015c102ab7da91c7a457e0208c21111d3ca3f2998c02fc5a980ad52ecae8349a366d022a2420417958085d449c6a833523f987908f4e32e85538286bb9eebd77c798da815577479ef383fd75e3290949db31949f86b88e31fd12a5865b923431f00518a319e538f518d368f940d46f7496987387d17be5adbf950a642a664ef50cea570d30530be98ba4115708bd23b091080010500200812030082008a102215485b88208b1046820028411040801c006a44090400000044401050a102024844090a961c05414aa8b41e289c2c115a2c12340c20e894e50f13227140c4c6d85bd093768f7513f7f1772495abdf839017980983c2297b19c114d170c1a4561b56008c01861493b22591b058e2262db18d80466401e746843ac414340c72e624889eb084050a053745505161e1002a5a200204180710605100150088297094818a96700b800228400603c02d20330192209c29826c109d4107151151004d52b483af9228ff18e2641eb413a20a80e029808131f80752b236f21f85ba4bf89e088b09acd0292efe181e294864f4b228dc6c389798d324ed4c62d6c2f4c197c697607215a00e6dd09d22e005508d7e3beca020eb18127c021660a37192332c255ca8a9578882e4110313a81ceb0bf58566a7dd44abf281d068e0d83342442c461b1034e00c5dc220ba381acae01ab064e542b191402b86fd4ae4803cb016c8044a75161362b160a640a031847d1f008bba09240a09c74205ea3028703955929a48571854c0b3c72e07b32ff9a4f2d4918e81741d4f0955983117800e0074416a809f0b56e815d9ccb4bf8b6d9cb7db195849d87dd19595d439dc75ced66be179e3e40f3fffafeabf66a10fdfedfbdeef1bad5bc7389707bc5ebb4591c512e7708c5b6f1e1640f43a9181f328dc22747b9a0a237da0b30d27e9af4fa3e4b6633b1100af4ef8e7d7ae647b2effe23c8a112f3c425884407c038a79ae3c72a7b9cbe8563acb2f9c7e667a3b4592681185fc37ab0e57b833000400200000000288008210220a39000088000008414000022828000032021004410083404880800000004008008202963a56d38cfcb4e386874ca88882a85deb807c955422c645d3aa22a717e1ba9d746190ef90662243165c0836442740b7b012248550225508c48a4d91245592011734d256e6c2eac272215b419ace31a085c290b5909e80ed5614624eeec9d012806aa877ef8c20d2fe3abd86e74ae04023ea82d395801c10e4e681aaba0de0f640299216b24d0a102ff33fa959ea5f3468200e5000028220108082c0a00003028065000aa0061094402350801821282a012100002101016c0b21041000400405401b9414517ca911158f65a3e38b8684a72256ae20d809c1408b950950c3ca822190d13d40d355022e19de0913a4a27d04602d06017165835498b164c940718150a8287d902c06bdaccf521d61821207517933fcfc0180500193692b10f2cf6268d9fff7341afc0d9495102f54fae94fa240b6fcfc9691c71c46e1d5ee63e5b7d33edd3e1b05c88b6148471148fee958367563282852482914141260480408821301384e1519b1640900881810bc1020a0320ca45054811c1012008c149882705021240810f4b492dc40250000796ec99c0ed8543c54c0120e5d6244242020c909a8ba2831b1424004a1158a1d6ce111c1009a13a46205128926c630c2cc7d9bd30d4b3e1344c1ad50b0809034cfe7eb411b154d66d3f8d98694a610489802573dd994746ba034522df9c5a16ae7c8782d307463c03706c8186a28435977a2d2e6b11c35ea6340d2bed929f667849e3f9dd50535

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_0 : Between 10 [7168,4480,4144,2564,2336] 8192 2177 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],8192,2177,3,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_1 : Between 10 [7168,4480,4144,2564,2336] 2177 2066 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],2177,2066,3,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_2 : Between 10 [7168,4480,4144,2564,2336] 2066 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],2066,2057,3,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_3 : Between 10 [7168,4480,4144,2564,2336] 2057 1284 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],2057,1284,5,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_4 : Between 10 [7168,4480,4144,2564,2336] 1284 1153 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],1284,1153,7,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_5 : Between 10 [7168,4480,4144,2564,2336] 1153 1036 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],1153,1036,10,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_6 : Between 10 [7168,4480,4144,2564,2336] 1036 162 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],1036,162,31,387,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_7 : Between 10 [7168,4480,4144,2564,2336] 162 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2336],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc546ab9873210,0xc546ab3879210,0xc549ab6873210,0xcba6789543210,0xc549ba6783210,0xc546ba9783210,0xcba6783549210,0xc546ba3789210],162,0,35,387,b10D⟩ rfl (by decide +kernel)

def k10 : List (List Nat) := [[7168,4480,4144,2564,2336]]

def b10 : ∀ P ∈ k10, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((b10_0.join b10_1).join b10_2).join b10_3).join b10_4).join b10_5).join b10_6).join b10_7) (by decide)

def b11D : Nat := 0x6f23eac9a872e1b760ef12dce1153528ca7bd4c04cada39f49e21f5c6ec9f6fa9dd834baafc8eca6622432a6920094144484481090c066049095014c06a01843896220d8f8852a9868c114c2bcbc0605744210121c4aeac45e60a98347804a49d28b08e206e94318063508c0dc0408404c004400c0d40af1d95fbe3c8443a6b2e9b1b6d9b5a5bc63e9c70b29f912fa9eb8dc0654e4dd6e639bceabf75b95ab47f3867ef58d4d3b96bafd15f84c3aecf401b6e747f5be7b5713c4a90263e313b46894fb69c000acb200a2b1096c0058240330401104984685044000420018040801b80c0a0604048001180304de04c0254650a024b4e1066c2204480c00ae080eed9d4f5780c2e04a011811361a3a4eb898cf1073712487c5c04b40325a0827cccb6e2b024a870bb1ae4989f876092ae42c0b0b82be2775c04bc02283292201342121042530145001118ac08394108b04008281523240a048224c15c090c01420cb574f11306e20b2b5020420d2ab85189d01dd1a93002e9180480b4306432016086203880e9290cc0b2ec7300c41968165ba1ad35cd87e8200bf0d0111602b44e46a9aaf2ad3672bc50e0644722f6e6455e3c13ea35582170660c6db3b62c08105090036549647803ac1ad6361080a398418181923280a9d8708b1732e821abf56e65e52430f074c243db07bc0bdbaa8cc1525249bd2659f899aae1e42bf7896c5fe14aa5109d581530a6a467c6ae93a6067d0341800211f55061bdf3030a909cc4414001f0eec4b7c7afd089c06149db11f1a0eb7349b5529b90f33f9ac36af56d86be31d0e5be3af3a978436d1a6416c809dd411c821caddf7b15d5d7a1c9bdd5ccac899601b8d80a122689a5aaab48aeec2274f9cb73563847d8cc5d7d48d3829861a8dddd818e393fb8f7018af089626a028725fc3153202fd8000020000004000402002000004001040001c000800006008248000000001000002000100000015577d236df8e41a46f7f95f06f202c8cb93e8c784aead45dcf499e51426143b49b74f8038918892124446ea47d22560eca8820fc912463069281e99464520951884031ab2bac18e7319b3aebb7b5c841e954ed5d240f8d054d72a23a53686d090848e5c710428c605ecbf658e210cad9170828285fc006b200080b088114020083404594c00009520000032c8100201216043100088080b021400c01d3084213d4ed25c6ba4b031406c6008c680d8b6509b3348e8fd581282643b151148941610acc120bed144dc1364a428232d4f70839a282108b2a84cc778531e1551c561a3422c91140e0ad40933de0de5f33fd3a9c71841db040177869bcd1a7157c463a2fec7b8e11dd4de41832c42c283992de12031add806030e18d1003140180290901880101c051100350800d4e20304488185000088d00782d8400009547e2c38ca0a528e49e51ada118e5b70ae2a29a20ddc02c6181684cd9e372f5cc2ba1501ce82ed83d6a01c32a699c55e69e66223f6a7281723f150df370031cf01d679afa39f5e479ac1ca6f29048360e59bb104c93efb58517cb38304a1e61783af20921d553db9e27d05fe2e7d5834eebc9a7e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_0 : Between 10 [7168,4480,4144,2564,2306] 8192 2057 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2306],[0xcab9876543210,0xcba9786543210,0xcab6879543210,0xcab6873549210,0xcba6789543210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xcba6783549210,0xc546ba3879210,0xc546ab3879210],8192,2057,5,314,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_1 : Between 10 [7168,4480,4144,2564,2306] 2057 1156 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2306],[0xcab9876543210,0xcba9786543210,0xcab6879543210,0xcab6873549210,0xcba6789543210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xcba6783549210,0xc546ba3879210,0xc546ab3879210],2057,1156,9,314,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_2 : Between 10 [7168,4480,4144,2564,2306] 1156 1029 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2306],[0xcab9876543210,0xcba9786543210,0xcab6879543210,0xcab6873549210,0xcba6789543210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xcba6783549210,0xc546ba3879210,0xc546ab3879210],1156,1029,16,314,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_3 : Between 10 [7168,4480,4144,2564,2306] 1029 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2306],[0xcab9876543210,0xcba9786543210,0xcab6879543210,0xcab6873549210,0xcba6789543210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xcba6783549210,0xc546ba3879210,0xc546ab3879210],1029,0,58,314,b11D⟩ rfl (by decide +kernel)

def k11 : List (List Nat) := [[7168,4480,4144,2564,2306]]

def b11 : ∀ P ∈ k11, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b11_0.join b11_1).join b11_2).join b11_3) (by decide)

def b12D : Nat := 0x41a86ff2a9cae419d8dbac173b6c5824b534fb86ff7afa6f9d827392d1a81c5b9fd603f343d4f8b639150468243bb8841118201a0422623282d6f05885aa8fbaa2e5084a36004240a91c100310cc1035813000c1321111c8a919115804442173580241e91e050c1100042dc1607de72f851021bb104820c29148fa93e9c3cfd1e4a37b3f34babac481520380fd207ee9dd123d2effda26a3b75a16d5a1dc66fe4e7d832c34d3ffa162ee749929fce154edfda0c3f96b0c2bac17c5bc29da725e0405b40af32cc8611700415804851085100470480800105080000029047800070000600800810301120140400402c010208269a8de9288488b78a3ec991d7342c459024098009ca41b70c6403002172623150ea16e51039185c171ca7aa70422022c286266468c80f0ce3d0d4c103566856cf9c32c37c8ce4c5b4141d5825210f4c60b80c0f606723cba22604e1558218206048842d8711911882db8995000c0cc70a60221a00ab418b86d188dc0722000801045e42029558d0476c84301a0319a1944005121b509ccc3c4252415495229919f18236bfad10491dc054e5ac5ce44ceb42e6580484509a5d485899ce11baba899836cb6c5f92cc3bcf853a8902b30d1205a7f29f12b5c137c2b37ac63077f07050aac90c6ae24364f7e57b5906224a6165107a059fd3b59fa7df3d1869624db7837b54461b67a066bb94c899618d84598356f4112eb70cc2e40448437e5fc39e9e8000b0a09603268b31004fd5780608d844106b229553c814232a3b2402de4843722b306d04cc61d4dfb3f5a26e856e0980377a87ffde257e3449a787828b5befb3454a42215573e8cb25bfafae0428239cee831fa4fd60389187fc53996c6af9076d094483541c9379cdaf37d19df03ec945fcc18263d9b9f602970467763fcc5441a55cda5a61e314ef20e5c87f524503d3c3f58cf1c6837045410111060440144000000410000000018800110480022e000240000000100200000000240008054aad90922a50cca2e808cf7cfa0204a724889609ba1ec3705971433f695f981e08e693b392f4fdf669a0e726a9940b48a9810708b4d83fd6a1a011624200c6940472183d9196928b02e5600298bc4a0ca28a9af8096660b4ae3e17d1039337a3131004711b44c403033350c3b4c5d61302ea6d29ae628948c251000668c89228808a6a02181411080080062090106180c00e1041811224100406c02080220821580801900509d8008015016368aa8b2188081c455338e10cc8f8282a0a8906809aba49a202d05154a1d024100041068814f111510024942f7a67f114663459e2009a0edb656259bcfd2510543161c3204a7761b82d3e37e30fbbaff004e7b961f33c1aa03dfd163a80e10832d33a1f0d29d1d7a059bacee674b88181840034044040044041008029024871a91004dc041a88220100104008a2088140005198c001b99d890acae2cc8f40d08bea96d3148800e091b0d0c06a3818b3409d12e1859239c686bea39945561155e52b0a98f62098bf83a367e581373f6aa460be01c72b0f297ee163fbdf7ddb5aad55a90042b6c528d7412e12835912d753ac9f413ef9b6a26654e47b8297310711a56687d00818306e9455b625002d8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_0 : Between 10 [7168,4480,4144,2564,2114] 8192 1281 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2114],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xcba9546873201,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,1281,8,322,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_1 : Between 10 [7168,4480,4144,2564,2114] 1281 1041 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2114],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xcba9546873201,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],1281,1041,13,322,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_2 : Between 10 [7168,4480,4144,2564,2114] 1041 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2114],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xcba9546873201,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],1041,0,64,322,b12D⟩ rfl (by decide +kernel)

def k12 : List (List Nat) := [[7168,4480,4144,2564,2114]]

def b12 : ∀ P ∈ k12, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b12_0.join b12_1).join b12_2) (by decide)

def b13D : Nat := 0x373296eac767c89b9e91bd974f2a1637039eff9d654bc14ba495ca33bbe6c33548821083214632242b12c393561dd8891bcc50027250013118402c589100ac5163c9252e63306118430a2a788045a80cc8a740600330906250a0c272f5bcefe85945f3fe08bf1d18bbfafd115bff17699b0531972d1f13ed99c97da32d65ec2b320d859e5f639c4ef7d2b427814532c45b88d1dcdbf1ae00000081088802880120200840e8c0048000cb0c901000146115100080cc137e7f93bcc5534df0b124d86001886c40f0413cd2922d1881b8330a1d0cbb283ce6e9404f424a6928f8283110512691734c34bcafb800caa09c93320a404d007807b9801b4ce04e26ea0e1790037f2cc6624902508438c072b2085f6838e0560119b904462c0244500803da0000c26660bd605c604ce3035d2a2c63f876d26fed1834fdd9ec737eeaa07d6e491493bd9344687a8070322a89fdc1e386d43aca4d0520903085513483d327d690ce249c9eec1e5b27c985249d2b2fa6654aa89e97f19f2b3350b66b27934a09d75188a5c0a18041d0269bc0d406e6c804337442a4e718a5e583b58313bd92900a063ec1d78f23fb0d392da5798180cf1ea9ecf6a2997614a2309e04283c9d1ae8d0ed25b8fbae06775fb3cbbc7874c0c66d5271a213943f85f6b9143f91b770172d91c97e631f890f8831f3da77c2536f26ab5a1ab7dccbcfc2a0230243fb331d31000004000000020020220800000081800040008000120400002800040281acda5ad4dac1895d17057d8d6eaadb830d67589e7eba1aa429b49688775aaa2fff834f811aca284d134fb392c5e0cee1a8f795bc15a9bdf40f160945a3376f25b4f3dda14562015706ca41b02dbab6400d899082076d4cc9abe1610a0081105224c0060000008002c1a000906300002a091069113280044209b86755ba200083f0337b58d30b0280ebd9030e91656c92e498301f58ac7ceb457340308921ae1f69c5a62c5240cb46610afbc40426886ecc052cb1551a3b0968541d8ccde84b5ef5605bb2f10bbe4f10b51e82de075645db28b881a002548290d1002424093029f956043810bf21d61080d50932d1a022939393fe60845b4909f4c6cd82f0818a607030d03482129c001d11481635430b22c99e4ef250672f9c2e6c6f00085abc1e6004ea9ed0b20a08c225ddc2820526f669721276b036a2ad82138409bbbc0ced9d7ba4756c2d2b56acbd6fe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_0 : Between 10 [7168,4480,4144,2564,2051] 8192 1090 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2051],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,1090,14,242,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_1 : Between 10 [7168,4480,4144,2564,2051] 1090 0 :=
  part_spec 1 10 ⟨[7168,4480,4144,2564,2051],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],1090,0,68,242,b13D⟩ rfl (by decide +kernel)

def k13 : List (List Nat) := [[7168,4480,4144,2564,2051]]

def b13 : ∀ P ∈ k13, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b13_0.join b13_1) (by decide)

def k14 : List (List Nat) := [[7168,4480,4144,2564,1538],[7168,4480,4144,2564,1312],[7168,4480,4144,2564,1284],[7168,4480,4144,2564,1282],[7168,4480,4144,2564,1092]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : ∀ P ∈ k14, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,4144,2564,1538],[0xcab9876543120,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210,0x9b8c526103a74,0x9b8c256103a74,0x9b8c216503a74,0x9b8c216053a74],8192,0,999,158,0x1954a7c0feb4a61564962673dfb3478e10b9f0cc80340080130018008845dd581804500800014101e805489881dd13d90a888214058ea7c6d98262235dd9d20bd4127ad305fb8966d4b17afa89f961ed37c378860cc73c24f70c65f880eea057881c92048009808002060308829841000008a042008001c53a014cd445c5b3d00406030cadd454d25d483415c700240f4d1a0523461b4460e615e210668c448ba088c1a11804119421308910d080c0071140e8d05888a10382a30124430c1314acf8de8132c636c9209adac3c71f0c2c10f3a38356d76f25b9aa1008444620dc4741097148b2064d48151409cb9026c2e3ec1087739925477750105b699c923805daa3b3e958963b81b9680b12af18235caa1f4565a286a482a2129d4d1fb56f029e75c3907dec8046944c9437046589ae490684455016831fa589daa910d60d47617eac806a3f25a5d82a9e0c453732200005000200000001000488000200000205000074b2e29e234d47bdbbbaac15ef648fda32cb237d44290ae083aeedca891992009001841cc80636052c62a36d7d3e92af16ecdca8ca738af3620e2243201030a84001300a0b10c07006000000000322d1103f184c2eda39948200740b0625db74c55038c826841578c5482a530670d81099640d2cf60522b3c5b340f2006f54fcc84bd59d489fcc8363610030600020000005100462a2105080000220c0039b06692e01de9f22bf4a35252c15cccf814444332c8a4179e53c4ee6e4a8fb5029516bae8441339ebf74a17ef67168f15ef2077b9b771413eabff7⟩,
    ⟨[7168,4480,4144,2564,1312],[0xcab6879543210,0xcab6873549210,0xc786ba9543210,0xc549ab6873210,0xc546ab9873210,0xc786ba3549210,0xc546ab3879210,0xc789ba6543120,0xc786549ba3210,0xc786543ba9210,0xcab6879543120,0xc786ba9543120,0xc789546ba3120,0xc786549ba3120,0xcab6873549120,0xc786ba3549120,0xc786543ba9120,0xc789ba6543102,0xcab6879543102,0xc786ba9543102,0xc789546ba3102,0xc786549ba3102,0xcab6873549102,0xc786ba3549102,0xc786543ba9102],8192,0,999,148,0xdb78c0db45dcd26ce90ecf5c083b049fe03ab45c00722804c4c46b0aa9c30d4801221048808a2370c80f922308025401c72936a08a6a633b6dd4f9a0cc3e1924d08dada292fd64c176575f2f62603b7650c47edda424566f3e22a08838306b8212000889409069a0309102188000007cc90608d877440810e04170a68cd4239843d5c3947504c42346904e1257470299036bc2aea110406580089a0f37c228089a10082821e0112aa831252c66110001c574721c72303801fefce7dce9dd4bff1ba2e4c65a110ecb95bb803990938d227f7448f8030077e64a8390dcb021ee8404236ab87bd03f4e083d9ba2471495a463496d3345c05b210711ae3028e4678c814135bc28065613f454334bb9357acb8f96df077b238fc45c69f7d391f8658c657a4baba31c65c21a7e01d1b7f3fb127a7656ef061a07ea0ec410084881040000000010001000000014000800200b10e40c7b6705cee51e69c0b78eb4091563338410c800c034840278840eacd5e107002b7838646a2ee73ef32a1088435aa2801bb25ed45880004100208110010100483040611000808846ea31eb18e0cae966c4e2189ac98677816ba4215428b7197080a63caa824eb40a4ec547a0aee65b085c74f4aa2fd162bea0b8b3998e8b305c1684200821039101051580400061810c08c21e15acd34dc302292984a760bd892029141e6390d0e0600a0ebd0f8fe8d668a49d1087f270b611eded91511089e0acc0f1d5b601d48⟩,
    ⟨[7168,4480,4144,2564,1284],[0xcba9786543210,0xc789ba6543120,0xcab6879543120,0xc786ba9543120,0xcab6873549120,0xc786ba3549120,0xc549ab6873210,0xc546ab9873210,0xc546ab3879210,0xc789ba6543102,0xcab6879543102,0xc786ba9543102,0xcab6873549102,0xc786ba3549102],8192,0,999,154,0x1ed0d56cfe2507370df1fb6c836e0577268787c8a0800d908c08a350e33d50f063000dc8016181864b4488906cc620c5300b02a533ac0c9a8293403f854ddfe65c81f3b6f02f4e610c64701adc88ae5f2602a7848e4ba19f6d24d326bd960557a02054010a824294640a80c010000000480145a1428041214e605222915e4c31b448cf058b2e9535d292e753c916002a40e0b898cedbeb6442818680218940226844082a424080026684d0106060088498252105a4ac814e494a82200882290284389fa09d7ac9b0ac960a481f4505f032a964e23319313f86693f8009cb28b05cb2e70809e8a321142285a5805125158e47d45bb69a3cc0dfd27072759a878c4fa569400724f226492f5b696da5193f350b8da99f5d1b268eb99247309aff862900886c006cef1a77d0d14613ae9f28531f510234af062419f4d793aeda521d84cb2b99784baed01000410100004008082884400005100000a02a91c6439fb652472d90b5ca69af929be952c64534b29b096f1b3019371411a31d0c249ac695195c1d56e9094fe2275ec4554e4a44202fbe28585805222f880080501000642280000402a94200002496601d0f8fca10f3e6c65cf1404440287d3b68a9580719a05236e96985542db8aa016086c14b6341443a64aad0ceeac2d39bdc8f5b62b287140888a81100071a3104940472a0011588ac9466414584f18cec102018400e6006c49a0454c0202323b5c44e3e0e396b53eee915a1679dcb191b37bc08c9ab1814459ac3878ba7ed1d9908419c4⟩,
    ⟨[7168,4480,4144,2564,1282],[0xcba9786543210,0xcab6879543210,0xc786ba9543210,0xcab6873549210,0xc786ba3549210,0xc789ab6543120,0xc786ab9543120,0xc786ab3549120,0xc789ba6543012,0xcba9546873210,0xcba9546783210,0xcab6879543012,0xc786ba9543012,0xcab6873549012,0xc786ba3549012],8192,0,999,126,0x2129460c984f42cff717d1dab04d0c1c38b0a00eb01444001040a548a5a810401c08738424a0451290886015084024e6ab491b95600234a24126105a07268ad329ef634cc060652cb251f579cbd7fc00002424093a12442400000401020202183f4f679115266a4a762f631253b5e01b64b5a7204cd23c1077ee2789d314d68a80806081e0cce2109466301008268401f0d61468780c3534080717becf077c574fc4d084e1846e18c7c709f525192b091f49e324c00142a2ed586200263204cc1cc00be80f7a55d053107ef8f438ea2880eb01a818c4711d184e9b3c16f8e5bfe1904bf2c81adf65432ee8e63bdb2b2a4e2963f648004b063745f9e22465882f00cf21d8350a7fc23db8fbfca2240000000008010000042000001100610533d013bb08306b1c0467b62d39a40c8667887aa50da9537780ac7bbe2e4702c892d6c53ca7a6c1be77c17b2bbd0226500481400c00a012c008000002a153042cc55aca44c130b4dd9d52c8e51ec58856b0499d21f404010a2b790091065589f0b1eab5006bcbe4feef8f92fad4b00022803018211800d800683a00b0883e0200bd239a1a11d095ae1a04e920a00b6127b18e6e375360e941a8cf20f9144b176be8905300ee1530d5f4ddb5⟩,
    ⟨[7168,4480,4144,2564,1092],[0xcab6549873210,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,0,999,157,0x12bcf883763d6ceb5fcb39cab9d29b3260623ef2680f42442659305c04809023549bc1cc644a0d408b85895ecc161c1fc8fb46a41b20e08894a985cc050d23602a64a02189814cc69c803b23e9917bdf9f6a0b7f414532b2df196bdda4ed6d3e2e92e010900002a04a1d002004000040240000141388113139bdaa58ae13c20a9efcb5c2dd898b56228c92483d581640288d41d470d8eb3063fab2290d0041700514816490052432231800682048810c941c0447155944113f545260a12ed48a8409f2801fb5962b906bdfa6670538b5b4c3873515dae571420009ca448a0449240a024d02d1c101d1b6a10a36b330810b2e7fe05fcda010c3bb642a0b44711807d17dbdc4f6848bcde2a640a3ab36af1489027f7f968204f3f656b9457b3040c41936a84bc81b394bef770ccd67ae956d770889c800090fe142497e4839931ec12df2dd26270dc45004f4adc1b90100000228818000004084090040d0000004209917e0e00e8bc3338744e817a238707ef68014a1258c47df74080e0419228a252540480073d2d5c0015f67d80c8c5192887835e1f97244eab6630841420c850105802028100004000040983000400005e298148400da0c8e33ecd613a983000cfc040c2a704e9530014721095ccc4688aac0c18e841f69ba651fca03aadc6ea605ddd20f13eb140d3474c024061000313e7e90419c4794029d680149c0983456864fba720c0b39f101c21d821006d101a02576a48832eb16f6f43dbabb702666483c0043e0b368e02d3dbbc248143c016438a849be8c25829⟩] (by decide +kernel)

def k15 : List (List Nat) := [[7168,4480,4144,2564,1090],[7168,4480,4144,2564,1030],[7168,4480,4144,2564,1027],[7168,4480,4144,2564,770],[7168,4480,4144,2564,515],[7168,4480,4144,2564,324],[7168,4480,4144,2564,322],[7168,4480,4144,2564,292],[7168,4480,4144,2564,290],[7168,4480,4144,2564,262],[7168,4480,4144,2564,259],[7168,4480,4144,2564,70],[7168,4480,4144,2564,67],[7168,4480,4144,2564,7],[7168,4480,4144,2336,2192]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : ∀ P ∈ k15, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,4144,2564,1090],[0xcab6549873120,0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,0,999,161,0xb648c1d314d7edbf1b2deb4e2bf72eec01b03e8290104043411e98342a01d04f82ee90ac168b8b0197350ec20c5033608a6f1680120096a1140800192b1c5647af6018e474fe71f4937f4f60fabcdb6a236d7012fd7b53e345692782a5859299ea4b7ce2e04003080814000a400333a2040802040002408006d6f241a290a832da584222ddf260fdb6748739c7804021a4288495645a000710481f7e14024cdcd0401805706d4c2c3361ac018c002630f1619022a258a00843484160c44f016039daa087060f15ac888e1c422356e8929af63652194b6ad8a59112347d17e164a348a1da4c202602cf84c5ce8b13300c4b2c04442011ceb4c90ace278081dd48c91226b8a058b1426b200e84759efc82741951895f132f63ce602a48c1af1b7cab6c5965564b257a7bc44a850bc52048d1227d04167947d0fe30386ccfc21297f81b7159f62c279bce76bb9fef5c458b6b171ccff6bd0002000856020000160000a0c0080000060009004132d520d472376da0cb5a2194e276fec0166a6ce4902bcd2235092a0237db028bc4050476604404386380de04222443952152a9428e42b640227098a60004460400201102a40c0011001801080008020437f0803074a5e64e8dc906215bc0bf01c05898fe5b18aa005d43e00b06e4060926a85a916f1c7525641aef36c60ac1884f03b625657bb1074116ff08870a6018325404228040f00c8218e04004802800883a4372c61538e2bfdb85e184500b9e8484e9d68b3102d9052058d16ebe33f85739ddece406f7cc3849eeee9d4ffcc74b11e6b2beec60cb1b7a36858⟩,
    ⟨[7168,4480,4144,2564,1030],[0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,0,999,128,0xf3a1c30325b50a72807310128e1d26d2b9354b652002102081209a062e01620006c084980cb4c5d4581f01f090c69ca0f671c0905ac1c88e100009e1f1f202d385e94f510d5a568680d35a20a207240004080004400180080042050801000248cb76bd7bbe1c6be47bace015ce7c582519618d63987212822b21b20532520d3670b0c248828d2100a1a2286600a777010f0a1c32357258db561086991d0080a4289d060aae83fa563d02275c8c2a8b182e80a06a88812f85087df90c04c0c72831fda18dc5ce51b1832685def8891eb0db1246574c79f020a5924ae36755390e62d4607c727000bc1644e742efb6ec85e6b1c42b9cbebd41639a4cedccdcc36df49b0cfcfefb7d376a6dc479c105459327000100000000000022a00110480006801574726a4afa78af4916368f32600850db3a20b9ba027d021d50f806a5f7514857800d35eba6b6258d1c86c4139ac1488800780800801063280000c048d294a634c30121796fc688569f023887082280049404536f2aa8041127e426b12c01c8a26c8b8de219b1323f50dce8529eb40a00701853818218147008210720200181288d22082c51c4490cc394c0caccd0b10b83b65e7e7cdf03c2a7d5f9e6512b7c07e4e3a882e8a5a3b1f54ec8d355ec⟩,
    ⟨[7168,4480,4144,2564,1027],[0xc549ba6873210,0xc549ab6873210,0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,0,999,121,0xdd75185c3bd300d2ee86cf36336fec500a03f0aa98022a358005782f2659800a16060802e0e0010d0502200881050f2393f45e2f14ffdb7e52f412293d5ed1345514685ca16141960fbe6b618000004100040821110008000000013272c91e7ec191a3626c899b66feeb83c3db4a80b27446a0b990314ec08032e068112c0d930564000408a100048206c9b349d1262c4de9f1f32f6efdff52d59efb254afda53f43cf244480b62a7ca1d0d1cec4324bf712604b014692e98cc5951895450800525d1a5a1a74c0440a612181907a828a8448128b398a803b2602db18242bd52c66bb7af9d326f224c7f541f58abaca8ea6c1481c985c97f9cf8da037282a39943b0100000200000084020009800000002b40bb960926139cc6d8f014c2733aafbf6a7076ff6e06dc1e0d1ceb26afc6dc99d02f96586e1634ae46c72a8840330100a000881462000430000000012244570f5aa9d0c633bca33989642cc11e03439e55e2a71252f25127996bbdc0a79acd215846965faad41e944d0b0020028020408a191063841080202a0e0d56b76dd1b81231c81dd62feba5023d438cc4e71478470103015c40974ffbcc2f3ccff7facdf7ba7f377ff⟩,
    ⟨[7168,4480,4144,2564,770],[0xc879ba6543120],8192,0,999,17,0x45c7a4bc04a1670a25c3b926390cc11400096002046bd7a42d18c92470a7572267ab2a550010430332a23a01c10924634c859449619040a48005d60cc33⟩,
    ⟨[7168,4480,4144,2564,515],[0xc546ba9873210,0xc546ab9873210,0xc546ba3879210,0xc546ab3879210],8192,0,999,85,0x145a31b8a19633c87276810659894d4880b44013100e840014102b9810dc0528905fd5a32ff50d608a9edda5921b2e99c73cb2374010180200000000203000405a17eff9f9b7faf66fed74594801b833492071a2861100000d0001680750809027abdf95f2f4a3c57b7a7af3b2c8c6eea0f28bda1036468005248b1a4500067c0febb2c2d9237dc3cecc1a044340804a1040104e51b8f5248b6f17801e929877f034cb8c866b5f3d1b2c43e03927e9e6678d7074bb00000008002108100000010bdd098fa867152b2d1355edb6398e9410f8f0f7ee011c73058b00285429780b688000a0000200208000248aacd8fd028cd8a3ad3024d048907fa37db1d3c7e0da229b9eba99e2d40d9c0210000000000803008405295ecfddb9ee3fa23bd7649c31b992325789b701200b8a36eb7d59ebcacef7f⟩,
    ⟨[7168,4480,4144,2564,324],[0xc876ba9543210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,322],[0xc543ba9876120,0xcba9543876210,0xcba9543786210,0xc543ba9786120],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,292],[0xc546ab9873210,0xc546ab3879210,0xc546873ab9210,0xc546879ab3210,0xc546ab9873120,0xc546879ba3120,0xc546879ab3120,0xc546ba3879120,0xc546ab3879120,0xc546873ba9120,0xc546873ab9120,0xc546ab9873102,0xc546879ba3102,0xc546879ab3102,0xc546ba3879102,0xc546ab3879102,0xc546873ba9102,0xc546873ab9102],8192,0,999,8,0x769528edf708d7a120dc9d9dc0114529e0d024000f00e4c9c800d5a933⟩,
    ⟨[7168,4480,4144,2564,290],[0xcba9786543210,0xc546873ab9210,0xcba9876453210,0xcba9786453210,0xc546879ba3210,0xc546879ab3210,0xc546ba3879210,0xc546ab3879210,0xc546873ba9210,0xc546879ab3120,0xc546ab3879120,0xc546873ab9120,0xc546879ba3012,0xc546879ab3012,0xc546ba3879012,0xc546ab3879012,0xc546873ba9012,0xc546873ab9012],8192,0,999,3,0x3101083997b0c2368c3026⟩,
    ⟨[7168,4480,4144,2564,262],[0xcba9786543210,0xcba9546873210,0xcba9546783210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,259],[0xcba9786543210,0xcba9546873210,0xcba9546783210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,70],[0xcba9543876210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,67],[0xcba9543876210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2564,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2336,2192],[0xcab9876543210,0xcab6873549210,0xcab6879543210,0xc549ab6873210,0xc549ba6783210,0xc876ba3549210,0xc876ab3549210,0xcba6879543210,0xc876ba9543210,0xc876ab9543210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xcba6873549210,0xc876543ba9210,0xc876543ab9210],8192,0,999,118,0x3d85ba07241d1e8b3ff06f0d482e12093700c404a20051010004c68293084a2074a9ed4516b288b90c81e4911e0c9836e4fb8c71c7573be33f01a0fb0ad1f1abe635dc6bec150d596a920901a4100a1010101100a020250421c2a94387d5a62f0f38ac697409a933618518fe14788256a681cc9c8d3d900c02c0e903060012aae5544810301080e0bc52e2028e34446828150c0b5731c49665b0188734bc1bbdfb3cb1ea36dcff743181c13820d081d434ad0724d510ed6eb78600282006e62d68ac1a13a402a7432226f03ce47fd572bfa0621daa7af95e159e44e4ee52dbfb367520ad6e04df83ed0e26e5423208f46aa301fe001d05a31cd9af080120200024204210021ca00810034a422c2e100e3e8631a6806c120a6d3001f80edc859a5a2854248a28cce1c00082c836d4ad68154016dcd091420035068140000020021d1002000877ef200108a7e7de3a760bb482334950e4a1108a5594f4524c2e138c2e71f14e973d3dac8dd097266940199f4b0311304c01370200917313f820021151881844f200d169a032900638ee9e7085c28307cad6f69f44e8886f4da6253284dfd257036680405d1d30⟩] (by decide +kernel)

def k16 : List (List Nat) := [[7168,4480,4144,2336,2180],[7168,4480,4144,2336,2054],[7168,4480,4144,2336,1168],[7168,4480,4144,2336,1156],[7168,4480,4144,2336,1030],[7168,4480,4144,2336,518],[7168,4480,4144,2336,7],[7168,4480,4144,2308,2178],[7168,4480,4144,2308,2082],[7168,4480,4144,2308,2051],[7168,4480,4144,2308,1156],[7168,4480,4144,2308,1154],[7168,4480,4144,2308,1060],[7168,4480,4144,2308,1058],[7168,4480,4144,2308,1030],[7168,4480,4144,2308,1027],[7168,4480,4144,2308,518],[7168,4480,4144,2308,515],[7168,4480,4144,2308,38],[7168,4480,4144,2308,35],[7168,4480,4144,2308,7],[7168,4480,4144,2054,1029],[7168,4480,4144,2054,517],[7168,4480,4144,2054,261],[7168,4480,4144,518,69]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ k16, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,4144,2336,2180],[0xcab9876543210,0xc879546ba3210,0xc876549ab3210,0xc876543ab9210,0xc879ba6543210,0xc546ab9783210,0xcab6873549210,0xc876543ba9210,0xcab6879543210,0xc876ba9543210,0xc876549ba3210,0xc879546ab3210,0xc876ba3549210,0xc549ab6873210,0xcba6549783210,0xc546ab3879210,0xcba6543789210],8192,0,999,93,0xdf9007508a8a35645610489883c561212c8402869c942120c1d4105083c468890950b306511a51903ee96b0ffc83ddd380d0a2635d65fc6c380990010b0860080840040a41010b23a5a4fcae3831472895db468814a759b4c3a0c42d973cf0922131015289c98024160873624456150231835a49265ae066e4cc274e50bf6de680db4e810763964c0f2a3d4df06d0209ca9908e0032c0499edb75a130d08083472e90b69138d4b63ee21fd45f80a5711611c41e8607c87c39f29d3eea865943bcfe48cbfed40a0002010004280000a0004381b28f455b8e02dc008e487572155739e4c5312482858069669889752306e8909aae0000014000801678650081007910b49461a640288023a001b025a5ff590a20a03b0c1b12a54e901eb66434b1fb9084a084a8a04c0d11118222441051d2282c0b071703e6a11461d6f582ad4a6400813d6c68c6da0d57f78c5bdf093542c⟩,
    ⟨[7168,4480,4144,2336,2054],[0xc879ba6543210,0xc879546ba3210,0xcab9786543210,0xc546ab3789210,0xc876549ab3210,0xcab6873549210,0xc879ab6543210,0xcab6879543210,0xc876ab9543210,0xc879546ab3210,0xc876543ab9210],8192,0,999,12,0xb3a8025d8a3b11b082671650824159d98f66c2b25cb0e9aa4c580061b24d13780219c499dc94809473f814c⟩,
    ⟨[7168,4480,4144,2336,1168],[0xc549876ba3210,0xc879ba6543210,0xcab9786453120,0xc789ab6453120,0xc789456ab3120],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2336,1156],[0xc549876ba3120,0xc879ba6543210,0xc876549ba3210,0xc876543ba9210,0xc876ba9543210,0xcab6549873210,0xc876ba3549210,0xcab6543879210],8192,0,999,4,0x64be30f55a447a58403b4300c49eb⟩,
    ⟨[7168,4480,4144,2336,1030],[0xc879ba6543210,0xc879546ba3210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2336,518],[0xc876ba9543210,0xc549876ba3210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2336,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,2178],[0xcab9876543210,0xcab6789543210,0xc876543ba9210,0xc876543ab9210,0xc549ba6873210,0xc549ab6873210,0xc876549ab3210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xcab6873549210,0xc876ab9543210,0xc546ba9873210,0xc876ab3549210,0xc546ba3879210,0xcba6549873210,0xcba6543879210],8192,0,999,73,0xad2554dd51468cfe079509322024b0b000540478448a2d21041085dd5c8f99aaf80927e6a3d25b454f6b73ec46c410400540a060004109029fd50d250027cc44c0a9720ec2a1daef247046a968cc4568102102c88b0011d003442ab3af2f0bda28035d7f49f16266b48cc00bdc76933c69ab0e5272d2ad9024c460f801420092536980f0dce0c5d0e0964f2cabbad5d63cf3826e4663a83eca8be40200218000018000047cd2a83d50ed275960fd35f696c3a91c29d6131e68c403b3825d7855908229902ba00411d0219e8121200ab5e00a88ca7112b4035ef38046dc6dc0f9f51d522027929f09c8e39e1510c0062043118800c1775627bab7cc0c837aa9566c22a09a3aae773e⟩,
    ⟨[7168,4480,4144,2308,2082],[0xc879ba6543210,0xc879546ba3120,0xc546ab3789210,0xcab9546783210,0xc876543ab9210,0xcab6879543210,0xc879ab6543210,0xc876ab9543210,0xc879546ab3210,0xc876549ab3210,0xcab6873549210,0xc546ba3879210,0xc876543ba9210,0xcba6543789210,0xcba9546873021],8192,0,999,50,0x2d988020677cb98c1020126c309831242a24726d6d13e45742100d50d9674e904041a0c210084aa485c2700d81d804c3c6f1084624c1049b1144244a9c9838ea5c5ea3f2c695e0a084a871c0c0de048d8d388340ecf1fc402a2cdb72c120a40ff6c6bb8295d91ffbad4d7a130006020001101a9658201210ca959ccbf74333a86105a180c0880594c5814cc02802ca1f31a47904a1a54cb9cf10015d4730910042201221db9f6030db446deb7199ce002519e858a33⟩,
    ⟨[7168,4480,4144,2308,2051],[0xc879ba6543210,0xcab9786543210,0xc549ab6873210,0xcab6549873210,0xc546ab9783210,0xcab6873549210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xc876ab3549210,0xc876543ba9210,0xc876543ab9210],8192,0,999,29,0x13fbb741205ad692dc284b39e5a17c7e6af020c52c002950975fc6a4f46803210e04a292095a2684151b730bd23441b1a41c9c6ad2797ff8f5e8aef4da6a202000000624225227e21ab23132b3210c4d40b79d07173cec34e6fbfc641c2164830034b6a862876847382⟩,
    ⟨[7168,4480,4144,2308,1156],[0xc879ba6543210,0xcab9786543210,0xc789ab6543210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xc876543ba9210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,1154],[0xc879ba6543210,0xcab9786543120,0xc789ab6543120,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xc876543ba9210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,1060],[0xc789456ba3210,0xc879ba6543210,0xcab9546873210,0xc876ab3549210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,1058],[0xc789456ba3120,0xc879ba6453210,0xc876ab3549210,0xc876543ab9210,0xcab9546873120],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,1030],[0xc879ba6543210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xc876543ba9210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,1027],[0xc879ba6543210,0xc879546ba3210,0xc876549ba3210,0xc879546ab3210,0xc876549ab3210,0xc876543ba9210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,518],[0xc879ba6543210,0xc876549ba3210,0xc876549ab3210,0xc876543ba9210,0xc876543ab9210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,515],[0xc879ba6543210,0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,38],[0xcba6873549201],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,35],[0xcba9876453210,0xcba6873549210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2308,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2054,1029],[0xc879ba6543210,0xc879ab6543210,0xc879546ba3210,0xc879546ab3210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2054,517],[0xc876ba9543210,0xc876ab9543210,0xc876549ba3210,0xc876549ab3210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,2054,261],[0xc879ba6543102,0xcba6879543120,0xcba6873549120],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,4144,518,69],[0xc876543ba9210],8192,0,999,0,0x0⟩] (by decide +kernel)

theorem keys_eq : nextKeys data4 =
  k1 ++ (
  k2 ++ (
  k3 ++ (
  k4 ++ (
  k5 ++ (
  k6 ++ (
  k7 ++ (
  k8 ++ (
  k9 ++ (
  k10 ++ (
  k11 ++ (
  k12 ++ (
  k13 ++ (
  k14 ++ (
  k15 ++ (
  k16))))))))))))))) := by decide +kernel

theorem all_done : ∀ P ∈ nextKeys data4, Done 10 P := by
  rw [keys_eq]
  intro P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b1 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b2 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b3 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b4 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b5 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b6 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b7 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b8 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b9 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b10 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b11 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b12 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b13 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b14 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b15 P hP
  exact b16 P hP

theorem finish_up {l : List Nat} (hS : Shape 10 l) (h : ∃ P ∈ data3.map Prod.fst, P <+: l) :
    Painted (quad :: l) := by
  have e : nextKeys data3 = data4.map Prod.fst := by decide +kernel
  obtain ⟨P, hP, h⟩ := level (by decide) hS data4 data4_ok (e ▸ level (by decide) hS data3 data3_ok h)
  exact all_done P hP l hS h

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R2.H1 := by
  intro l h1 h2 h3 h4 h5 h6 h7
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 10 l h1 h2 h3 h4 h5 h6)
    ⟨_, (by decide : [7168,4480,4144] ∈ StarPairSearch.data3.map Prod.fst), StarPairSearch.prefix_of_take h7⟩)
