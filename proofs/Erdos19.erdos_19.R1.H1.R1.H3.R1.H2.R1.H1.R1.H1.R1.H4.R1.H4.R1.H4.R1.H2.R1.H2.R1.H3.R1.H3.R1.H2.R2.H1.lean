import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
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
def quad : Nat := 7680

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
def pool : List Nat := [4480,4416,4384,4368,4360,4356,4354,4353,4288,4256,4240,4232,4228,4226,4225,4192,4176,4168,4164,4162,4161,4144,4136,4132,4130,4129,4120,4116,4114,4113,4108,4106,4105,4102,4101,4099,2432,2368,2336,2320,2312,2308,2306,2305,2240,2208,2192,2184,2180,2178,2177,2144,2128,2120,2116,2114,2113,2096,2088,2084,2082,2081,2072,2068,2066,2065,2060,2058,2057,2054,2053,2051,1408,1344,1312,1296,1288,1284,1282,1281,1216,1184,1168,1160,1156,1154,1153,1120,1104,1096,1092,1090,1089,1072,1064,1060,1058,1057,1048,1044,1042,1041,1036,1034,1033,1030,1029,1027,896,832,800,784,776,772,770,769,704,672,656,648,644,642,641,608,592,584,580,578,577,560,552,548,546,545,536,532,530,529,524,522,521,518,517,515,448,416,400,392,388,386,385,352,336,328,324,322,321,304,296,292,290,289,280,276,274,273,268,266,265,262,261,259,224,208,200,196,194,193,176,168,164,162,161,152,148,146,145,140,138,137,134,133,131,112,104,100,98,97,88,84,82,81,76,74,73,70,69,67,56,52,50,49,44,42,41,38,37,35,28,26,25,22,21,19,14,13,11,7]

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
    (h4 : (7680 :: l).Pairwise fun a b =>
      (Finset.univ.filter fun i : Fin 13 => a.testBit i = true ∧ b.testBit i = true).card ≤ 1)
    (h5 : ∀ i : Fin 13, ((7680 :: l).filter fun m => m.testBit i).length ≤ 4)
    (h6 : ∀ σ : Equiv.Perm (Fin 13), (∀ i, (7680).testBit (σ i) = (7680).testBit i) →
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

def data0 : List (List Nat × List Nat × List Nat) := [([],[0xcba9543210678,0xbca9654378210,0xbac9768543210,0xcba9564783210,0xba9c765843210,0xcba9654327810,0xcba9768543210,0xcba9765438210,0xcba9765432180,0xcba9765843210,0xcba9765483210,0xcba9765432810,0xcba9765432108],[4480,448])]

theorem data0_ok : data0.all node = true := by decide +kernel

def data1 : List (List Nat × List Nat × List Nat) := [([4480],[0xcba9873214056,0xcab9785463210,0xcba9873425610,0xca9b875436210,0xcba9875463210,0xcba9785432160,0xcba9875643210,0xcba9875436210,0xcba9875432610,0xcba9875432160,0xcba9875432106],[4192,2368,2144,352,112]),
  ([448],[0xcba9876231450,0xcba9786435210,0xcba9876432105,0xcba9876432510,0xcba9876435210,0xcba9768432150],[304,56])]

theorem data1_ok : data1.all node = true := by decide +kernel

def data2 : List (List Nat × List Nat × List Nat) := [([4480,4192],[0xcba9657821340,0xcab9786532104,0xca9b876532410,0xcba9876512034,0xcba9786532410,0xcba9876534210,0xcba9876532140,0xcba9876532410],[4120,2368,2320,2072,336,280,28]),
  ([4480,2368],[0xbca9867321045,0xcb9a876324510,0xcba9876435210,0xcba9876231450,0xcba9876453210,0xcba9876432105,0xcba9876432510,0xcba9876432150],[1312,1216,1184,1072,304,224,176,56]),
  ([4480,2144],[0xbca9657821340,0xcba9786532104,0xcb9a876521340,0xcab9876543210,0xcba9876534210,0xcba9876532410,0xcba9876532104,0xcba9876532140],[1048,336,280,28]),
  ([4480,352],[0xcba9876512034,0xcba9875632410,0xcba9876532140,0xcba9876532410,0xcba9876534210,0xcba9876532104],[280,208,152,88,28]),
  ([4480,112],[0xcba9876542103,0xcba9876542130,0xcba9875642310,0xcba9875462310],[76,14]),
  ([448,304],[0xcba9867542103,0xcba9876452130,0xcba9854761023,0xcba9876542310,0xcba9876542103],[268,168,140,14]),
  ([448,56],[0xcba9321876450],[7])]

theorem data2_ok : data2.all node = true := by decide +kernel

def data3 : List (List Nat × List Nat × List Nat) := [([4480,4192,4120],[0xcba9437865102,0xcba9874356102,0xcab9786543210,0xca9b875643210,0xcba9786543210,0xcba9876543120,0xcba9875643210,0xcba9876543102],[2368,2308,2054,336,324,262,7]),
  ([4480,4192,2368],[0xcb9a658732140,0xcba9876512034,0xcba9876532410,0xcba9876534210,0xcba9658732140,0xcba9876532140,0xcba9876532104],[2208,2192,2072,1312,1296,1184,1168,1048,304,280,176,152,28]),
  ([4480,4192,2320],[0xcb9a875642103,0xcba9876541023,0xcba9876542310,0xcba9875642130,0xcab9876543210,0xcba9786543210,0xcab9786543210,0xbca9864375210,0xcba9876542130],[2120,2060,1288,1168,1160,1104,1096,1048,1036,328,268,208,200,152,140,88,76,28,14]),
  ([4480,4192,2072],[0xcba9657834102,0xcba9786543102,0xcb9a876534102,0xcab9876543210,0xcba9876543120,0xcba9876543102],[2054,1044,1030,336,324,276,262,22,7]),
  ([4480,4192,336],[0xcba9658742103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[296,268,176,168,152,140,28,14]),
  ([4480,4192,280],[0xcba9875643102,0xcba9876534102,0xcba9786543210,0xcba9876543120,0xcba9876543102],[262,148,134,84,70,22,7]),
  ([4480,4192,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1312],[0xacb9857632140,0xcab9875632104,0xcba9876532410,0xcba9876534210,0xcba9876532140,0xcba9876532104],[784,704,656,536,280,224,208,152,28]),
  ([4480,2368,1216],[0xcab9786321045,0xcba9876324510,0xacb9768435210,0xcba9876432150,0xcba9876432105,0xcb9a876543210,0xcba9876435210,0xcba9876432510],[560,304,56]),
  ([4480,2368,1184],[0xcab9785621340,0xcba9876512034,0xcba9876532410,0xcba9876534210,0xcba9876532140,0xcb9a876543210,0xcba9876532104],[608,592,536,304,280,112,88,28]),
  ([4480,2368,1072],[0xcba9876451023,0xbca9867542130,0xcba9876542310,0xcb9a876543210,0xcba9876542103,0xcba9876542130,0xbac9432875610],[552,524,296,268,224,200,168,140,44,14]),
  ([4480,2368,304],[0xcba9876452103,0xbca9867542130,0xcba9876542310,0xcba9876541023,0xcba9876542130],[268,224,200,168,140,44,14]),
  ([4480,2368,224],[0xcba9876512034,0xcba9876532410,0xcba9876532140,0xbca9867532104],[152,56,28]),
  ([4480,2368,176],[0xcba9876452103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[140,104,76,44,14]),
  ([4480,2368,56],[0xcba9876543102,0xcba9876453120,0xcba9876435120],[38,7]),
  ([4480,2144,1048],[0xacb9437865102,0xcab9874356102,0xcba9786543210,0xcba9875643120,0xca9b876543210,0xcba9876543120,0xcba9876543102],[518,336,324,262,7]),
  ([4480,2144,336],[0xbca9658742103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[296,268,176,168,152,140,28,14]),
  ([4480,2144,280],[0xcba9875643102,0xcba9876534102,0xcba9786543210,0xcba9876543120,0xcba9876543102],[262,148,134,84,70,22,7]),
  ([4480,2144,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,352,280],[0xcba9875643102,0xcba9874356210,0xcba9876543102,0xcba9876543120],[262,208,196,134,84,70,7]),
  ([4480,352,208],[0xcba9786452103,0xcba9876542130,0xcba9876542310,0xcba9876542103],[76,56,44,14]),
  ([4480,352,152],[0xcba9784356120,0xcba9875643210,0xcba9876543102,0xcba9876543120],[84,70,7]),
  ([4480,352,88],[0xcba9876543102,0xcba9876534210,0xcba9876543120],[70,52,38,22,7]),
  ([4480,352,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,112,76],[0xcba9876452310,0xcba9876324501,0xcba9876543201],[67,42,35]),
  ([4480,112,14],[],[]),
  ([448,304,268],[0xcba9854326701,0xcba9867453210,0xcba9876453201,0xcba9854763201,0xcba9876325410],[259,168,162,131]),
  ([448,304,168],[0xcba9584736120,0xcba9876543102,0xcba9854763120],[88,84,70,7]),
  ([448,304,140],[0xcba9786324501,0xcba9867543210,0xcba9876453210,0xcba9876543201],[67,42,35]),
  ([448,304,14],[],[]),
  ([448,56,7],[],[])]

theorem data3_ok : data3.all node = true := by decide +kernel

def data4 : List (List Nat × List Nat × List Nat) := [([4480,4192,4120,2368],[0xcb9a876534102,0xcba9658743102,0xcba9876543120,0xcba9876534102,0xcba9876543102],[2208,2192,2180,2068,2054,1312,1296,1284,1184,1168,1156,1044,1030,304,292,276,262,176,164,148,134,22,7]),
  ([4480,4192,4120,2308],[0xcb9a874356201,0xcba9875634201,0xcba9876543201,0xcba9874356210,0xcab9438765210,0xcba9438765210],[2178,2114,2051,1282,1156,1154,1092,1090,1030,1027,336,322,259,208,196,194,134,131,84,82,70,67,7]),
  ([4480,4192,4120,2054],[0xcba9437865120,0xcba9874356120,0xcba9786543210,0xcb9a876543120,0xcab9876543210,0xcba9875643210],[1029,336,324,321,261]),
  ([4480,4192,4120,336],[0xcba9438765210,0xcba9874365102,0xcba9876543120,0xcba9876543102],[296,292,262,168,164,134,7]),
  ([4480,4192,4120,324],[0xcba9658734201,0xcba9876534201,0xcba9876543201,0xcba9875643210,0xcba9785643210],[290,274,259,164,162,148,146,134,131,22,19,7]),
  ([4480,4192,4120,262],[0xcba9874356120,0xcba9875643210,0xcba9438765210,0xcba9876543120],[133,69]),
  ([4480,4192,4120,7],[],[]),
  ([4480,4192,2368,2208],[0xbc9a758632140,0xcba9876512034,0xcba9785632410,0xbca9867532410,0xcba9876534210,0xcba9876532140,0xcba9876532104],[1312,1296,1048,304,280,28]),
  ([4480,4192,2368,2192],[0xbc9a867452103,0xcba9876541023,0xcba9876542310,0xbca9867452130,0xcba9876542130],[1312,1288,1216,1184,1160,1072,1064,1036,304,296,268,200,168,140,56,44,14]),
  ([4480,4192,2368,2072],[0xcb9a876534102,0xcba9658743102,0xcba9876543120,0xcba9876534102,0xcba9876543102,0xbca9827165340],[1312,1296,1284,1184,1168,1156,1044,1030,304,292,276,262,176,164,148,134,22,7]),
  ([4480,4192,2368,1312],[0xcab9875621340,0xcba9876521304,0xcba9876534210,0xcba9876532410,0xcba9876532140,0xcba9876532104],[784,704,656,592,536,280,208,152,88,28]),
  ([4480,4192,2368,1296],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xcb9a876543210,0xcab9786543210,0xcab9785643210,0xcb9a658743210,0xbac9863475210,0xcba9876542103],[1096,1064,1036,776,672,656,648,592,584,560,552,536,524,296,268,208,200,176,168,152,140,88,76,56,44,28,14]),
  ([4480,4192,2368,1184],[0xcab9785632140,0xcab9567832104,0xcba9876521340,0xcba9876534210,0xcb9a876543210,0xcba9876532410,0xcba9876532104],[536,304,280,28]),
  ([4480,4192,2368,1168],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xcb9a876543210,0xcb9a658743210,0xcba9658734210,0xcba9876542103],[1064,1036,648,560,552,536,524,304,296,280,268,200,168,140,88,76,56,44,28,14]),
  ([4480,4192,2368,1048],[0xcba9658734102,0xcba9876534102,0xcb9a876543210,0xcba9876543120,0xcba9876543102],[1030,532,518,304,292,276,262,176,164,148,134,22,7]),
  ([4480,4192,2368,304],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[268,208,200,168,152,140,88,76,44,28,14]),
  ([4480,4192,2368,280],[0xcba9876534102,0xcba9876543120,0xcba9876543102,0xcba9658743210],[262,176,164,148,134,84,70,52,38,22,7]),
  ([4480,4192,2368,176],[0xcba9658742103,0xcba9876542130,0xcba9876542103],[140,28,14]),
  ([4480,4192,2368,152],[0xcba9876534102,0xcba9658732410,0xcba9876543102,0xcba9876543120],[134,52,38,22,7]),
  ([4480,4192,2368,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,4192,2320,2120],[0xbc9a638457120,0xcba9658734102,0xbca9846375102,0xcba9876543120,0xcba9876543102,0xcab9876543210,0xcab9786543210],[1284,1168,1160,1156,1030,324,296,292,262,176,164,148,140,134,7]),
  ([4480,4192,2320,2060],[0xbc9a843275601,0xcba9875642301,0xbca9843275610,0xcba9876543201,0xcab9876543210,0xcab9786543210,0xcba9876542310],[1282,1168,1160,1154,1096,1090,1027,328,322,259,208,200,194,146,138,131,74,67]),
  ([4480,4192,2320,1288],[0xcab9875634102,0xcba9876543120,0xcba9876543102,0xcab9876534210,0xca9b876543210,0xca9b786543210],[772,656,644,592,580,536,532,518,324,262,208,196,152,148,134,88,84,70,28,22,7]),
  ([4480,4192,2320,1168],[0xcab9785642103,0xcba9876541023,0xcba9876542310,0xcba9875642130,0xcb9a876543210,0xcba9876542130],[592,584,536,524,328,268,88,76,28,14]),
  ([4480,4192,2320,1160],[0xcab9785634102,0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xcba9875643210,0xcab9786534210],[592,580,536,532,518,328,324,268,262,88,84,70,28,22,7]),
  ([4480,4192,2320,1104],[0xcab9658741023,0xcba9876542130,0xcb9a876543210,0xcba9876542310,0xcba9876542103],[536,524,328,296,268,176,168,152,140,28,14]),
  ([4480,4192,2320,1096],[0xcab9658734102,0xcba9876543120,0xcb9a876543210,0xcba9876543102],[536,532,518,324,296,292,268,262,176,164,152,148,140,134,28,22,7]),
  ([4480,4192,2320,1048],[0xcba9875643102,0xcb9a876542130,0xcba9876543120,0xcba9876543102],[1030,532,524,518,328,324,268,262,208,200,196,148,140,134,84,76,70,22,14,7]),
  ([4480,4192,2320,1036],[0xcba9875642301,0xcb9a876543210,0xcba9876543201,0xcba9876542310],[1027,522,515,328,322,266,259,208,200,194,152,146,138,131,88,82,74,67,26,19,11]),
  ([4480,4192,2320,328],[0xcba9876543102,0xcba9876543120],[292,262,208,196,176,168,164,152,148,140,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,268],[0xcba9875642301,0xcba9876543201,0xcba9876542310],[259,208,200,194,152,146,138,131,88,82,74,67,26,19,11]),
  ([4480,4192,2320,208],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[168,140,76,56,44,28,14]),
  ([4480,4192,2320,200],[0xcba9876543102,0xcba9876543120,0xcba9875643210],[164,148,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,152],[0xcba9875643102,0xcba9876543102,0xcba9876543120],[134,84,76,70,22,14,7]),
  ([4480,4192,2320,140],[0xcba9875642310,0xcba9876543201,0xcba9876542310],[131,88,82,74,67,26,19,11]),
  ([4480,4192,2320,88],[0xcba9876543102,0xcba9876543120],[70,52,44,38,22,14,7]),
  ([4480,4192,2320,76],[0xcba9876542301,0xcba9875643210,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,4192,2320,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2320,14],[],[]),
  ([4480,4192,2072,2054],[0xcba9785621340,0xcba9657834210,0xcba9876521340,0xbca9432178650,0xcab9876543210,0xca9b876543210,0xcba9876534210,0xbca9432187650],[336,321,273]),
  ([4480,4192,2072,1044],[0xcab9657842301,0xcba9786543201,0xcab9876542301,0xca9b876543210,0xcba9876543201],[530,524,522,515,336,328,322,274,268,266,259,19,14,11]),
  ([4480,4192,2072,1030],[0xcba9657834120,0xcab9786521340,0xcb9a876543210,0xcba9876534120,0xcab9876521340],[336,321,276,273,21]),
  ([4480,4192,2072,336],[0xcba9658743102,0xcba9876543102,0xcba9876543120],[296,292,268,262,176,168,164,148,140,134,22,14,7]),
  ([4480,4192,2072,324],[0xcba9658734201,0xcba9876534201,0xcba9876543201,0xcba9875643210,0xcba9785643210],[290,274,259,164,162,148,146,134,131,22,19,7]),
  ([4480,4192,2072,276],[0xcba9875643201,0xcba9786543210,0xcba9876543201],[266,259,146,140,138,134,131,82,76,74,70,67,19,14,11,7]),
  ([4480,4192,2072,262],[0xcba9875643120,0xcba9658743210,0xcba9786543210,0xcba9876534120],[133,69,21]),
  ([4480,4192,2072,22],[0xcba9876543120],[13]),
  ([4480,4192,2072,7],[],[]),
  ([4480,4192,336,296],[0xcba9875634102,0xcba9876543102,0xcba9876543120],[262,200,196,152,148,134,76,70,28,22,7]),
  ([4480,4192,336,268],[0xcba9876542301,0xcba9876543201,0xcba9658743210],[259,176,168,162,152,146,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,336,176],[0xcba9785642103,0xcba9658742130],[28,14]),
  ([4480,4192,336,168],[0xcba9785634120,0xcba9658742310,0xcba9876543102],[28,22,7]),
  ([4480,4192,336,152],[0xcba9876543102,0xcba9658742130,0xcba9876543120],[134,52,44,38,22,14,7]),
  ([4480,4192,336,140],[0xcba9658741203,0xcba9876542310,0xcba9876543201],[131,42,35,26,19,11]),
  ([4480,4192,336,28],[0xcba9876542301],[19,11]),
  ([4480,4192,336,14],[],[]),
  ([4480,4192,280,262],[0xcba9875634120,0xcba9876521340,0xcba9786543210,0xcba9876534210],[148,145,84,81,21]),
  ([4480,4192,280,148],[0xcba9785642301,0xcba9876543201,0xcba9786542310],[82,76,74,67,19,14,11]),
  ([4480,4192,280,134],[0xcba9875634210,0xcba9786521340,0xcba9876534210],[84,81,21]),
  ([4480,4192,280,84],[0xcba9658742301],[19,14,11]),
  ([4480,4192,280,70],[0xcba9658712430,0xcba9876543120],[21]),
  ([4480,4192,280,22],[0xcba9876543120],[13]),
  ([4480,4192,280,7],[],[]),
  ([4480,4192,28,19],[],[]),
  ([4480,2368,1312,784],[0x9cba847653210,0xcab9875642103,0xca9b875462130,0xcba9876541023,0xcba9876542310],[224,200,140,14]),
  ([4480,2368,1312,704],[0xcba9876512034,0xbca9867532410,0xcba9876532140,0xba9c487563210,0xcba9876532410,0xcba9876534210,0xcba9876532104],[280,176,152,56,28]),
  ([4480,2368,1312,656],[0xcba9876541023,0xcab9875642130,0xcba9876542310,0xba9c485673210,0xcba9876542130,0xcba9876542103],[280,268,224,200,140,112,104,88,76,28,14]),
  ([4480,2368,1312,536],[0xacb9857643102,0xcba9876534102,0xcab9875643120,0xcba9876543120,0xba9c432187560,0xcba9876543102],[276,262,224,208,196,148,134,22,7]),
  ([4480,2368,1312,280],[0xacb9857643102,0xcba9876534102,0xcab9875643120,0xcba9876543120,0xcba9876543102],[224,208,196,148,134,22,7]),
  ([4480,2368,1312,224],[0xcba9876512034,0xcba9876532410,0xcba9876532140,0xbca9867532104,0xbac9865734210],[152,28]),
  ([4480,2368,1312,208],[0xbca9867542103,0xcba9876542130,0xcba9876542310,0xcba9876542103],[168,140,56,44,28,14]),
  ([4480,2368,1312,152],[0xcba9876534102,0xcab9875643120,0xacb9857643210,0xcba9876543102,0xcba9876543120],[134,84,70,22,7]),
  ([4480,2368,1312,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1216,560],[0xcba9876452103,0xcab9786542130,0xacb9768542103,0xcba9876542130,0xcba9876542310,0xba9c432875610,0xcba9876542103],[296,268,44,14]),
  ([4480,2368,1216,304],[0xbca9867542103,0xcba9876452130,0xcba9876541023,0xcba9876542310,0xcba9876542130],[268,168,140,44,14]),
  ([4480,2368,1216,56],[0xcba9876543102,0xcba9876453120,0xcba9876435120],[38,7]),
  ([4480,2368,1184,608],[0xac9b758632140,0xcba9876512034,0xcba9876532410,0xcab9785632104,0xcba9876534210,0xcba9876532140],[304,280,28]),
  ([4480,2368,1184,592],[0xbc9a867451023,0xcba9876542130,0xcba9876542103,0xcba9876542310],[304,296,268,200,152,140,56,44,14]),
  ([4480,2368,1184,536],[0xcba9876534102,0xcab9785643120,0xcba9876543120,0xcba9876543102,0xba9c432187560],[304,292,276,262,112,100,84,70,22,7]),
  ([4480,2368,1184,304],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[268,208,200,152,140,104,88,76,44,28,14]),
  ([4480,2368,1184,280],[0xcba9876534102,0xcba9876543120,0xcba9876543102,0xcab9785643210],[262,148,134,112,100,84,70,52,38,22,7]),
  ([4480,2368,1184,112],[0xcba9876542103,0xcba9876542130,0xcab9785642310],[76,28,14]),
  ([4480,2368,1184,88],[0xcba9876543102,0xcba9876534210,0xcba9876543120],[70,52,38,22,7]),
  ([4480,2368,1184,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1072,552],[0x9acb534876120,0xcb9a876534102,0xcba9876543120,0xcba9876543102,0xbca9867543210],[292,280,276,262,208,196,148,134,7]),
  ([4480,2368,1072,524],[0xbc9a867324501,0xcba9876452310,0xcba9876543201,0xcb9a876324510],[296,290,259,224,194,168,162,131,42,35]),
  ([4480,2368,1072,296],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[276,262,224,208,200,196,164,152,148,140,134,38,28,22,14,7]),
  ([4480,2368,1072,268],[0xbca9867452310,0xcba9876542301,0xcba9876453201,0xcba9876543201],[259,224,200,194,168,162,138,131,42,35,11]),
  ([4480,2368,1072,224],[0xbca9867542103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[152,140,44,28,14]),
  ([4480,2368,1072,200],[0xcba9876453102,0xbca9867543102,0xcba9876543120,0xcba9876543102],[164,134,44,38,14,7]),
  ([4480,2368,1072,168],[0xcba9876543102,0xcba9876543120],[148,134,100,88,84,76,70,38,28,22,14,7]),
  ([4480,2368,1072,140],[0xcba9876452310,0xbca9867543210,0xcba9876543201,0xcba9876542310],[131,74,67,42,35,11]),
  ([4480,2368,1072,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1072,14],[],[]),
  ([4480,2368,304,268],[0xbca9867325401,0xcba9876452310,0xcba9876324510,0xcba9876543201],[224,194,168,162,131,42,35]),
  ([4480,2368,304,224],[0xbca9867542103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[152,140,44,28,14]),
  ([4480,2368,304,200],[0xcba9876453102,0xbca9867543102,0xcba9876543120,0xcba9876543102],[164,134,44,38,14,7]),
  ([4480,2368,304,168],[0xcba9876543102,0xcba9876543120],[148,134,100,88,84,76,70,38,28,22,14,7]),
  ([4480,2368,304,140],[0xcba9876452310,0xbca9867543210,0xcba9876543201,0xcba9876542310],[131,74,67,42,35,11]),
  ([4480,2368,304,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,304,14],[],[]),
  ([4480,2368,224,152],[0xcba9876534102,0xcba9876543102,0xcba9876543120],[134,84,70,52,38,22,7]),
  ([4480,2368,224,56],[0xcba9876543102,0xcba9876534120],[38,22,7]),
  ([4480,2368,224,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,176,140],[0xcba9876452310,0xcba9876324510,0xcba9876543201],[131,104,98,67,42,35]),
  ([4480,2368,176,104],[0xbca9867534102,0xcba9876543120,0xcba9876543102],[38,28,22,7]),
  ([4480,2368,176,76],[0xbca9867325401,0xcba9876542310,0xcba9876453210],[42,35]),
  ([4480,2368,176,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,176,14],[],[]),
  ([4480,2368,56,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,56,7],[],[]),
  ([4480,2144,1048,518],[0xca9b874321560,0xacb9438756210,0xcba9875634210,0xcab9874365210,0xcb9a876521430],[336,321]),
  ([4480,2144,1048,336],[0xacb9438765210,0xcab9874365102,0xcba9876543120,0xcba9876543102],[296,292,262,168,164,134,7]),
  ([4480,2144,1048,324],[0xbca9658734201,0xcba9876534201,0xcba9876543201,0xcba9875643210,0xcba9785643210],[290,274,259,164,162,148,146,134,131,22,19,7]),
  ([4480,2144,1048,262],[0xcab9874356120,0xcba9875643210,0xacb9438765210,0xcba9876543120],[133,69]),
  ([4480,2144,1048,7],[],[]),
  ([4480,2144,336,296],[0xcba9875634102,0xcba9876543102,0xcba9876543120],[262,200,196,152,148,134,76,70,28,22,7]),
  ([4480,2144,336,268],[0xcba9876542301,0xcba9876543201,0xbca9658743210],[259,176,168,162,152,146,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,2144,336,176],[0xcba9785642103,0xbca9658742130],[28,14]),
  ([4480,2144,336,168],[0xcba9785634120,0xbca9658742310,0xcba9876543102],[28,22,7]),
  ([4480,2144,336,152],[0xcba9876543102,0xbca9658742130,0xcba9876543120],[134,52,44,38,22,14,7]),
  ([4480,2144,336,140],[0xbca9658741203,0xcba9876542310,0xcba9876543201],[131,42,35,26,19,11]),
  ([4480,2144,336,28],[0xcba9876542301],[19,11]),
  ([4480,2144,336,14],[],[]),
  ([4480,2144,280,262],[0xcba9875634120,0xcba9876521340,0xcba9786543210,0xcba9876534210],[148,145,84,81,21]),
  ([4480,2144,280,148],[0xcba9785642301,0xcba9876543201,0xcba9786542310],[82,76,74,67,19,14,11]),
  ([4480,2144,280,134],[0xcba9875634210,0xcba9786521340,0xcba9876534210],[84,81,21]),
  ([4480,2144,280,84],[0xbca9658742301],[19,14,11]),
  ([4480,2144,280,70],[0xbca9658712430,0xcba9876543120],[21]),
  ([4480,2144,280,22],[0xcba9876543120],[13]),
  ([4480,2144,280,7],[],[]),
  ([4480,2144,28,19],[],[]),
  ([4480,352,280,262],[0xcba9874321560,0xcba9875634210,0xcba9874356210,0xcba9876521430],[208,193,84,81]),
  ([4480,352,280,208],[0xcba9876543102,0xcba9874365120,0xcba9876543120],[168,164,134,76,70,44,38,7]),
  ([4480,352,280,196],[0xcba9876534201,0xcba9876543201,0xcba9875643210,0xcba9786421530],[146,131,82,67,52,50,38,35,22,19,7]),
  ([4480,352,280,134],[0xcba9875634210,0xcba9874356210,0xcba9876543120],[84,81,69]),
  ([4480,352,280,84],[0xcba9874365201,0xcba9876543201],[74,67,44,42,38,35,7]),
  ([4480,352,280,70],[0xcba9875643210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,352,280,7],[],[]),
  ([4480,352,208,76],[0xcba9786452301,0xcba9876542310,0xcba9876543201],[67,56,50,42,35,11]),
  ([4480,352,208,56],[0xcba9876543102,0xcba9786453120],[38,14,7]),
  ([4480,352,208,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,352,208,14],[],[]),
  ([4480,352,152,84],[0xcba9784365201,0xcba9876543201],[74,67,44,42,38,35,7]),
  ([4480,352,152,70],[0xcba9875643210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,352,152,7],[],[]),
  ([4480,352,88,70],[0xcba9876534120,0xcba9876521340],[52,49,21]),
  ([4480,352,88,52],[0xcba9875642301],[19,14,11]),
  ([4480,352,88,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,352,88,22],[0xcba9876543120],[13]),
  ([4480,352,88,7],[],[]),
  ([4480,352,28,19],[],[]),
  ([4480,112,76,67],[0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,112,76,42],[0xcba9875643120,0xcba9875316420],[22,21]),
  ([4480,112,76,35],[0xcba9876453210],[]),
  ([448,304,268,259],[0xcba9867453210,0xcba9876541023,0xcba9876542310,0xcba9876105432,0xcba9810765432],[168]),
  ([448,304,268,168],[0xcba9832765410,0xcba9876325410,0xcba9876543201],[148,146,131,84,82,67]),
  ([448,304,268,162],[0xcba9854762310,0xcba9876542310,0xcba9876453210,0xcba9867453210,0xcba9786531042],[137,82,81,74,73,67,11]),
  ([448,304,268,131],[0xcba9867543210,0xcba9832765410,0xcba9832675410],[]),
  ([448,304,168,88],[0xcba9768154230,0xcba9751864230,0xcba9715684230,0xcba9175648230],[7]),
  ([448,304,168,84],[0xcba9867452301,0xcba9751864230],[14,11]),
  ([448,304,168,70],[0xcba9753864210,0xcba9786534210,0xcba9876543120],[21]),
  ([448,304,168,7],[],[]),
  ([448,304,140,67],[0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([448,304,140,42],[0xcba9854763021,0xcba9261408753],[]),
  ([448,304,140,35],[0xcba9621873054],[])]

theorem data4_ok : data4.all node = true := by decide +kernel

def data5 : List (List Nat × List Nat × List Nat) := [([4480,4192,4120,2368,2208],[0xcb9a876534102,0xcba9785643102,0xcba9567843120,0xcba9876534120,0xcba9876543102,0xcba9876543120],[2068,2054,1312,1296,1284,1044,1030,304,292,276,262,22,7]),
  ([4480,4192,4120,2368,2192],[0xcb9a784365102,0xcba9876543102,0xcba9876543120,0xcba9784365210],[2088,2084,2054,1312,1296,1288,1284,1104,1096,1092,1064,1060,1030,304,296,292,276,268,262,84,76,70,44,38,7]),
  ([4480,4192,4120,2368,2180],[0xcb9a876534201,0xcba9876543201,0xcba9876534210,0xcba9658743210,0xbca9867421530],[2066,2051,1312,1296,1284,1282,1216,1184,1168,1154,1104,1092,1090,1072,1060,1058,1044,1042,1030,1027,304,292,290,276,274,262,259,208,194,176,162,146,131,84,82,70,67,52,50,38,35,22,19,7]),
  ([4480,4192,4120,2368,2068],[0xcb9a658743201,0xcba9876543201,0xcba9658743210],[2058,2051,1312,1296,1288,1284,1282,1184,1168,1160,1156,1154,1042,1036,1034,1030,1027,304,296,292,290,274,268,266,262,259,176,168,164,162,146,140,138,134,131,19,14,11,7]),
  ([4480,4192,4120,2368,2054],[0xcb9a658734210,0xcba9876534120,0xcba9658743120,0xcba9876543120],[1312,1296,1284,1281,1184,1168,1156,1153,1044,1041,1029,304,292,289,276,273,261,176,164,161,148,145,133,21]),
  ([4480,4192,4120,2368,1312],[0xcab9875634102,0xcba9876543120,0xcba9876543102,0xcba9876534210],[784,772,704,656,644,592,580,532,518,276,262,208,196,148,134,84,70,22,7]),
  ([4480,4192,4120,2368,1296],[0xcab9874365102,0xcba9876543120,0xcba9876543102,0xcb9a876543210,0xcb9a658743210],[772,672,644,592,584,580,552,548,518,296,292,262,208,200,196,168,164,134,84,76,70,44,38,7]),
  ([4480,4192,4120,2368,1284],[0xcba9876534201,0xcba9876543201,0xcb9a876543210,0xcb9a658743210,0xcab9786543210,0xcab9785643210,0xcab9784365210,0xcab9438765210,0xcab9437865210],[1154,1090,1058,1042,1027,770,672,656,644,642,580,578,560,548,546,532,530,518,515,304,290,274,259,208,196,194,176,164,162,148,146,134,131,84,82,70,67,52,50,38,35,22,19,7]),
  ([4480,4192,4120,2368,1184],[0xcab9785643102,0xcab9567834120,0xcba9876534102,0xcb9a876543210,0xcba9876543120,0xcba9876543102],[532,518,304,292,276,262,22,7]),
  ([4480,4192,4120,2368,1168],[0xcab9784365102,0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xcb9a658743210],[552,548,518,304,296,292,276,268,262,84,76,70,44,38,7]),
  ([4480,4192,4120,2368,1156],[0xcba9876534201,0xcb9a876543210,0xcba9876543201,0xcb9a658743210,0xcba9658743120],[1058,1042,1027,642,548,546,532,530,518,515,304,292,290,276,274,262,259,208,194,176,162,146,131,84,82,70,67,52,50,38,35,22,19,7]),
  ([4480,4192,4120,2368,1044],[0xcba9658743201,0xcb9a876543210,0xcba9876543201],[1034,1027,530,524,522,518,515,304,296,292,290,274,268,266,262,259,176,168,164,162,146,140,138,134,131,19,14,11,7]),
  ([4480,4192,4120,2368,1030],[0xcba9658734120,0xcb9a876543210,0xcba9876534120,0xcba9876543120],[517,304,292,289,276,273,261,176,164,161,148,145,133,21]),
  ([4480,4192,4120,2368,304],[0xcba9876543102,0xcba9876543120],[268,262,208,200,196,168,164,148,140,134,84,76,70,44,38,22,14,7]),
  ([4480,4192,4120,2368,292],[0xcba9876534201,0xcba9876543201,0xcba9658743210],[274,259,196,194,176,162,148,146,134,131,84,82,70,67,50,35,22,19,7])]

theorem data5_ok : data5.all node = true := by decide +kernel

/-- Children of `P`: next block, relabelings, number of labelings, labelings. -/
def kids (P : List Nat) (l : List (Nat × List Nat × Nat × Nat)) : List Part :=
  l.map fun x => ⟨P ++ [x.1], x.2.1, 8192, 0, 999, x.2.2.1, x.2.2.2⟩

/-- A child without completions. -/
def o (m : Nat) : Nat × List Nat × Nat × Nat := (m, [], 0, 0)

def b1D : Nat := 0x320bdf0f9b5f89f7d4497a90ea63289da95d040f3b7238ba222bee53dee435f8ed4eaa63a523239c3ddc43ad8fd2104b2904846cb046c10cc846d8a89051c710a34e00a0b545c18322a8d5f141c8800b8c239854020400a8b488046052015206064033004841e04510a10200298014414a02808441d4c0258e0669840123e1b641838e58a78d5ecd2d0273606af5c0c8f029532da599c4deb90f0fef8130292a12a19c4dde836f5fe70ddabdce34f0dbe72c044b7f88a0e28f06743a91b4032137f6746de62e9107c4144c1bb15a96a00666b8045068000b0900020120a00040806b82110015200b088240308c3201210804040050540b08007701281970f20cd68256e38903e95265e5808eb09365104402aa1178e61816901893125180310804605b6624000804194f90c046e09229503268bc5033aa58aa29508d02223c40263321590321760e2d931e40523ad890a5b161c98074de00171019260420a60822002810814108004539c0b08e142406249881e0867020200da809d204c7506426181148d13e484920cb996034a7d4887b2218c2c0cc250a670968c4028983af08ddc16bc56a562bc57b851f993305d55e9af8446ec4fb31016d58dea464db4183201827b3baf592127130ea001bfdaaed9735c5727e179094afa62300a00abfb03022b88165c524bfb08ce50a3b33bc0f65a09984263895080bc7111697312c01e8481a718442f9864b55532fc04e0f9e691b354d5b44a130351207bf393531444c9204aed4842dc8dbef2f98559fc461571639187809165e6d0359381c1fd172c1db1b56064e955de19d39d52883bdfd1282112bd10f73b59a2c86c7e6e2cd8b2a35e1daaceaa59a791bb81d661cb577bfc6b78e7df33efcbbfb1e8a02617cd9716b76fe07012f67f86dee7e05795c0e721cb5a629e5e05588ddb0c9d775f0db4414166ee9e61932c8148f06c8fb26bf6468a2d4da021bc48358a0675429324612440402000421000005000010000100006042000000000000080010022602900080006100218001a42da5395b0e590b473f9f0a30690158da41f01184da7a5dfc2eb6408919093e89600832708de24ff6b0c286ac4c938ee553af8c21ae2318b623f74a7056c6a5bad8e7ee93343634673419011b7c53e7793bb2dcc61551fc3780603317145ffa748ef42be8878834d3824a609e130414ac8044100310370b3cc017750084810070062440003082004200034008070000000000494192608b206001840002240200818006a014ce0f92c14a100167298838400ee982a89f0f42db5837e29389934a09a1dec541e21b29080288b92236c064e00414a20084712881c0253d00a00a0280c40a273c10011604c36066804ae4340bc4b11024a044852409c116d44654147e952527230e742deac40eb7237128acb0aedb8f3c40562b1c973734d3b805c718280c2081c464020003a420b89921ad011346016600400403683a8842840458c9320668140211400004ca526acf01321d1a20833ae02c18081bc406255308c5671612088646236e6422098922c97100c0c6d400fbc23615618e21022f524394105991989d044064aa95039dac9d4a32055824882e810c3c21f35a2c4ec016992940c41a405010af8898fc6cedfa1989b47385422842642ba1ad3d7a3b7cf99fd1ff3551ebb8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_0 : Between 11 [4480,4192,4120,2368,2208,2068] 8192 1296 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],8192,1296,2,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_1 : Between 11 [4480,4192,4120,2368,2208,2068] 1296 1284 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1296,1284,2,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_2 : Between 11 [4480,4192,4120,2368,2208,2068] 1284 1216 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1284,1216,3,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_3 : Between 11 [4480,4192,4120,2368,2208,2068] 1216 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1216,1156,3,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_4 : Between 11 [4480,4192,4120,2368,2208,2068] 1156 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1156,1104,3,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_5 : Between 11 [4480,4192,4120,2368,2208,2068] 1104 1089 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1104,1089,4,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_6 : Between 11 [4480,4192,4120,2368,2208,2068] 1089 1058 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1089,1058,4,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_7 : Between 11 [4480,4192,4120,2368,2208,2068] 1058 1034 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1058,1034,5,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_8 : Between 11 [4480,4192,4120,2368,2208,2068] 1034 772 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],1034,772,8,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_9 : Between 11 [4480,4192,4120,2368,2208,2068] 772 530 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],772,530,19,331,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_10 : Between 11 [4480,4192,4120,2368,2208,2068] 530 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2068],[],530,0,54,331,b1D⟩ rfl (by decide +kernel)

def k1 : List (List Nat) := [[4480,4192,4120,2368,2208,2068]]

def b1 : ∀ P ∈ k1, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((b1_0.join b1_1).join b1_2).join b1_3).join b1_4).join b1_5).join b1_6).join b1_7).join b1_8).join b1_9).join b1_10) (by decide)

def b2D : Nat := 0x157c55d84114e0d9819f38bbc34b85b26bd9e3558525312a50dc171e2746472002210e0054c82250b0100c10405005108505140013862d8da1088d22f81114418084a08a2248a9112ca4487434977849201671900318e5018e100270a110a0370240120a18f28ccd1f7ef527244d0a651508ae67dd3e7d57d01fb52ad882f59e7ab7e2a2590e92287416f96c2549be1e8494219b5e5168e1f532aaa26583d812f132b34e939f594b98e83cc27470000004100181c20d214028a9004020d00020046002052119041700104440842002c21814c04c0830306486d19ea883716e894f1c1cc0140f8400135903095459c1c266c8cb023092e2139a0a103301f101172444c2822452400e1602b09cb82f60620a18226f09643600109002100199264349362a40499da24758c80802024591447c06e0882201ec48d444254001a77960200cc5164aacfda0026c0529a1b18661c271c81e00f8124d1090a791117018c0f543c8dcd75070ed97da18534db2635544ee6406a609171d0a4e97fc5ca42ae3aaac56af253708b9c9b33b0952b411ad9d0be89ac04c7090fd09a4bf5fb120d9984d2bb88383d3c6e58041c15217a2e06901d11230390df4f17045055cda00c2870010fcc10047a3c17270d8f0a8747a4869964580acb0747a4cb0158457f8005658a3b2d078bf9082a471ef3ccab195d8eae6a9a7d24b3b823b0fcaadc73d2498cfce2dc2f7fd9f543e5c32181a0414dcabd0f9dfdc895a4554e07776210b462571f2da049949f9dd821d1ebc1197a780b395251b3ff5baa95a13d5fb2d9ab1973bfe08a0b38596dd87c30fed0c0000000118804000000000000080280000000500000000000000004089050100000616e1633936181875476216d5b673eaabce484fc3d31ca3da013cfaedc190c0625985c8ade32a60a9c220637bdf21f5754d54c400eaa63585af0028bb87e2c6012ea89cc856a22a82c485ce611b8032f029e7eac9ad1989969485337558bfe3077c52815194edc74a02460110181000241020000c406110000800940004500201030200004006a440600825ed04816c3b33048f287ec6054001446726d81ec39410ce63c2e14614604089b00680746a6021a9986ed0f145080441a618e8748c4a622429331890261902073c028a20252d6eea9edf6a426fe7baa9e43591b6716c64b3837bf90479eca89f489b18e7342f502326480810d898c0809046c2139045a41a0081756551350a3c300e800609882f40c78282888d3e383b2150724c01cd026d82de2c30e0005112508c08088af809838a84c041e2be0faaa3d15953bf178d0f520ebfc7fd1f9f9a266f7cb757404420cb889d582d623c1b3a85a6286b6d361ac8d2bf34d054b4886e03215958036a86990067b14de69a18724a4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_0 : Between 11 [4480,4192,4120,2368,2208,2054] 8192 1288 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],8192,1288,3,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_1 : Between 11 [4480,4192,4120,2368,2208,2054] 1288 1281 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1288,1281,3,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_2 : Between 11 [4480,4192,4120,2368,2208,2054] 1281 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1281,1156,4,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_3 : Between 11 [4480,4192,4120,2368,2208,2054] 1156 1096 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1156,1096,4,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_4 : Between 11 [4480,4192,4120,2368,2208,2054] 1096 1064 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1096,1064,5,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_5 : Between 11 [4480,4192,4120,2368,2208,2054] 1064 1041 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1064,1041,6,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_6 : Between 11 [4480,4192,4120,2368,2208,2054] 1041 769 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],1041,769,11,277,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_7 : Between 11 [4480,4192,4120,2368,2208,2054] 769 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,2054],[],769,0,70,277,b2D⟩ rfl (by decide +kernel)

def k2 : List (List Nat) := [[4480,4192,4120,2368,2208,2054]]

def b2 : ∀ P ∈ k2, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((b2_0.join b2_1).join b2_2).join b2_3).join b2_4).join b2_5).join b2_6).join b2_7) (by decide)

def b3D : Nat := 0xa4436ac1e7fb2a3446330ded86c3a42d26dd34a2239d76a32dce5fc9acaea958780e0329ffbb4b9bf1fdd7025888189492e8022db20458b0c66700046025628291302a56479134eea8930a006201908c07a0106080ca0034a0091d9d2d244c224014289128e6610f667d6054b522140684a02b004119b252f0072001c4810a106534c21b0d3c5276ae1a96c99f5843ff195e051ae8deb09641166b9b74866d67479604fc40e6c89224ca9fc424e6bea416086f0cc2ea6ddc094da1eb5fdfb6876e0d214727d1c66aa77dc39c5827e9a56c7e33d1800b8208ff43569b930f945014418200204080805441d6a11003770c81a40a8014000826002a0040302110020902100000409014908821200faea1c08e46adf9642c38241995300389a042009a813602056d46eaf13b2907c7da322d8b1ac40a8d10572020aebaa04c492ba290faa88280409c488f2425b940c2b3c76d0e0549982c3080e00c0f0a73346262f2a6e47ca16c6d49e25080449058506003030507411812140d898831062000826100b03409034ea8060788d6128040a288037a4a4854bd70a8b618b047a0c3ea22f90632ab8048c4312309b05629b12b2b83704541e1c1000015b45414c67230df8895c04ce0b5e38c5231672ef619f101f772c5ed9ef786047c0f6b8ca5104385ef37869a78ee70f9712334e18cb0e0db16dc46e044f3703a05bca32a367c00d805e25d051d4042a86798482bc2bcaf2cf033b374485cb4ddf502c77484448b9c6d7ff66987d02b4c68ae0a52cac2b49a047777858002994e12d10a08d9b364cb32570ec4988a50b12ce4de6202a89082c14fa044034c4089606c415e81ac2a6a8030d5400b7345e5cdb110e48290cb44dfb9b3bf4993f6eb47bf11c62d93a06f375ee71ea8fd97527c6025fe1ca31ff023f653ebdf0fa401c0d44ceec6ebefa790e45f3b84690789d4855cb45fccc65ed22e0dd86b1c904c5b3726d735a86e7e267e4d0b6ecdefbcdcf893fb77ab864dbe4a17af8f9fe481a92e5ce6d24faa7f0e37ece675a5a42ce2b7ea6bdd97e2f133fe386adb486ab0084800001202020100000204800000481000840004400050020000041400200008009340506211009c300424041290b169b1623193702e91055f8224539898a3d90075b42321cd540b81163023145032b41e1729ac812de8013d4b22452810cac86d198b1c14b864085096b7117108fc0a290c70e82c1dc800780832cb702804a6062c2a0daded2018161b1554543e9ea95294c33089f2995670c4e7d280cf5119ba221335811cd79006c3c57a3c5090b400bc00209320a0134190a2c0542844591c220350810168004a00060820490006c012111cc010810824840004039005e04ca3395bb0e90934fe060820988a5790900ba81ae45289e79772921ac48b800a848814b1c6018a9c24e1051599260125840b02c5406001380064245cca41acc1526b12d4993812001100b2c882129c90814020810a1340daf3900751979eccdeb8ade94c893adbc75039de0e4580ef7925ae3557721c0e0fd2bb6156952b22ef7b0672e17a9c02580100640214229425200204209c9dc008980180900108000a55218863100404032206080910612d001c010e00003be860c00140a20b4f06640d040821c51019b530100600108360520300adc45340859489a01000cc02c3579dca02bc485e00f34a2211b32850ccb0701cb0381792968c3251002984281e37128f0871578f1900cdcfed62380153da6aaf599420a431b338cee41d8bc90d1d19496b0906ac18ad40ea64f3cae7948604500af58c9a708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_0 : Between 11 [4480,4192,4120,2368,2208,1312] 8192 1160 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],8192,1160,3,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_1 : Between 11 [4480,4192,4120,2368,2208,1312] 1160 1153 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],1160,1153,3,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_2 : Between 11 [4480,4192,4120,2368,2208,1312] 1153 1090 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],1153,1090,4,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_3 : Between 11 [4480,4192,4120,2368,2208,1312] 1090 1036 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],1090,1036,5,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_4 : Between 11 [4480,4192,4120,2368,2208,1312] 1036 784 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],1036,784,6,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_5 : Between 11 [4480,4192,4120,2368,2208,1312] 784 578 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],784,578,14,358,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_6 : Between 11 [4480,4192,4120,2368,2208,1312] 578 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1312],[],578,0,63,358,b3D⟩ rfl (by decide +kernel)

def k3 : List (List Nat) := [[4480,4192,4120,2368,2208,1312]]

def b3 : ∀ P ∈ k3, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((b3_0.join b3_1).join b3_2).join b3_3).join b3_4).join b3_5).join b3_6) (by decide)

def b4D : Nat := 0x28a9d162ba418ee897dd558f58f69a3d5d96b260771f124a98f89f03067f37e6f37fd16e1000db3eb359d4cc05500599440da3b188850d3019da2ee08008c80523145005123815db8b2048285c4500c2210c002c478a2769186b406109910b08228817040daa54520b02aa98cba201008012784c140ca800334b07c7a8c9c5e917aa0eac7a901f5533ce1b681e4d7432485dccaa69e91c85d0d16658941c9148a6c1d9c52f3bc47f3ade9ce9392b2bad06a36a078605617078ea6568e27ea34c5827cd8cba7fa0e705380d7ce80a0084d800201000080401e021201010100342807cc00242a10000000800c02001a254464968100c57512de800577eb23b0f03e83e2b4186a79df2b4ee003a66044acaac09101c8f2c694604c4c0521e012758e79068300ab5a15f80a1a024d68202dd8b01f8018549d542a67a106d80c13304423111683ef70486181844344320aca4951070065a000fcd4510400404d8b422219800a228042900c5f88905c49450c9c21616412ae13d400d22163be0815880ca621642aa2c1d20211881ed03412b4118e815caa06904802895208454980a474f487228c1bcbd981f95b5987c142eacc8a881929c720d2971fcbf32b821ac80643eec70e604c23961087919b47e1142020d34b90dca6701801e9250ae4356a2cc8537c6cb90da4d60ad4805d836c086310f4e98494e833029bd793ea2089a92d5cd85a3775f9abf40e7f7eab8f025170a31ce9008ed13f83b5b05a99e4200f7b0dc462cb55a64140c65a9bd82761b040512500402124e73ebdf014bbe239c0836e9a3034f439ea2ebe436eae7917e93a06126f3dbfbf02ada80f8576a51bfbaef7df72bc279b2a8bca1d91979d757c1cc2f5113a29b2e2f1a3e3e9bba9f67ac687404460d55612b80a3f72b7d0fd86fbbcd4d0558fb8a56279c04d7322906fcf9643147d39534e5faf44676e524d93267e903ce410001044010000200000000108000408030300040980200000004200000020028003022100011008481ff63ec1c8f09813cdf4ada850f8c48ee1b18ec7c9cf3d31e614a003bf740be0b310053bb301bcc4d6fd68d30daa6f35c32a01e1054a16306a438c6892206c4ecc292316b0fe5401d3fb42140f5904017816869b2c63a3ba051c5567e7257516d5da252358d007f4dd6c41a548f779c64259d207403fbb0319c8a100002302001806000a0000a130d83100051310810000e1b008c08020000020d91c803002410680060200d40051d48523eed447dc692c0b034e2312ace9dc98301cc461713c022f149001431866daa0c0e6426d580143942a0843485cd440000c0041808c428b2ec1c0e44227c1f08ea04024238c67482601409ad2b12448131402c79e4131786423fd5c2571ed168706af19f426976156ab113c91316808b2101a56629282a00142c00550c4510402c900210081482002406102004110000002500a2040246260440004193104416a00043fa0248003a15001a2239d28853806bc19100848896425e0881000d9006002a1b40299699de326c16fa8df30c5900ca1d490c5441c040614663c1a27c74042a7a392c25c7711a58024a163431a931240444b82a2ee4a2f230d37657ccca7b1a82862208b008a91daf02a4d95c435ae2240b7eea00

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_0 : Between 11 [4480,4192,4120,2368,2208,1296] 8192 1153 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],8192,1153,4,326,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_1 : Between 11 [4480,4192,4120,2368,2208,1296] 1153 1064 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],1153,1064,5,326,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_2 : Between 11 [4480,4192,4120,2368,2208,1296] 1064 1033 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],1064,1033,6,326,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_3 : Between 11 [4480,4192,4120,2368,2208,1296] 1033 644 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],1033,644,10,326,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_4 : Between 11 [4480,4192,4120,2368,2208,1296] 644 262 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],644,262,29,326,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_5 : Between 11 [4480,4192,4120,2368,2208,1296] 262 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1296],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210],262,0,41,326,b4D⟩ rfl (by decide +kernel)

def k4 : List (List Nat) := [[4480,4192,4120,2368,2208,1296]]

def b4 : ∀ P ∈ k4, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b4_0.join b4_1).join b4_2).join b4_3).join b4_4).join b4_5) (by decide)

def b5D : Nat := 0x30a4739fb4c48761806640ae8f223fe9e73b552e110190c7cfe58a721f794252931251e1000b4baa41300821221d97542ccc102462ed088600a4b3889902470a3901872d38211040a0104425409a28c04450804000bc464104c219c1380a94c28fc8ab8c493e179903803fd77141b601b1a17b19954d30438e4061e61765c4f07c3ec1862bf7e0701edb21ce80c5607cee1ab3080cbb8e0bf0436aa9e015304241095c101000422c5500738682010a2291101054c1240100001006065a818c4311a0a19350cf44e8a0431a18350c571910506a4d104b02fd00787c8a2c7a504b2018e88bb8943a03c84795800200124a563010c486658e96b216a80594046e40c7009c6e0524404140a681362b468980851601c10140982e2995fa9a2cc025081f40a01a10e60a261258321524400f58023b8f378cc0c0249af6164a8942dc341be0ac342f0abc846f43cbd97342dcc3cffea24689c2fd3944ddf122f6e088d0382642817c0e456f18515ecb302827c9fe5b087e1400d74eced71412d27e6087069f1d60d881d58a45f40c736394ac403b6f68a82c019e3022c679c2a353482298d66d771e2281588071e8ea4381a83a667193906d08e9af1d7009ec7f008732d811f39725b6d027705443d88586f7cd83e045d9e5aad851c260fdd67fbc168a58135359fe87d0505e6c8ad1a0813c58bcdc79bcbbe8d5f8a927d1d92b7b4490b2928d5390e62a17ad43fc1197229e6f9dff5300002202240080000080212500a01400440020102060020200108001310004030cb00620095a07fc9a70201a166a28a00e537ac4614b573bc8d8550116306b76045684aa2339e05618c804d0a6894903bc009da9eac046a026fb844586afcd8355136d4d1856454852410c74a8d2202c2aa0400a87102aa4fb1b397027825801a99842542104001615261480e001000ab00002518d004910200395082320f98009254844a4b51a1a0032dec0a8191d0347936b10bf281ad103189070001e24066982080030000a0480225003230c009cc4c0800e212c74ca8423219100dac7c54b93d035e31caed81cd6ff4d8757ecb729d9f1d71574d6653e6298061441000dd0c0df40c5200224601212a000c0104468345f101041d26003457c08e1a47c888d400eca074c3487da30515f4ef06ac0f28832c88a8947622a87f5d3108464a75c23a155c9a72b8da28303e83c9800bc054805013905cda442a3a71a87664a4cd607e3d8b13702948d5499e5a4ce9c64abc33b01a4c8740

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_0 : Between 11 [4480,4192,4120,2368,2208,1284] 8192 642 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1284],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210,0xcba9658743210,0xcb9a658743210,0xcba9567843210,0xcb9a567843210],8192,642,15,250,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_1 : Between 11 [4480,4192,4120,2368,2208,1284] 642 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2208,1284],[0xcb9a876543210,0xcba9785643210,0xcb9a785643210,0xcba9658743210,0xcb9a658743210,0xcba9567843210,0xcb9a567843210],642,0,64,250,b5D⟩ rfl (by decide +kernel)

def k5 : List (List Nat) := [[4480,4192,4120,2368,2208,1284]]

def b5 : ∀ P ∈ k5, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b5_0.join b5_1) (by decide)

def p6 : List Part := kids [4480,4192,4120,2368,2208] [(1044,[0xcb9a876543210],154,0x345f58afdbb557ed0107d98ccedbba5bee2f06aca40f284de7183400032544a49002305a626344466c15880610c0bac73408c203184140230608adc09dac547981448a55b0fe21b5010438292d1e826e51e3fc0249805a544c669ba48dca504d0001210129151001004900211121214801000203bba22d359888099c090fd631b586ad6b82a250596d4d046402b1e94b62246600458849c98e11c5100701b341401c190b311cc4028331f24c018e2b5e25932aa838b13c012044f557220300780d63c385557823238c658d38bed3c6218b8c4b22306088f006c1328ac30f8e222cd19c7c1660b4129487129425a859881c5608618506607a6622e0e2e34bb3b3d169de210a200900ca344f51e7c2fdbfbab26b9a9a275c9e2f4e37803772c992f7f755a18e053e4e0c09e2faeded3d3d8a906bbf25ea4f7fa00d8041b671c7631f338893d7b7b7c01640090401080002000000410100000880000978270d20949498623e07a4213cb512c954d42ce019f64591490407d39eef218e6d4b4e513ff73882d5c02a501b4476b016fc225270ff1c10c2160200207098054e80008008000080030024c0020314e1c288088455b54e7d245e19892cd4c12f109cd9c8b44e8117c9841837b1564d8c08309b7ecb78cc83d1fff3a115b544bafea241db9bc9d06106c0880000040001a0460414a44a06111038432e0f581cda1e20b511821aa292a06660b2a04b83958ac30900576adea545b1ab7a3101e649216e82c442b17965d51816e29a2401f56804193),(1030,[0xcb9a876543210],110,0x27fbff2678234197592fffc55cac020000e0285800512b011000466bd6bd98015608403000b1b078265431161b2afeb0b54e04209e043ab6f82cb01d8ba95260f2c63a68b942138088c0201c4203cc0203920004015cdc783602f350ce136120a10843517315100914422886040db5282c0c200dc0920000126342c0211e0f8f27c8d106eb78b05270f1c43e2c5340d6ad800c69d4f9566224145f171e028514c41ccc03e574300ae814457c7205ee2e9e80ca972a360908add6145875132839c9a4101eccf01ce643c1ab738194f27134bfdc699c1475b2496909fdc1988987503586c3db2b586abc3d8080000004800020001000080001c51791a341003266c439dfca30443502ba0284ac985e620abe5945964068bf3ac2e75123920e79703b570100850a0042006040800101c6a29a04a0450207441854a0ba180202cc552d567943c091c5024d819d6af0b1b4e8977b61f9380194052442844c0204268a08900101096a28e0864ed1e761834caed06840456c87aabb6cc81e9d45bf6d83424c25b1a1e73809d5ec3380723080),(304,[],82,0xd7d8f594638adf6ea3d1f88d0c210ba835074622404c1c911405e2ae28344fbfd9bddbc42996e4c12d8dfc82fec9d9177b973ca0311002804018b6000857f22bfc492918027b884008aa2101e0a8140967083382040848c4008702c0d30d68bce98258d616427f58b212659c8276a254b1b0ec03c64fcf4ba5981ca3d6848422c060baff98e6611a01e70e2204445abbb7b3b4d601d0637bb94e18c560bfdc2b840cac3c57b237173d6a9ee1870400001000c0104100080227dfcbaf0fd04a065191189ae6c1b390500a046a159f279164872e93078b72010c13102008c60232103a00410345c9086f704387832808911b30810814747434c575a4f97459b984104401d8400412a8214d1004240082187040902417e43c00550007b3dc916c32595ffce92d25410800),(292,[0xcba9785643210],63,0x187d8c3bc0bc66f63199900935001058848c03451154904d192dc4de9801762726a7a83e74798df00400441d2110044105d747452cd09065eb9643886881641a290072548884804a880e0a526e94df65ef89f47db0b6fb511ca765074e0b62b66592fcb721e860b9957003e08e8855831e470571291fb4018f2e1ed40a7ee579c26f7b5d842a0020042840008800b209330948d8e0ea362ec048fd5c99c5483c9ab529319402004a20008021001a02613ae4903183a38000042cce0030c3cafdf7f6f3b4c9042c4310900802a9f48361c25ea0b8a97a16e556b9bfde04c50c4441a8a78a6),(276,[0xcba9785643210],39,0x4cc0e7690984d02f402a4252a130a3bff9bf7d7566416f072600c01280906631124e468081a45502900035277ad8bd91204799f0dee83a3501d4c80f4efac7589542f0498545e15e331b578af61c91459ce53d4442000441256857a7484a0637861dd4460089208109010012c56d8c810d99d912d71d0298d117c02040202068ba1eb61433ee688ba122617ebe4),(262,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),o 22,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : ∀ P ∈ p6.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p6 (by decide +kernel)

def b7D : Nat := 0x70c4e450a47b006ed151843e66ed9e8d09c154185f5906a8d034988191075e750dfcc17318c1df58dab0bb05ad248b424409f0860609844d240ab2da2889a461422422038002295b600ed0184079530b03360a92140a9400655404470083920c4123360009560a34a18402420830103a0bb487951a100044019c8250418807112e24880a281c12400a202662243c0414588217e49100d4a721d3a439c2064b662acaa5b8afc4ed262f830a936151ea082f59eeefdfd9bae90bd11dca172e140e435843046ec386cf58e2ba020062b40ba85035f59246b7d7dd4c49e64dd8bb0c910dacc4053731a80000ea5026e6112005400000150804440a004114010a0410081064b132dc10090b0400080041060440146a609a42786c4230630235805856f7c610101a302822005148c2b2056ec0c36158246182ce134e768ab496180548402248054aa834500460628b2ee0b0ecdc220922268482588e08148898d33c083330042d4a93ea36d0f200a42044a0427d00b31a81d18c9afc248300200cb0026c281895c0ae8d526d20a808401901191008329845021c093e1428a11b6621b5808003418e6ca058670621b84118a038648500222a45b2426a0c315013c485e6d1ac1617a452d01c7ae0c4133ac90479a10a19f88749f269262f79ecf9b008f4e6f2fe83419aa6ed9eae942f5093d51791ea45537f82c4745a355da9fea9481fe89d164018c3687bd22119abaac62768a4a8607a027f63b44171936728dc9a38737da7dbe8980e489471501b172eea1bc4d1beef1311340b067fa6d709040127100b36bdd1a54ac62b8f858466945481daadd61c5271e8522bb813c4205086432b1e8258893f5fa05100f185792c0eb49d7a45333ce309986009d20640374568d56500c0021432977967469d26fbdb8e645c429b3bc45e50894fed36cdfd0aa8795b4369a5c2a94ecd0159416fe0365482d47aea6e964f249294537e5a15b6634060806e17bc472bc9672a46e65a493b3650ddd7a8dcf4f19e2c4c0f01bbe84554973ecc9e6d9eead651d3c104665ea5bf1102cb3aee1f42a6db156ba990c4b3e313c53089910dece6f0f220e1853013824df2f000000000000008400200800000200000200000a00200000000040016080408000202010802001004000048828080449eabf1c2d898a4d01ec8cd92d0fbcd6a7a8a63328964322f4057712a8d0eee4c38034c50257cb7677d74642720d573b04aaf92df8cce8245f929ec2d5e8b144d70226171af08070c4c841ee345af05257141055aa660bc2041013d075fd9638152ff21dbc6519ef801e2661aaf81a7a62c2c373dcc25483078585374d8aa5908c4f273288da7c33e039fa9010612a5a300068042200801101010612001b210720044300a1012240411138133047414346000080066a0e4c20059993d8a098faa0d55b88a7cc05565025327088de10f21606e91f1823300c98d9918201d68016be6bd230a8342a108caa11400134325e0a53d4b72849f1221241811b2344e001891271068a0ba11c011c8258a022ec192b4052400e091e8fd8181dafcff9d2322abac35fcd8f0981012b8267c3c916307ede24426c60927d4363ef046dd001ddd695e4961280480301258214d00c18e6224824100000a3466888603140000030083002cb1210041802800000082810209204108dc0649602023061143c200380996104578197128a9020803d3f00c0502ba09c0031201aa02a0300c2dce04da63e4c5dca1e9d8a50e0d42bb758a98bb1d4a00e924a2670805ad811a19040f78d6f4e66d754ca021c74344a7681b73b2046d5a07c4333c517c19b08a6154906267e010a31884010aabe1f4888642c0844f478432882d888b096e3088bb15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_0 : Between 11 [4480,4192,4120,2368,2192,2088] 8192 1296 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],8192,1296,2,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_1 : Between 11 [4480,4192,4120,2368,2192,2088] 1296 1284 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1296,1284,2,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_2 : Between 11 [4480,4192,4120,2368,2192,2088] 1284 1281 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1284,1281,2,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_3 : Between 11 [4480,4192,4120,2368,2192,2088] 1281 1184 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1281,1184,2,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_4 : Between 11 [4480,4192,4120,2368,2192,2088] 1184 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1184,1156,2,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_5 : Between 11 [4480,4192,4120,2368,2192,2088] 1156 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1156,1104,3,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_6 : Between 11 [4480,4192,4120,2368,2192,2088] 1104 1090 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1104,1090,3,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_7 : Between 11 [4480,4192,4120,2368,2192,2088] 1090 1058 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1090,1058,4,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_8 : Between 11 [4480,4192,4120,2368,2192,2088] 1058 1041 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1058,1041,4,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_9 : Between 11 [4480,4192,4120,2368,2192,2088] 1041 1029 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1041,1029,5,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_10 : Between 11 [4480,4192,4120,2368,2192,2088] 1029 648 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],1029,648,10,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_11 : Between 11 [4480,4192,4120,2368,2192,2088] 648 304 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],648,304,22,371,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_12 : Between 11 [4480,4192,4120,2368,2192,2088] 304 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2088],[],304,0,47,371,b7D⟩ rfl (by decide +kernel)

def k7 : List (List Nat) := [[4480,4192,4120,2368,2192,2088]]

def b7 : ∀ P ∈ k7, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((b7_0.join b7_1).join b7_2).join b7_3).join b7_4).join b7_5).join b7_6).join b7_7).join b7_8).join b7_9).join b7_10).join b7_11).join b7_12) (by decide)

def b8D : Nat := 0xb943d2d1345d8c0e37eb7c06d455bf40d293392e6f25a9943357548a7009bc3b741e5a5738a802ddb301b15786008801342248a264de1400400441e0680ad80a000210640a010d51c40abc82ba7fa0d6330640a285161119a0a1c34188300480e9902881481940111294c0611a0c270261001026900001600c0822923c50b907489da310318d3508231fe213f83cb90a0e93d5a0bb70b33f0556206a4ab2e157fc660c61388340f01f80312c6afd9364269c76bb6ed232086624899a60b5bd6db95f0653b47c57750be5e000800105002222800102b01c4499809400c22044200833880c26100480020000014015234010900724b535262ed594c36c6444a629260066b282c41304e2380472189abdb51e4e2b82cbb6a08abcb6d18621266892bcdc5109caa440e2ab445140711801a85ad58441a39042232a9005a81e318040964664c0c3783040c8423902f806220a8110944311901a89cf08c62816ca00903009b6954312414806a01820f1483c6a21584c2d0075898405e030a1c6c6aa02610a7219640318b6acf140020a0cc02b09848c28a04f8ac4027c0b8121b6952416eab18ccdfa4a222b7538b48798bdc84f5faeb8d96d88bb8516d71eac56683b02c4e4a01c7e2f02c222f7ec00dd6008776803a4373d48da6b64d789a28ceea924c9ae4d337891e43e7233b63638d8a1025070051fca70be3ab15e9fb78184c358cb524774552a2a0611309a837a48e130b9165d4e5be1f10cfd48e5850f58cab19c6a365d8880218010d2907e05ac1856c53841378cc2bf168a459c1977ef86c587cacf7374a2cdb20013014cc28ef2088fe3c534b48b4a87a022b6a5bb305cb943a55881e02267de976b1f56608a0f126bbeb55b0ca72c096208c72168c2faae7768bf832e52ca3440799f96d6c9b7c653e9c41c7e89c96842bfea2998774e505bad01edfdd2aefbadd8bf3d4b498230844020001c000000100000010008840400000122818000402008800040020000c04010000000110076bab09f5e1de00984bcdacde9523201151bab658360733ab951068c2a55d450239be6cc3ea978aa5b21b54c620076a05e2423fe3478233b602fd2b4811c7e0f881cc52edcbe6dcdb4080ec26ead8a2e5045ab04d09c2ed6cb2e8a00ece17e1434aad6a2255482b50304eb4222dbcc530583b2e6468e0c0c60d080240000404010610001800048f1020ec26b0060004080108062081200005865202c82067608418485ec8240888bf6c8e8c384a8c830630111084e219680d31aa0895716934d4a60258d304718920121371a1a06e71c11c40e27522c22b00060303484ca1305893c8d7000e6cc645d85801cc07d4080170672694d464554fc4b6c2a7511d93189567fa47596047c88b88052671bb066c50d89f2e55290bef5d31f504f3244003614a002020189c808a8236001000202a8822b52a8082820000400050118034ca6003220fb0c8137c410200004c2624262311d0114edfa9e1576804a055259408f12a0750fa600092116441545c829ae158b13c06d88845e86b5bc40700a006b29e557344402905c4afba8a1e407a53066830a4cfa4a78f43e471492e3d8dd6f72f0406f90552135cf85a2c821647097759dc91b592b46e32a0297b8105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_0 : Between 11 [4480,4192,4120,2368,2192,2084] 8192 1296 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],8192,1296,2,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_1 : Between 11 [4480,4192,4120,2368,2192,2084] 1296 1284 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1296,1284,2,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_2 : Between 11 [4480,4192,4120,2368,2192,2084] 1284 1216 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1284,1216,3,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_3 : Between 11 [4480,4192,4120,2368,2192,2084] 1216 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1216,1156,3,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_4 : Between 11 [4480,4192,4120,2368,2192,2084] 1156 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1156,1104,3,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_5 : Between 11 [4480,4192,4120,2368,2192,2084] 1104 1089 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1104,1089,4,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_6 : Between 11 [4480,4192,4120,2368,2192,2084] 1089 1044 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1089,1044,5,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_7 : Between 11 [4480,4192,4120,2368,2192,2084] 1044 1030 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1044,1030,6,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_8 : Between 11 [4480,4192,4120,2368,2192,2084] 1030 644 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],1030,644,12,324,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_9 : Between 11 [4480,4192,4120,2368,2192,2084] 644 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2084],[],644,0,67,324,b8D⟩ rfl (by decide +kernel)

def k8 : List (List Nat) := [[4480,4192,4120,2368,2192,2084]]

def b8 : ∀ P ∈ k8, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((((b8_0.join b8_1).join b8_2).join b8_3).join b8_4).join b8_5).join b8_6).join b8_7).join b8_8).join b8_9) (by decide)

def b9D : Nat := 0x4ddd12cac6fd848107c01c599496c9903d26c60e1b08c18063548d81fab39a549432d2880b229ac8800a940812b829e1818138e804056616d78a9105c221190910822beb6e446c8128ca220ae091c74001ac202c118428876532824020099468294888d46908010010e46879a4d1489405bc0605eb37bc60afe0ea4a49fb70dd0cae580b45a173b0a3dd3d317cd50ea76b0e19c8303d2d7cf61fd6ff56cae0490f56febf349ace71c1d7cc04a03b400004c00300105908204000e01110040014008bf0000040e4c00440008090a01c06001a7dd603816c5d45811447060585055481466c680256a16e060e07280884ca1101f1a649b1084a224ca8894540fa7064198b8e9b0391002067cc8044510ec798e0043c0240de0709070c1c07a0280004396f4a00a09d03273682ca2a58858161a8742d1791a8ac60d2a14c816306c0bda50b37092063fe0cc1512112b0402346b085140b152440142ca03e52aa5352bf7c2f47771e6e048fcdb0bde0ef8c2fef41e55cd42a8e58ce617b2b0213491b830c401419f46dc9a28b3186d10a661060840a7951411a34485964578e1fb2a6657470193d50d70890864e085bbbc15e68e7fba63129207087bf554b17031800c593288d93336fcb495f4ce2cb2ab842086cabba05140df957238c00841d5f93dccbb5a56584e8cd1b80b2d000ef5fd9160dc028a3e3e0693265e170143c2b447856f27b77f785924f08b3c3f53da80979ba5a423fe00d1630f06f274651980f428a6a731468cc269210b05b7f2f4c0ccbcb3f6a16c0223bf7d4b8ecc9cc4ac14ba05cf5f5029e85e0bd3cc9df24f952d4c40088c010b0400000000040400000483004000124200080002002000040090000030431aae63f42190a385579f12d3fb4124d8340be75a1bb3e67879c58c45b20206462601060e1446239062dab2d4294028d2100982c2ccfbb69436d350e5a075e12fe8a1626c021ccc908677a500750f18d9139d5c981a0471a52f258d3387f0cba488ef1ad82b842670c0002140604580420000000058840000006225900000812402024040165000109300402537381f390044013af3966804670fdc3d38b4d8d15e9814904b2c28c04d151ec8a31c86a058d20408467351304bb4958102150a0000a7906c380641c6ca2506857a21214676990fb1a5777047774a66da94c611f199d3bdc6caf0161532754dc0fdae6a31f14b7e418b520448c7081834282864f0020830230061114419091821630114c298a0228620e0282959632e00ac831784280018ba0d1781062588568ca88721390c5268ce87b8733c21a1d2a482b0f00547ae550ac07d44161bdf804ba88e56cfd4f2f769ced6ad5fa63574e9972e0174065d007a99ad1a416e864ea060e663cfef61c70252f46471d3a8761b1a14ae

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_0 : Between 11 [4480,4192,4120,2368,2192,2054] 8192 1288 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],8192,1288,3,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_1 : Between 11 [4480,4192,4120,2368,2192,2054] 1288 1281 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1288,1281,3,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_2 : Between 11 [4480,4192,4120,2368,2192,2054] 1281 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1281,1156,4,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_3 : Between 11 [4480,4192,4120,2368,2192,2054] 1156 1096 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1156,1096,4,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_4 : Between 11 [4480,4192,4120,2368,2192,2054] 1096 1064 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1096,1064,5,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_5 : Between 11 [4480,4192,4120,2368,2192,2054] 1064 1041 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1064,1041,6,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_6 : Between 11 [4480,4192,4120,2368,2192,2054] 1041 770 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],1041,770,10,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_7 : Between 11 [4480,4192,4120,2368,2192,2054] 770 140 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],770,140,47,279,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_8 : Between 11 [4480,4192,4120,2368,2192,2054] 140 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,2054],[],140,0,24,279,b9D⟩ rfl (by decide +kernel)

def k9 : List (List Nat) := [[4480,4192,4120,2368,2192,2054]]

def b9 : ∀ P ∈ k9, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((b9_0.join b9_1).join b9_2).join b9_3).join b9_4).join b9_5).join b9_6).join b9_7).join b9_8) (by decide)

def b10D : Nat := 0x1c99f533598abceee748b9553700151b816149781391624994b7be909ca64ee8d758d94b611c80d6d274448684980152851680008ae12240048d110465871231000431221320112c29505040448490d0708285892c01212c5425442fdea2072e93198952140804320222acc566f064d720c10141061518131347b0bdcb4b2a806b1da1488f758745bea720398f944a15008be090904b0c245e86353d7151fc11134a5a5b4f5a7298b03923f571ab9dcf25b8442043367ee70e9c05adfb3166d9e69ef40bce99bbfb12bd734cee01ccc00c812420484280000c1004130040068200006200a20218f08a8449430400800802000000000400080278a0292f928283e6c1a09c94195a081a05c78aae80e4a2873095d04431493f6894ad1c9a1c3d6604806811b45448c546bcb079cc7a2008a25a455fc602470d61c14400018114bf54f8643f94ea0bde9588b58110840e3181120142c22004c2eca0081555102a56486201ca32880483018560311459a899459242811326ac48400030eb4e9aea75100022c83515410214d348f708001994bc7d250d077192293350320ea0a0591720e8313b7923186b704a35b675e993efa9f1da2f1a0509b9e0d3aa91be3f074f3e506adb8077c4040002a22515b3508895986760c013034159ba9c2da8850068c69406f6ec0a8e104071224af14102dedc42f8a879778446ab554bc55513ca6e5d3089237b356cf74bda7238a02027a794ce6e0ec403adea1cfe4b52dbb7881c3bda41583561a0e9f66b69321270e49391c81c802a0badc90044db0bb428b50bbb671472820e34da4809aa6b767d9a59bda4684c39eebe190b1366f4734e21b5d452077938a71b4e6f074e3c7165daf32c255fb7758b6686936a10147d95700233a6b6454102f1313b0429d52609bb6cc5dcdadbdb2ec0b59ab6b6c5dccbbbd2ff5c14d0e3b54a2f3dbe46d3345aa1f47af7dcb884e407ca7dd2c830000802001021102010404022000200041000000800000001400200000000008000200100120000841d6a1ad43bc226670a0585df04e738203c76ac5e8ba9519a700f78208f09b3f3061f04e941a440e680c2e469e57a70a02201ab48045719ee114e6bd1ae198f2f72d7066a6e4aac46d6c0dc3731943b3e49ca190c3aff3285034db17133a13294ab03835413ac985c0dfd6242d0bdf5f77d8260d8da2c059807eaa27410850c0a820e8542803c1040040822384000c002820021504a30104411c1400300012c1041c900008024001122be28394023811511fce2600298a3872ca08cc14542a080c0611409c038fb0892c81b66b235004014a1016c5e2a0b70334f24d4950187828105450a852a0440480468012a13094890b8a3809c9d5030702136bbcab61b9e53d4e011db213fea821fa4124390d7cef01c06bd54bf7e07a46f7efa85878fa48c04802804811012208010030160000040889b9284044032242f5801280ce82300892014020008421091a00129853c54c0aa019200790a16285f92a020050c8720c92001a401098908640843b020f3f3de379487c102501fc4bd6a5ec61a966c04340e27fd6ee43255bd8a45d0cecaf7fe1cf6e2e99c1528093a518f89481e88c79154193c7caa3d40e2b8bc6c84888d41c549a3e5027d402622618b66120536f0a2a7bb90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_0 : Between 11 [4480,4192,4120,2368,2192,1312] 8192 1153 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],8192,1153,4,329,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_1 : Between 11 [4480,4192,4120,2368,2192,1312] 1153 1090 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],1153,1090,4,329,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_2 : Between 11 [4480,4192,4120,2368,2192,1312] 1090 1036 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],1090,1036,5,329,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_3 : Between 11 [4480,4192,4120,2368,2192,1312] 1036 776 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],1036,776,7,329,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_4 : Between 11 [4480,4192,4120,2368,2192,1312] 776 552 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],776,552,16,329,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_5 : Between 11 [4480,4192,4120,2368,2192,1312] 552 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1312],[0xcab9875643210],552,0,60,329,b10D⟩ rfl (by decide +kernel)

def k10 : List (List Nat) := [[4480,4192,4120,2368,2192,1312]]

def b10 : ∀ P ∈ k10, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b10_0.join b10_1).join b10_2).join b10_3).join b10_4).join b10_5) (by decide)

def b11D : Nat := 0xcc17371ee0f4b116f9af024eba06d0a93f947505a64a6b0432a7625c1635d9aaa16bb76ad18d1fd3338616214044308493f424210480400dc49c051811eb00a446110861d20c4729040200890110a25f029424192d03808b8daad04a8202145294c0072086c00cb120052a908240bdc50b64c6000e8b4099b48240001648e0c1a01619851b4cd36efc95ffc307b04a6527cec820a1382b628d56c0e1bd635ee8b12d80428496112de830025b08db8d74e754dec16a57bc132c42cb63c28199e314a4d36170dc1f6374970b44bf4750c92fc3acbaa749b531e02af241ec014b012260080006004205d4128922120002008082000081a0228088002290990312001a03020284010090a951a508a76735b5427d810802c355b5320f91519c1e027bc48293404c00620bc8963320b82e2e36509f1008412768014509bd6b441bc3df2082c22d82d80041f4f6dd2563a0bc530023a1c6646a4014b60607945333cb10e160002b108848480462aa08192a9186a3803041021e08d11e04f8410b44204292a480511d888201c300d8c001be97f529158d0c9a25107068111b9a040562ae9678784310228107b802a16959421b01089c43788211c1c0b3001b789a71f68e315b3f14bea55520003f5b853061ae9f0cdab104958c1cf038248f2d192367b5f8e5724dce282327a828163d4a24d8b0ad89854c2d63450a883d280032380d7c46028a107867860314533755640421f11ffa08002b0df800052861fa12796118530405751d311f8512a74092a66c6ca771fe8b0b5aa9b2e270d6a3c2f1907cb5a4445f107e699284052122393717802cc08b890adb1e35296862241239795a3eef868e8e6103bec26e8bfd57687b6d7be03e749917b316e2e61ef6e52d79dd5111458dd9970e53475213edf87a9a887a875043d1adcad241a911ff08003c7435f3adcc45aba91cbdbb42ca28c344564374b92bd39d3ba04b356905339d07213c54492fe42c0ef2d24536152e195ad66db8e048d784b5de8b405c4890e1cee661fcee276ee6d6c28fdca6ecd7807aa39104800000000000030010000105048000000004104200a4401a600880000000000010500000000000040110021cc9e1eb66b00cff339918d79c064a30445d56120210826b3022f843ce5f78bc7b0241f9235ccd4f7edf022e78315e4fcee1536ec40c59afcaad227335f6382073c9501826015f043047fe611c8ee8a88a1605e4da16cc5c1b8d4896c829f0149369211282c2edbb25988caf2ec4c966c610419c677835b948c78e9241cf3f5a3806388f4100001006c0900004000532203c0441000410a30101608084820008914001ac40020240c08220480814016010568541a64019430ef3bc002190e466285c5a54121b25db1a8149485a87de046ebb0849430650243c72e1060122625663938296a202940000201012407c3a718c80090107930a352242120508e95c88112511a2575c3989fc8342dcf0f76ee756a2c3489294642e19bd935e04272741a81ac4c858487d13ddb7ec4d566de1dbd804e4558b5988064a1146048092209c005704100882014010110a88806804e000008ea01089a4149880811602005ab4048449a8247106285ad14690edc00c2174073881d828395c04a168c3430d500253d90422c115911a7105210060c8a0574dd6a4a946332c21f4b6997d0c986a1321747cf20f773375318540a891c9f9308b6da9f5c9504c442d51e708cc9bb03181ba976b86166ac78a507379c603e19381366c02c575ded1bf30d99f59a578da231d0c78f58c8a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_0 : Between 11 [4480,4192,4120,2368,2192,1296] 8192 1154 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],8192,1154,4,354,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_1 : Between 11 [4480,4192,4120,2368,2192,1296] 1154 1089 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],1154,1089,4,354,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_2 : Between 11 [4480,4192,4120,2368,2192,1296] 1089 1034 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],1089,1034,5,354,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_3 : Between 11 [4480,4192,4120,2368,2192,1296] 1034 769 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],1034,769,8,354,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_4 : Between 11 [4480,4192,4120,2368,2192,1296] 769 529 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],769,529,18,354,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_5 : Between 11 [4480,4192,4120,2368,2192,1296] 529 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1296],[0xcab9654387210,0xcb9a876543210,0xcb9a784365210,0xcab9653487210],529,0,55,354,b11D⟩ rfl (by decide +kernel)

def k11 : List (List Nat) := [[4480,4192,4120,2368,2192,1296]]

def b11 : ∀ P ∈ k11, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b11_0.join b11_1).join b11_2).join b11_3).join b11_4).join b11_5) (by decide)

def b12D : Nat := 0x1a8eb826fc54a86d699a59807066103cdb18f008b5ed2b6b1322633d3fb5129e797ca2cf3ac18e264b2311a636081024673490201122459437339ba0948864ad24a421a004484c11008380bedac40c0a2a052440c845418865304a104ed0206066002b159205a14d0d810f4443102230ac3a009085647fc8cf63a6bc1059468a9270fa43412555cbc0bc101cf98b91c8084933422f4562a6414dcebd8c891ec2c93560ba6a5cce66abd24bbe1bf5ccc5557ceb10ce4dc9606548c0e07b73412035324001e104009831209000888000600040c2024481000c1008140800414a1e4409411374480841880006006dd613e123b1aa8a10ee05becf1a3e51145ee9b48905fa5c930a70d4d30654449a030f104542828837d902834bcd14d467e2c1c1010062190c4c52f56259314021404c050d892268798809d8e410052516262c0445c502104d00136c0088072080a01005a0022227925c8a0543809984c096142067442d74c02054d00d1437c863e40895b3d447130155642dc4ea40149098694e1e811012b441a8c5f771d09f4d84af94b8fcfb46d69bee8de3ec26de5c1321506ca96e696b781182cae36f2d1940201b380629c270afe930343e1dd691bcfd40b2f0057d3894fbafa1abf7b7c95145efe1aed14bae4ca4b8f878648d6542bc7085e3b8f754ad39a9c1884e46398f208cc46bd29333c4882c2487044ea8f123f4f18943540f33f478760addc089e8c0004510a823c91db6918a02b565a2b0090480d08c439da244703133e0ec9aea53c53b261454c36938214883400435a2696d371c1cb906349e1af1a25715363c59c1c82668d0e8ac5e63c7ad7081266b63b1e0e88084737bd7a80c501a5ecdd1565df6f4b7f723ed0967deb8e2e4d2a5567111f7ccb271871aecb6451bd5bcf2121db7459a4d7428f2b66420000000401000002006000300124b1600008002024228734000000c000d2100000002a100000044fbeabd0ed27db94158ff1c5264d01089b8a1e8860e200203a5b72836182543cb857c0e6c107af12cdc1fa2e1137020fe33be3660241834b016b50b69518023d136c405981116722c7155356e68994aef1bb7805e06e9e43df41e993015120d6f551fa598b011f0e2f0538c138327acce084bce3a5028880201001104022a0800020043a80440004044a07c011030041025000a0401000f642a0c0441499982c255a359c0aa93afcab1d809314f2995c900c05250a7b1e1897e4a4c1446d0400289955a650199788b4822641561f34462431466855e6e4846c0bb93712c03c494f0068b8f98208100a4a9b7c605fe47cbc0a8dfad42bf72f9a529c52f3ab948c71cc3f8a95e8be870b2fa9d05f56694bcbb20830018a1051470c03e3400102020620025024100c130505100103400104108220043000420004c826e400f5464448fa0618d22040c0c30215c8546102351900100e4572451414a49506668a4ca600f920e9cd90434940eb1125cd82d961f21208a42700c0e506a00594819781600d45882a7c1ed3b3c1ab4d8c468b43038922d4ce26b225fd017ba550738300255a32216f3f1c2161b3525b249855

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_0 : Between 11 [4480,4192,4120,2368,2192,1288] 8192 1153 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1288],[0xcb9a876543210,0xcb9a784365210,0xcba9784365210],8192,1153,4,313,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_1 : Between 11 [4480,4192,4120,2368,2192,1288] 1153 1072 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1288],[0xcb9a876543210,0xcb9a784365210,0xcba9784365210],1153,1072,5,313,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_2 : Between 11 [4480,4192,4120,2368,2192,1288] 1072 1030 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1288],[0xcb9a876543210,0xcb9a784365210,0xcba9784365210],1072,1030,7,313,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_3 : Between 11 [4480,4192,4120,2368,2192,1288] 1030 577 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1288],[0xcb9a876543210,0xcb9a784365210,0xcba9784365210],1030,577,14,313,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_4 : Between 11 [4480,4192,4120,2368,2192,1288] 577 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1288],[0xcb9a876543210,0xcb9a784365210,0xcba9784365210],577,0,63,313,b12D⟩ rfl (by decide +kernel)

def k12 : List (List Nat) := [[4480,4192,4120,2368,2192,1288]]

def b12 : ∀ P ∈ k12, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((b12_0.join b12_1).join b12_2).join b12_3).join b12_4) (by decide)

def b13D : Nat := 0x7e9ee949f35f289c487abbae28564f11a0cd27ced02471e9be5a30b688702be99e18e00311011a78483052947262d910412110880400970b904251844332a12034b1269462d00050b40c1da6580a4848000365060250844a6245825cc06280e00204c04800c85ce3f4f8a89d55dae9b724403bd314b8410a7891c62180b55044170b21692105f08cb9397c1a9318426223d2aa1154ee9e28a56cc0ade340dd116006234f082fb4a64e3d5bdf33400840b0888200188200111010446d388240058c440202ca11ec0a00a020401c052011681d3a602a66e71b25fa176b64c00200cde0d381c14e810d6004039014ccae08524f69ac4c40905866c9192019b2f9826090414f20882e401d0c2880405a903381408494d3f14180038ae8243100116e2b24081f0369800442505102206ae9298d43499c10e8123074e015e2081a0857ea448426d18605e0a29058686174ead4a830a28465a01e10336409dfeac1b49d8c4c4ba125fb944399c83efc9af1604550d0c488462605c416b8f3585d056e64411e7689f82c81bc7ccf1e2a48a202812340f5ed2a10bef05424aa97d31bb08ed004dc3381840280f6f23adb984e65842b3a5da0b58f35746a0d8c7367236d67236b32eebea50231c52900996241831cbd4741f47c0444020484191103b09247a892db307e16d66815656f5471a29957a5cf52ff992f1d19e5895b0f3e3bfa8e549cd924e6c85e71a58358c5258b0816d4649993a9c8b5746ff9c249ba28c93204aef58322b2169744cd28409bc2377078123dd42c1cb8e382afa444e51e968b58615f3bae3c8db162149b876041000200408100100000004006082000000080000a010004001088002000084e40013964afe9351af351569d741549033c66d2c08b21102bb48f052228b122f112200ce5e72103910562860e39bc29812f3244b05fed805fc84d5f1560b7330c3a24f0c0a008840938198bbe32419a93eec1082942431715b17218e241f5d4b08182cc3e3da6660054bd02222081815443400016008005105900000130a800001001b089400020220088240439ec8a0be3f4542547054cb9d100600479a04428a665ad58f03894aba22e400ba68e84070012058e88ec20006809d6c0084097133e81443430531b0285a92b83052d0866a24145e6735371dcd4e5fa0324440ce2be130213d33332ee59376357d3bae5e750b1ba1975a4021206c750406a23808000a4c0ab39842c9a3d0270003143e3849122c1144f0068c2076342004064688403b860c049ca0232428824024830da5500e15960a9e0480024801026c8259439f24126aefb58bf5614ba26036178d8b55954c08210821066916604593854bbfa933952797170ac9528225cc82ae7806eada31ea4d4e0baba86b654758f9f08

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_0 : Between 11 [4480,4192,4120,2368,2192,1284] 8192 1072 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1284],[0xcb9a876543210,0xcba9784365210,0xcb9a784365210],8192,1072,7,277,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_1 : Between 11 [4480,4192,4120,2368,2192,1284] 1072 644 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1284],[0xcb9a876543210,0xcba9784365210,0xcb9a784365210],1072,644,11,277,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_2 : Between 11 [4480,4192,4120,2368,2192,1284] 644 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1284],[0xcb9a876543210,0xcba9784365210,0xcb9a784365210],644,0,69,277,b13D⟩ rfl (by decide +kernel)

def k13 : List (List Nat) := [[4480,4192,4120,2368,2192,1284]]

def b13 : ∀ P ∈ k13, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b13_0.join b13_1).join b13_2) (by decide)

def b14D : Nat := 0x180046ea7310eb9e2ddb2a04cf60b7e34c6c34a7f5ec2609efde0fff1b693cdbdc666f915aa4008910065908241e08436458da16d8511404811181281d610010355051ea00a004205c102306085048015e20408495a4921b860028b0e91402683abb22281812220809fdf91934738b2fdf4512e7235141c977d25013239484640376d80f503253931432f2e028fb8ede3d275c742d83042134ddbbb0a6eb2773988c2f101fc056d4d70401002400140020202104141000004231218c0085844c10a1002420208019340442abd1384746a6cc325a09c187b8372ad100418544688041b8283342246c7d9101c8adae6521ad56976159e9afa688036cc3048dc521e2201230116e95145942080c282a627d454c0b1208620a041092a23924c92081b0640541002112881419140350100c002600eacb10948e67834f2d2057030c996c70080b4083121b34910f112dc22e9e0f55a0f1eb80cd01021c89d1dea7fcc202a5f3c2d783935dba1276f0d04bf66b6ba204924f5100807102d33e01f060407829b9fc8999ac5c8a4c8b783455a9a87c3fcdeb976749bcce766367493ead1775fedf1cd16dcb01229d4603f28dc011501e1a30415e0221db26254e8ab2491623036aa04964421f77bd0914c3076904b03e980f183c0004f68c00e2395c4c104c81361695bc694cdc91e5899426a89f20020e20962f18903bcf7ea553f7f20486656e8fdb3ecf51df207189751420468bb513aa05a617e69abad38594e2a79b2915bda5840c058a2da83c6895339efca835e6456e130990f1c2033b6400000004800028040000001040208020110000401206a000200001008896200080900344e745a06954a19b58d13e5d15466d216d6c2287402ed339764815582421d07483a72c1232977c2b0a10c014ea1ca09c92e04e683214017d798923a11060811fd61090bb2f8ed696a528b34dc1a8a3f45b91c0bd568c533401d4638e70359848735d431904094800402018a3800c10004804289109643500080220112420000088a04840002440d0c3d8627d114180c08da40dc30d2348230bb40c412a3a2e7db615187698b3546e334b48d10d5e5402002225cb48a90283288884e91009e020a0108415010178a875aa407ba88c7dcf80aa03d4842744355c4048740ff10b6d1686051f6cfaf0d233a8eb4a501d38a944800c480986022514010200800842048800d01601096468890154384400828910526446001b00201228a28824a54f90d1ac024caf03711a0401c29a211824b09d0b03042d64549419c400c38284e942748636882532a443b5ed018b70656949b2ce6833646e5dd20db18493ea0b38777a205c074b061ccb16b3894d09570c80e837ac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_0 : Between 11 [4480,4192,4120,2368,2192,1104] 8192 552 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1104],[0xcb9a876543210,0xcab9438765210],8192,552,15,270,b14D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_1 : Between 11 [4480,4192,4120,2368,2192,1104] 552 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1104],[0xcb9a876543210,0xcab9438765210],552,0,62,270,b14D⟩ rfl (by decide +kernel)

def k14 : List (List Nat) := [[4480,4192,4120,2368,2192,1104]]

def b14 : ∀ P ∈ k14, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b14_0.join b14_1) (by decide)

def b15D : Nat := 0xf1546b8dd81f4b25ce57fd31bbfe1d46849ee756fdd942ccd5e03bdf885da44011180817a010a89088000f0b147aaa0a4c4c708f1350e43044540c24805173100c8c406f208b6aaf0e070400202905851412014558ca480c588298ea0372523e8200dac845f0d6fa4e2c3c253c77ac87982525392c025ff9ec444c5fa92e3206424925f48d2444b49dcf478f2661000e1940b3d9529239a5b26002209002890814804180100202b4004a0004002051a84000260742134044ee842000e8a53c52c990d3646c6056cd0617d03eb8201c7e7a4540ad00d061ea2648781d80a001a2046128185208cc6b341371c304c920a6462f01240e0e3b2d3023600061600335022098042001085240d100843444203214ac43450400042440735064b362576e990292ae83390dd032a14a54d20c00528865249b2ac19af111bcdce774f48566f4cb793f63e960b89b4c5fee81a072afa16d8a3a951a20d915299341adb5139c480535730a6600b74a663890ae6a5606baae47d03a456a580047420e0421316cb0466dcaafac01fc42456b8ac3884a2b8511c4158c238a3d4dde9f0a8a8d66fecb3088ded665791997e1e84a82f90f99113f8db0ac4555858e2093ac11a2c85a16de5209d76cff34fe52ec9d0a180439919b8dc11180bf350915657d75936aa7b2e25de84827042cc32ec94e8b40496f3f800f9627b5ac630a21a6f61714ca17a39f386920a014179000108080000002a0408c091200101000000820c900000208000000000041e1e51bf07d5772a034e3998529eb5c21a6009a989659ba26bc795f648ac9a19e310f0e760372122798ed00489890d206c4d00d09686361d5d4bc71752d9173c6d85adc27f8a84ae6c100154383d4866f8c6d6915a26eebd154d19e04000010d0001021082040611085000208600100c2040010208400112042022221a7381fd55c178e6568e439c3164f142162b9875ce56afbd97640b00caea0f9108af509a0bdb60405ab0c830b60020c87070009d393985069a38c7e01f1148c76743cfca2140eb01c40092c133bf00cd7199ad8bdd1218ede9f34b402008080020a08061030a421040821800da033012c09500c86608300001f036101c0c401ae92835a2252a0022802a9928646600d00749288b9e5903a05a3ca020e6600829246ac19716899cbe79b770a005e885a84a77d631cc6e567e01088d91d38874c518c154d408488bd805bbfc8a549308e933e4e81cfc1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15_0 : Between 11 [4480,4192,4120,2368,2192,1096] 8192 518 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1096],[0xcb9a876543210,0xcab9438756210],8192,518,24,245,b15D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15_1 : Between 11 [4480,4192,4120,2368,2192,1096] 518 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2192,1096],[0xcb9a876543210,0xcab9438756210],518,0,51,245,b15D⟩ rfl (by decide +kernel)

def k15 : List (List Nat) := [[4480,4192,4120,2368,2192,1096]]

def b15 : ∀ P ∈ k15, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b15_0.join b15_1) (by decide)

def p16 : List Part := kids [4480,4192,4120,2368,2192] [(1092,[0xcb9a876543210,0xcba9784365210,0xcb9a784365210],227,0x7aa9f29420165f0b64f41c8a721b0ae2e8abbde679ab8434f6c369072292008f0961c04013466ae04740712122038019449066060910088d108d3be806904157941022017514a19199a80e289161a3200654986204aae5261d9869b6e13a3c64dcccc9b37682431a1e4a0f0f9cea1810569a9ebbabba3a52da8c4307fdf955271ce55b6ffaec5de17daaa5d1aa6100001448000a0210965350208010b1646448002012803000000ac2200d9d7974a102be94c42595a9015440527300121185ad40a75cf207310b12f720129bc4e689a01282380621082a22d0517380ea0ec2e694e224958cc13450d42c72a24618214020871863c4018a13031244c89894181c0023c075c45a3083a12899d46b62102281700ebd9d95172648e15c695532afbc5d19bf53d028046e0835d31617551535b7320ef61ec51f7d54032ec73633a001c14f04568b7ad04a7595411a08187c100e617778302bb5020059b08262a6d5014594247ea41892479990706474b6f0902bbf9017808590437b8a61e1048a259eac5d696d8d8b97f0f46f526fc31c91d93302598c6d48d9658925cbc9a209404545b9c0194d11c75825f0f53a4e9a258ceda9b55d30ca8d147e8b6014cd40e5d7e831c956e308c274b0de5cfad2b46c379ec141c78e8c86cc22b73492da95dabaf605f20043040200380000000100000000000000102000000004011000000106119d0e92c86557946614b5f8674cccefa049f278c1c53f5862fafc0296918ca2c21b3d095c225c5320589d62b4253cb043ec082112a3a590ea1834662901941ab1af69c4ab014e6915260ae4849da089114cd59d0122ca040020100000000124835a18c00020018900d4010005c020840d93a0940858c0053d484f530610308618fa2f0482614618de06b201127010928add2f0335ffa32145220500803159f08b0c81c0bec80c5084235b43c24d8fccb2473887564bcfb28e305c7aafdaf03c8f04e20c64b21044303c0a6110086100010902812180c80190d300030ab04826000095254850201390a4624283c05b2999cba418c8651e2f8421e6a92e01d2906a5a40c01ad4dd39bc021f508c075d21335c13807ab1216835f885e2a25663b61cb7a352489fc209f47102d13d179ee72470b3c815422a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ p16.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p16 (by decide +kernel)

def p17 : List Part := kids [4480,4192,4120,2368,2192] [(1064,[0xcb9a876543210,0xcba9784365210,0xcb9a784365210],163,0x53200d3ab460bb9d46dfe1538a4507727d75fedbea47005614100e6288cc184a611819d00c814414820317003141521182a04032209478015c4046690192786886a9058b90c33190cdff08fc2c49e466bc676198eda5e69c821d2c649f2d65ef413d01657f8a8620000083009490200a030004700121008100020000dcc14819c0496b64ba039a70678a8d45daaa91a719252c42900d00289242f9cc31c0404d4947c0492dc012505a9285083545406200408b0096008504d2008c34e005234069551013bf950a954d382b5526f08fac323483be6c0b57d14f0a712b3a5e1fe6543730607973b280833b002b12d20345d75089b631c906d01100cfc9c09809581832641ee1a58a71fc0de017ae5074219f9306ce16ad82d6eb20f7b9820764b1ae7d39c969d8e5c76089dd28d8f5ad27538023d7f3a2a5daaa7b0f9d899d168ab4f0d60a15bdf12efae8976ee6c5eeb1a47bfcde911927063a9722000000800080004c8a00008000014000080308402992642ed8024f42403a426a4929c39118030cd2d4cb850840c831de459650f54bd0e28e321ab1dc129fc389b4313f83810a2ab73a07280d0d63563a0a020c30022d442002281391543360060110019501038049f3b0511b223a500d112911d426c19ac50551028716d6488046105390a080006c22e9325123808082ca32d87dab5e2ca1aeb7c8c0308c8fb2894e2000c54410605e2b02904c40280d904080912c8e21be4657552240388929540390000090a5211804222bb87aa8d82964802ffb318db1eb5564ee6b875c2ae0910de009406aea0501df8a00b1963535043c3b),(1060,[0xcb9a876543210,0xcb9a784365210,0xcba9784365120],155,0x2091dff11c78a7dce7357daa8cdaad43b7a4f1ba8a0022b3000004023055668a53c82108391840aa3561088f9a410f18f541289506828ca09035d4007243edd2dd492df85d6827e98d508ae0fcad640428cdebd22b159bd84729f80c854d574889540130001902054804044640082384081a09803465995aecc13e52c5441632c4db8d2a588a4530230812328107c884440a424ac8600d581441c804f1222d0c4d01d2349d4c01d5a0861d0d7c40016059101a300645b06c447bc0418c081e404431857acfcabed4dbccbb0e3f9a422ef9ffc5e3bf200c194c846414bb47ed45e3302ed035c4a51bfddc748b6f30917ec303a77c70e787ed44e01fa15c0ca20e7609e017c2c30872a7481e0d052c1acfb19b6adf8e873e3f447c559a269aa5bd8ccbace1735d234606f58cf782a01868c006b6d2c29e54ff138d2269ca2551effc22645e459f9efbaa00800204980c1002010000000408004180a040116a2e3864ba1c3d3387c9a2ab5a4f56cec1057d50be2045804c1d44da9a21ed0743ae50b03489b29b68e930893296ea34fd3eb02a76dc1c85c4a78344000812300007820108200c1000208404c0009045265991a5490f81ca59e02ce5c8a541647da0842391821fa521b280026284298e2527685416be9e9e295dc2a2a367724900bfc63bf98799e1420820008800802000035c9500854102808e8286806a0d6ed30903dec6846046af458fafaa259b42d672dd1cae83e2039187e87369941d59e15985ab81e4ec7019238b9755b30281474e6e8a02),(1030,[0xcb9a876543210],109,0xacc87d06f93d5187d935598262936bc780ac84e9085541000e06040420839a029883054506bd89005e20bf361c7f3d1480655d64801d8f747715a3623f287b4eb6c6369e3182824004000042024704529080516841d1d4485401c040c06942108b1a42f02e97e7220e1a215046100692660139240819281b8e091b4a896ccfc6269ba836960200304af2107c3df6168563c49ca5995569ad3321aac6390345052d025d81a907e16221cb7c85100c9342a16216b390c7306036b72b05d8405303b2894b3d2e209d3743a32cab7947821d4d24464a51c53a7bac51198416f6a12c0a3948c9840b3d80889042010328c02c4000804881399840066224206a011479e922170949027ca13509a4e14e59694b98c697132151a827073246186ac5256e40802000540120200800632090805ab2830c43b2c896a308e4d2802c14c606083a31c6c48f4106fb4288abe76b5fdaa4c2c15118350050120a8429020000408108d4803c0568025826879490abb381037babc638a41b8c3c16ec0d5c1ae565101108a2a4594ee0b674ff58),(304,[],82,0x14723b24377035488a1648a310038f0e619874820115207714300598824a7f040cc21d82640045bea5c066ad5386b15bde51070a5288008000100208803d4a01598f4f91d67443c308014240623618c7571c8e41524c1345c00002da4c472868a92c8cfa494858941423e00ceaab5f0124e8289117a383c72044d145a1d748d7361d86e8e395adc2e9c0e3c199c032b804d5d83369ff8b6d9ecfbbc1ea2cb54ab98dee4726a82fb1d0c23c63f334040000880180000002009026e1dd271a2b0f14029a934ed45e6485f233c5c4cb73108d6122b99a03ec0574008004340000000a08a259120072bba9645c32089296159082dae98955657ec0a972f8ba16218e100800023200814232c3120044b102419120010013c51b6962ab523738c61108209bc2378d5237e8b2),(296,[0xcba9784365210],68,0x7efe2f95b39660f3200b0488501601006e904c2712948f6a201141a9312d623c260eed9dac0321ea8c6dd64808a038508403841a5f54f0081692c019061609c62021704141408509cc023023f2a9a12e630f58c4002c53d4ee08b2622480a1ae6c2304d0da43e4ba38b0fd0a625b7ad405a2ecde2142a4071c28b357755f943e1a6e570a97b9f3fb377cd1fa1b06959c30000001012000084e644a038ce9936a4015a12c007487474621da04ef2b6db2851b0000002004092a000092e765a8aa2c16b672874e1c9a52812179322f36d37a8a93540242c0e7512a340e4088c12008855c0012990840a05d8eb4206e0653b0c8c21495f26),(292,[0xcba9784365210],55,0x4257d6033f1e4f2500b008c3038020a413600830781e7e78df3c4fffc5eb1ef7414720007012400000025c13c0386ce4381c05941c37d9482813020a54b1002f090aaa160835649712edde82074005a825a32df023ea3110bcf6a569e242ae1043d8f33908da7b1a95122e5f70b41bce0ed00da3cd08000009000000093303a84033a69299f3897172ae850887801b333814000430200080847cb207968e850b320b1c33a165ac2e490835a9cd088202aa300021a8d18aa2177460ddfd57399525bf17c56382ad8),(276,[0xcba9784365210],45,0x1ba90726861209e241871a3020e92144241bff97b916fde2ae38cec5e2c480200981280bfebbb03044d4b07184006938019128ac122d9232388954cd05c144b1550c83495c29cd3fb1fac69a0c040cdebd7c007976c3ecec00d82f4acd4865e4008000004046493c60d8ed9a07764d48ea5683b5852a224a00aa324220a6c02440a56d5780132c773eafd9cb4c60c16c808e2090608b9808f020a0165f2d7c661724811),(268,[0xcba9784365210],27,0x3150d04d3918480844169c6d83386d7931400b0a543812b42ed18221008c019fe26b9d2aaf211a4d09903678b9810996aa22fd074b02e97c9370211000ca55d29378b9306875d350202080a8d94281695c50f158750a00130e05752b87f2a8d2b158),(262,[0xcba9784365210],13,0x1eb34e840be93e22114964a50530982907b106851382189084459d9f0005711595ff8000094f1e82684804205bac464),o 84,o 76,o 70,o 44,o 38,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : ∀ P ∈ p17.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p17 (by decide +kernel)

def b18D : Nat := 0xc409ea38fa3d6720425de459e4102fc099686e84adb300a26eb6c69c327e55e094603c528ad87404271c104831141f10101a5b420a499ba604801010044810d724312c4c4522c2203a0204c92000e69946005017a1121000a8d800004598f33570c8050469e501518948108a48c3c8100555a43d135077a362a0b5f859280a1ca9b63da95fb32f3b16edd542b9d58765ef8c970bc64e0bd0806b5db237ad23fce53dd11ac1a81c857d6f9ef735d040d103cd8998b0d6804110900209201208000100064080258010464000088000008c01c250518008240025849798613670b8017400b0c022dc0e19e431c29c50fc18abbbec21f506d0d73890e974a64a02682810d43482eb0824ff0956649f649908ae056bd5504cc010010703c914f1b478a670008206200985442c91c1044026a0d120f18027131bc0044e5406f5e02402b6084a6230858e14ac0e0b2844e8171c214628838366010e8c647001f500001c0506484804dbd0caa2790fb31741ad4995e961d18b2911175cb77ef239fdd6355c9dab9d098dc745c975e345dabeaa8800211225c918626f5650cacacdd442f29c93ea416576a04408047861f11860ca8160e22bfea4252c9942c0881ed023400954b796d186ce80b22010004460e2940235eefadcd391ebc23c60451bf73e71a0c7880dcd5aef05c9ee9d4200ee515399d066339bedcf42d3158841b9009b9320be90c0d92d64e72403123a85d2e22dcb581459ce9c1955c6721910dcd981f73d26bdc887ce854d4c7fc6773afdced40a10498b4f0cde8ece2738d12c735491364d627e298d1b7fc5a11548e2c6367c1f547e225365ddba3e083da299aa47c441921b83df4800204015800000018200002004004000000019110120a100400006421101014430ca411003c6820130040e893a88cd8df1a9146e17bee3505b410c5f19d02cd2921f470d258207504a9065088febac050159aea428a48a7a6fbe701baaa705a60c9b386d32af3f0cf18943baa9d8b7b40f1e7575cf97bca99134b17d191a04cd10410a9d21cf631198dc51932924178cd080000240202a00001439040000110248a18820004c810510502a8220c90201900040461fa4f20c118920b18200e25c5369460c122828e6a7488e2102c04a02a21a2cd703b181d4738d052e4150015eae02211a5e5423bb494009271cc04a080108d54315c09275082a274e51c7f0a692c4699cc0a92ee0a75b0e9920947722a0e7ec2b76c02f7a567ca7503f739a5e55014f0201908040614440002000903240580c01080310bec80e00c00c843462880289058aac48585d169d12c35099e6e39e964616c0396f0922548013c0f2143024614eb0543931283298b7754b2365713dd8aa7106e43e3ba5b07073e8b9b34d39a702d82d1e1011f2ea084154350d9fdf229bc6e0607ebf44e09997c07e6f0ebc84007fd33ac4196c78358b0d2892926

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_0 : Between 11 [4480,4192,4120,2368,2180,2066] 8192 1288 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],8192,1288,3,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_1 : Between 11 [4480,4192,4120,2368,2180,2066] 1288 1281 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1288,1281,3,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_2 : Between 11 [4480,4192,4120,2368,2180,2066] 1281 1160 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1281,1160,4,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_3 : Between 11 [4480,4192,4120,2368,2180,2066] 1160 1096 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1160,1096,4,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_4 : Between 11 [4480,4192,4120,2368,2180,2066] 1096 1064 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1096,1064,5,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_5 : Between 11 [4480,4192,4120,2368,2180,2066] 1064 1036 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1064,1036,6,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_6 : Between 11 [4480,4192,4120,2368,2180,2066] 1036 770 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],1036,770,10,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_7 : Between 11 [4480,4192,4120,2368,2180,2066] 770 262 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],770,262,36,289,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_8 : Between 11 [4480,4192,4120,2368,2180,2066] 262 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2066],[],262,0,35,289,b18D⟩ rfl (by decide +kernel)

def k18 : List (List Nat) := [[4480,4192,4120,2368,2180,2066]]

def b18 : ∀ P ∈ k18, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((b18_0.join b18_1).join b18_2).join b18_3).join b18_4).join b18_5).join b18_6).join b18_7).join b18_8) (by decide)

def b19D : Nat := 0x46e5ca482a20a0e843060a5132de7e06ca13551915160f84e747ca3b2b5892230c52a200232a0203820041b0181834810b83000845205ad130d3444b9a5738884256e104335102150a01b1a05291150f189ce0b76908a3ca0aa5119f3148205ea28329f49a85060351891b8406721e36d433a0c7772e8ce437e01935ffbc47906d83f41266b74529a1d5634eb90fa0fe31ac2ef5759b7318021010800002080800805075a81200340000004202400000000644420030da429088d7e365942302888005926650d5540e885144c3cddcd022a927f03c5e4093c1be43255573c0d8a41ccf8c2d04ba218789332cbc939939d7f361c16340454381450602204212a35025d011618825800c2052086361c06c0787020a688c06048c2f3248411002820ad0a681d28f28f30b11e420806478f489af726003aca1105c67cc370e5529ce57f3d51934fc58779219b894f78ed0072a5d9b01a07f97248060adb08e3191a5264ab8708692a97e8c443d5a4a23a028c58f13603697cd53d09298d210d1fb341961cdcb9023449e75aa18470a89a2c29ca5808e1b7bf24755c8c2ec8cba7d23d38ed7cf0d48f201429e82f491754e89dc9f8d294fd5dd99715672d3f8c2af53367e87d052088f51d100b8a2d2d9506e25f4e8189839412df2c04453150330275eb28abc080d81229f42d036285c77856a7478044816db57d4f17309252c6b439dd12000400002000000020a000000221000000000404000004000800000080226ee6ab4546f6afff870221b6cb57a12fdb00bed269eeee87f552c95d13974e0715beec5c922cb115d9b1695c8c9dbfee073b06ec6d1d1c1be18ce469069601802d208a408b31117626807a9f9bb6ec2bae44a4aeec8ac76cc5d370001140020020002034063a00012000000081480058501256050844080800067b838d6ed7b6d3401231377f946b0cf11bacabc86b49624a10a05c4ccaa4fc29b65bed10b47c3f945794e8b5919b20610952229452948b719c29266fcfc264abe37453ed2d4d07db94e924c4495276290c1a64850f454a544a540080c008340058014e00044000048508090043205840460321180004209e689dc07932f6c86b843fe6451a125a1145b8e33780620c57373965a000d811f4ab1570ebfe7309155a63ddebb2b14f2093c52bac828851c9391eb8d10571c934a1ac783cc34fdbed0bf50958c82697cce9101fc8c0b52de35ef29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_0 : Between 11 [4480,4192,4120,2368,2180,2051] 8192 1284 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],8192,1284,4,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_1 : Between 11 [4480,4192,4120,2368,2180,2051] 1284 1184 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],1284,1184,4,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_2 : Between 11 [4480,4192,4120,2368,2180,2051] 1184 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],1184,1104,5,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_3 : Between 11 [4480,4192,4120,2368,2180,2051] 1104 1064 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],1104,1064,6,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_4 : Between 11 [4480,4192,4120,2368,2180,2051] 1064 1034 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],1064,1034,8,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_5 : Between 11 [4480,4192,4120,2368,2180,2051] 1034 578 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],1034,578,19,242,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_6 : Between 11 [4480,4192,4120,2368,2180,2051] 578 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,2051],[],578,0,59,242,b19D⟩ rfl (by decide +kernel)

def k19 : List (List Nat) := [[4480,4192,4120,2368,2180,2051]]

def b19 : ∀ P ∈ k19, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((b19_0.join b19_1).join b19_2).join b19_3).join b19_4).join b19_5).join b19_6) (by decide)

def b20D : Nat := 0xdc0409e014d8b263fe11b60c184189cd0c79d3605b3c40388d75b9742538cf3dcad7a3d821224a6112840682b0b6902081002058346882010eb5130842c80003c432600128805dc84b416082928484948629c5224c7a148057890604a8cc7b422884029848fcec4873bb3c4b68c18bd902bff7abf66cc3642c2109078aef6d21d1b80b0070866a0023312a5172ffe47ac16c596577aca502ab560091ac42805d7b6bfd47a8b047c4b263825e25400081084060000040810000240104a43081804640084010d300aa220104201240848a4213282b68225ffb2587c564388e153cd0c0d8838e02f0e082055c922a99d6c8b59013be3e27039b516aa51ca9d418642b52cd08348983e7ada40ce9059550a31dcc2219452810c8420c90c6a29015187248dba49084000060048ae0891000caa52a08613c885b2d7a9102d306408046f482181a5045a2642584c973a511350ea64001a44210c02612075cbc18492fc462bca8723317122bce3be2e4f97cc487e8c76b9660914483eefd060ac6811a1ac909582408009ce13a2445fa81ca56d5ba8d19c240d2c9c4383e2741e184d29e08008a6c806031fc3204809a6a00a917f11b115619c7659097cb4eebc984ab3bf4f3146dc72d63a75ad787199fa15bb17016310f0446ce852c3655010b14006e074043c86e82aa32512da5eb7b39ce4afd7ceb480ea29a3d343633398e43f9dcb572794a8311b01fbf1233cf9e6dd362d5781e757063f09ae9e267598405fc9d23f58e6d7746c1b6bd4e984e8e0449fff1aee08a4d45e1dfedc84f3e8e622373fae60cb5529cae2cf7b480188c0100000001910808000409040004040604208a0082488000004100420003040030370427e84ff52245486c56016794e6382d0b98011ce058656b223841680aabcb84c2a53058b4a3c7c860431597e112598382321159d3043804215ac44230ac082760137af8442f8398174404c5395326902590f0132f12091656c3ca161212888b6bc22b81b335400100800f1a083920800800200144b9044400828118088020201c24ea1004204000083c23648602186029042a011cab2880441ab792c0202e24593d28190000b3814aa7d2020c9d0250006444031176b081008340812860000a6210021502e0991564035937583183369b41bfea171a81bbb3f9018bf53ae62ddcd05708892d8605537fbd13c8073e8a8b05ba1a28051072a4400040003a101401c001209a025088a0008d8230266a0600001401205049510218c52a565b8584582c87436c4ce41ed00125aa0621583098040b242d67063b3a4ad620d8c3e4ccb993564aba0ddea849e5720302a590e0b5caa44b6b8ccb040410461f08b40025c0fe17354841062c23c4b291ce8c34213e13c7a9e9b15add88f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_0 : Between 11 [4480,4192,4120,2368,2180,1312] 8192 1044 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1312],[0xcab9875643210,0xcab9657843210],8192,1044,6,276,b20D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_1 : Between 11 [4480,4192,4120,2368,2180,1312] 1044 1029 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1312],[0xcab9875643210,0xcab9657843210],1044,1029,7,276,b20D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_2 : Between 11 [4480,4192,4120,2368,2180,1312] 1029 560 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1312],[0xcab9875643210,0xcab9657843210],1029,560,18,276,b20D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_3 : Between 11 [4480,4192,4120,2368,2180,1312] 560 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1312],[0xcab9875643210,0xcab9657843210],560,0,60,276,b20D⟩ rfl (by decide +kernel)

def k20 : List (List Nat) := [[4480,4192,4120,2368,2180,1312]]

def b20 : ∀ P ∈ k20, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b20_0.join b20_1).join b20_2).join b20_3) (by decide)

def b21D : Nat := 0x29f499b2ae327f8d50a14a306dfc4a0fe9b14166d1562d011a19672881e11f54f4f8867958071144b012828052140187901360aa13d250190d8400644092e02605022a2850004429de092a129a004e02320d0e026904146a0928a9bc80d6628c88403628132121a158802cd668094960740e33b87a498c8cc10270dd2aaa24285610f78434d5082a92f672dfe0c0b8b0ad31f7e9a3599fbd26da05f214b2c4d02c3a19f8ae8d84a07cbca1d3af368674a140810124c992a0008cb894280002520008108301008528051404460041a040302b2022ad410a00491a44c9044198901e34016e3120591f8ec8a13a9a3a8e74cb03aec0f037d62187c949212250a4e334443834c11a460e0402888ee1a40b8a97180cea8150d48908e91e0b601c2e4104b4a741664a290220c400807a048a0e14bc00a680022861f06249211520050370500fa4d2d22ca06565a5754c4e1a0068d940008041444a7c65a3800728869a16c62ed040d6195872f312c4e16f8c69ef3d9e95e4e88266b5e50e1791a7e095115310280568446546f5a3614c155045485e6bc1706e0690c0f0041559e1b6d6d09eb01822c821eaa0da2bbf63af1c68abc8508d7f482f41f00843909623a98ecfa5ba6988c733c30033b7a3e1fc3b27b40002ce8c59977205028b690b486260cb2da24864825627dc8719220ba1469ece44bf886a11e02624e201f08ecb9a4652f07520591a248402d42c0bbc6e693043921913d81d304c161ba5bca9c730386cefb42d291c836ffec206811969270818b3c77a2bc921d7931c530cf46d701be5721256166cf4beae80eef440a9c3a85608885d09e512a080840062000403040400d4012180040040000080000000402800420001418092000001c28cac4627e6fe3acc1f4ab63080acaf2b972acffca4f04d9151a10496868f821d494026d40ae057d11b46ae3e1012e903070552f7021554920183a84e5adaf440a0a0466074d0a92cea15392a200a259c091a793bec804f01b145970e2aa75b847232e238d5b0e1a1880020100010000c0000020001146164830080c208a0a4c001c42011a0000280081050013a843a109ae050bfb64d64c1a2c6848110da4720141605a4084021115e1d5db52b60c91ccca660e81a1822f3c209d6028828348d2512422171033103818ee40051d55622e00f65bf9772a26014630c21b53ebace7131bfa1bb92fb4c03cc0d80779a37796399abae4cd8043040150b0821110812100001800801406011c45000803620404800800220280040a5a81147301c250328091b514a6999785a82205a0c4b64c632750cad1801d34065e8e6c6e54121f0a76ba6e681fd3c52b6f951b04281c23cf01e22b21910162f8b559e032a62e354c1262253b3547fc0170781c6692f85f593fc18c94b45516a1fa6ec1dba7e466a50936

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_0 : Between 11 [4480,4192,4120,2368,2180,1296] 8192 1089 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1296],[0xcab9874365210,0xcab9654387210,0xcb9a876543210],8192,1089,5,282,b21D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_1 : Between 11 [4480,4192,4120,2368,2180,1296] 1089 1030 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1296],[0xcab9874365210,0xcab9654387210,0xcb9a876543210],1089,1030,7,282,b21D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_2 : Between 11 [4480,4192,4120,2368,2180,1296] 1030 584 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1296],[0xcab9874365210,0xcab9654387210,0xcb9a876543210],1030,584,14,282,b21D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_3 : Between 11 [4480,4192,4120,2368,2180,1296] 584 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1296],[0xcab9874365210,0xcab9654387210,0xcb9a876543210],584,0,65,282,b21D⟩ rfl (by decide +kernel)

def k21 : List (List Nat) := [[4480,4192,4120,2368,2180,1296]]

def b21 : ∀ P ∈ k21, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b21_0.join b21_1).join b21_2).join b21_3) (by decide)

def b22D : Nat := 0x8a1216ce312e02c9ffbd72198d078b7c0d6dbabf257d5a2a536e7a4a542fcd18ce6280d6899b039800c12aac5497200609325032113408868527a4421910bc02cc2e919e4e408442b204231ef87428815300824c2248366e604799025402906a313a14e8988b030d0d50943964061739b2459802e20b791d871791b122b51dfde9a0f6faa39a2612013b4fa2f463a52d78065fcbd8a2745febda283552f4079cb04be4ba9f2e06ee4088474be0d607f4cad1188004a182414074100c400e445216044923004c298001044ee00885001b00015032210232c1d073ecb5cc065d851b8c112904081683a486a3f914d58861bbc6090354f10a044190860a818b61a3e07a78ed2c0c4a4a08c1923e44c00f11a00047c8c226a00107825147204c40a4832d85a080060860c3131774010509078853606b864008aa2aa122193084f705108d32da648392fbc2c320b061250411b41216001d64100388c2882c82f625106a0842d34129ec049c416dc325cbbf345774b4d33ffa1bcac86070ebf66a959f41decaea6546b0140e47324639a403f890f4d182c05024986161414006d3cef5020c8287a7249bcb36184c0c815740ee957e0d0a69ee130ac83e316cd1cd3b0dc06188642e97a6cea09381082474db001c5594300441956930cb8c09f124254fc4a3a3bd3c9130395a1c4610fb31fc0ae4d5a704bc20a282bfb23e8a6a9165da725cd2f8414325f21ab55a246a02671f65a510f569d79f49aec79c6f484555299fe74e30bdb03f618e8d2c5a419ac8337734dc3aae3b15f8f08d92972a7fdade8432e949cbf709e0f4397760f45f40c4c0007992da7862746d403278b2a2500005910002000000000080080b4200000482c40a000848802081018801084200000069220511552282a08beef322598b25e486cd91418b8856a4222e93539008561444088901484b140011e95bc52f72e34ea9000d664b60cd06914c6ca90e43573e0d82904d56a1b44354d164ccd4289328a9f74ef0cd20094ad100102429a40f4c741485d44a612a303278e0098948a080800022050a12401803081030400049120e403030082148e745486c3c0264198294b070106f08e7800a08ca0bc4057a443e6db00900427a6128252844149c0c1c88951d1580171dc0a3b70018080c108a240010cbf6c4aa5c2480120841ad46088924d00a2220742797456b0b162a45693e92b2bf9bda429d4b787f4306c4a8b869c79287f400951fb42600891f80c494803000300c823012855280100c6212248864cd2b470a400a0918030c09c46b8400c11a037017dc1b802816219428644694c82a8a38d91400c4a9782f271f260382454d3e315e7c9b93b19a3ed4a0351e7ad599992e2270ec24d40ef8a96cec659ad11619358dec04ef3e547010fd9a8091bac0c153d34f55a87fe6e13f22012aa2607ce609830342

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_0 : Between 11 [4480,4192,4120,2368,2180,1284] 8192 1154 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1284],[0xcb9a876543210],8192,1154,5,285,b22D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_1 : Between 11 [4480,4192,4120,2368,2180,1284] 1154 1072 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1284],[0xcb9a876543210],1154,1072,6,285,b22D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_2 : Between 11 [4480,4192,4120,2368,2180,1284] 1072 770 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1284],[0xcb9a876543210],1072,770,9,285,b22D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_3 : Between 11 [4480,4192,4120,2368,2180,1284] 770 290 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1284],[0xcb9a876543210],770,290,29,285,b22D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_4 : Between 11 [4480,4192,4120,2368,2180,1284] 290 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1284],[0xcb9a876543210],290,0,44,285,b22D⟩ rfl (by decide +kernel)

def k22 : List (List Nat) := [[4480,4192,4120,2368,2180,1284]]

def b22 : ∀ P ∈ k22, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((b22_0.join b22_1).join b22_2).join b22_3).join b22_4) (by decide)

def b23D : Nat := 0xb67a5692f47de9d932b86b5c9a81b996a85acd30ea14e80991cade121efe64308a05512312893c700a7d1c030d0810d807a98dc0a810013b94225d000a58693554880544d068000d400c04880b081044040323c1244ccc048512009c00302dade8033ad02ff2de3928bc78d038c67948b601654a02aec5e23c65ad96d7174c1078a7b4859554cf38420328627652083605f5713afebe030442b530b9604801004680424008410cb140eb111004000008a81001024a08001400004281004e4b2197830364616e0020414044e5a315ab2020bc01020a42328b7101426d67be4fb05ca50bf60a20401514c8e0da6dcd7404aab65584d7ee618e3b241a992b34964800632c24046a82823610264314243d880109410545c140d183219a890830185451451dbab052845c067d0248bc8c24758822c7822261028504c242d01cb0b6861b1223d09d9924ae278a831cfe972116d9a84aec51f6756d3617f3f92c39c88512a8812e3300e0389814a8c1203ee2e02d0e049043f53f6c8da011715a2464cab431460904d140724c2550d1b0180820321c54f70c88841275f222201f086898dd3e01865ff171a903e6d095944243363b1a4fb209f526a04a56d7bc0aaa0adbcd319456f150604948454d2c1abbb745c08ec385cf0c4bbe7710be3625f2b715249fcd06fe11b36080554d481015cdbc69d07056ce61f0cd78a09829abe5340cce43a705d23406c54935fa8d7bdddfa31e95098b30921e70020010c00008201100000010004000004080400040001001001030480000405e8f86c2225241962eaa09dc1b5b11e10936e8aaca19c065ad16c8527a58d94a480b0331ea9785c0b393230846bb1288185938d0ac830fc23a440497ed7094971ce0e0307d717c0dca2cd8cb32267a7006b2c8a30268ada41e3c2817a41acb20100290082102082401003208004c01081103320144014046000184884008495e56d6470caf0b09310e185a3a3a0bc33c2800d10324c3cb901a269670df00010c91212454d443025c95cc03bda210d58050840a20b88811b1983223119698a1deecb6d62f394be505585b463e4428089662e8a9e0051c56001888317f3d030818820804088005202b898c00d84822d18200514e280040286b00a58a4c2f450c55df2a0b418ea43540610482210190e74c38c90d72b924010af0a4130360e141b04695841b85d4e7f26bda66e4212415e54fd7d7a3060a1a1d51233369c24ba6c19eb5e01c2714c1616561bbd452ac47c04117e061a078026a8ec35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_0 : Between 11 [4480,4192,4120,2368,2180,1282] 8192 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1282],[0xcb9a876543210],8192,1104,6,252,b23D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_1 : Between 11 [4480,4192,4120,2368,2180,1282] 1104 1044 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1282],[0xcb9a876543210],1104,1044,8,252,b23D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_2 : Between 11 [4480,4192,4120,2368,2180,1282] 1044 548 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1282],[0xcb9a876543210],1044,548,19,252,b23D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_3 : Between 11 [4480,4192,4120,2368,2180,1282] 548 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1282],[0xcb9a876543210],548,0,58,252,b23D⟩ rfl (by decide +kernel)

def k23 : List (List Nat) := [[4480,4192,4120,2368,2180,1282]]

def b23 : ∀ P ∈ k23, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b23_0.join b23_1).join b23_2).join b23_3) (by decide)

def b24D : Nat := 0x2d15458e513a0c9e3bd2cc195ad4d95551d587bbe00ffbf6f16b02c99cbdcd0866c062c11c6c010254c20026204584a573028737090814b3001ac52ae575399b104754cd1219c623f19044698e32bd447485182ab18044c744818802008a15150c88d560466787cda49b408fdb481bdb4560a48b4049542abb3c482d41e6273502c0f6e702ae5626cf005fbee1ade255abbc7275ce5f1fc408eb226ad46a322042c6c2053c545230a01890206a94032823809000820000808180188280c40204002001500414084008832006089c20541900185ed7e63310fe5e9c368a7ac6778975c78e8c0894010319ac989e1d2646148cb14d1180176d16cd2184811408d454e427ac245348314a0e04829041051446460335462004101c2e268440071a420690c4011d88980439c219a98a3070011440633048916324b20c008180353851021bc29021e540c24bf70c410cac03090f39d4ab07139d1f9c7f62d791fe69c6e1c96cdd6414536e90256e4f4548f4513f6b9e8fdb19264bd0c7318c0ef80bc9f6d2367be2c28e298b9a8a740c20a8e4a9b0aeb41b15808a24dd42709e93d71827e83ab1220e2478091c620fcf1ef130d3874c5ba878c2b03d7842c07ecc60d49083d0c420b7bad285b5a39e403062499ff258f47410aa0e598bae1b4b23c1302b483649749c685f944045de1724283953726c6e9541b3816f2e65bd3b45d1a687e6b86828af5337460549536a92efacf47cd4e3dfdf42861656f5f6e939d627ce5b68df5a70959aa6cd42df275e3d180f63a4a08050756d1b2a80ed92a02032004000080000000480020021002000006840000008424004040ac02002662012810187262689e8086e12049add88db008151251db9088a6372e1b4082e84c2310d00a108d8482082b152c54c985692599920db22126eeb24004460684c406c3f226434b50a2c5d49e937f271b10299cf30878ac50f2884ccb74e192d62dd8e00402aa44e45097480c091194112800b00020620802800010140010205482d48024a4088001200500023325ed08c080299e9c2e91312432c32656128d1c8642f046a396850ea048a30558c208c3cb100d81430c149242000a8162582b02949222087081940040c9164a5902b4d131d37b647abdffec60e6ab0296460db8e211414bd24f8df365e5b15fa91734db2f5d6411081a0050b1f4a0a81100019022046000005002901040cd82104c32c21021051844142a00140e9c16260b085064cf33e439fc2551da014e64402ad3430a1a4204a4832883c20b43a18d88bd729c2a2834ca4281a6281b88ee67ce645e082a1ac567e6f4d2b8bd634d51b294e89aa4202bdde4c904e00f0f7a64041198b2eab6026a1606e59725

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_0 : Between 11 [4480,4192,4120,2368,2180,1216] 8192 672 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1216],[0xcb9a876543210,0xcab9568743210,0xcab9568743120,0xcab9568743102],8192,672,10,271,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_1 : Between 11 [4480,4192,4120,2368,2180,1216] 672 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1216],[0xcb9a876543210,0xcab9568743210,0xcab9568743120,0xcab9568743102],672,0,71,271,b24D⟩ rfl (by decide +kernel)

def k24 : List (List Nat) := [[4480,4192,4120,2368,2180,1216]]

def b24 : ∀ P ∈ k24, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b24_0.join b24_1) (by decide)

def b25D : Nat := 0x149e39cf094d74b37614bcd882932d43b7f5d4accdbf29d93bcee132fc19e1900581010d8025000618840050201014ca22d421a103950274181d47ab180c06220b24b483b6070078065101e0cad8010108a0173d103b00f11088113800aa10c37a065080ac8c72447bfb1b5754cc45af7848b65a88b09df2c5d7d43a91b4fd158395ac12b6721de222a056565c295f6d43867f66a9005da17ca88a0a8005203626c00004a49108240014100000802010d100a0401024007120860458f20282764fd5e2d4d110a04f00b32ba515b34a4103d3e5d960c681331054e1bc09cc1c80d18881b2a47d80043c098ce4350c3266510934790a68a073002a1ba810145204688068895d90c632328061a00004b24c84601a2463032144cc7014db9a29182096401c28908022534ee20017f081041021e1148727228080435d8b5487c977427ab2cf178d225169d25eb79fbc6cc655a01cba1a421918d8707ff54daa35e308e2c205e4b7d21f4a287409d107d46c80c0a58d692040215258da0287e40e35ca66688dd1b23241614626ccad4c69d1ea408445482a34d1e148bb55500db75c0796e48e90e32663d4094aef06382932502e6701ddc661d01923355cbcf3978a0a5543f32b981f9916b30dae570a222fc72084064cb169c1d37648bcd1e06394f03886c56c79b04f3dd89a12e7205d0e83e78b3b0bf63160fbc93b10f33c8da49c3a5e7f98e402027a249f525fb16dee729efe2a32000880000080c20b010041011e4000040000518000851001001222b000000260dcdeea2e83cf692a8008a11061fd122d03409bd318114484c34350cc7082075922c46180614048a4508c4411f4e8b08438465575aab2480c15c0b0191bd7f618cbaae5f404916bd8b1300079006dc85e8833d9830d10b0234103d70ac2248010130a008011560400fc0044006184900880b2204008582c0024380103221e49e83878183808166580184ea8a49c808cd6405288d18810827200790e0493488ec64b433a4a15b11031020cb900040865c00029960a0433a8841e218f98445173308b1740e6d409f0801e99cfb82381427c269325a11148b818bf94821140a56015021502b02018d086900550c6288071144ee94a88101510204009710a0281ca9c323b036080025852a02084355b83b8a4440c51c882a9050d559b43232cef13b65e2610505064a0d841a0e4a1a680833d7ee023c8e2e579400d3763043bb2f4298741dce8eef5da0315a59e5628d5d42a155726e63d4cd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_0 : Between 11 [4480,4192,4120,2368,2180,1184] 8192 1030 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1184],[0xcb9a876543210,0xcab9567843210],8192,1030,10,250,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_1 : Between 11 [4480,4192,4120,2368,2180,1184] 1030 193 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1184],[0xcb9a876543210,0xcab9567843210],1030,193,43,250,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_2 : Between 11 [4480,4192,4120,2368,2180,1184] 193 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1184],[0xcb9a876543210,0xcab9567843210],193,0,30,250,b25D⟩ rfl (by decide +kernel)

def k25 : List (List Nat) := [[4480,4192,4120,2368,2180,1184]]

def b25 : ∀ P ∈ k25, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b25_0.join b25_1).join b25_2) (by decide)

def b26D : Nat := 0x3c8cf2ad1fdd95ae1c45d59b915e42c2dc460fef2fbcfd305d898df0f4de3bb1ea2384004b00c6942833c20322400be6c0b81543703b8d08440520a4cc15138128ab0062a69626252ae985ae92860a8204a81d0490180e5a560312834410440780a8231a4273cd3509eb1f8121847e73dbb268481a15882b0094978c8e16c16d506f18395a67ab0c642b538f1316b286ba872dd9b977fc4fd00d31887275ae248470ca2d2202043020001184499048a000000c0952000000650450902100022105e446901a958561dbfc45ce52cdf2e205b9ee62450139f1414820217bdb5f08544374c6433330202320e888c05894c45807aac0182069db8262e015b0200d03086002a5828900e6a01ca1033640520880798592c00207064b124102514293005a500a830a8ccae129d40006181414ae4640440c039b0a18008ca502a142a4058014cc05955fa483dcd74a8b1bb22cb378027e1b1c3e01e0d729299f2e1e450ef1182a8f80a4faf4154333d9ec44802485c103e12a51aad753902c1b3a67c83d70a24819a008f9e196293153aecb28c94f65214fa9bd430a00b3ba18944b0837cde5e9c02bf6849144087be0106ad21befa011b41958b6de0299074fa3507e3a0c21608ea0b20944f8ff27bcbe813855ef34043a330aa84214aa995aa3f8489820740d583027ce63a5a408ae308364aa67b286058ae48a64321eeb08406e5031fd1f073197dfb18f97bef15d4081ca017871588c11a82048e95eb3c19d6bbb8e1a65ca6e38f2a00004280e40020010200051a1000a00000010001026880000004000080100000046d038e4053c9a9c812d744a93783311bd542da98028592639b523c6174293e166126d0d4480d5762243d6104169d7e941ee831c9a20106a6de6c5795bea581e86c2b968984b7a78f70c16870e7102d119bc3710e028bad0314bc933d2b64cf81b4288126184000202248110112002a03c408091402120c100a142051a015006009208a5b2457ee8101b0a4180d91b2110146f08c3d1c3a6dbab0583182d810d2682d4cc8079e12a3304015889a20e81190239e920903060c0206285e000502b42edc77e32f7e52de945bf315afa54acb6dc1249d9711709abb46765e6ccf6bfa5cb5300461511900600f8240203a400c524100000a054526208281030c852008018159c010151c44911a0e21919004fe009106cf5c9414013b8dac879e0c0956c68896474190a7801821536dd049ad3b85e211bc1ae2e1b6a40e20d6e36680130c8888040f8a0b3f8118c40050f0e85169832b7c69ea75c547f68641747896939f937a5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_0 : Between 11 [4480,4192,4120,2368,2180,1168] 8192 1030 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1168],[0xcb9a876543210,0xcab9564387210],8192,1030,10,259,b26D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_1 : Between 11 [4480,4192,4120,2368,2180,1168] 1030 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1168],[0xcb9a876543210,0xcab9564387210],1030,0,72,259,b26D⟩ rfl (by decide +kernel)

def k26 : List (List Nat) := [[4480,4192,4120,2368,2180,1168]]

def b26 : ∀ P ∈ k26, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b26_0.join b26_1) (by decide)

def b27D : Nat := 0x6daaaaa1c9fcbd9439aae4e3c5e05837a99d640ab33c11cd49e164aeb5a452c08188e2222011e922b01c2c32608401969c1a20100015014561664b2010702515558b2210c905838085190a606002605423d260841a8881ab0213e12312e586cd3c002c01ec6fde006549f659c9963cbaf700d326a6c6f70c16a400bafd201b0c049fb259c096a892a8fb70599cf26c0d012000808000422f08492028a0090080981020e00800c010840810102c0084390453f211d06630045603b6847142a3c714475a1c6919b1042c11338a272f68ce0c403120c1474202f11625e4440e30920f8331c4e906107d295c809188044e12403415c0c0050913055463cc200839118944349702400137201439b048280aa20207fa82e468221c011f81c0663602c340340cde5a92b177eef629886f4161b7ecb8523afd434eccaa93cecb379a1eecc17c0613cbbebb10a0c950d6780e8214208f90c5561bc1620001c7450f12c0b1aa68950db27e0750ab423d3e031979a3fa72592d8f18d4ef20f2d004d198a60ad06e9b4c8b68a08275e33f34273c8de232ecb0dd2017374602096da4bd5306a4087982b3c3e44e114614c002966d64d0f0a3b2b536b6a6af9448d90c08b37aa0486061f95aa4aa9f8ec011422185ebc7070df323579cf23dc78dedce3ea0a421a1b38d3decea8ac61700c7a4c611048000000200012088080000040082008020510002080042100400138050139beb588fb28c72f5cc43893a103e10170cd78416acade392070066995db75d38734888109771071be95502535d8ef14101522580606340e4c22067b4c8a548185644c0cd08091d5b5981a6bd5010220d205baf280aa44250a8000604100c000110268800d010140228c8100810000819c2910aa1894659d8302f12bbfa6ec075a5042ac29991058687ca6bd7e405800b10a6412151128a00f8900f1033780202409954216140e83dd3003cf8b965c84a7cda473b9bbd2bc281e36fc5968580951756474612dc957a048090000264820012492890208402c0044182008d800001c410ac0142834d61a7e1907deaed20810f99416d387a3209a060415d643a01520a95a0c56b4bdec21b825428c46bb2b5f009f84c490d248839de2a3d4b8490fe34b2c34893a46bafa1d1ec9b7a65b3571e561a2a30d5b0d52c0521cb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_0 : Between 11 [4480,4192,4120,2368,2180,1154] 8192 641 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1154],[0xcb9a876543210],8192,641,14,232,b27D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_1 : Between 11 [4480,4192,4120,2368,2180,1154] 641 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2180,1154],[0xcb9a876543210],641,0,66,232,b27D⟩ rfl (by decide +kernel)

def k27 : List (List Nat) := [[4480,4192,4120,2368,2180,1154]]

def b27 : ∀ P ∈ k27, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b27_0.join b27_1) (by decide)

def p28 : List Part := kids [4480,4192,4120,2368,2180] [(1104,[0xcb9a876543210,0xcab9438765210,0xcab9438765120,0xcab9438765102],215,0x4250f4ce59308019d210b8a7206a279f78b8ef8f4582363789707ca020c06819c048721614a020045f654c9712b3b248081a5c06400011a07121446a42019096a39231013160401a908841e1c3443177c2f436ca149073031b11114782caae4280e936d3228003b24125917fd52434a200e25d8430010e6c850124abd5e14c6ad79a7cd903bd3320000071c048100804001000c192080000000040310080080580108327441440638802f295832620caaff20c3dfb7e1d1c6b64e431f047b76c3096401e0fcd1604f8a0208407bec79a560145234d0196780609988ac0006173a00760a122180001241a44b2c448560608040da28886ca61873c003e80309cb801cc6d8782309a152a41610426584aeeac34399cfe8bf49862fd16edb49528321757678eb68dfa019128da4c43e758a5d576e86190542c9b95065dc04020c07124264ce90dcb2cfc301d8014823a42f1360e6ab95d12e6bb4ae5241bab472df4134036c950ca0e190d220b31ec02a0020a34b11a7684c3691cba47a673b796850368bac9e33681639c86db0af101f5f4f4f4f428d70b797003716d6cf033e3ee872b0318121a09b0c92eb3026d33010feaf1181bf2e99a5da0ce7968038c3436731c00855ac100de7402510400020008000000a000400002100410410000022000400040395c15e3eba1022bea5034126ca7c9d3d64054df901206ee1c595844a027024613000ec05459e27a03b5a7e1b2994569616762184e9f28604aea2f36bef8437265494169e00ecc5c6116b78245f0b1840000104008122008d480881972000094e80801e10b74c84070410807c0072a4f988228149c81c813724c020966182d60044c700449c5393d1a8709945884ac44449034483808075dc008c0201ac01802c8c85b9d4140ba5a5d01ff1669dc87afc7eae27d0a9ebea60ea82bad80942c2018004b3d0c02218801192c024492990800064c1201ac40ca41002e4719690441b824e1a5cd015104c848e9bc5220cac8260fded280c0a01e27ece1dce00181871ee68090098f51c045338e15ba2114e67e3541b20108ccdf5a76f71a8b9b7e564afd4853c8a2c9e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : ∀ P ∈ p28.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p28 (by decide +kernel)

def p29 : List Part := kids [4480,4192,4120,2368,2180] [(1092,[0xcb9a876543210,0xcab9437865210,0xcab9437856210],212,0xeb29b2823fee4ee9afcdad3d2d0dcceff117a5d6fed00bc583fd8c609964a8a0004ae39a119483f5495dc25a00202841eba402b1102082218410c341510048c62340200a2152062d49312045bec042746b4da192f71f0baea922060598c1bed4c976b79ff6b41b0710d8a8d6826c634de11e69b1df559c73edef5b9c18faab1c0e429ea280610d022021a2090140052588902ea192049000c0c8094a04006071a72d11b1248b03c9030c04706914c64ab66043a34763159fc0af08820481564952149ab018030391164122276e1d07348558a7834a88823743a87205810420030e301090b1d3e0010132b0b38010a11744180a8478daa3272c50c718c6a20082008961e4942003ce109a8962e9099f82b752a3fd5bf97430937314ddafb6ec64a5ef05671511f8314036c4894ebf3224f8a0982584266c12f4b8185042b32b28aa39a7c8cb788a9c8c5834c7647c85cfe1fc82857291a5a8014dea1225a8e20173b6414470835eb9db9858729e8f88b7c82156c15f1b5c58c76ea1b0fc2fc3e58f0901bf41049540fc08eafcab235d29d77f1d85c9cc8056fa5000820dec773be887c68d018d64ad0a9bdc7b7298d8b192ff972945c144028f7223d906e5a28b42f6f43204000080443008240a0000006220008000c0800000004400913840a9c331992ce60c0c55306449cd07a24612227560c8a082d6688918222703908791981148907c91ca307a51057a6eade53afe6c001f8472656200711c925d85e91885d727296333f2ec200380e0820a8ae30810000140000008a608100bc200c05100202010005088421210c10048162a3d9652508a0e5040c8c132615d980261183124455414900762103260802118240e1411c005a0d08046c5c28e046e63392a01678a3c4becd206a5effaca2c56263a280d816be47c1c63610182900227128801082a00c38056a47aac811531380009801880626212dd1400021a876c178303b011281510aa006c643846d12add6021a5dd84a272d8e3432d4cd7290f014f5c8054959eca3bedc02fa1253ee4b915ecad99c031117ba308462bec42c0327c24d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29 : ∀ P ∈ p29.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p29 (by decide +kernel)

def p30 : List Part := kids [4480,4192,4120,2368,2180] [(1090,[0xcb9a876543210,0xcab9437865120,0xcab9437856120],199,0x5530954c3b671de0f2e0a3b91cea989a7cc0ddb0d2a86e419087d0058080004773021542b40087903240a192684a13128040801a54022d2031112140500408b0db025030530828980ab76a9acf0c118d1541250e7c55100c450005c591df282c8bd1433e65c218c9e3715fe08b8a910501830e5d685c80aebfb30dcd804051011984000081098280042104c4006a0314013018406016494c080cc42ceef54c6a71a0218257bf21a8831d85896b0a2ab69a2a80826131a24891a2c173c8c03803f1ab011b88462501c5021a0500cc302107095e2004442610c65e071a87a1c1592465e800a4aa24060c61cc428a7706a3d260035040c018200d5551c4a950ad4cc245549835147621c3cbcfcc8b2f92cc85b8048b91e912209865cae895703575139098d2980aa5e090c9acc60363b5d8ff0e3600ac0093130140b5445484c18b156468265939285c986cc0a164f6fa5498b193ad6db7f625a1b00417ef6ab68140c6f4b583cd0d4974ed3670a0da73561ce5021d13950d10de8e4bf33c051a08385ad43357ac125058bee9a34f078eab3230dc7e52d8637e4818fda8ee810995cdf0c880a0779c0000000d000000200202210a408400810880000000400000011b635885277fee87134819227e85103140e7f5c4186faf8defe084a8c87f211561405561162ccaa1508c0fabe1d80826554c56610e03ea930e0a6ee4d3a48ac4a2f7308ef37380552a0e9522036a048210c00100000611021611044841446814c045000133490842b1920bd07712121d8881dc7227003304d63271e5ca20004044b60444f8431285ab0303990c9c126451a4322069201aed44fe03b27e5a27cb54c9692ac674d69a2ea384814903071000caa9000298d190049060c804280ce300284840864814610ecc620d04f2881cdb4082042165808011032429440129d4d17256a401e37114b072408fc2370d5aee02ea00c81da454741f27f902394b1acea519c6bc2b2d635920437dca6fd5743e0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30 : ∀ P ∈ p30.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p30 (by decide +kernel)

def p31 : List Part := kids [4480,4192,4120,2368,2180] [(1072,[0xcb9a876543210],182,0x28b364270373d989f6ce2c335815e3f89aaf79729a32b44088478884a02d928d403800045282317098a80981a020150e009c0059488080b61691e630822011154d80a8243b82483a97186bbb988934dab18df60c7243aa8d5858f335efd5ba76e3bbc92b8db629a6cb683b29c8d000c244714004c04b06240000004184003826401c400a200801a120870cee43056deffe48188eaa0426708a22c06e96383008769148489981f4c413870e980c821c0aab18a22d40e8c9509a01004064620602aa48112607147082050d6c829d189806d9bcc66a2760b050da8a61a00e24e28942054408b129addf5cc5dd10fc069571ec741eca0c9af1a71e48550dd14a6941a545e6a1aad980080aa2295b7393b81116b32028aab0c018a9315c435547e0b068d31fe7b3245b2c8e2d9b10120e30410f6f40ac350253c97288c4501edd4021b1915ef51dc3382e249e3514a29e603a9133a1bd13b7de0081188588dddaf0c28eca14fb816d7bc189c87add21254e2546a5fe514c8a4d1b9a423dd1de1a8029bb59bd02000000200048000400044080080010002820800000800235f2ef1a6686d446f76c4ddc8d5e2e9812606be77128c98974441c132f03906732e2b9371c26d1381530e6d42c5331ff349884f066239665d22cdd8bb37517c44ec78d0013040888502003820100810400010404b00f00004119a131ebc0883f572167b26d50e4da3aa22931c1794028866007bd7440143306132362063308cab1b4300e19e0221a18ea4ff6d46c2254fd6f1f65d2440c37eb368eaa81cb409001210c188402c60902010810000d1c01200e4041026815500343882a502113d52a4d0dc2888d6b004632c1cd4783b89660a0ad3366849c7fec09a0898cbd4e402485c54a14279c69488c62481de921c57b3c70779072ee4676),(1060,[0xcb9a876543210],162,0x33591a4f397cfb306a2dd25430fe37f02cb2161cd0ad15940882008c54a46a4040c18101945624706c942a12d0c00a9000c08429acc38bae900a4223804107cc3c170850d13be797c4d540c2fc08bee8c01169186a1e68c92cb82e70cbb72c817fb10f95b650288040a600030024030184000009606201100921d4096694519c2c42ec1b1e181f6186c35e08e9a41936224108a182d4a947011b354548210068646dcc014b4209a8094404928300021854012c8880c0a4fd290064002ca842505d3bca39420f84d5164e00d591020aeaedb703570d0febe0a1ece66e2552610c7388fb964e90f8cf11563d31bd0910c91e401258660ed869557a77024f987403e675f3419912d0292cd950612b2040484660f289e04344eba733e76263a0e026863bd2b3967172916270656ce72136b796a0d55550e70a64d80880d0a49a2eeb676dbf432370646e2780a5cd757f312c7554b94eedc58ad4c00008400821d0020880040001884280000012009078090f44820b0d1084703de8008901c1d3300cd041332a082d02ecdc700c82532028511cc8d218a45cca4c160d183ca0d9804f34e88af0a7e087b45d9a00441300101200a85033088ae010e8008a0903206e60431c43d13c1420532098046000be597985204ad3120ed2521bd140108b1410120003031408c068c5164eee182a66fdb2a93b4d19661ffbb28973d4401000544000318c80001200120000400044415e436a2c4ae13aa10456225953f250ea4290866928de62f3ebc1390e1034f28325eb4c5970353513630287e75121dd3a48dc9b020542b1ef0114fee2c11)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31 : ∀ P ∈ p31.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p31 (by decide +kernel)

def p32 : List Part := kids [4480,4192,4120,2368,2180] [(1058,[0xcb9a876543210],147,0x351c62fa3976bcd09a5a33a573adcbab746570035388154852b6130cfd305b23c1015349b59394883804a5802d9800494002838504848073609fec92ef70117eda641f96654dd6911c4d46392201531e3ce272dea678fa913cb0eede4008c9c401410940286206c006a088d82300149222017896ce4742a2b921172be0c4e3982c5498506e624b4ad9061504a220108c1642982424d2a400106949a03408b6010910082a08a820218b552950c2499862e02dd205cc7234ea08a0cf7a4eef098de014d977f62710c340f43b25bb2e59408a80210327aa77861a9255257b1b4ed1903c346cd3d543186f22d5a1b800e1830230055ae9f10de68649561b06c578424a4680cb9b6e5bf71109fdea589bd3d3d1a8f73a0e4a35c155b26087092c5abae772fd2719cc79662d2bb782dae8610b7218ce4fbb52b551600002024380080090010000120006000800408562b5808ae241004888de4d2c0f008aa6d60e0e21e440211530b442641c90bac7e61d14805fca90da1b926222d12b54c6bb504bbafe1e72c1480400080230c3200008012308900800102012eb3766e390c70040b481ca160130b4c0201245815853b33c312e534f01708c05966415e71846facf62cb6139db87c63feab94d7edc1080408549910088081001d200492820000079071628000d8848aa48d3c017e2d0408dcf8745645982a2ca54c74809ea8d70d2c7c130c9800f1d019820cc1cef53f21097338e0030e9),(1044,[0xcb9a876543210],148,0x5d7df473e8169b29af51a02b2d5f69f9e5062588a208383298034981a08ba5ad2a4e086802873105786c160c4920218701a420080c384a4404b9d6411eab2dedd898bd74e536ebc354382a383ba1a6aa61bf4d1d9aca40ac582a492f900018308040c12143028001054022086000002af25c67f0d34ce8c783500b2a04067116ddd9b7408b010d2e8a803104f6b8980ca0130a6234180dfca40100983805288812828111101084a87c20112d2c142c47290770d516aca278b2bc18b5f9b0a5e109dad810471d902f445daf3c977234a8816561ec14e852b184d4cc457c5848985d2c0143b1e152513b160fd3c195cda6e1542223249b8ab2784a43adc2018bb4822792c0de23500a1aa411ad88d45a4e80bff9c7216e9c9b858bd351bd207393b1e21eb24b9626e4c9e2ab9a1fb7169bc35d3c57d34334f768aa8800002000000580a1400480100000024015017416c51a3348a0f042c52364ffa2ea0850a32102be9a497668445832d83a4a8cb30507c8e841db6466d355a754c0ed06160198da09b4ade24a81801349505000001946481043140800001b00e0da812aa0058ed4098910ba4a256ae7c1052c4700362a07806484b196632001405a0440460c79d7a7dcbaa9d6558fd70a7ce1599d010001900030854cea04401a9cc9a00223b309ce6c0212a0e200005a3878421104168980c36600a8686f0b67a154f3af0cc039b02cd2100ea99bc13d800d09e28572b7207661566b1ebc7),(1042,[0xcb9a876543210,0xcba9876534210,0xcb9a876534210],126,0x3787b68362e148cc883d86e0f3affbf434d502b42202845121ad0991818006c020815007334506ba284051812943608ad6cc1a94dd17cf7b2403130d68114b93029649864b6970e00829c40956ca862808002342080902001040140890280015d6be02678d4b42b298808850325d59750f094b19050d094003cca0541460ac2d420b804910c58f47430e6e3206680a0a749044c2b829820082064201841a0ca996265fd738541b1f59648ae676a7ec607008a61219d04429030c0c02aa3a85fbf81e6731479ebf18438d4f2a55910120e807fe8e215c35fe1c31fc00fd423233b08cf6988283ccb14791e41c35c144dea3b5f0ff6015d22b721da4b042505370467ff577c1a70f769be6fb8e2c2410008008000000048000300280034a2f82edba1ee91edb888723113481a90db22634570b1bb0f3a2525c7ad6f71036b3031020dc4976b4da2c11125625820012008881480648090281012000791080a41cd9f01de4579165998b55b61392240a851560289a234f93c50dd7704dd8bbe4c9c1fd275f7ef18d67fac14404a252132400615641002100c81022124c101001641638a68af208c08a3321bddc07d043659992a8cda960d16cf4d790ce01b854737712180fdf24516ae499),(1030,[0xcb9a876543210],104,0x9ac7757c425d31b35ec1791a8b4bb05192034031640c54420fe8a40c0220cc29c68340a9b450056042b66b8f6423fb4b3e0442c7409a990bf13c20b358b30922564244408040440020090528216089018f1b0683b6991052474612183203483630738d6488944813c20b19542a0e6145bc4011c0e618c406a0157190aa402a062410340c36ecec000c30155e8ffbf46bc8353000308f18ed2e084d88c4e1a0f1e1e4fd87d8405b4b0abe05c842780030021081f1a6826414a82f255ecb137fee148acf0515f180c5b175b48a8f6c2985ba10f022011c5e682e0f7a84390000020000800112040005200017b8a8cf8a55d660da9c280d4560940511094dea2d6278b2890d1824fc10a97ae62471915008a704480041040009842400804430c334e83aeb326452c859081ac072216d007136541840f713030ad60753c2fe619772f9cdc0075c0066866860100084c750a0429adf004096170fac01382007b54051b0c73787c70a42786b346f7c4a873949a84a1aa32696c8a180),(1027,[0xcb9a876543210],91,0x630534397129c34b43f02e31e48a010e9233871151b0144026260c0828020945001c2a616b1454aea99ae617fa08350792a2dc0363b6bf12d540a00080a012800420202057221fe569d98d6e737b7312b039209026b47c0a3a7014dae0313152030289658a257020a111951796025246b241dc480db158267eab5dd76e90cec02a5b1c72b604f5821560157e9c2c49a70e04ecfc2c814e04888e0804472072a26f581ba50a5ac380b8486ac62dc917461ae9840ae73e80d2c21804fc7315b9ff9f100008001800001002080020789a730046cecc0a209b734d2c198797ddf31d80c6b8588cb95af030f8a002935005002200000000048cc8400811419fa2883e6d4a22c7bc3dd7528325ed7721888e9b1e0dfc9c56a82c9f37448fce20831a00008060e8c1420021481c9f94a3e240e6c69a496168178dfcb1543af8d7dd1f16f22163e145d3b8971a6a),(304,[],67,0x6a8dd6e44e1c5d4fc487423bb18030a3424f049008011148111f16fdc7f11a400b4cbe749aec7d294aca000411100289c23842382105f60241a8879d09229fb408341af0401504448010057014250e242df9cb01954c5708d77ee7e361cc02a0020144c68a005b25c5c1ca65b4b05f3072a35841a4814f6d3eda10ce68a314e88320fe7f4396d62b08b1b26256e2800080048a20083000f22fa84e2ad638f0d745c788034dd92ef74ba739b24360a33a018180b0c0501000308a0881e2b5a19c4010c0ad10b016857c3a4bec3842a210f0802090751042804c789be1e00816aff250c3e4897416c82f9f5729fec56162c6cd97),(292,[],62,0x3336b741ac3f446d10d3b9048455805108a103294a89a408729d3e8c8341d24cbe2349cbac656433001008140200c5114da71806a42c240d9ccb5ea45e4002940e50080402c135a2c61c07e720b30de8b4b2a24bc614ca50236cb5825b02523a552f290c78b69a5d0031f3584db9d442e85ee2540092e2f2eaef306076e344b35a5548440020204811000803942278992008d1d8004cd87469a2121a04e2699aaa28ab00030490241202808260499468164478038d2074004d507dc404e945e1b7c614ca81a100164a240c05884a85a6454f701b0454a396cc828914048f21286f),(290,[],59,0x62a996a7baf29f61005531060438021e6410461e08c21c09fc12e12aaab8d3de65a8f8a490022428810105002abb1285dec15b41450c507b038a94100188a2ae184538048a2a883ce6014938f3ce35a5d59b8ea04b2ba90823eca8c980891fa603ee0859d551120100537454b410bc9fc66c023052be5dbf5f2ec6f4faa2180400020d0012a02730a90a021cb0832be10543e3b67178a8a0b938b408218480204210024a8c4d68313532c061485d62a282c9ba23c1fcd43a932202c40002049812bb270502b3400a99d1ab055658fca8f2cf0f2a2440),(276,[],58,0x18abb2d2fd655e1942841808460cacaf04c8c8441404857d5a2b0f7a5ddaba974c36f5bfc480850002400682c2881fa301f45934132c9613b712805104443440000482842c42e3c198b4870d88a4b3135880488a53728f475df21cb081b2dc3f6b018a0114029a26ce121167fb86af2724b70039ef21e1a73c465ba400820420404002489362b40a4a4484c1c091c3a853a71d156930449082038908404480485d109ca64a080902424a1b7223a04913a5b11549eaeb100c1815820a112ac8e1388454788b412c23256831d932caf78a9150a),(274,[0xcba9876534210],52,0x3dd520da29a5a401873002093116a100cc536ca0c3a92ce51c16b91e317c0751408000440020204690e0a48d28475d7c89831a17c1c829a6822810e33060865c486e9536c6e5768be0320136c8a30b8c4ff0d0d12e4a5ab2204594d8073ef0bb96a718e7748696963054b8887d8be0202100101048c4ac2f6c8c0810400a892f270024ec29a28e3b010d0216016dc80807808f81227aa239618a821004da8967d7082210864456000106b4181a1c87aeea7b2ca4200a16fcc9a128987)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ p32.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p32 (by decide +kernel)

def p33 : List Part := kids [4480,4192,4120,2368,2180] [(262,[],43,0x769adba3d5e5392a8c164508c0a4013669edf92c7b8f2a86e39ab954880c09483040d46e0420280b09ca8b1050c5b11464e5a4004062d80547866e92c00022544437693a045cbdedba9944da4b8e969c0ad8da8cd3aede25cd9b465002105008407b10d4b623bc2190ba1890983546f38100021008103eb6a986114a3940321d0016bceb0d20340c205622332632a4292988c3ad0361b42a25db7f67),(259,[],39,0x1617fde3bec39410dce6009246043257ea5f07c78056b06c5898010550a449d4751c05882aea343c0960050a87e807c5e82fbbbcf216d0473080c24ee226fe50a8b3b12af0e0bf274199a393a57d55dd9b2599102000000089950ab9c6b34fdabadc5c7cac98c6612000400010a01a53e25835c8919e7b2478e824410001011544ffc8b223614c0a9a45cdb3c0b),(208,[],24,0x2ae9b688500816adb3681f5254d94c8c98020361954222c59d4b426224bd1e68b88e3d99a553660322f060820441907e8cbdd20100a110bd425ec00438b05ee00c2207d31d0811d16143b7009200c241ae6040f76bc369),(194,[],18,0x3eebe85aa96910d4df6eb2e80314d90a390685221e01696e3707210d10e913e77018e31d90b9f104a0385603009b0132888f4d5c81070c671f123022321c00abf7d),(176,[],15,0x42eec0d0304b4cadb070000693673d27b2900a3a6fb75c0247d198c713a6d4293000057904ee209c004114099cb33a1403138166de4aa),(162,[],13,0x65008208222f7ff80019e23d38811821313d58167c2ced23de7d18f8419c11a1054410045759e9f44608c4b8295e5a),(146,[],9,0x126d1801890d84258ef75051ad0fe12d19cb57e02d01347080370b8fc22c694b08),(131,[],4,0xc30335a0206b21a4c14e406da0d41),o 84,o 82,o 70,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : ∀ P ∈ p33.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p33 (by decide +kernel)

def b34D : Nat := 0x13499edad84dbe341c5619299190b0e97029dc134b23b1dc1809a9b1840e11b7636855630401da2a0c4000008d302223840a018a202200d896848700009e29212418c010912eb00b8021268995ca88689062ec800d80d3ae94678002089801a8fa002640c110a90a7600370253d3e512996cea8c7e6c745686d020b5837c971855e652a31c4e5b181f609050f7267178d167819ca03c46c74d2ad0f1ff26d8406a332ecc48b7062376d8dbf0866aa868fc88a2000121400080201210001102e12a5001040604c4c80100e64814948a08882c94301c42e744c0242cbbdcb60511273240422d7fd0070b59888793f800a7124a06829400507f1902280a83860d17b08b5847119a473123a3806a504284a22586618012450cd0d4c251d025084926089b43e2a0db6b100b010b330a502f4e5a008218952051284112b61434007c3c00b8b60c1124a0422900a17fa2c4a4450d78810d0533ea2300892281436804520650080d9b036f9701abbb51188dd78ac4bbc9e8b41a33cd1892c07b7da03039f5ba03d101c26f6a4cfe45a4705db9c91af0f1153810214b148a0af9232e4ca4810593afcf938cb6e2638f2105310245dc1a116078cb538001d319a6c9a6c32232ed2847e774e310177907c1ccf6c2db86476472c414eda448a7bb085b442d502df401e230da50866e193051182780b2841d71993e9f90b080c075f2c75692f609958270b6c5d7098caf295f1aff4fc64f9635b3aff18a28afa9875d6415d805b6980e296d008a8e5a3863507e6fe06c6da7570e0c71c6549590fa7938c7de6b0676bc30f75b3e95234520965059f3cc15b254876b3b10d5d4243b94aa27000220210000202c08000084200084220104400440010c0a048000040480204082214001d088b2b2a302f0912279b98406e39c862009e89cc54418275002094b430ec811ca9487525e41848b942730685677d207cfce82779e29de26cc3ce52e1e5c420803070c9a610a5087c002a4c89081252da93c8799d63602408677045c99e682b48ff9e4f041b6705bb94d7022069084341840040250a098000e1020840080484516096040c0010295cc3a90030802d486804a9c4a04991cc442e82265044c5110194035510e30ade803b5cb41900a66c2b860571e0906c0e9807ee64986d84f4c6343ca920dad08905105eac687a05200b003de0557442f915b4a74c459a6c7a59e8537c2c8bff56e34cd33ad5bf1c76317fd383f4f43c5dd04a20108e0007f8005130843090000d2003e0a9cb1808360c1100049870180276c44c04182cf6730b65803f1d6439980931ba90ef4062000200ba49923505c31801212c09480b8d1be61311aede29b461228707e8b31ba4ca0d810c2d8c9a224b43d88d4ce48c32fec864bf42fe1463e7a0b6f6ccced288e9db837dc71ce5558b4d8ee7c0351bd69943aa5a637b07c6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_0 : Between 11 [4480,4192,4120,2368,2068,2058] 8192 1288 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],8192,1288,3,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_1 : Between 11 [4480,4192,4120,2368,2068,2058] 1288 1281 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1288,1281,3,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_2 : Between 11 [4480,4192,4120,2368,2068,2058] 1281 1160 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1281,1160,4,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_3 : Between 11 [4480,4192,4120,2368,2068,2058] 1160 1104 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1160,1104,4,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_4 : Between 11 [4480,4192,4120,2368,2068,2058] 1104 1072 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1104,1072,5,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_5 : Between 11 [4480,4192,4120,2368,2068,2058] 1072 1041 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1072,1041,6,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_6 : Between 11 [4480,4192,4120,2368,2068,2058] 1041 770 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],1041,770,10,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_7 : Between 11 [4480,4192,4120,2368,2068,2058] 770 194 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],770,194,41,285,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_8 : Between 11 [4480,4192,4120,2368,2068,2058] 194 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2058],[],194,0,30,285,b34D⟩ rfl (by decide +kernel)

def k34 : List (List Nat) := [[4480,4192,4120,2368,2068,2058]]

def b34 : ∀ P ∈ k34, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((b34_0.join b34_1).join b34_2).join b34_3).join b34_4).join b34_5).join b34_6).join b34_7).join b34_8) (by decide)

def b35D : Nat := 0x1f3bf6bec3770e8cc301820183a59da58050208fe20d903670fcb44406803675e0118404e0008386240714901260a0841a14cc2240dc088883256c34202131e8a5628f00cf93234c898510632c4a9b9f0f411e098106b893a0949e4cbc3610a354f531dc510dd5c08f471d24bb679d7a87f174d05507ccf0fcf8d861c0f4e909637c3d4c675a36aa8b6c5ab17f67c5c77c96265904ecc471579bbe85fdecf208048008010b08400047b20820409090038080040000400013000059000320428298c5ada0a3ad31650266bc81eb384903d3f3d86628d75547da18354be254498e9110160c108c1d661140472108d90e1eddb48b404c0b900ca7e09ed626ad1e721420803c280160010980a18067911284068049005000b048012262a647960045466bee0c0e7495f211b243f4826769154329b5913ff86d8f76040ac5c1b160b275dc8425036a5e81a27681ca229132fc0d13b7ea5cd8b67b84659e99c02825ee8602271ec28e513d19147416a4413a0c64369d8ad0082fc65250b48c901754a0cb49408fda4f6e29b251657a05ad6404162181c9610a49cf0976c73de3e51efbf580508a0da73ca26c30f467f2345c1afa5921cc3138b3607d5bc4fb96ff53274c3ff55711f28e4b004e68f19aae48db6b2c590583d977fcd24174c3da41375b27da70f55951295fe0084c2b61093ca4b372db59b235f01f4f5447c1fe6793a0c2c2a9aff50ef6a0acb4d04af0823b62345566fa996c6a0cfd8800000000620080080000880000008250001041006000028201800004011020046bf5ead8ae09bc1eb163b544d4428809c17ce35c01256940e2286641742ede550a0d5de127d724b585cdda9f1a9e69c92b6435420681153789df56041bf762abc50b9e381e38c83da86c39d2442a0d1fd3381b29cff2b068a3bac6a882b46808280400002048008001038106a20080420248002844000008200010000824982a234ce4dea13673ee6102e6c864d9f9a009aeb4309b211c88eb747b07be90ec9484c1dd50459bc05e0d0b1a076718c27465e934c8c9ff20a2ee7056b08257dd1665b01517daa655978cef9fa2c8213ba1eced32e996336ac10118a3d9e11008b1148140704602143904080c2106880904020004c82902201004b292061716805349a4a034442c10071d051281823a321c0d7a080495eec96f42092e8f5e79930abf8c3142e22c20b639d628a28cf69cce429454b62934f4ecd31eca9b04e0a1a054d2510250d7435f6bef18f167ecbe2cdfc149e44b4d45407f11794

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_0 : Between 11 [4480,4192,4120,2368,2068,2051] 8192 1288 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],8192,1288,3,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_1 : Between 11 [4480,4192,4120,2368,2068,2051] 1288 1216 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],1288,1216,4,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_2 : Between 11 [4480,4192,4120,2368,2068,2051] 1216 1156 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],1216,1156,4,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_3 : Between 11 [4480,4192,4120,2368,2068,2051] 1156 1092 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],1156,1092,5,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_4 : Between 11 [4480,4192,4120,2368,2068,2051] 1092 1058 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],1092,1058,6,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_5 : Between 11 [4480,4192,4120,2368,2068,2051] 1058 800 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],1058,800,9,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_6 : Between 11 [4480,4192,4120,2368,2068,2051] 800 292 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],800,292,32,253,b35D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35_7 : Between 11 [4480,4192,4120,2368,2068,2051] 292 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,2051],[],292,0,42,253,b35D⟩ rfl (by decide +kernel)

def k35 : List (List Nat) := [[4480,4192,4120,2368,2068,2051]]

def b35 : ∀ P ∈ k35, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((b35_0.join b35_1).join b35_2).join b35_3).join b35_4).join b35_5).join b35_6).join b35_7) (by decide)

def b36D : Nat := 0x9c65c7a7233823b35b234e06f32e06703e1cecbcadc6bee80b383571fcec3760d6f357044a82b2e274c00d140f461b1043b0222900e8c9f0d8dcc81145381fc43b4280822a10b2ed451242208a1808642e4122a503777407c54183c88001822a11200060015c5b214a9fa9201b81d3cb0395f070b9c4c92978a614f2a3b37e7ac6f17bd70c1ee933b100f7e93222a0b46382e75f5a64eaee9e347f6a974e94d7b8696ee33eaec29925e9e8a7256b37a2b028c200808d49284102020018022512010050080930410009001040006014101078011375c412d6cca08407387363381616bb7f972b39bc0266a5b532c2a77266f099bbc0a1340000c5e59721452824d54c1c57542c1146325a61649302294c0ccb38193abaea10642805204c05c11a204d561695201f02110210ce012401201089e010e3180402050120110086b288b80808406c827a02b7901952393a0079b098a323050703421040b71a1b95318ca66411314dd5fdb4c900f25eac3e1d363bfba592132f58a595aae7249e12a41d297d2d0c7b7ee0702e40ac04cf3fbd1a814f3d30742c2b9439eda5203fa14e7221d4401d16a233922072b2602dcf6953ba5032719a0c0c4153c4492d167c81471db53572c0645fa09db90b2ef2d12b05343e20112f8610c15c14352203eda0f241eef428aa90970cbb8c3a44ccefbd344902ac2f1522d7afa52813ca4e6ec9dcbc7c23cc029b14943cf77753b36c28ba17a406225c8ee182e99ced1e8c39bcd55975be32fefd069d9ddc34b1cc50d37badf164092f455ccd912c2141a1e820fff432e085d4d3ab4a009034692e27a47b3e4e9f1c5389910600008010200000080020000202000800824080000006000000110000000010800030fc43f14d22b5ce0ab4a996f2622847f4a15a209ab217b46274cfa2323a846843d78021058470c0bac5e843335ffd820d928bb62c611ab2bb2ca28e61b5488076d923061516bcc1e359e8518d667305d930302ce53521107d224975b109a3e427ef2b8a706806217d111020280080c002108030540093294020024130001200b000900080061000085828c00b0574d051cf06a4785d22624850142c869902138d0b7890b20a61d0da30ac9d2020c1f10a240d674552c0c480f8ea002084214d570804ff964fb41e260912ae885679306d306d05a94e9a9f27c38c4104e5d0a07586c8b3d56155a58a2444c9608fe5b0d6195ca9b41408b99902839000212814012d02240064820009904d00828c00a18b0981688060014185056e492452133323941ab9901c34e4665c71850a8c0f175c3c40912990049da2b08b08b2a02434a807ab0ee39078a981010190e03a842780c23f05953cc80e086e0e087279583f091079d0aa21b34211070108a8cae90b65b9b21dcb7127dc29e04d058275ee144821d26284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_0 : Between 11 [4480,4192,4120,2368,2068,1312] 8192 1029 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1312],[0xcab9875643210],8192,1029,7,282,b36D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_1 : Between 11 [4480,4192,4120,2368,2068,1312] 1029 577 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1312],[0xcab9875643210],1029,577,18,282,b36D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_2 : Between 11 [4480,4192,4120,2368,2068,1312] 577 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1312],[0xcab9875643210],577,0,60,282,b36D⟩ rfl (by decide +kernel)

def k36 : List (List Nat) := [[4480,4192,4120,2368,2068,1312]]

def b36 : ∀ P ∈ k36, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b36_0.join b36_1).join b36_2) (by decide)

def b37D : Nat := 0x14ed38cdbb609940dc2da877e8171a65c355911d8cf4f179096e30e1f82614647929c7f59e578123238444388434044160200f060540912098175127605400233b8a821890709147de1271217a3141eaed1cc429c2e22751c0000861935514a292002026c65201910598020928a00300100581089ed9e3a737055e5c792b152bdd1748a463332ac75172103cd17cabcd066d046e5ed83965c999420b5b1be6de68ee26e52ae562388bf8c1adda0556bc592c4a8f8cba37e268927e060c0730012042e280003424208000000005cab000118013402922085000948001000808008006c1e31db84e606085c50f0721f1669b47c8801dd021f000ee40529ebd44259459bbd1c59580e01100402988809020640804e48a5f794521503484c02e415128cb128e20b12c8b9f4e42c20191685919001d4080c848450b120d8008134708043a6349c81300f60e29003809c0217a148080c05801032580c41c4c1a4251a249874812a28f091260100c02400603402516d03e181624d85cec181e5acb4504ee24ac4c08be3b6edd7546943d76d94a54983a1e57d188c80ebb77c8ab0133e64e25a111077b4641eef0230015c09d40632699c041456b00679c213250250f23439a00554f15efe20dc62b528d50c7322220985d004631c5331e1adfe1e3e28b3858f561c57c0a8a4fa2a1230d6106819024d38130867a178f3e6a9fc478716ae8881848576dca4ebc46ab83c403007830b07031e8f33ee7b54aaff20743752494abcdbf00dc54dd82e35734219829a12c7a521124c8d8a28f8a84e27def95bf1935b4253f4526081997f0e1cc20daa83dbda60a8978ddb03a1b70e7381e1bfcf00d5096a43cd6991215dd18a7d4304dc337cd143bcc73a71fc837b3475550f196a00000028010102820200000000d140200028322000000102d1000201000000c008000000088818d4505c0858e044d463d9971830424d38021068fd3bd2b43bb8a6e04ef7f4d08f35ea155dca309f1076470294439510a60d20c1b5fc8154899e4b4d6e02cc520f8f2397f37266ffb5993260c09d457d9306024664f9b9a68881d38eb0b043fe7e9cb608809273bb24e0c161685c410d5490cb204060001909084104805011c18801220d88152001044103a8000018460010020026020938c178e2566a025814c360641618209c492389d5a335a9a4fa210ebb989c277a9ea787031018f00c9238443825042a2327001881e2590491210a200ea480c3413ef2aa3b9ac2f0930999c240fb460c58540f13348a7b01c4097a6800b0ace06cfb3a250c2aca684123b7e11b885c9d2e4b112171202091a00282038200188041080061e10043130000448103c5003810044a86501838814a6a282c15805e60f52101598c3cc11a060062b680a1a8b4417840003e023e4a006004051d4800c1cd330493dd666a7efce488c3043b12b5475e21d04ba8d5c584a35f0aad847078e5390a4011eb9e5383300c365c191c2c545108f27724fb811820ae04140ee33a63a157c74e52e2e0853

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37_0 : Between 11 [4480,4192,4120,2368,2068,1296] 8192 1057 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1296],[0xcab9874365210,0xcb9a876543210,0xcb9a658743210],8192,1057,6,302,b37D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37_1 : Between 11 [4480,4192,4120,2368,2068,1296] 1057 642 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1296],[0xcab9874365210,0xcb9a876543210,0xcb9a658743210],1057,642,12,302,b37D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37_2 : Between 11 [4480,4192,4120,2368,2068,1296] 642 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1296],[0xcab9874365210,0xcb9a876543210,0xcb9a658743210],642,0,68,302,b37D⟩ rfl (by decide +kernel)

def k37 : List (List Nat) := [[4480,4192,4120,2368,2068,1296]]

def b37 : ∀ P ∈ k37, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b37_0.join b37_1).join b37_2) (by decide)

def b38D : Nat := 0x1aeea095d820bbca88126f6fc1e7db9d5d3a21b96cf80f48c301cdabfd17e70e710c830890b082009a2dac4340e5871523908747106521868718004051040533821c019aa8e9a31eeca2021283c1091d1000a011091358420f1083e1e5420e01059119ea42f185123c40a733965f1c722c8bc67cac6181bf717793847856155cc079bebbaec1e1bde763417576f74459d1296a531ad96030d994a2e43913e84831ad021d620000818080040004c100c00082825000004111272113008001040c31100310420f78430e2b626c0a431c25bb2f0324e3baa2d00b11158cc72a8836311831d00a00c69ce96c4d812cccb8d8064da5822e550c3a930140b105e67be2c2280d96d013030444541000001870ca290a4db8122e61609801501828017504d90c0215258d9c95276464a2e0784000aa48a00004b20013a0d3c5704a6bc113204e5228559aab1e23ca2e670a29ca71c5e90760aacd5f80347bc261121a64f605a57e9480d9224024a221cd749670e0dc4d3c984015b7506ab1aa71c284e4a5c2c5a4a097a493019c7e4ac838281ae3f1625c1a5de1e85126114d3ad7092a8bc780106b2b7e7283b039415c3a698429e84ebd19a4fce0a61f090e1a88825ece8a77f937d5806edcb6e1e50243321a41f241aef4df5bd57653d4278319040632f05548557559a02461dc2db624ca503b6aa57eb99a0c22249871a07470ccd3bf161cd6ca8894fe841accc7388cfa57e71774bb0f0509270b1714f7280ebb1a51a11148acf22af001810000010820001001101010021040210000040001000000004800000001425b411532d3d2b2401055d0e0844da556e89d31c94c710ff91e3a1613f13e8f05a431f83d8719d16762aa81a6150f729e2702bdece829f97755ad109067b5a338c5e00601165d426290f52a12d273c8e7c2650e73dcae300863a87c91643b720510042000442241a040020401a9824a382300009000400088406026a8108008088697711db7113041676fb614c2059600b308fc895b43760437122822e94ade22cf070a38e8cc5218363904ca1840a69409329b44b432ae7cd27643604a35d7d251053a3a4d524393f8e4281df9959c9c047c0f4738bb26715961f2a69f8d2908b1f971b0e608096102aab2078140a004184a040201000c220002b82e5342608a43010688c21c1a13128081a501d288fe4006867e321e425a257ca08a311313c291061a0a0f538d8ce09c21294320e20980c7956428182488f2ab3d280e032f6a762530a68690cb2465f86b38a3139a29f9b059c6a84b91d9ac44e493aa15021a098b139f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_0 : Between 11 [4480,4192,4120,2368,2068,1288] 8192 642 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1288],[0xcab9874356210,0xcb9a876543210,0xcb9a658743210,0xcab9874356120,0xcab9874356102],8192,642,14,259,b38D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_1 : Between 11 [4480,4192,4120,2368,2068,1288] 642 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1288],[0xcab9874356210,0xcb9a876543210,0xcb9a658743210,0xcab9874356120,0xcab9874356102],642,0,66,259,b38D⟩ rfl (by decide +kernel)

def k38 : List (List Nat) := [[4480,4192,4120,2368,2068,1288]]

def b38 : ∀ P ∈ k38, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b38_0.join b38_1) (by decide)

def b39D : Nat := 0x2cc269de90b2ec73634b4a386272afdcebf860d13b1358bf0577f948d18407ee244335c97d54e18c308f3474455ae1801800051502c4502a44019540c045220f680140b2201101500d21058060415d108f06a2f09c71240511a801bc11180e144e1808b10ca6d4f80a85c676c12b90291243e25f92cbdb798546ad6d2bd85a731c068e2712dbb15302cda5c0e83a75899022fe3713c0f95465eab3e355fa57d999c80d5bdc89abcb56361a142714918084280081444a40008018001448008048c000100c0208111002031c0080642c01113080e1c8130c8adebe3b01e1a55ae0bc0b8b675538ce2bf35342c211fd1400f40802961ce4c28b8ce1662ec401b022a1050809cdea79a01e316ba84b7c20510e40102d11cc25948000960408561a5230282900300a02100f02c661e088f0226d40c704414071194110213ab07caad05080248a630a4788327058060ccc082b81aa800c0806b7e3ab9f917a751cc9aa0d141232442799a7fe5f482f4a7871e276db7d8a21f9d5ff0c00c90dc60516f9301aca108ef052c462bc586ba75c9001eb1389d883d3a52a9656796b127f518221d72eeb18c1c5a7a7cff2c09ba1343dd2a169e2f10dfb650337dc14fcead500ca3c061459782fb68d010f18a749c2665068d7ee813d9598d80c3cf11231e11ab4dacf3d2f61669a02d8a3c5b8f093464451e1cbb7a6df654a0799f0d87ce7aed511ef10d5146a8a6b49d0b4b21b55c1280223c52dd566b5069d83edd5c6dd870fd3eb85e3c00f5926a90d9f5f8bcced95b39d0b6144a47c73c3c4e249bd4a9b19ea49af08010204244000000408c0180011000000050a1c000020001000400020200000040079fe589dc1cd1a28894b9dd32cd77ea39f9848403d42eee132f71435e36da3c605b5fd0d9d50c0235f5d3a98c0a8862bbe7f3826b838d7bf464cf026cff9a7d766f36e5aa6c2451f4944079c966023e0c1c0442384611a1c5b20f9f4755d20226b59115ee740108a00a21200901000480080c40300100490008a00004cde0814108d4310811000a86418cc8650b1362464d9209d90043ce3a417609a6d6191104391769114711806c8234b09494002641051a001c0c1c82f3a43a2c1a8515c90a0c865401b188e1b1180aa41a430d80f13fa869ec458d9f08ca9ea0855d20c3473b51c9a2c56865da935467a92e9252a40878480444020060888469c20010812aa02143584289003f3240a5091021c202022440c2c1519cb0ea4a0a20ca06e893392a00045c435eb150006403290023a3123a365267622ccf19e2eec0d512850576dbc7f610f2e821e958362797d92539b971ac0dbd70ae126915100c857842fe1e11e672a3da15f411d4962047702d94247584f8e66a83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_0 : Between 11 [4480,4192,4120,2368,2068,1284] 8192 1057 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1284],[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643210,0xcab9784365210,0xcab9784356210],8192,1057,8,273,b39D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_1 : Between 11 [4480,4192,4120,2368,2068,1284] 1057 577 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1284],[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643210,0xcab9784365210,0xcab9784356210],1057,577,16,273,b39D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_2 : Between 11 [4480,4192,4120,2368,2068,1284] 577 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1284],[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643210,0xcab9784365210,0xcab9784356210],577,0,61,273,b39D⟩ rfl (by decide +kernel)

def k39 : List (List Nat) := [[4480,4192,4120,2368,2068,1284]]

def b39 : ∀ P ∈ k39, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b39_0.join b39_1).join b39_2) (by decide)

def b40D : Nat := 0x18d68d353f58178ac6eb4a939ca866a846218aee1b94a638827b5afc98c45d468a00b210a02848130c81222096000f04265822a2048190c8292228841c088c08f08642072b13b0212f0a060459007c604082aa4d9d340143422895715a1afd5e83cbed186d37870104994a173f0c5033662118d635aed3d61e985f4709cbb66a21113fdba8d140fc3af403fe9b483ea70a0b422148203085e4c141f40149405100002208c20302140801101303001880c00440d9058018009722b2885159455d7044c8109e0e71b2942610305bb014032c0610550ff17ca000a0bd002ae098d0a72cc5021810c9179083003281980102a5898a0a59d75a3550001012222c0880815448440484ca3444c8e40a404b003240104824874c08002f114246a138a7b4041911fdb89200048a0178969a1c0651615aa41810bb15821abbaf6c8895f27ae459122d3c2e3f87e67c0b90c8882b31410acc9494c11a12c03720bc1f1ac3b4dc80796740a34d8711800a5d2544348041331034a64ff09a861ae0a06a9467e8bae80d63fbc80e418c2fa287b0f11ddb26439480e922ffc2b151d432aa50427f80536255292e49a61404b805845b60af34a784cd1f73567518e2be4e131545fa5e63e0b809e76fab87d3c4ef659fafbb5deb1e12791c407eaa41579441ea12f89dc9acd55d1c8dc99195db155d3748052814406e8339354db36bccc2bfa7b145c18c1e82723facd6084c6799f61ae421736410008002004020005000400000060000040008000000000000104800004001f15ab8e21fddaeefd54f9f130050d31f80df5b2c9b574dd0b5578094bf828cf217d13a5bef5532e91fce527306045bee6641571c0ddadfa94024b116af3e256a00ae30a24a80a0ab86b83595222d6c0f428ce81aad509021b0f26c0730094042004402201200840050048203101024611240014460026000010a2088f14d8ece4dfa66625d2dadd5b8be983385050454cd15540200419be202abb315a30e4262f300a846d4462b22147013ab4603aa6d642c44ce6492feb940cd544084a653b66c45a2e6700f8ed532b5117a4cf38b5365bc295bebe7ce0c168144a24a515a26d2400086424a4200420313380002840944548180000104101f512e0a8002a01482c5ac00c04a76d8d86061c106aceb5450aa19793970619121c1fbac003a4102af88864cc85de2040f103e0d0ef1021b1390f8b914d6513c04148414808604aa3480571c3a47bdd80f8c142b6a05924883a7d931958d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_0 : Between 11 [4480,4192,4120,2368,2068,1282] 8192 672 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1282],[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643120,0xcab9784365120,0xcab9784356120],8192,672,13,249,b40D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_1 : Between 11 [4480,4192,4120,2368,2068,1282] 672 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2068,1282],[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643120,0xcab9784365120,0xcab9784356120],672,0,67,249,b40D⟩ rfl (by decide +kernel)

def k40 : List (List Nat) := [[4480,4192,4120,2368,2068,1282]]

def b40 : ∀ P ∈ k40, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b40_0.join b40_1) (by decide)

def p41 : List Part := kids [4480,4192,4120,2368,2068] [(1184,[0xcb9a876543210,0xcb9a658743210,0xcab9567843210],204,0x7763c55f9435c794e8c872beab26dd1dc9c9e70468ae35850b93000141105008411d4e483a30da35aea4151824a68000c2c05c059c826010764bc200186008a25c850494ae2c1406895191b212a842aa69745f2e1758d7064840344452fff82e757dd944236a4094439875db1b4622438ebba59ff67e80d319283d7278a3cef80082c008184090402008018000a145860520140c20000810007045c3d77068a2a90df20023c09403028ca03217290830389d70eb0829d2641f09084a00de3851168a58028b03804822456aca82c33003129c4230a5c0072a61c140b21099bd04a209790c0093118c140e06198c1001ef040903c2d0c6826409344468431040af54dfc8c2f88079cd2db9ba55a663f1f69c891d4c3ec46f2112e194c7225e336a97228681080acf941499cc8170d0c6c0104495d54097868465530195c54d2c4f559c967d235890219e91a9a41a6aec17365d9e2d79bb6f64b2106e9cde3b6e22d9f308c6b144078b7a17125f9af216889422d00c3dfd6c1c67414a336e9361e5dd10bf222537eabcc73fa402f4d766ff67917b626ac1fa352f4b3f690652c9224551193b41a76fc1736a75f6d78a3ffc20d8050000000020000000400400041840000800200000009000002702e5ba87d425f7b609af304a9659a5684db8f3b693b45e8e508075b4acd25eb8f48b2090af9a61122a464d95bef826230f5f10aeddc4f04daa6fd50b680a85a823ab247c99c11378f0cc3d20800000000100200481a2000000892040100c1800022e0c0000f7106e98ab81445db725076c991108290c51003131cc081fa843663f0494e2080e510c48ac25c3164a086e10031d05d0e36ef97b10dc91f8054e27c853c5df3862ff1311f1c1d10df246b0d74010802010068500c0411d10b29000a2018440c742b00c178a081e554180f4840bd1c20a2014460a948e44982183c09e30061e36c873503a9c000dca14e99cf9f09b98e8a70241af0d72b9ecb871f6e4f8dc0c9371040460c476c9a1ecc43b03639d3d9245661)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ p41.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p41 (by decide +kernel)

def p42 : List Part := kids [4480,4192,4120,2368,2068] [(1168,[0xcb9a876543210,0xcab9564387210,0xcb9a658743210,0xcba9658743210,0xcab9563487210,0xcab9563487120,0xcab9563487102],213,0xdcb8ac90d0eeff89c4e046d499602bd2145db0686e2b7cdcc7e8605d40f52384631630118382044346cff8e94b230f7801e8bc2dc28d115004021445480870420985a041002800a447001a601a0c10e392c3a480787d4c61ecc5bd28a1e069a5cf1a018179cf4c9c05bcb693bd97ad9fd8f34d3be0300da9d112ccfc6c45bc02bfb63f3b00002865024131020210000408081000240814c48010440400081c35fab043e0d213890a1589198cbb10d2cd284959b4381a5421a600764022960c138030302822e814284ce0d8f888843a0498d3a87032b10492508140000ca94873099019059137137b1030020a407028ca15824430f40c1890052c24b22f2050000100061873c20454523192e9f4fbf92272e3710f60c7a027e6957746cc3283c8e2e8c2339b7202a4c54c4c0708a0c81c411e524afcab6525880081f14284880483ef83c0805f173a5a178c714ac7929620b7038734436a643489f9bc520df65033787de5691c8c806140437230f098d520235e4b11e1df0615f96642a09240c9ac9db90061e18c96037ac434570fa34a7a4ebb123a2049f417c0d94c405833ace4a1d3f5f8092ee3e8be1abb39935b4c4ed4a634fe983e29aeacc4859e9c792aced8743be029004080004104000000010009502004088000800000802500401c0134731d79515c3d97b716bda00aa11239944b173ab932d741abb5b5699cfe2cb25d59e700bbdda3548ab11d9f92bf181d549c43e48c1e36ab266c174ed110d91ac5569526a49d9e4ea124c5b104678280000108c010e14401222000a0253000000402020008209982028bc84545102918711b724831a8089634b0b8d0cf620da048000e0451868c1480b0402cafa674009614932378a40f450a188610953b638eebbb2d0f6284acf78aea7e78f89332c32a19dc472dd2397f788a8c4725a013026400630047d032100a1003e00e380a3089000023080984d2ff018446e0c73580682b78a574002e882a0831b1c34dcc0c733b2f1022bbc89ebe7119b9af023da9c1800dc0112989385d90cb30202174a937c9111d012b12844ed178e52a8921b0668935)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : ∀ P ∈ p42.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p42 (by decide +kernel)

def p43 : List Part := kids [4480,4192,4120,2368,2068] [(1160,[0xcb9a876543210,0xcb9a658743210,0xcba9658743210,0xcab9564378210],185,0x945b9c68b81e94024b10f30a510935711493d330c8f33e24b3a404c3e6008ac096ec32c4842690c02c8d040910122d242c319a0856008a1481c080282c31134101082b73a27536505790105423178c8324ba3030ea208c6504445d486a338da22fec8e320e5268eb085f1908354847f1988731c12d0004e00100208c1090000056220260200081430085070945a987cc2d0aa01535c073d0c8b602656ca74a7ba17020aaa6c3c921b708e808405ec2550c6622be9e050192b4080d00c088401aaa14584b87833012421046452374452a0ad05084b05de208f552d0043e2376c20554544e4181401e7671b038e25adc5ba38128cbf8ba81b1db3a6f66f8fad1b81171595967a3ff0da2283729d1b029d249e284864b748b10c207c5322a36988a33e4e03429691415c505164ffd2bb00b15394243c03382a36d8027f04328a59304ea19219b3da0015ed4d654224a41725190eb2c3ed51366120b4f9abb70d6a1a41d887cd4ac60e2179709c675d2f25af1e67d36157f95d04993bce95974dc8f8e25305409fd97d6f39040040110000000000000000020084000001119002220b7da71cd3322674478d9c48bd38af319346aa6213b4c260a80528399bc6839687c53ce191159a6b5f72bb112b0108852e91841e9959218b0830cfe59f0d510a3c58882b9b98400228800091200410b0e00640300a0060000100008ca118f26bb5fa016a04b7a18a80d7e3520741a7f2431231ae0b4750026b18315c4201445844f1643087343c921ed402a64e27bccadb96d412b060234cb62fbb8e0e2fc1d734c6180a000104200040d9401004280a50301113400a18140150c05faf0d8fb112015564bc2bd884a426065de0c341a0437aa9085152660080eba342801c40e823050449045ba0003613f3ca527e70575bfec685732eaa6f91073fd4b877b4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : ∀ P ∈ p43.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p43 (by decide +kernel)

def p44 : List Part := kids [4480,4192,4120,2368,2068] [(1156,[0xcb9a876543210,0xcb9a658743210,0xcba9658743210],181,0x7493f20406bb7944d101db072a3b8ad99d98fb2a67f70acb0b8564b3d41dc422712d041257320e2c67120430d029218390d2605610c60826819f09020b009443639460169785a2672e1462843da208c32c094a8e0136759f90e3ec20c0e963a92a39e2661535ae98c2330d5ec31cab132f1052b498201102010014181051480040041e8c020008071d6a1900a420e4e374073c4c34b2755844021d6d7a9e60a01051f4a39a0626d0c859690c41e86e581c966e504ee0102e111c0150a0c0ba507a5aa2614a410411898910880c3e0b1707b57a81e02904240a2865888709308120615a1e67edeae28e732e2c6f477540c7d08727edf571525aaa9c910b499d905d4c71950d20f77f302af527895d24b21b00fd84f651b24d8050a166ba0d0c96281ed7081e9a4c39ca8929d8d98d2b01ba88870b06a20657af1e0611d6547693e16523a0e583934640159cdd72fe476efe4e9c54b03ee516b2066e555b8fa2e4d490ffab6417558f7079e6edbe89e9121116858ed0540ad507b5720f2ea6eb5258004800000042800000008040032040802000000008003fb999834c95c8b01f989270b304e5a96e7e652cc8bd98498464b15800146a9807854c8e24a49b12200ba19476405d64160c816877ab43c4a04080b65ec22f25729c6f990048a8816002268a1000720018041609404515f000210b718832b4afa442266fdc038014594994e11600073670800091dba2d6021163118360816a58188044a28013e3a5860f901284dc423d6294b587ef5f35862dfec1db3a01663d1021bc12420c821240270000c9a882000ba50695b344037e901c65ed1bc5049a40f719b01a2e768042c95042f80bc181350f11dd3007f045a3d6cc934f1d20cedb07688d89d811cc15e13101a1edc6f44d8e43025094cac151),(1154,[0xcb9a876543210,0xcb9a658743210,0xcba9658743210],160,0xd48b14c84bf0f4aab4e1153673df7677dbc7d6b627001a2510001240100a21f478008121150300849879210a61ff2890c004400906183c90a090a663db19d2eaa0cc06898f271ad1df443266c8e2722b387dc01c92ab28f08998d9c165c3db522e83a6b45800a470888220c003842031040004480018888aa07749851235180318311f40a0b1f984f3c4061580445a0613080914806bda8412e0e9b6baa57330883880ae31a4982320e1505290b244020830c2dd40862d50825002084a10ac8c4d40a134a7023000fd117b2de5e047ce09779835d4ef5b67630a00fa841a9396e4b58d01b10cc0e057243364e6fb2c260a0e8879874838a98efbef0dab9d189b01b4b630ff81192c0ae9c4084584394878b960e2ec0490545a28b2cdf515d532746507fe49547741805c1898f99fc98270506533d0b346b21b0b476c0830223fe5110fc2a401307aa140ec53d035c3381df3c96d00010020000104002844424020041000148080002f2276126796394b011abdaa85986c1fe22c7758c9bc3a56a89022e192b805019a2b43d9c07b45e93fca1b4c737a2a5c5189819390eb4d550b6f65ee0014c088805410800040000843a48008000a4121dfaa3d113e08cb6a8d802db2384113f21f6490407b030451068b8113019356c028422ce5d1201a4c0421724951380c0ce527bbe67413ce0c1a2081045ac2a02a0c2228f000802512004d200100010402a03558151348c301d61092015cb0d1eaead26191a0b24058536e9197bd965aea97b0489cfa28c920df1445c4b511bc4fc71676c512d1315f480302a5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44 : ∀ P ∈ p44.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p44 (by decide +kernel)

def p45 : List Part := kids [4480,4192,4120,2368,2068] [(1042,[0xcb9a876543210],157,0x1c1cf7b3df28c7a454bd623802bf1f3577668d690b0820e28c0437221100da8aa1a8300089230887062880e89bc446e862400a0a4038404924e7384ad7d9b752b5db2cc3a0b111bc4713d98c4c4273f05e34f8a248809a0fc12c223628f686014ab18502c10a0220881040210044020840a10451014003e0c72aa0a23b1878d30583eba9d203543401a01845106340d8310c939c82852000c62600a32d0b71ca02804422000880480840211cf58043104c203009a1f816afa8bab4bca5ea740000a9876d9b8a63b5b956690d3ebd7cb987533f931dacfc2dacca0a1dcf4c880491b60a2305b913911300f813c5a2c53452836b0ddc8d8821d2bd0b2887502f65df241c1d6215e94219dacb928ba333083a1a115180724fba03a579810e5f4f86b309dd1f079f59e7836df4b9f7813476359f187d5b112b9e703683705b8af73fb97db6c2c989b7048a8d92c1d49300000800000000010020880002002020208020039f76a563345fe1d584f12626ee46d2fc90d6e1d3cce9d8774321072a92c8dd967c56d7408a47730abe4b7e1d0aa3e8423e290d8a4d89bfb27bbae4004200a000209200620028070840804811410019b122f8d5a8c94394a0920001b4184d9a7441ca8ca1240501b3182fe672604c19009b646b88053defd0007327e5af3a802210a97315c23cc0559f631818829801005208017a140070200048811104c12c20c015d348400d840e086c00880c2286658d36655144be35f52d1e019650a213c7498c9ab2b68c437591fe041eed1f93cb327498b46e7f9d4),(1036,[0xcb9a876543210],125,0x13e8db8e687914523dfad62a47611b0e2b5cb8c90422c25e880969740302482e811239849e814d01a7148009e409a6284631747fac7ae59003258f8300861e3314d3086109f57cd9548d7104d0a34605024030268a000006cd1080040c0084942df81e812be26f490523f41100f040074480165d40d524440296783445c2000928304aa4e96d8b04e009a01956836a028e058a888480034879a0bf054c4212cd8f10186a9ac9630bb0936fef148ede8b5eae92880d4345c46483404a6af155ab226249869ea709f47f00b0b0d0155b0c9cf671478da59878c1edcf6fd7ba9e20478bd0da93d64baa4cbc2c7759e4cdd6eea7b69fe5fa3a74593d0208533f8dff5867c47f2138d380f76c0c1080020830820200000810280024151c59de448e4aac498f889d288ea49b248895c12901cb413a8ca9b200204259400a651201087061a9362c598598878010208998c0c08c6209842108924002513cb8011921aa9880908e942a2d5b46904394080144dce12012e19d036c9e73dcaa134174d277ac1c7237124d913b108014a46420900004c4e06422617543607e48889e62543f0948e80ee0c410e58b9156069da52b2c8e2a3358ff40e24b03a4f798b4513276c620659215581),(1034,[0xcb9a876543210],117,0x5abfefa72cb68ad8fafb88489de1d006502c80c5023440f3214b91a488b5012e9118d4ee0c40665122008898f98e07aa838c07d1102bfa0fc15d1982c323d02a48b64e3507c7f599b0010a0032200904470420482c40044663a5806c928515020af1860556194a310a601025a4e4080225a081202ca4826182101000560b4052400171400b2ce3491f7f044b8550211b30742cfe030130f75c885d4f8aaadf3648578726c72d77280b286c2c29ca2853136580061ee3a526b19e8a30a0d9e27634c6fa0007f2b5e1741dfd282c2930e4c804a95092f131582162357d68624aed0ecafce58b294cc087bd076917ded62507ce46cbaffe44fb004010241004808040000000800c00645d3c4c2399b004591d38616e98adcdda006132ca424834694c1a6814336d1da5c64698922c0bcb12c9a66994100d08100040118200000240a0000b2f800953780052c978e8a822c212933cb1bbb1c11b9e71a3de62425592627a22c2fefca5ce799568fd8112004003000844040c0d7605002019c85c73243721920d998441c1bedc302c7e4e173e2aa2e4648c041cd7199e0c38c98e2ef2f97d2e1f5c2074c7),(1030,[0xcb9a876543210],106,0x24ead35019437fb0dc4b4126b29008882903815b9e80e00423060061d461310ea00810c7eed1046d450d051ec589f889462962c2fd15dada508c54fc8307ec9a30e48446200244800600546000a0004ec226e362d41c7fe8c7c65589c0aa04528230a00c5098008581207248e6404d242aaa2889042194c364c2648c24f11060040857188d6c3477de762cfc621590f1e10ee211a2180440339ca0524b26656241a102822a23966dcc22058a82b2f26426a0ab54205cd47494e424242ef116d1c4a624870daaede2b9c5537e22aaf21c04b32e8e4f817f3e094926154f11fd46aa0000020009001002a01c20000c2a266b09c13db952517065f47c28ab4f192a236ef19460191f243a4ad357b7104f8cc0478c69dc802a00100608881c001508200842644939d4509590d2f29da0e941451444ce17505e06960209e808915a96bdafd6ce6a96e6c26357523102a8b00c0118009640400c8c42a15112cc952178da69a6201440be95b53dcde86e3ea5bf7d1e1878ef43180cabe9f562ca4ee9ef),(1027,[0xcb9a876543210],93,0x14eec6aa1c5af5782df3723ac2121200061568383c2010d0620b2b0a854484020801311babebe2131af1f96c3af02871de1332f6282d544e5f88710080160008840480012b0071fb1d0b6f3bd783db92056480465027941204d6320104c02bb06c2f02180088016000d4a25c9e874f1d42b7241beff2dbc9618a1786ceff8082c61a8b8144143e157ead2d40be688834ce2a08c09bb43086798a3201862aa249048e57d6fde422bed809d1bd723b7859108c6b313a2a193645788014b75e4e572e855102ef110800000020040081054000051ea1757c4486f302c4630fb196d7a676d4c5953c8e9f3f228d65c19e14e8c1f125721408901c0100a000808400001b902d1734102a9248c9a1fa848b20658792908c988233e9ae68e3cffaab75c9d11f655d00b0082850048c808084050612713238605909e1f8d6e0ea439c640dc8c0b0ab0421701ef14d2b4fa8845a675d1),(304,[],83,0x1e819c80f897bd15ed05118110081c1110909b1247cfd4d8d41c4c8d200d333cdc75cbc284beb09b51eac28fcae42755e0e7df488160c020000120821a48245143cab7f7982dbc3469e250e410c3d02445040430a003448a790a5b32348188fe1122b0c29410b169a7c74b1c70756ee727ffd5a62f4543c5dfd08031210d2045dc2b470709d1caf060b184c2449395fc9c645fa7e0ae709f5e20161f4c99e81ff130a776e5d6097ca5f56f3e444e4c4a30e0148050288020044c20c1c40884f2035a430422b41025c8a244f80ec0074e0de0a6c301a9eac5888f080b400401048200010858448431680f49938388c2421200e2218500500b88615c7cf60546b591cc923640100bce000061906004156d328217f0330c0041779be1d38b431110ebbb8194323e8c63425ae68bd8),(296,[0xcba9658743210],64,0x702331a0a91429091789d602b8102100401200e1058512035a6bf870bc501959b8fdac3db2c74eb0a4062000030e082d11b0c3f6f0f1555602011de89071540b02b1a02b004212840044440467ad6c15919e94074d4493a7465402d4c420c3cdfec5e9cd805b600218038f38747f005f5f6abb13b6346111feefe42936c0a9265ce0d1edd3dfea42080000002120000071d31c85588ce155b480f43180dd9ed8841e93369884bd80800c07040300820e63b110fa5cb761914b61604820dd401b96eb469179d7c18001280d421000842a1444122cac1b32cd204145561acb94d9877dcaaca363403),(292,[0xcba9658743210],61,0x14f075be29cf1b8508861d6678403855a2c210483d061a32a0994a8440ef247b59ff70a503c90100a020a2000406530a062822a30eb98401a44401cc91b40001294ee3014043c5d0258025f04b1e7aad669ce9acf35813c4648a3300405bc0a5dd2ced934cb3b8d7cb51ac6a676ce03fe26fcf73d5a2c96472e31f91d9462380cf18800000800202e028c9c9f3fa8be0fd0bc25bd37f4f474cb607aa4c70700d330081940002000467533256804838412bcd02ff7d006c7e392d7a840e96448fb9700882a8029a02100892a23feac0e925265031bad8988849c1ecbce8),(290,[0xcba9658743210],47,0x3cea328753740a02044200a1a233332812a7f9b87c79b4bbbf0d6349c6da00214024304b74053cb0070583628c443a800838001100072986c34d315ab49e710d82713c11e6428aa9fd1f6a8fe4100ea12c34c9e2e851c59c334ea45f5c4db6721b41457b51800000042418e52d892490a8cacb65c3692001f6ac1492c4080103001065c4bdd93c10010533400c1be44f523ac8a20d0208412c89448bef64a613a9a8ae5a012bb6cd2c31a),(274,[0xcba9658743210],45,0xd426d00c7ea045406069625110b0e42050f04d75d15581c19501fbf13602062300024b0a4266cfa0302e1428c0343a050000705a00d1d5502c24006e031652ed766b344d38d0068c14f860f9ef20ec67fd5ac4af52a0bc0a3aff5c528250fb080000240186265778ddd0356343a4629b0f6f8695f49448042026004125944a4aa62c8ad1d242267a0b73aed8c02e80609e78c80aacc80031782ae71e60362e26e9402),(268,[0xcba9658743210],26,0x22e02a1280ac80524490cc347e1cc526808640904a61d2d0903198226409c3447891a3f84858a008e51a536ac136bd308526870aa391ff04206414b48090354904a5500a9100511880491021d8eed31dd98c81631c4a852709497a9c3a20),(266,[0xcba9658743210],23,0x40569b6c5c370103919bf64b9ba6c0008406c4a363086a9160859c0ee5f80b451f737d66c5d2b02651ed829f9f66c56e89000081e41821c9384c6c0a7000061153939f126567482202296202a9196298906800c),(262,[0xcba9658743210],13,0x6d1144b41bd9ef3482082c8a3904a7807f4ac01ab14ca79e8f423a4000609391d8948153814f0176d12016c2e7dd21),(259,[0xcba9658743210],5,0x1b416e405c54138166173d8a0821378f922a6),(176,[0xcba9658743210],2,0x3011074ba289442),(168,[0xcba9658743210],2,0x20f14e1f7153d9c),(164,[0xcba9658743210],1,0x82ea766),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b45 : ∀ P ∈ p45.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p45 (by decide +kernel)

def b46D : Nat := 0x7d83e2a9ac2db91619515aefa73db3ad95262554171d0b3009defa62d89a59200e00adc050c4524802028200821065700808014515492148c961237c0b900a01044245e85f0705d5692480d5b4d6a88288811c72f442af3e87c5b5d7ac12d7a4bd346bf12955e31bb9701d4d183b61165ce4664e5f28092121c26b8e0a91f9c6231f56367d42507a1028009a200402002a080006200203e108102012005110900280140821531861f24b6c413dccaa66396403184967e97beb0019ab0968526001a608e89f980c4014f6984adcc02e6831d61b28a092bc4026b5031c3d2504a080a811961008c608511504026009040c4d4082d800861870248806d011881220a0807ce3981cc623d530082c8b5140af0b35e311f28e97060bfa601921344ea40213a4d42425915874aa67baebaaa32a58f12e9c25a218d1225c0f8f68c45242eb2d62cfe99eec25a0fd185410ac1f8b076c03afa8cb8c551feeaf41cef1209dff7033c2541d7a03b4183135f0c7c80733072ae19646c30c6b7300c02145d325884fd5ea09a99a9777f071931ed935749fe316d12fa7f8fcbe4553ac498af456fdf054620155736c51da34d3f8b4fb051f695729fd42cff706c66e9a6d1981e2682e16e6ab2e240ff5256901cb423600c80000000030000100104400280102000cc200240021110000001c0c4d47e2aa83f903a7532206e44f1f5b0c805f8297c2132dc372443035800b2890ab960d7a40b84c2d2c0340321400a28de6ed0dc98dacc5119e2a6c258d00523028a413c1411108e6c44c92591b159558014280142c064100000014000c0c20004483011103600281002c0607a91e2a10dc692011378200a854558d065824a8ad03d30193c0c46d8a45968c1d004ad12cf8b5400631395925cc4842c88d82475d0017116c6c5755491713257a202d313c0e1275b946d0d11e939e87af86398e244025e56406ca00785094bc0047461211135513101c4b909bb00452afd20624684046c1000280e8a6262a48a90aaa1080691351058117eb0211a6aba25fb9f144cf377b9008028f7aa6de6db1c0fa809b474cac48f82363777192aca53d613a871a94a3f9fbd51c5ad554

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46_0 : Between 11 [4480,4192,4120,2368,2054,1312] 8192 524 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1312],[0xcab9875643210],8192,524,28,218,b46D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46_1 : Between 11 [4480,4192,4120,2368,2054,1312] 524 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1312],[0xcab9875643210],524,0,50,218,b46D⟩ rfl (by decide +kernel)

def k46 : List (List Nat) := [[4480,4192,4120,2368,2054,1312]]

def b46 : ∀ P ∈ k46, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b46_0.join b46_1) (by decide)

def b47D : Nat := 0x276443fdd696f6ce17184aa01fd891f406e4087d464d40425a46c8c00a0220c4524c202835e990043d670c0230018101a22f1201197363b412118042644124a2841974e084141161c7809e0130217738a0228294925218e40341ef31a3a22140659e127b600bd9753de252954979163c2b73a44f70cbf97fde1182523e79aeaf028dc0d052078e40d000c508d144002000041090ce0002402b002a61003120000400000078c68dc12034f128588bdb486ca644742ba00702f3a069aa889fc99d01ab40caa1e1a0f32a04020d065a2c4c7910cae80513a0a5361b81800240d0522a80208a4790551b7849cc5c0a0045e40226c110502384894a02622055a0112e0a823801c18ce869318a043500041a20509c212344b407711fc7d1bfdf5df8df0c4a59c8cf648341436cbc1aafbb2e38035d64ba1ab2314a92330919484c5218a14b09eae0a476c83095f9f1552db42dda16c113fb11be1b84f318c62768b125ec2208c41f0cf74809a06459362c13c0fcec78626177ef8c48a32621e6030f2fc1f18605ce88a004f44b18bbdd971311d2d8af09c0743081cd4814cea35ae99956d508892f46139380261e5e643e20bfac1730051819f7f35ebbf94832114f3f97fb6ee5e17b122429ca22f6f7ccede018000081100044008821001020208002840280180800016520220158c46e8aa3f9e270c8450d707171df0d52924eb8753133a696071e7c7bbe41220e62b21464e03ca424d1461488813017620248a9a0cd558419b9828c9447140f4262332d34439005614e1359e46a401843c00820020542000046c8091a0200601a0010201233050290094f480321b1830aaa4e0046400018546f45a84b43b2817016ab0199ac0436c1688e43a357abd202184055469122012a00acc089049490490076039e1e258a2fbab4fea5a2d385cd952e7f79373b7bcd7538d56cb200000223130e400004c22e2060b5c340c1ac808c90500a16068101447f0923011400a706424035c5020924cb908a8843620d424806150a12f627c0e5e3f412225d59dff18be1814a0f3a2298239a3e07cee7ea02e41bb7c74d1b1bfeecba0d1dc1320c108dc3c6df07d3d1e5028

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b47_0 : Between 11 [4480,4192,4120,2368,2054,1296] 8192 515 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1296],[0xcab9874365210,0xcb9a876543210,0xcb9a658743210],8192,515,30,218,b47D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b47_1 : Between 11 [4480,4192,4120,2368,2054,1296] 515 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1296],[0xcab9874365210,0xcb9a876543210,0xcb9a658743210],515,0,47,218,b47D⟩ rfl (by decide +kernel)

def k47 : List (List Nat) := [[4480,4192,4120,2368,2054,1296]]

def b47 : ∀ P ∈ k47, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b47_0.join b47_1) (by decide)

def b48D : Nat := 0xc3690eefd6dbee7352098dd303346c6f6b2e6d16c3ecd6a93168ef1bdf8115c6145a80d080881068130204202186000400a27c100841202640a02480382185090064508516a86d811d8e6993d04d4503a3c1b285081b576c22bb40b8cf87c5d870c7b34930e23c527f4c4c82795682710ca3b0d429b4f33c4209a2bd68a0a9c9d7763bda3a10b920f1c8858b46633b0fa50518450410e00050200088498182202100204404c42c40210500808002bae420c02c0f5521cfbd16207a1ccf4ac4c822b80b1117c6689d676d45c2858241470369a9d3ae34340249d6d23187307201d0970252fd0654d5c822c84810843922810c87089163e0802225044307226114331044081932553682a43ac49564d108750e981b790dc22a1cb8c91681880fa3f10027695208a602db00b16003e853d146867582bd266e273c011bbac5c0e82f193c021740408026465a0d500a74402422e947ea7e922315c21aeb134b7757d58c8da6530bfb95a60e3a020bea6094935180c72c21754131c4c04a0bb78a471f95e8b1020977d53774914531009b2c38c76ca87b9654950f0fb3b0c2f9d13283d9fcc80cf2c48d6295d7ea87384417e28ecacb7902476891d46e70f34ce501e4bf8be3037cba7d16481d1256c757e948bc36bf666dd907f7214adf0390cbc32b41b438d775c9a2b0384bfae33705404084002040002000004022000001008101110800c0580480020000d827a75868d50f73d6116a379434112c075c368057871626717f6d22f0009319131582824515f19503045afe48094cc6eab2183da00164e1ccb460a00e78e2822acbc9773f158496d8b07242e46e22900580ea290d9f0f121924600a845080080410980108042088201040003b060458046500186c22c98870492a11d6422346be1672537156cc379c4010e3007b0a5b2584e64999d47a850b76e8ec07e2903112300c02b491c4902802839a996228d725c8d589ff49756446be8d3da5f531c094168ae6132f0cca9486492a38261800c87801880000cd2a10400a03ac2d12404806805440214181d5c141a71500029066045a02d422a4d494414205bab2b0450b80cebe44c2c2d981522d41c7176e7936ecd9628d05d1dbe0f6911ed92eb28f3feb8958b9c8a8b708aa759554bb804519c56c33d25a03bd4939a2f55c3a14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b48_0 : Between 11 [4480,4192,4120,2368,2054,1284] 8192 770 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1284],[0xcb9a876543210,0xcb9a658743210,0xcab9786543210,0xcab9785643210,0xcab9784365210,0xcab9438765210,0xcab9437865210,0xcab9784356210,0xcab9438756210,0xcab9437856210],8192,770,12,232,b48D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b48_1 : Between 11 [4480,4192,4120,2368,2054,1284] 770 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,2054,1284],[0xcb9a876543210,0xcb9a658743210,0xcab9786543210,0xcab9785643210,0xcab9784365210,0xcab9438765210,0xcab9437865210,0xcab9784356210,0xcab9438756210,0xcab9437856210],770,0,70,232,b48D⟩ rfl (by decide +kernel)

def k48 : List (List Nat) := [[4480,4192,4120,2368,2054,1284]]

def b48 : ∀ P ∈ k48, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b48_0.join b48_1) (by decide)

def p49 : List Part := kids [4480,4192,4120,2368,2054] [(1281,[0xcb9a876543210,0xcba9658743210,0xcb9a658743210,0xcab9785643102,0xcab9784365102,0xcab9437865102,0xcab9784356102,0xcab9437856102],198,0x6c5acd7d2f91bf6aa6fed2c6373160ce5db24bd9a5ccb7e8604d05091b19aa0a8b1b62540ed226015242401a750643b4200ccac05091110700c382400f44270708800230142b20b10e04c5ace5c7506f4a84edb70bc266ba3fb0aa55d081f004fe436f3c13fb9f490356365e4219e6cd53ae7bac8f27aa6391e196d22008000300081088a88421008a4038480828930082408000c62a8779d282159d4551ea333586b41c805e55a02004a55a3419811e8286021a565463b48eb352580a207d520bf6cb111cf37a8046c3d2bc087ea01430022201d45105a017944da23806621142a010b10f0c015d261ff350d08682c036202ac9531f624fa54e12a71d8be5c7ca1ac058372e1ec9da8f0eff2b27bd16031dba8e768f257889abe6c185638005e4cbf15a65c6c7a0f2c46931254242e28b17f56ce2768004fba91f22c689b470ecce8c0b7538369c39b1e10b893088b1f68022402e6171a32818d5fe5763f0fb647d7cc7e3f3ff3d786703eca23696b6a02d71afe242edc79c149444101539a42c33ad33ee34b3a95d9569e1e38bc9a210f3dc7f481278a20a0efa8d4a3ad3c955e58c02a080000000a02820000882000084c1c000401000c00040020494a7181a9c085f1fd3d0065cb0c8202926ca2adc926c4fb0c507e8192845317087b8561cd837036131b838b7a2d2ab0a4e318fad62a243f4223c95cf570b1c880a39426a740fa22be35850308045450a201080020c60380a3822580f64401aa505a168ec342ec8e9041004f9a7c65b138516209d426ac68561a87a00d4d0e8892509d0a69555184870406158120002881008a589411c4fa1ca789d2582cefee73e5d948e777edab22379fd7f245d642052362a8e7b841394030438c77052086e0310b0049c14806f1a2025018411a3318603221ca004248e4232a10d0808a1f97541c508521161d536a63f40cf8450ed3175e27eadf002f096c609504c0da954a225021a4c49cafa37dc3f53912a187e9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b49 : ∀ P ∈ p49.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p49 (by decide +kernel)

def p50 : List Part := kids [4480,4192,4120,2368,2054] [(1184,[0xcab9785643210,0xcb9a876543210,0xcb9a658743210],163,0x20e554e292e0e4ca6c114b8e0115ac8469ea694780838e10d6113a81225c444b4c35224a4000522300aa061ca00cd8274384523284485b0626fa74188ac89fb1a833b88ed1e922c9c152c0e8279814077f2a3c5242ba25a12239c00b63137b8f24349d69cb91801080204411a410400501008004016004a0404007d5c182841d8b31a736068c81226510142822f400423129424228612610831280c521aa19c51e2681f319220c33c951901caa0114403010020440984611188904400605cd802a235563e9edef90572c81105a1b0aa8016a546874b84fde5aa196dc237c7d602047229a07105935528947991c4a6895a0d70a53e7c4b5347e071158c118aea4ae415197c90140d4e142a155d6f3964a0ec562c9c93a94958184c762e18a365c5f5d9664b63af9c2d3a6cd2f0dd0ecc5e2f7a282d40f8056264cb5dacd784ebf1dd149779ee318680fd872392a1aa605c2e1f3cad1dee4b9a01bb02000000030000100410040400200000002010000f225a23050ab5a47e1dc03355d9872c400190c3cbe26e104191105ca060a6040d30597517bc129d19c86c83b94a6c4d945464818d2a8f7e186da6e27d800102024200012040481120510012400028800632c7139620883991b7b0944bf014982236a02b0c20bc0172f272a94b40ac05230eb31124db7454f0c3264f57434473abbc602e42df3ea0f8da48cd35644114104000018402074e6b404023008080016408d0141d027010cc5a1e04101594e1920082f34148e58140ff7c4c4d1b76a4e45b919de3805c98d10736d92795cb2e350d9c856b08119b6986b46cac489880d),(1168,[0xcab9784365210,0xcb9a876543210,0xcb9a658743210],162,0x3b06cb991d8b1c0caed2efacb38a3d8ab205577e628a58202489045028503003255029ae8590006b1b4969c434c09ee84161b31500a285845a033f64312c6c3ba5af8162093cf4a8b0e1440425e0eb2a31f0d2208caf92d65cec3e64c4781c57edb986e1d0b5039000008a011022101a1024200a0a0201c10082960bf51dc53fa06352f1203645241424138a2a8d0a866c85d60826095ee458341c1f02064e430a31f200cdbf095b087304c14089066f838148c850c680068c100d291d201c0b09983424171aa804830a4d14c0421876f501bfc1643e418944e4bfb7395c3a2d110988311341123544e5314146770508e64d6c4682bade1d09eb481837520f12ea0a2f902bca45fc3de206344e0f63b47aa8dce16290a08b05172730b2cc1609969afa521cb930a55546244134b60794e93a84ca09e09a229929221a895bc634a10c76599b4fbcbf50cb0f0313a89528a3e76590439976414080140010080002000440410003000000050010024f489dfb804bca6a4c2be73bbc2af2bfb498d9c0e68a15cafe5c65181c214a47b3c4842cfd293c1150c38ebb975d47f2da0658f956428e0cc9a06028e4602081250000700e08200406038488820005082266c60ea00461237400108602640e1dd610daace2200071a8afb0c8600d245aac1302342700f803750280c610946c83f02ac4a187fa878e8ce11df005f24ba4685980802709280830100820880c0a6ab1056c068469901b202d14098092cc644484b52013062745390deb7e9564e59d7f26f7109667fff90c24220e86960c781ec01f5bf23b5c1d3996ce41951ad)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b50 : ∀ P ∈ p50.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p50 (by decide +kernel)

def p51 : List Part := kids [4480,4192,4120,2368,2054] [(1156,[0xcb9a876543210,0xcb9a658743210,0xcba9658743210],160,0x7e55365f3ba85f8268469de670a330551befeae40a004500062004c041761999f2310f20b8292c15d45c805279d7d01a8c01a240088880dd4212d2e8bbc21feb387e6e7b720dea67e71ea277775d0da1eb62a44a66dd1ff3eec366791f5fff4241bf09c6086086432051039204000048ca80080452980902e5893918deaa984d7ae40b83302201ea2c02e6cc068679280280646932abc0a10154f332280180203f89000a206110091029486849d283469e401d00c03255949f8660a040140505862458b90107a2a63ff17b391acf24d7b2286ee04b148e6e5c4520899a926022222b20aa8c7909a1f030c028002a094a66e31b491a934c46d0441eac3b5f1f05384b2e91656d37ec193c380c1235120d43211395794555be9e57f77725d087248a234ac455a0fc858e61585aaecd2c198b213b4410be8ec02f0b3cd5166617658a6403cd15107850c559c82293286e8595f2362246000890001c20008002202100180000001000008174142125c084eb2c845ac028639740f7c32de0800ad128bba04e2606a9895ce9074b2b076081ce18f5a40b6c02d3293938904423053e538aa7e447100c0000001010081804000182018148108138086eb163e5bf6285f066513cc05d960c870160c3512dd05521aa232a816291eb2868524436e30242a777f1ed32932f637dc654dbd0694fd115291787038634044025c81281480448401010226e6742808c2883e1898a07293a26e93506c382c58188bd33504e0eff0d9f7626b0578f3a39fef595859e5717946180fa35c83ec0741691a2a9240e1d3079304621),(1153,[0xcb9a876543210,0xcb9a658743210,0xcba9658743210],127,0x467fb7b41fbf4c3932eba92db74c785f1082e62c4fa61489d3088603090e06550c6212802033946001e280f06ce1425517727624b2e86818d1340d48c3d0d9e156bbf45e649c5bd9ab56cc9cdb62b4a200301020cfa00112438e4084000845623d1604984026b95b70217cf55be730332d049048807b9110b14425ec52040001310160522d2c0c92d043e9113a282a0415c90a188107e2021c2000d101828b5e2458899180974454b60aea4791862272fb8358dac8d40b7c81d00cb922c9e502ddfb8074a2576eedfe1cefcf4a54434e01e2f380f626e025c9b8e13b0d0143b487893de6df7b0981d08fe1c9ff64538473b0b6660e9722f622bc1246f647745ca6e27fe5c8a2b26d24bc96ab2e869400a088000020080282058000024152d39c28eb00fc33874ac9c07a7f21181001a8045e30b26acd7527607eed50a8814b68b93582409d2340cc9133498dc52014600004112cc0000000868c0d40020f1237af34dca47625c786a0222115faf1a8550923084077154560800c8a47073a3f795ed32ec5ed33198b131a41f5a3202202ecc2451500005726d200209428a0abf800195050bdef4190010d88412f792594cc7072ec63731a66505f30896606656a6d55c0310fd883b84bb8dd123),(1044,[0xcb9a876543210],134,0xcc7ab26f550d4e557ce4d903ba8ff7f4d881a100825ca0c92300048e3a80588001948839a0468c34c2100c048210b00d1081a339afb498ef9062cc4c3cad38ecf437c121de035a5dd3139208f4dc5ef4026d1880a04a082408a0008802001000140001409c341047425d29c447549f9c0081c86895714b5f683620287126c646a6b4b2faa104000451d850440648130022048306c000365d68309222ac60df216e63c9c220a5a72410e71d46375d07dd8a12531235de16c418c3d31861e07e82c2009dcc42262775aa81729484540a39b2a0ae09aaa84f23e6dde3b0ee0529510227faf1f25917c54845a806a46dae2795a4923ef179528855a0cc1e6f9aa9849cd905676aae50a340b8197c27c40ed046aa54d00c9a9946ea2136894000000100400000008410000060000044329f26abf663663d8d0b309d8a7c2f5e622b79272269796d67312e12a790191f42939563eb80acf8ae1a9042e1ce65b191c4a08008000104220800b04000241260002a115b821ebaec371f111c1ddd0216434357f4611ed4c4144164209b0c9d8c9927e418973425bb4a20ce1a19fac754832f9245f48a09c0601f0469008012098242ff088b0893080460812e1a5588101046b403d150052b24e92804909c7e83d1400d113527b9e56b0cf69fe0bc0a034bddfbc41204153),(1041,[0xcb9a876543210,0xcba9876534210,0xcb9a876534210],99,0x3ec4ec389c049c8b25fc56d8353a1aa3e0a8d548331034a4585008090122a0149914d92a14f9a52134909fc10db2537459285443ac3a85d0d12a3fe4ecdc3c440e100c01d0007100210048356c05d65e85bfe1dc409af2088c401a0fb02a92101800984114b8100e0a406b4c5a4d00200c284d4e3eb3f20010a40552dc3493895d54cf0a7b69e589d5ae435dd957341fb1b8de36782c8b112fe9b53468da994340b34ca6481a6131e35528c526642ba3e410cb3c4a4685c374878c96ce69f22c805ec3948fd86a572bf9f4cb32cdd5614578a4000200208042000c000000214b7831fb8af138ae13ae2093a51d42b0305e24d3c3cd15c9652beaceaaa742e599c60fa74806022d124008c500820200020f001001842267016d3398852bc0100a809700c8c1d5f630309787d745b461169b49daafb959002ca4c19041c06100014b04919a01624c870000c78bc2855ea1f54fd9f5386c7205d2a86e1de0ec14764cb3cfc8b2c01f),(1029,[0xcb9a876543210],94,0x333014941e1c5efdf48679ca7d5100d04b21a008c40305080288240853007188cbf283c0ba5ec10811ae13230262761b29aff94df50399c9cf4d11210006d80282304004029043699f809db5443c43e45004240a820201030010321a92cac021a11006c90c0a0445bb22105111b9c0898ec6a2891022aadd1bac4dca2e38954d94a95e9276494c9b8872089c2e49c4037412ec10b83e51536a02a1da3d3f3ede04126cbb09abf7594a8085ca093e8ec5780f774ac54007cddca26a3880aab726058892a245cf54e322c00020000004052004004150424312d98ec8a321e746c052540892b256218c463041d607ee76868b505c2242528c000c420140c80310040002077dca4128b4d0513d4fd6e607a2230520520ec2111772c10598c9b600c534081359c96640409520c8c90941a1386262e2e889789c4bd2782b027604fd978767801b40bdf23a83226fa274edcda4be1f04a273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b51 : ∀ P ∈ p51.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p51 (by decide +kernel)

def p52 : List Part := kids [4480,4192,4120,2368,2054] [(304,[],63,0x275d1df63ba3007a6481908210a1820322385003c6988b63cd2cb5b35782c0d4f67e4ac0f73451cf808404d0c40004009207b40c31e9a2800d81208c67aa0c0002c0293890901040727da486504b0d0aef763524e2033c8ecd0a21a258ff40414f80e9d14b713881c93b310e08055bc3ca200232806a3e1a26546001fd819dbcec21c608fb3121000040104001c189186600c153b030130cd8d288c1a07832a869cb7439d1a82a88482022000101808505830179f00604ce8f12777bb24c9e655b289a922c7005132000c110340045510032645b109128e176c7e53220fe992e073066c15),(292,[0xcba9658743210],58,0x2075ad28d03e41778583042ac58db002920e444a90120d9ef0305944add28b5e38f0ce1b0003500460001c00c421fa0429e811218a76100d2e324b41800c2004811d251bb0b7428c33a8e036981a793fc308fb4542e0095a124704b8658801f9283203d6a67c6308d621070f3301a006ac50efb890f5d23caa1a2f700901040000000ba88b0ac78c9e546721a7a4356ac85e1241409640fc50c1488a10a164034d2d4549c126e60023754a8020b675524dafbe02dfb2d6e5510087040442448381900ada1a10295d0bc2801907228a64c6824),(289,[0xcba9658743210],42,0x2dc34a066c60024c022029064c8c37f5fc3e8f1d457c0f60a748d000210000c35d30004d033b8dc1ed22a1b02331240692d601b491d54cfcf3711d1134921bb8113ab9990ab7b044d0a3e25bf5f9b973f39533f5e500d016be200000002021640fab30d1ecf15f8879e92cd57207401c80155000e0db68213906004400c3c156f4361bd9901a50a0a81858010395f0a8a4517a504d0691c43),(276,[0xcba9658743210],40,0xb60cf0b13c8c020800247149f26e587fe0624018e6c87a1bfb0000208c090abc9340b29a4a850014083a04403a91c1c9180546835deab4358464526cda5128c381ce4a98057bdaa1e790043f2ce303372b2f5e69c310c080000221155ba1b9ce20709d99623d2c932d4000082204ac0ce5c50bb785414dc0514721857e18c23902882035c61510a5a50a88971a4f62e241),(273,[0xcba9658743210,0xcba9876534210,0xcba9658734210],15,0x52b40001bc5758e08311040894c2823072040016e261018074a570134f9a5d14020062c1c29743808804eac0960d87402137a24d35e1f),(261,[0xcba9658743210],8,0x1dc13aa6a8805c031802b96c80827cb0ad0089b937802159f014012c62),(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 133,o 21] ++ (
  kids [4480,4192,4120,2368,1312] [(784,[0xca9b874365210],130,0x31405a649d0304f7cd68f3ee83211fb06a67031e68149143702205303514ac5844403c0020fa8a8822712a93628ad4e82adbb9609745788f3446b1dd5220f854ed42b5cb5cf514fed2d9262056798a46e60000e00920390101000502590d10d41101cd85a01371a4bd09f49f48900142a83eb321e100d06c878798249243043090684809120c86604620044d0a4b4144181800d4bb58c663a01214889c08220e19f912c0ce12c8f20dc464c7a292a70ec6e30d43c92767e66367d18cdb0388e2531939408976ed35c7d8e886cfac4d02a991f19c4ae9c8b190c943116056c34f8bd72bc0cf52fb97a2428bbed529d2d1274260f44b35ec63dee2970fc6be4b949586494838fb7b17d6d4834f323fd0ad39af67ed600882008000002803a442e4060431210189133b5fe03b85be060242045623b2a33a035f0430f7c964811b819d0ab08c0d91dc52dc506bca5a7126e02704c13a22d249204600238044084890220600408a2345a7ea53971fe2f980114054656a80138144f3896582e19c6842d5c81c8993018cac1d836312b88f132795499b536cd5d8029a199104a401002a3575b082407844c5482181b012499a905202100b0e404c0b82330239b670b16103c3a82b4040a2be9f14b073110c589c440c3049b9590bf),(772,[0xca9b786543210,0xca9b785643210,0xca9b784365210,0xca9b438765210,0xca9b437865210,0xca9b784356210,0xca9b438756210,0xca9b437856210],179,0x2dcdf35b5e0c48d6caad3fb6262e9dfd9a5272ef5d7fc23c394154fc80782621800124e24d0145032ec840c21010589791606340d829cf1513002605c0071202c74510ad31da07dc7473d65efc61803c12da229a5437866fde88587533b8240586f473510746d6063555365fbb202077a0a0040409082100089047068208a00040000004034c0983e8532244e10528cc130e2fbee9a2833a8a3a771224405925c399c361ce8d16e3a1371c20c061001e4a30c1e858900141222c5bc0e049a85200412a23260043469a50540148d790a234856134881584821a821b0e92142085e66a758b24e130a62bb16a03ed140c989de260646aadc89a4133300e581bc6f1895360cf823e6500ee295061c11c93a29370817daec6bbc56072ab08254fe2111963c380dddb1106cecbc8a63149f08ce9f52a2cb305d86a5746e79601bda76e458165abe0e9ed092103734750821bb0433f4f4e839cd1da49f41a9c063ed514adfc171f9896a4b84f797312dc9b1a36c4bbd8b9c4c584c8d8c4d32310200004002050641008000000800822491820002e08895a909406c9f0c00176f0010fcb3c18141050dbb010c63c7b03ef631e9261944750f05948ca24080e1b2040899547caa83827018d7600b609530fb04c99516357405000410560300902080105029e181000700050060002098043ce41b12e903469540c8010d073c03e45b7118d844e2298225b2252a38620610005872494350c10444e8141f874200054d211ee1514b39a8f4fedaa72376f32b735cbc0c4011010295a42060203283040010131084304400a53a255c5717ad0a29939110090f60256518c318300f685af65cc39a97ef26867444292ae8d4824e88efe3e1c309401dd53eb9860da5757ee86aefc0a7643a820154ecb79),(704,[0xca9b786543210],126,0x5a4c57c1e4b3e93e55f447419aeba1b44826a10200fb49b08204c2378c1238c25745285750028131c7c012014902086ddf49aa5ea4e5bad3bb086c2d8408c789131925f1597297fe987b44fa8361fa001005094a26ca8408091502a0418206a70b62c2802455ed9e4389d05840c246a66a08294c0255a323640f507242058b843d8410806118058040c5000092f0018d084a955e7b1ce8820c21ec41343664bb3194f023b3036e8c902fa563c03d1ea1d30a28efc7ac99da2a881222886fbd90a273de22d9c58549e78d59e8126405b9585d75361070001c67c204ca4ad159331b86804abe2c6b7213737e755d6d08371cbaba6d8fba4402e0867ee188d6813d06b3c5915bf41fbbed0122d00020012000001c0b00010058420004124f024164094c85802598aa0c04f060c208014ce4836219081fa4e058db27999a0526069b6f98cc2a249f880d247e320407000031104380140883012481002003e208ba030480072858928b00900fc58804f00c2288047226348461b76172811aef7a477af49c650219d8398ced6b0197a421304f02160128800040218053a801471026000000010c2fa83e79d8fd3540712a4c35e364baaa07a1abec913320a80325083e220191c549875757f),(656,[0xca9b784365210],129,0x187e45e92e5563c9b7376ca9c9adbfe7980c7200042402c5717f3400038c052082b9c2b440a4509d0240610fd438d90bb791029b8e35a5f8eab94a55330e2f5c309db677435a8747110c2189c9476a71dd0098042110400c00810058000813a1001da378073744981f324940ce5ac42e7531900664088658218f1e283ae453073040401e6546064804125569082b260c400d185085400c8995c2444848c82898de6933ffd5c0bddfb98437299849d7bb40b253026c3f080d60e0be69d5c8a002773d806cd06815c96867226f0059bf48bc727e62e3f3fd1cea03feec024b732c42f427883ca60dc7fd8f0c4b4ac71bbf2f7e4072837ce11c16faf02ac3dd4221f72eeebb41b142a8d7d31d63412f83c92faae002204100800018100000200001230082408f064e82be13e3877f234a4706503d6a536ea804ffc0195fd1e02721241f19a40183960126a49d5b3ec96fffd8026e023022040880020040210080808200d0b4e5a069e81838300c0e57b4a1b47492b823353040440971a18111dad6c842008bef827e13b1156ea3c4766adceab35b75102009000d6005d4640012405051421035e172165902dd11496f164256d758f4e189b228b2c8cf813794d481079770cfc3f83cd39a5a79404301bc39293197a4),(644,[0xca9b348765210,0xca9b347865210,0xca9b348756210,0xca9b347856210],145,0xcaeda3b109e25cf68f407011f4597ccfb06a4500621c07105403481eed40d70e005d101050710ea17c14548849b089510400e25050757389940fe74cd15798d0f38150e3d4a7597f76c6642814216b81ccebcff4b000a2d64b386a160400010180e20110181400480080322912b08d8677601f067a5323e122095e17662b306036582e01944563813188a4e9c8809210800080020094cd926114c02ba9400b11028380f79d68ce359914c4659780221cea54163038a2660b5564c3aa4092057343cd842737f8a005765eef650c4878c4b6843409a12d9291ad607419bbe14e50855be7312914153133b1397b0132242ff05515c20441e0952343db1cb1244b29c976e781cf520f0d8ac8d5b0d8a6a980c3ae5d12d2ce53c4a9222941cb0fa7e5f51dd17eed166f7f71fabd3fe30f5f3c42c1127800000100000c00006002008200020280000013fc064fe2e0a7a04964e70a3e929a173a0016cb2f287320007ec7dd2cd60052134c5f68cdb31608e8c4016623598ea82bcb25826ff52848322000040121600141b200a0f04061000a82a284d80c2745400e5720a0a0879ec6555840e113aa84210601912a0300818344603ca9ad92f61169aa35a1eeaaa6c5ba773f46600401888400000a298b208860141220b2418048212b28f35998a90a2baaced1446c22891f5948120098a9e8d513a7de59422487b84f183aa878af8b33bb16da309090323d322a18d4a09),(592,[0xca9b438765210],134,0xd072d0212c3bf641f4a67378b792dea76a834a0898880cf21026586201808501154080c34d001a88231d048415d985aa4b0a552037962118dcf2b7e93ffcc64c0189714453839968b4d7260bb4c72c04b676b62201980000101411a1001006800902008004019e17830e0ea821fb97654f0ad51de7428033206842900549702117e1260a00299770810a402480480038310320089c121900297914ef0c0a91d4122b620e1584b39c0d6921e10e6ce83169336bb121a325d828ac6ffc13d057c3ae52c14532d839916160ae902ce18fb7fcc2ec115e0e781fb2a75c30253a82b983086649d98e067e25e4709e55b706e14f90d89c16e1ff613e649fba2c3ad7202b7d57a00ac716a88327ef585acff5bb33f8412f6b82bc852efd0a6de048300180084840001041022001008c000e8208f9231e8e25bb00584377334c0818f874b56010384066c6e9acd006e1611dca85d39100dded4359904a3836b6b6842d2c0001a0a414000912480d61809005000005baa069248b845b36890261d1882ace613e60c4659a27690c001701e1221e28008a4479e8eced4a86f3f7a21f20f4b6c974d02221e08a086dbe0068220080043092248f663054c59a410076416221910738a0692204426eb14f830b7c2328251b8b832256d474109c3820f0aac882367d11635876d)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b52 : ∀ P ∈ p52.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p52 (by decide +kernel)

def p53 : List Part := kids [4480,4192,4120,2368,1312] [(580,[0xca9b437865210,0xca9b437856210],149,0x18a911209e68f494f2fddba857499ed4163e668e80a69642170401923296c300468dd3a0430901e00b4da1078610222b4861e4810042c4c79297f9b26ae1c07a38631f425560fc73839197204a314e9a049e9280846c4ef10c4386487687c840803008200410a004108102248518010300b8d02e7d98da9b5278dd62146a4b171940c40def4dc101a1cc38064e49510140d210b0292b017040151502011cd38f116aae0a48008808019414d410132192180102242284acabb8803f30d4ca6d6d19dbff1fc581aa79f9631ca4bf2e6e5d0d2c6e54fd6a723041231ff90d001bee8a57a0e096b200609a5ac07442802aa1c223096828ac23040f5c7402697fa082342048a4c03a8d397b181e65eafee820b484b9b270f96afd3c8159547e38d32bf53ad4132d0ffaed1512d0cce2990262e6dfc3b9bd548b8c704beedac5020d82000008000410000a02510014050220010e906c51883d6400795aa3e5406a0ec00090cd74090a8d001320002e1400430c6a0620600f682078cd03812861d6536168449b565451816c800000491404324080001b02680202240448026d37e8a3064209d3a34326400424ac0d0194c78005401086700685611125019128128c2da99f987f04fe787afe5810923cf505a42dab7f028319200a08e223143a044120200f7490f127480234178e2086874c2a09b0b81b841a4860d1f13f50975cc254138b59830144f1f75893d43ae780b38c9f5c046025d53ea1429005231d1),(532,[],130,0x2381897cd6766d4f53f03c16c0c907b40053f08f4f69264aa8454045e1610512906b03540c0410080448a0ac0423128b423056cca0120123ed924a63b0ec1aeb51f327c5d25ba34678efa98fcfa2dd274dc8a020c1012002100000b2440041104400d5030f8ab6c63bf07a012c14a728a4aa70f5c2aa801e568621f0833201c60a34bad0424a9f001a14270291902199582111020f04502a307aa6260b01b780a92409dffec39af26fed4b8ba2562740d841242add317881a5ac18028c80900c75ce5e326a33c9db8e1c5c0d58608d80923841302578c5c98195d0797584b67caa72f921af71cd9bafa21e0115903feb1147fdf4784772509cfc38693c6d5c9cd2a4b6606b21dff30b3e3c0369374405fd687eb4f908000800130001040010284c0000000109270544cb2c383088c3104837340ed66a30df6c62827aacadd6b8023cd84d271809bc0cde13b948c3b6141e06334bc36023c81031140c40900a01201004000081b304da500060e6c0a8452428faa991c818023e1c6a190280325664c0c03168e1dbb81461591521e28abac4da4d08becb79080e54404a005806202820522031104000982a01610100165294374005138bcb3caedeeb94f150209b2edff2d969a023abd308410284057b376640520c5c334c6),(518,[],109,0xeda1255bc1fb2d7dc7501e70440151249003330881104a00090980e426da1e8444a0425d28f4b2b260c4cdaffd7b8ea6ef7ee7c9ec5b37c163a68e0fbd40b889a4ec10474a410040325318051245082d0604a55454b841653bd34d151e15c8290b8a2e512828043b4c2c008c18ba00ac9e01000c4002202100002a0f7a1804c3168908c25e35666e470f2302338300445e6557f1d734e904085c3da7822b9008e8e802f234a30de93101ca630ff83620ac8d6ad84820f1b88c52cc304124474ab3fdcaed198acb4cd7ef04879855b1e3ab2e35ff0227268035bf0304767e6c598f3b8410ca7c2b100920400000200001400101a002119279082770a8f35472a230ca816820022e2024e05905e085919d6604963d6f0a10282c23cd2cbcc800211000120802012091000122012ce7112f2a31c892aa56b396cbfd300343b92c1f2c01899832a1777bfbc666af8576ea643546f70d5601008894061e22ea44204209b14f625bb00d860428050c6d033200bea3dbbabfc8370473d77a7fa381f32ec665b342ffcf44fc7aa6fd),(276,[],78,0xc736ef81dd3deb2707902e064aa201c01832c42900424473e8cb9d14a6fa3cdf38ae5292eb03ad2239eb61fe2dc230448a61489294014c04000412325d340af04eee4a8411ea14d609ca38199202456ac14000f8702043060804e0c4c808074023497ea27a00cbbd7d8df82a0143408008564ead5b107bc2232854a20f24fd7f638b6332dd48422a5e6f7d985f32142e148be934bbaaa3896a3037b4fb06f7478aacc1d6bf3001009001300408400004b1952a9a1384d26752b9e3e268ec840b68012024a391b51264b8411000b60442040004569c482d20cc93a49c0c818a1c40800a408d462082120c3bb03177046f4efbc292009c983101001185c527d801930b4b89a028a104d1d3248634822eb4e73bb0422bac8ac2d8ae1),(262,[],62,0x3f31e2ccceee8bbf66ba844c3ef2b84040018246042008f9b0ee8f6b9d62833b19f0699b2ba12f0009c01009402040f590420f52ce58e0d1032aeb03e0b852108c82a2f02c24363449c5103f4d4c4e79d34f1a9443c241b2020f43010a35809cba547c2a063879528d004e5d4e3e8e5364b124469a827a2917df2ae13776cae57c1fbd8b60000914000804406cf519aaa0500c81137404162573aae74350109c896c43aa8000000001010504f39396cd89382456284237c285e81272ed00f41e959701000d2302c050b102548832d0f43017afcf6c94c478eca41d0caf9ae26dcf),(208,[],36,0x75ca46c2102b01b124554920018b613a15afbe566226f48081082021d3cd79d84d045707c011adfc13ec61202e029dab3ea5ec2011f9800eed505d054c44c01c7e8214b204c4933d40ca59122000600002efe95f0e479b06945849a970f09400838a00112644186a171834a1fe5b62f24868100012594e73a042ec06e3cc700a72974),(196,[0xcab9875643210],25,0x1e9fe098858283a42c2c96590af3b98a0a82005826b7901641544dc40059146fb5c689100638f65513955437f352d4c0f275fd6a123000200086a61cb24081312a6e1800900244240143196e01b4ed12544874904a2105b28a7004),(148,[],16,0xd19e320b85f06ac46d6e0808f52576b4c21010272f368063ee8d3082aac4173eb5be40401c2dba9781894008291499c53f9b0c2811c46c4020ec),(134,[],5,0x1e5902c1c118166f02a5ea045132654402bc6),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,4120,2368,1296] [(772,[0xca9b786543210,0xca9b785643210,0xca9b784365210,0xca9b438765210,0xca9b437865210,0xca9b784356210,0xca9b438756210,0xca9b437856210],176,0x46ffb8e76ff51a09825f3af8d07105dfb0baf4c2492f8744e9aa70088dc8130e1038206d6c900020284023b0580b10510c3522154c4044c59c921346a6d216a01c4efa24a0186c8dbcbf9aecf66d45c1ffab8f43a1f4f5c621f3ec9744c47f913b47e5126bc835c0c5c7c52d7c8041a0401001a000301202202424004454838600c11268120a00218c1b218ca4c45881187881a17c212c10cd96a80b158e404a53c62d088b99413d992b1818d81201018c46806c002a9001024009181390205000995942420c01893c126d50493204a3c0e1c4439aa3c966a68994b0759e6c36251238492324284af10422385e699bc50a0f4ab0bb3416e802e8532591d6a08a020f5220425003eda3064a1b312aef5c385a0f9d1af48c7a09c96d2ff922012ff5e62ec53d918809de013d6895b1e2c200e1629f4c48eba2e80ee9b49aa0a9a22eddd5af5e76fcb97757dfd0978160b5cd0f7338966a12b2c21ac07cb1a2d2445784bead52793cec21315e6e31dd50f661fc312ad915058080000c04030442180000000801440202200200604a210423a0a3005bb161e1f1c7867c9bdcac92e90c9fb03038be316224c011009865c695c239703d4050960428220f6c81e3e8e2b42635b14a44d03ad071448cf3068c0b48c0245492000006441a30a110a00200080c001251408423ca8300cbe288b1c08306220b4d0c3620500c53d4a517912a0c222361a045041600434c1e86100f2187710255ddcac64045215c58fb0cda8406fa4822337622090017208a002080b0012290903c146e8c02132c28093287e81b74161f1140a0c5072b42238022c088019211599e99088897364a00f835463009e49596d4dce02283d281065843a059a4c6cf42900777b04b0b266914cd),(672,[0xca9b785643210],128,0x6d0838e8426611786d1a5cd5f14db5f97002821812783e84ae0aa8b4471b01848ed05ca02d80401101a4560300c42c093d91bb6598cc933226270dcb93871f80162c3c713b066e5c6cced81d68740ad5011001001009002c00020b0010200100062da8b4a85451d2b43d00560c870aa708c9c20a02267102c84900ab4612f8c0421098ed22c18600e0000412780604201de0461049242192198edb4585f168958c33bfc423913eca2d8591a3ddedc60dab67c532450fa8713635f385007b29d3549c6ced7984be5258528e11fd860d6c0dc2385cb2ba52042dcc3d9204f4449c2c32a6c827f22ae160666987840f20cd37d55d86ce5b99b24be8eaf473ed9fda273dbb1f366df187048defa4a40505e63100000305000000620030300040040086b8f7100aacb5dc0c174482433bf2028698ee40aaa7b5108820488d4401ebeb0cc9324cf276f7a19c448406a61e387f400290090160082111a331403882840821382424580100ce28080e8387757161a2dc2e844690c08aea100884040050c42db6708c5c020875d9fbe99273f2522b200009284c0401c4129080201980814490a0d41100b06c1a6c055800406d000b969cb01e4c74452c1880e0129d4ba144a69feba5a2b94cba00060b9782352a19)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b53 : ∀ P ∈ p53.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p53 (by decide +kernel)

def p54 : List Part := kids [4480,4192,4120,2368,1296] [(644,[0xca9b348765210,0xca9b347865210,0xca9b348756210,0xca9b347856210],149,0x4c5c5cf6eceb97538dc4faeb2b470fbc28006142380683c10078a88804a029206280da34483522364b61b75c28238848ba20c4a2c82415320c45df995e9bc43c74ba60652071f0e468e9135d0d20db8cb32aeb158ec3c8caece2073d3b4040001290000004107400003a0048100e900058eb3e023e6a1687700d5be001458c5d0a5889ed65d90b107704e382bac790014c4a001918000990220130953040801081404691840a8104eb314e854430060dd85241f09c8b6182a921945b297fd05f663c55edd76731c54b66c8cfb51d2c8ff353bd841041a4a2ec1613e27164132327b8a5476684d0d9242db87ed524b0db94228ce0ea506e5acea1fd000120bb4b4f39a2915ba6d4366b08888009910580049ec60548bb3f17413ad36863cef6785c785383db3c4e74eb8dea2f4d1b32b30082625c320448d4af13e6c5208180020108880201080820030302018000587823b660b59b0601d7999eb2a4c32c20ab2c19cd165e4ab051d9623528b7fb2a37269d0f6138c4ca9b3dec090b5cc3238bf1d0320ce5220a2410006289000000109081429066420048800cd05c08881151af19793801881081ca508a47827249c01403394be041d70018804536215268d742878b23d37aceed663a146908c665d1b2f00865211aa9c0c0502460962a400a640014ba26bc14952a20d0152ec8534804a9889e350805bdc4202d64048b95351933a03b47c45f8060632ab3220c4f1caf5b763633c063000fbc2ac6),(592,[0xca9b438765210],153,0x1ccc8b84b60175754d30a38dec1a0df8ad4214125f00224be1141470600128d5058ce9242090ae504ce6020f65d401c44a2a801c198a01869588167ac87cb9c07f14eeea647727ff56881a5c92cd43153a404b3621abc15de11ab8f1db37b7ee0082010880550490f396742811401120520010d4aa29280e8155a280344443a515570b5497609ad41825c922049a03106090d8875030081492082043462806409002a35491a03141060e02868802d258024ccf91ea0204970c200450884c241f613e962b95a09cc115c7dbaade1b638d2269e1441c95289360cbac6d9f6b40b273073b8a2cc229b6cf63eb428d394c9d34800894a3e501e31c69c8c8c7d80a9c454400410398b382286e724241e4dcd39fe6f437d064f9a59c59e377e3e9a189badae329f5f99d116f9a2a1b54200ea39586028a552b0a5bb750c6c3256198d884dd80c8f32050000000000110008000880082002000001d8212fba9d873cd550b9ee61b8ea026e3fb3dd02340325430486f91148fcc006e5e1dd68544e887b5ea3233f456c1ff8d886ab043b55a3032280e8120000030888401084202c06804a000002182362c3baa25b039196a068e9aca30898c2606021535670120880a102526300241e2472412c71b68879bbc9c352d8d1c46cb8f9e771547c27dacd000043af08080b4442800111242009d800484d2de1d42020a280400e29116300888211acc25065f200384054c6dcd22e20302940e5b74e666d232d1d0949090a924026057c9a2d3240dc04e07),(584,[0xca9b438756210],141,0x875e4e3d8aa65239fc399a2adfdb4b124830c5092a2921a0a5d060b13dea646207a0001817302c14c0824068325210a8586c0248d1780cc6b56251d16538bbf5ddf5ca4f03742a17ec0a60c5a5848e43354bf1efa183b1124101a80528282a5000202009190200600400a26087962e3c2c294c34520724e948775962a601a091c1f000f984948c10b90002ca2d88882060e61210540b8124170a18ae14024111b2bc10076b790003341607a90a014cac1f2ed0f9a21eba1790ecc2d154cbab2471e5a0b9063037c15311690a7028a1d8019e10e6d1922a4e7a5833022044e538e55146c19c9a70b2f292020b28ca85e8704d55d408b29401e7982474ac2316f3b23b3803b45d2474cdeacd86d8426c30be403dfd79fc62f0f2d242243f5c466962c7a52937cb56383a8031a008900268d001204000900080000302042074a84328a917748de0d956f0420187669247e598954080b790a41bd1898e4ba12f1893c064c858060ca53454268dfa184f70ba76b88c40040ca008810500a0010c0010002014500dd8d918653206c7c851e382f264324b18542cbe8014f1db842b97b0b4d700101110608c8980c2710a9253d26465e6edd3d721a6204100308280c118003070000a1200549401c165b070418016120e2c2cfa000ae8580be03a09c22ada603150482146534cc14771e633730e32c9f250c48022fa740ec02dd4a35a),(580,[0xca9b437865210,0xca9b437856210],162,0x33ae3017c0ec9149b3d74e0cc33bac5eca09068f7509b000942edbe2044a5a090e98881b1c621134401810e0182049026aed205c1c580d0108a113800b1381527762a2a0294162da1fdca1c903a9a19db5eed481c60cd6d97365364c3b92f3b42ab786a2006581221848020040442c00c810508080003c1023448f362840652a06e2b4d904b9284717795060b602220c1672255c5803b80601403890d0d5101489418032825981000060f004ad000c96080a0849428453735129893ca766c3e4c406145068d16d21a644a37717799b03400736e66dcc6813c8589087f18dca625a41a9b125c61228e10ce920383d925a0417e186e049e97461409cac8f2d5c6492e05d04e241490f91b26426858c8845a5be1061a112c8ee166d2c1cae60e955ba54fcb99eb38a8dbe45eb721267c560bf4cd79a5017dc0fb749551b9c2fb7932ee75bac75068c8f54723ac37d080e673e7b6c81c48db518100004181044000202860000004200084000a00004ecc609982238fe40564bea7ea409d9abbb846c423a4d0e087393a151d61eba4d721670734f959070bc884a81360d9a42e120fe08f4a0efca6810753b005309c018248004c8121202a012010a0011040483020d0128f65f3a404a203756321ba5259ba48ac46885626070346d3270ca08d4401ec10c6606a5b51cbf811a5d1a9b7caaf116156173ec30b1fb8892c213666618880c6884ca51510e05b28443248222807222201098cc4188410b29841e934e84005047508bd5ba79232a71765afe051520a79f97b99355873e909220164aafc8e1161e98560718da80c93cb6e),(552,[0xca9b435678210],133,0x1f0c30aaacbfeb2ae5dfc6aaa0378c364842aa608f204416830184449000954020386aa84a80a48743a510188237cb14282ff7158526dc62cc8955e3dcff414360a02828f04c3692af337ed0ccc54084c40b2c900824011080040540001403685802306801a844142b9d9b140b1f44a4292ca25c1b004488a9970c668d9b3a1a218896234413814b00866cb081c160c5202500930807212084c1840a09e020e8d47cd43a23a0bde3e0ccf5ef10294756638c0598402bd432b761493a800008519859863d47e12b68caa064372cad8ebc3370c5e00178906da0d2711b86156ffb7d19108edd8c0eb901cdbe6cb668f04fc9fa42a037510cc75ee683d6bce685c27cbee7f9225ea39dce9cc7d8c82fa41d7e2e191d5e71ae22fa09a001002014000a5040241208405000402c4443fab44b61a10472ca473c0812952a04220307f87ea461e242b16522614ba864bbc5beb787a2a3005805c940241f7a7a260406180a1c2100002020080000a023442300483b820033156434c492d6b82804000862694578338e4e347550e12487c028019bac198d330b496dcc9031e91a556a10f46190044002900405080c0021005a24621880394091282cdf4483906672d82c58e458bfd8c295ec8b5fc9fb4933f3082dd80928c77a3c320d74c535c095bd2ee0b030),(548,[0xcab9874365120],132,0xc87011f902d676e9ecf05232d58e1345ec0c5a0819806309ac190100081839a5103f20156440d88021320d4331600464a8321dfccec7a99c4d741c6b37d674d7e578d16db960ad900fcee37e3d7e1c70d0b81400001604450045102004821882020005bc77f81a0a0ca186a513b0de60dc40bc0abae869e2200312c2131104611df4b96830820ec27800c014298040040048f80184b61502480271c0b860bb8689085044c6e93a8fda3060059e6bb02dc810b5d10d8c818a094d3f3888a147881cc4211f16961657536f6c2da778abd6093197eaae3a8c766169a080e2574d8237294242c4c536a442d32530e933a8186995bcdfb6100964327d5a88aa0b3325a195e832598e2f0df90c90a5a888897f95a3146720956508a100120040960005080001492000c00100443882f8821d7203239e6a09f2412b08c22780fe382991d2262f60a2ddac10f07da9e6c841e487008d29a760642a71c0a46450040087c0a180519202001084602422aa85a61181b4639a4601dd2a34b139acc808d2e300100a40a821c9b06572005a18f0ebcc10c88244559f2d160b9be8ea3460011f05049900441a6020940204443008dae20785a20f42280075e02b5f8a9ca7130748027bc1f29c24001b32dea33a885f5f091760f50d57bb251a727a97947dbe1),(518,[],111,0x77e853fc0cba8e14694a615dc7a80813201821040074c88400230a2087d03ccb888209104e3093a8288076717fe02b4b9e1d6a90fd80772ad60b5fdff6ebc42654340433439001c4410189e94040042a5f86920b44773db8482c766de40b4060d95918a87a41880a3cf0814400a0102a9f80007d220088004108002601aac0f83d0112be05982003ea9285c7970268c3aece4cee20060a18883752c65503d26b185c9c7c66457403997af1d8d8b80e4a5b8bb140967ad1049238f41d36c40a08a10a5180bae002c5539dc01d19d095d00fe9b46dbf5304f7e4378c21b80f8f826b5a2c54caaa5a20b6a22f841000200204000802440001000080c99f1fd19201cdd15682107efafa989a72b5c45d4a44634812ee352f3ae690e84c3030ad5c05c7b09bd404044e4200600100286c00220000368023408024691a85267d327d0904a00640040113ac140e3373e41c768f0d21246c0d0a3d15adf8f441000c5108000048150188d210003179c40422ad886c00e0e60956287ac0c89637b63dce4c897bba7f7508f1b5c0383dbd5f757ea1477f7),(296,[],84,0x1e830cbbe4e3ee12279e00741900b8e098c52a3084e89e016031c04309488612745fcfddf8120ce7c7746e31b54c4c385ee9bcf10c100426c80080d154000934bd3c813865c0a893f52003198916247c0aaaeb8495ac08201a3508d091409280286dd2588110460173ce84895d254d2307b8555c288038684f4a8362e2631b3a421b6cf1de9d51cf214071105020e4289c7d1fc78b3a6101c251a9020dd461374e903e3b954be60ff503f0e73b48a62a3ab10459001004408006800921084f861a12438605a40c21a229cb9012261010305b32077a931a01a001f24142c04216014116c0440832c1b99c8ae22290b9982c293d89017890680e8316cbe7144f90f082142522df006111240afa80500c25831060613d404652002504648f198465fdc9b8263113a00aec8fb071522eac6a),(292,[],79,0x688e2ae1a768554246cf61cf0932d594808869303c60211044d05c8a298089a31428bd5d5d109af135b79587e5b19f52128aa312500002040305480018cb03eb214609304a9141321178156831e001bc310ab957202301a0c0870ca88510b709f41c13dc88698f850fd40ad9472c2040a0880d5ad58dc2808b794f2f4847d02e30006fec3c12ccd0fba2e57a468b009bd3772e4844999cb31d45d4a0a882971a4943f3147f249d1300000321001000841005438f391cafc9562181b064bcb15af50675079f25a603c6a7457a83db17120182180c080060a0c109fc2b454566a32c9605a0299290c300225060c1d6c09b37c89d2b0bee8e040041ce6b54046401a6b21b2062284186342882eb0aa61f6785e04241eb1c5cf2c9242d74741ca)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54 : ∀ P ∈ p54.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p54 (by decide +kernel)

def p55 : List Part := kids [4480,4192,4120,2368,1296] [(262,[],64,0xb31572fc3e18959f230748881911101adc881672a68aa4c5f627929de0501fb645f9fea002df348cd000020a00000a8223e10cf52e19e5592e09e18583fcd45548c184824d001140970e613420ed6e10026f559002f87d506644005ce014688113bb3f127e5c710c89b56b49080881f4b54838e11e41c46be330d43304168dbf512cf2a0373ed178010202200a00200c0405580ca5671cb35c4089def0ff92427acc919fd0f884f20013030000d005088248e0259502c044758850fd08008011a812884d84af4fa3903214802d425504028d2938509108e0844c01e96eecdebe2d7a851e82962989),(208,[],41,0x1255d3950c204304882303ce558acc36f4f08785bdc76d1b1e4b0460800010cd422a0ca2b0409f486bd800050a2480f001300188d937c7290112a209505cf3bd6191b93024318fc27aa623bb548de0686a5c972bf01dd2e80000008e0265e3801821e5178b9004f30d29e2010a8508040078087385893812ad74436a10a582d15000c2414508871a4f014086acabd820a98e2fd41a),(200,[],38,0x2974d710f93e5282dec0068484847bd271f3c24e7a40a5c4709005b0141da9e1200044bda066203c004eb954022e04114b3528eb131468bf36b33c99038ee508b360550be789e188ef276912603ccd04450a800148414077cadc655653c868b44070282c81a810c8419854a49216e104e241ede434f0a54184180594f1e41209a7b4a9c7024ba3896140),(196,[0xcab9874365210],29,0x671dcc75222814d6ea321092bcdf74eacd3108800104a241e008cc9f044c225d0894e503a8e0dfbad498dfd17318c2740da9eaf2ba122341e7ac59ca348000040431f19fd472c0a0366cd0a3190881010011d4e011de13a85254a42c50044e940c9c76f880e3aa4dd2),(168,[0xcab9874365210],14,0x1acebc48048e18b8865096b8208439481819e01101529aeb29c31da13f181101908c6de029818c1084a7027f280406295aafbc),(164,[0xcab9874365120],13,0x44c2324e646a045500125a1f58402ccc78d23a026c0155827e22b76200cdca73808608153d11722d64144a02322350),(134,[],4,0x4285f06387427594d8543834c10c3),o 84,o 76,o 70,o 44,o 38,o 7] ++ (
  kids [4480,4192,4120,2368,1284] [(1154,[0xcb9a876543210,0xcb9a658743210,0xcab9438765210,0xcab9437865210,0xcab9438756210,0xcab9437856210,0xbac9864210753,0xbac9862410753,0xbac9861042753,0xbac9861024753],205,0xc7486d01c0d14e697c183a796e4fc5cdf6a03c516298cd95e424923ad11430521445bd0f2e0b24a3a85321a041030080951192884400564e3c4b001204048326c002304092d96243a27341106b1c015d871dedb563f084353c2414909434a4025a02c64116de02eebb7fb67cc15dd024105c9cc03c044a345e25eb6b1e63738a00482408001c9601a06400b00118424400402314a0000202840214b0d2872b114b0004c61a4c8531ec0c184ca05a1c3660e189b5e8c4cdc5a84822920480035938ea00f824452203306f6644c8029860139840de630a0a628e026200021e78c00102728084845408086a4229c100620a082b82204e000c0c3982e4a863b080813da0d10c1325ff50ef335d98829826e8f4283f056aa5a776d822c4dab784a6a74b15c3fa4823c479131bb65c39721ef4722a84aa85c203bdaacdcda4f03d9c3513e70651e885949a500f7625ab25c9f8d24027b112842566305220b94d403393c9112c214b0cd42c1f31bbd0a246375bc9f028032497cfd3f83132f5909c93d7c4839c7524dac00e0b8fd86449993188697d03082cd8089d73ada77d402f66a88a311b2183d69cd394a1974eb49cf65bd7773d908000000138000000000801080140000c4002820000101000005124b94ae6266fcf71fb2c040265df4089eea128443d6f62691183a4490c91a29d71750d6e994f245784ac8d04719af9a9bae9d6019281280a283404088354e610309e4064504389d2479adc468486c18d280026212c020b030020100101048880100a001001cb1089a180169cce9609e023419e543ba0a2d081304b8d65371000580200118f0005804c20050b02a29306884487704d02c22788e025741b652a06f68688d4db64c69c06bb68d5c3a1bc720dd429864ac0080219030e0026041018109041a10c00c3c04458c02010cd08558e0e15478ed4439970186211d0439a49a1d19d01546054974925cf998b181ff1a660e80193f10826bc69186873a2d30d0b64c5e8d99714f46062470067a4d60b332f1059251c4653af)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b55 : ∀ P ∈ p55.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p55 (by decide +kernel)

def b56D : Nat := 0xc2ea7532762e19e917de88d8afbef10a3a0dd63463a2629356cbe4554599c5000600142300080000894008424924a8405150018374e0954665811909c80cf713ea35c79b5d40f703773b89209179c208b4a34021f22a99a300490239d5defcbb2449ce98931020f6e9c9b7d890904d7ad84709882c9227eca6510876c422f78ad0c4ccaa75a211cf0c52a13a73001ba5c48c560b20874b09e08020012d000028000034010000a0dac0202a22801004144002202c01e910565913c9033e7875df2085cab681924261c14c164e441e11e591e411612686404c6e00612d01a77c4244bbf04f0115c3c4c170653ac92850dcc35410aa906845d01e6806817106e4084011a1c9480e00260316704e108358241d0486606922380840908880800c2a7260e0485403081740982b1aa54849940581c91dded2167bde7c2df9ec273211e284efaaa288a73d380e8a15b9188d5879ae1ec40e64806aec343600c7f6880d5fa18c01368187cc51d52af345d37106a641d5c514328828dd04b80b8609960722178c356221b2cc3d01e002892c015283b0aa68171e8b2afc3c40a9f20d0e7717c0212581431c6540b6b4e0256202154325418542cb3800aba6c54c862c529834b0e23e85066fa4e08653fc31b8eda29004e655e3c7eec91031b2b2ee3c200224be8c8f7c6198c7f57fab9bb00266199beeaefc64fd02910a28af72eb1d3e24c1fa3c7f046071404048004100042208c1000200040060100008402018010600000000000022e8fb6053827798ca10cd859c2c2d6926957138701a5bc9119df7049b365d4b231655186e5a1850089a790e28d0162d7c81295fe010c1869f87afd091993b0923d8e57b194e314701418d2c891234410b9d124dc190095f3aa32c6c409000948c186040040a063800800008042a0258146284006e4010000a82049229b0a12059400b2e4c845413e55f18a9034a2839d2af9010ead21b13c5b202d04b108180991921d001fd6abf6578d49d244304021a819a229dc0592037170bdaea3b9177a7a9a39a0dbaf2ad5a246232f93dd22c8afab2c60dfbb8600ae108405003cb8018820e0408260001002514120c90c001c2c20084144073518922e2e3c3456864031d98518353ead82e224e22316fc3500df11e940a8021e58127ca605b4e942060b0405f999aca6bb820532187322cd95b4bd10f1941e40f7f014e9040f8563c4cac9206f8f218bc9e6f9ac7c9bc5d2b5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b56_0 : Between 11 [4480,4192,4120,2368,1284,1090] 8192 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2368,1284,1090],[0xcb9a876543210,0xcb9a658743210,0xcab9437865120,0xcab9437856120,0xbac9428610375],8192,0,74,244,b56D⟩ rfl (by decide +kernel)

def k56 : List (List Nat) := [[4480,4192,4120,2368,1284,1090]]

def b56 : ∀ P ∈ k56, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done b56_0 (by decide)

def p57 : List Part := kids [4480,4192,4120,2368,1284] [(1058,[0xcb9a876543210,0xcb9a658743210],221,0x1c608f6a342fff4e053aa8a330ea00b94e99f83fa41622f07bf541f809a8884dc3a8524086079641a260220669248800b4203008c50050672023b100c089282b88800472a42088c002c331225a2a2319c1b1280c8d073c3af580b6940fd98dcd48c4dc093892af457e1014b821a174895347cd98d4d2bb48a7fb4b031a52f3652da0440d31c374c22a0910040aa00003015e1026b10008440000504b6909b8160060210e805057db801295c4e400528075011119eba5300431b20b4044b4c4087d29cc1045108909a030001195a5449ae86001010100024621210440099580642008400ac4320b0302409e28180c099e211005197047830c8a120c506bb125a11a2f274580600c9f131cb10a024b14244cc1418986f3190c95c3cc1d7d4a756372b5a2ca2d4f07c905eef5584c989d416129f6a460c54aa04dc5e3ff08800405461cf484e14008b26d38c9807e90221934088948fe54c7338b65eeb06eb154c0db08b300d498821a9970c460439c71d80e8c407c5d2a46dc2a63494e0e2180d421e5cc7a5e87b51ae147479331dabea3adf00d8f55b5a9b58f1297f6d2cf0200ca70a395728dcdb311c601476b4b30cb994325018fb21e56d7e25790eff57e95fd5c46feb74598ef398b7d3b3d85e3c3979b7db4b1a90a04000080000080c00c1220001010001004001801000001000242028b571ac2cb31aa01b51864c8026859f863015e24d5fa8b85736dabe930d0145a442494060ce3219703d3e6c1460da0848c5680a298213ac922bc527aa6a4307c25801a240b1af98866f88e984066e9536b1bd1200168680202c2e000200020122010012e804101400000080a200560b1f42c0ee7a1c001c24c14b520aa5790024df67572ebbcab2e585313b0a504f42f08400cd562512823b9b694182eb688358a98a90634335195fc503dc222892104edaf3180b85168dc4fad9f4233e4ef384057500046a40016280042150154c28052000c413c160001e16ca814000563b4884ed7422b312e155548025c40e901d2020f850050909d4828b0a30a10f4ea4c56fde43e86125b5376de7f2c98cceb298224427f0311564af503ce30bb4b0b10d363361121c06110b31d2e9b28463fd)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b57 : ∀ P ∈ p57.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p57 (by decide +kernel)

def p58 : List Part := kids [4480,4192,4120,2368,1284] [(1042,[0xcb9a876543210,0xcb9a658743210,0xc9ab564387120,0xbac9421086375],220,0xa6cefb027153097878a2df2f2cbdcc88d07da34c150f2ae1651961482934b2a11244c0811001d8b99ba4103016440a15810090cb4017250d2c80d52482b074ae7bc01040413e2cdc182b0483a884f34a1a8d244248a2028f082cb36b34a2e16ede04e351a2241312d14143c85c66266c99ce7211994005445c3dc463614c208194d8fceb55370e749070e1c08218203811120c80a8404958040260310121508000081c0020d0e3d19e3c70448eca20c56a39422e95091ccaadca27b88e160c70d8141059c35045c068e12a141f060288a80646621c062204b2e1de9d14008d20181f8210209309382205586160221088181000420012c0381ce10cee7c0040dcb0852834860079694c8071281259d2530e9098fd19a010af7bbf1f1836ea9a5a9b38d457b2bfdbb9ec46cae07badb5104f21126b07781fa076e7fbc192949b14d5b9d388c3ddb85b0393c092b8091f43b0845f86cd015be8a69f46330085f731fac5f90ec101d634d8861170a2305d1824ca7105d7266b4da5a491f803858602c2526bf866e3f97b41ae8f30d5d474298c59fe091c11129748a890edf0af16294a6928378eb646bc00bd6a90c528a40f5c050027862731f8a2e3b9cd5a9a10d18b48cc56ff4861097d7346c90ed66a10011234a00040000004040000340400005200320103208804011800000200025c803413c7b2abadd416236f1a05f04ee741f10db4ce7e731d51b99cf815ce3208a939c2438ac8ae840a8854ac1c2528e6e21371f1997d16415a9c53bcab9cfc090a054a9b0c1b8f8cd63b35e4663de8d063516141310801dc550000114008408a49840a40480480200288000000c1e920c77200102ab548aab500365201be19aa6f20f0fa4741fd5a049828ce20a00082c1442c02d71470b422809b170130599d7611170ac4d7335fa4e41946fe4a7280780eaba8deaa91f9b9c6a17dc8200a24002178d090a2088288888840104000410216a0502000e8408008e18adc2820a241d85401550650f010d47ae8c8957809571172e6a110e4634e1f16011910308d45eae2c86b2d22449b6eb006e1826b64948725a90c129939eaf8302f835b69e876508fe45cc4e1b04108024d64a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b58 : ∀ P ∈ p58.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p58 (by decide +kernel)

def p59 : List Part := kids [4480,4192,4120,2368,1284] [(1027,[0xcb9a876543210,0xcb9a658743210],183,0x2c56cf1c97e2ca319f643a4b22529f98832ea6acc32c806a32743279285861181e650580b4a111910021c68c91022982138005874e100d0135847e848c1481183c52a21cc24e7524ba6b405347321762bcbfe8ad2baff7820080ec7a4b5c34fb290b11740bf148c722a8a33ba25489f39c2370005025024f1888e000c0ab204a030420010000000e02f619180191414aae3acc2aa929298913153939400021c2227c0c60b68398147b2c31514052c1af7d588e65b8c46409050c0918228055008a050110b83800087b0244d200048010e5ed8e827655f4e2f5bd9a098599ed099b3013ef71f3cc04f256fad8e2b9921430cc2f64f1dce154fda7670aae29665fa2e975a066e3b40552aa40257670300520e07a28a252c0f024259fa2489534600a3d8102c55dbcf25a0eedba52c632759d46633489ce06c7dd418a7a24ea1777689b47f46925aa02e9b15cbb87be7397095526cd9fd761ac04189325a028d41e6ea55cd91e96b05dd568ae8251bd1373ee1b1b98b0b79a7a0535f7527b47de5522eb4cfabd018410022020000001000042200020004000000880400088e090503fb3f677342d4a789f5f0c1f39c9eb66ec519950aa98e6024ef9ff5bf1c2b57964601c574763003e5dc7708763e29aa80d54875f084450129ff049572aaaa074c0002d818420204840808020004020180402c00008c021150620f8b202166838765e25db09a404a7f2161b8c5e1c4af740414e616a4459bc60735c17471745846ef214a25996132899b990cd7ffa95454dcd30df371bb1f22b743d7fc16c0108430288040101020c4c9009020092c850c82000642218236908887099f1f0e7225f696afed0615e641aba521f33f6b0c6d9ace2e8078acd32cb2569b2769886cdf0eb85d53a848b830997b43462dcaa2f02b4391d067a8d3),(770,[0xcb9a876543120],118,0xc6e3475568f20be03061df130b2e044780446068c1b69bb34d0c6d12c328c0d42e1648f80490324b8c4990610d61270f71582cfc0092b880c6a1d99f789483485b5e06bcdcfc36c93660000a000040c10002000550a408c46bae957dcca413ebf42cc2094e5c4adc4f4d7c8b826630d5f72aa13a22109b000542c050143100850210048088813ec2943e8a03122d83f6b6ec9dc2ea22d16d67710839b00608a3e6194a1ff8460565992d8207acc721dc3a592c50e29870ad11a7e5529f85d4de8140b5cf05aa2592f40192092ab0ffbc2d0321d0defeb7b786d4db8c35b98542c87ebea8b21c14a72ad26f4bc385668d7cda1bb5ffa6ec7f88b56084020120000021a0920c2000280419493061220bf3605c920f542700e7079114a9c369002062c400d9ad2cb4560c4db10ae542901b288195e51af2560001434831040a00ab12a0051800a5c760421b1b23150440113c0a8c5219de434154c1124e1404810d0e069427dc5f5e9d33699b40145d56177c48211004a1045e8554283a04026406cd2a11a558c004c28b5e03038025559923e331f8d497e8de31e29ebaca4d797aee739cc502faa3f846c2663),(672,[0xca9b785643210],120,0x7dc07a4617907d312aa048586fcd59ae040b28b230081404020408ba465450b0d053484012e3726d0a1741b008e7bd4b627df025154b3d1bd71e44b9e550c3efbf7520e35f22fab52bb88d82118b1e0041184223044a8006004524ea34e0d33226a598d9a127708da235600021ab060614cc32357130858200de022518065288008b4f062b98934e21d91860c98d655854202980666cafe81669831fbd7fb1c7d4c5f5f89fe092540007f0b8050337b08384e00207fc2aec446ed1b1f99c6f922b8dd0b06e673a691c27aabee20828a347e42e8455924a2b7c28a059857ef54c4c203de2200e6fa5cd9c7ef4750319028f1f714556056d57af69136b059e8820010800000001440204400408400a8b2a52247888141015fb10c32322615e7e330807000aa3a1491a2a2036214790909de7990a83fcb33bea221040aa4460c020730218010001001110945502192d80803d0344d6a0d0a8822804220212df8c81e054a0a2986426209f7b28785c7fb61f591b77d00918ce0c2129a811c02500208001c16c059e90941253cc3052381310e81490a8005848c1e6844c9cc2447b71da939270e58c66474e8832c9736df01d6ff3cd),(656,[0xca9b784365210],121,0x133a337c5d9250a133fcf1123323c4799144f5a428b7984a05e80389019c23041d012cc284320a7003ce087901a1bf02dc2be309faaf6bf2f2146a76fb8f65d893c12296efe9d7885b863bd200098800014480801101a81150008063690826485521190068289252b396e7909de45a06449db9b08170a0ea939694104a222bc19123515491c1959010b0458060880c00264555011f1425d5f8350eb92ada4b3c8574295b373813b142483de6ee8394851e3b861ac6441b1d18a12ef88ee43df0c229b89350d1d50b654603750d6fa7194f0946421c0391feb268b4ee1c081acd5db9b5e011aa2fb015a212a376288918aede7cd8d5ca1f8fe41361d767ccbd5fe350810001100243004007004800000024bb3aa57714de15092071d19d04a7a184ac098bfa20322058264d6230406663421a19fe340855910fc0bcc47d93002104082000e010600c06001240040d80687241208a928330c851640e7c26319a54e468068aa3101e55414b8494008119b254778d2517b690eef8e0d050492104401482000c47086301821204592a3c89d42e4ef0dc43ca3c0893e8eaf19836849e32622524531caec72ae054b7d51839dee0ed495101e611),(644,[0xcb9a658743120,0xca9b347865210,0xca9b347856210,0xcb9a658743102],135,0x4b1016b4f801b4cf56229c9571e72cbfd0041801001108600d42090f0d000dad4f9d8181f0a6444b30851901a0e4a5a021604000d70a10177ed4ac4f1664127666f20ddd1ff818ebc8b470dd8c6ef823b662a4ab602010004112002129052003c11014d822cb0a487624d24a3d00700d78041c040098585505487a875f6248481ed00107000800549708101030009832e61064021101250802c028df8901b8451a10de2338c81d3586415c1833ec60eec6475122f98bfeeca17a08ca0c08d2198d48206ec2beec7684ca248632082bd1dc45410d00422a060a464537819b0ca4a99a6b4f9e6146260a4ccfc6d55c275eb95cc8eeb5854e32554a03a73904b84c4528f6e006c585c2b80c3e296ad92f4eda669137ceaf13b74cce4efafcceec0002004a0010d00001000800220100b00154faef42ba06475874858156ba3d829ded30015a55dfa404dcb0c0469c07635108b96d2554851d013f1773d2851022a47056d85004d0001c82006d0b884570240002144759f61c8c80615400c82f0518a040c9c318ac08345005d62c4000dec00200c0b380b0f44781d2e7d41b3a77b3db5be43d08021d0004890c01399343261790966a894b7ac19566a5a0c0041920815058120288290ae4412a8a0f0089272250848fb6da701d14261c822f59acf8a0d898056152a91b204)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b59 : ∀ P ∈ p59.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p59 (by decide +kernel)

def p60 : List Part := kids [4480,4192,4120,2368,1284] [(642,[0xcb9a658743210,0xca9b347865120,0xca9b347856120,0xcb9a658743012],134,0x1c6ac3d6ba024e62077e93552fcbdff9cecd00022280a397201a458c8c5035599bc44a602615f401a21c948085c0372201100994a662249589b8e3897fbab5e346009b54e87c25e3514282e84330f7a7ebeb761e09042c8080494813830080250482212002902109a4609251a081f5e6690c2661143941980136710066858e162caba2d48c024e07ac262e020115700ae45008501c85b007c00c224685ca0810d0403b409b09c82e1e683b139c521ecdda2ec9a00eb8468ab55763332d6791deaa800acc2525cb0b8721b43bb682a33c9c6a93145c486d12fcd55a8d0d408c03ee0851487aad074bfa048bff299214c2572548737a90d32abb9ec13ff75757b1a200a7805381202dfc94fbc5777a1b55dfc4c20e03950908e83d71ca03001000000000510008100a040000081603a0171dc85e5e23b7c29c50e452eb85a1a0fe8416189058c106406f5131423330856489080a6a4cc3017d18292c8ddee19214022008c800800152100821808228020753e416485bc4e83292324d49a1a441d3c0af581e6141937d089809080472940a59007de3c8268eff099f1412a212fad5291db024207088160b093a1e4220208000487a7b073c0d4e8611411584c1133c8238d614080495287654ed406e165a6143ffa96304f8f1690f320c7094256ad68a5bc064418c),(580,[0xcb9a658743210],125,0xe3bfe774ceffe519a23fed9a11f646483621b010f1c18be003a32d8601902a1c049267087161007662e0010b031881a64ce3c1f949654bdcc598e0377637c59a2899f0e15f1b63e16f9a77b12e6b051044060414800132400a010d14507c17015d8f441be1724dd58b258744601c03c0c8343a4c4801049061089a88000238408cb4181584d6404caa283505592619f988561e4318093092ae1447104c808e89643084166ebcbd5be38f45bddeb67d078d41597374b20c90b24580a0dadd7ed6a03af9620d38767e2fd451380030b6126f29b7e90058d29f235df510be994e4d1c44a1783b2e568c1f600b14c8554fa87db3610a81c76a68a35732200e33a95ab9748bd0efa212aa2ab02800005008260042084402800040006eb1156c113242a56c8980030440cfa38156614930c4730039249b117f0149a20cf5ea5e2c911a3a8126701e9e49970140061000009272c2408086d00a0003a14c0505f8630848a9e08081288de0840b10481063526048034f14009c0e0f8acb01a84ea619f776a91b6364ce48f00040d384243086443c844c52e6031071dd416190c84b04dc09c58068c48016b420ddd697fe084b401d482e2949381c519901d9c10d6dc578308e48210074),(578,[0xcb9a658743120],124,0x6eaad9b4679e55a556b5a2549b6487dbc8653cd62e691e55008732718294104369083288102810a4b50cc08514bc63738b976a4e56493c68d0872dccd8558efb851e19838ca5a3528d91ceeaa99081020225404800086002218088e010502bdc1d000a48337847d140d77104d43ead2850020689e11828c83e771220344a0584011b259a5082119208994200934e8019a40c041277c026552020c48d8de41cb8ea4ffe6bee1377ceb3e7e45c31aa0232456030b8eeddb22c47601a68488570bacb88cff6626198100cca097531c094cb8d9a0411d06b5b7c3794b08afb2aad9b646ff018fa0fc8b4141d34149717e20c34c493a565ed50f8adc69746b94c05f78d42343680458394190200000800000000001c80000000042b52ad4e7e05b5f03db2061281e0a086d981d6d50789d26177014276338a8a485c861b16941e2e5f942197436925000812221226080082400000214340a7ec4adc5e419426c75b82368ca843d219504404e488f42128b20a68d6083f366e873d1e2c9843af849b9f1c72fd52a0a00a800a016a0e14a06002384002d4710016314380121a8179a41c6aa311f278f163446047f79b952364668d8ef00448aae7fcab878407e0ecb4c18ec),(560,[0xca9b435687210],126,0x2c926340bebf891df6407fa800d2473e49b42026ac29de46a90b090341c87502112c6904484800c512d28b92c8ca214703d803843927642ee5001b06d157986916abac45eff3490b58b100126fad401010622240010000217004041408050fb81e07249a1881ce401204658bdac00244d05d19b08d81b0e07c898c916f0093b00003808004072289660001606c39b01b69d1396b2bc1458820d9f84e4f3ccd9fee79e5c145277f0e688d238d868b5f3858970b4ee61e89a27526728d637884ed194a82c94f80404222be95047202cc2bb218a3499cbd270ed90c24e4123c008f0f0a8f2796c27ca9ff258366acaa821e7850c022769005489605b347111ad0563049106bfb84eafe40a1f2a02c19000000000080400503000080801a47989adef3e9312066a830d058a5aa88162191da0419656a1205c1a970f13fb47103dc2945759e6ba60c3bd8d18a806500000012640820129988040002809a63dc593e14098f71a58896c0a5f4b8f0a3a2a8e408811c0480413123401343ae83a5d345b226586285a5a3fbcb85f938900625d8c0010b404340a00800780311a42368047858c2eab21905ce220ccf1f230d1b4f3808191ae3818545f3f9905bf221128a83601dff591902e7504),(548,[],135,0x38f17ef87f6f8351389dedc820cff8362e08400859610c1b0ca14dc2e0b0ea51540a883c2a0418a700c6b520400c8421011163fe1afa1ea8e027037a8d89e52420bd2f664d9c37e61b47b6feb20ab4abee7a0ff6d182482882c0401a001481471140043332d44b2baad2742241f4165d00c57a4101925040900190f0000095892221ba780831000301011032042068400a413501269a9e0099a0895b8a108e0361810191ed22c8020ba28ed083eb7533bbaa1bd505b2094bd50eb04f74151e043805222214cd1248168e584213f7d748e8261d9eb1fd25f0bdf4075a438836132fccae03128c25dca216a1829d3b428a020a6eec24f4d1713e24951a3f44f30e135c0591249661890a40fa4d43d8b3d61678cb373402996e20e1b6e9e6041f01100002000004c080400018008000140031130d32eeb2304e4c5cec81c8233244f1022f8bc063ae40f98482ce8a2c627e20f0c27b44eb8a578961b150322e22c41f55f0040d82109c02621228000021180280003855a4e11886c2208a87ae8c90455aaa08930c804010894605134158223210d15a800236d92ddb50c7a1b2efed787f0d32bc0e010881e88104000a24043a28e904700861e448f40230867e60862401802ca209a915a295ba116ad6b669dc68959e4805bfa2697f48d10ce506708e50be30f8cf1c858a5),(546,[],130,0x18689fc48514a8ceb8395c3c7e966cb55c03f087130b01406044c2414800120000a201d80a3d0baca7c6094b8c51b344205b664969b7930475b703208aefeaa84ee46dc156b8512d69a99a298c6c17e1fd10000000803a10074110a9a1f04840813074c86a1e912afa2f129504004420023341f7cd0358041908640064c000389088b1850e1a6e322e420c100668041cda0cc10084710031742a54682c65ccd849444a5a11a1eaa31abd3a2aaa9c212b0503ba00ba44bcf02a6d16852070c4e03405c11fa6a2404bfa0628ef556ac656174ab31c36545f74f060089125154e5ac80cc1aefeaf9183b33b955b0d5f3d71e0e3f008e9304170344be0e7f55f47b3c80237024f6b67b3d704bb1fbe35efaa669fd5ba4480808001880000900300028000002102c21c19ad01a90148be3905415342e78d11a33596a306a8f4df437397dcf044c061558851605bd004ad50b474121a1570306630002101802181000c8006001000432450ff060a931795003489f42c715a2ce8186d5d6e040c0708ca12c51588d44024c717cc878e883e87c13ee3580429a25b5901268ad10005160684082484154cb021bb161d0a136eb246144c749628a8902ae0e1b712c98a4cac0010e09675a92067db62161ad535cc33f15e4805e62dd43),(532,[],132,0x8780f31ba551d8a94e7cbf31c579963fb2b2031d8cc4c9946a00a1229e66502405844d0220012046010a14a9401912d915aa5c5cfa2ac582d70c2915ea4b184f7241408be0b2e46d97dfc36c5c391da7f83d032c4011d081032022000130a468000212042a7ee26028816919ce8cb0287c6b580c9219c0277ca007d1666c8610914388018028e328d4801c40721030202856240045d9608d628672298008785521380d35d35aba328090259582d90ad5c16bb6d04ff4a21298ae088bad03aa895b3b1a07a3893e55da0c4efcc516d595c97146d19d892b428c51107301f61224d7a483e0d2760c01500eee7e87cf40a81a01b686aa935514cb906b12a7f2edcc3fd62057bfd989ab6d0bbca973733a611f3ce284eb230e5cf000410000000080008020220800120008de404616c1ee66e7f159495f013c4c117a91b25444420e4646359d5511e12403827638cf1f3b3ae696166d10587d84c7867052008c3027340014042448281500000872513208518c9986a38808745a2d8e682c2143628c58c9b1c35118a49402f820d10ec320ad3d3263c3d160e1e37a156edff3229000162909104109c090403644b718c1540772010e08b32b4296a9001ba40879acab5d2103d292aa702306808d98c3c925b54d61b187fc8d1c510ffe1022e6413),(530,[0xcba9876534210],125,0x10ab501e6201c53a38af215b682592d5901f166b20530c80134f1040125408020b0400825567124f600179c8201f821e9e1b2a2478e3dff867f07bd9eb93ccce045c3fc873dbedf1ae07a2b4442cf6a824270b00029001e04429960a884408a244038554e240508c06234f2904901176b010231242d5824a2510290c4c2448107843012022003422002d2800a09d272001e314a06f7a4ecebe94a02261b706dd76efa407535ffd7481a16b923eb34ec521237c41809507cc071e90430a770c4460a429bb261c4990ee411bf59d0651660cd6ad1b84a19208840d426abad620704cacf66038198aa01bbd8b2d21240a050cfe9a00cc0baefcc4df7b83849c9dfa41235ab0fb753ffc3f1b00041100000000200800000600014844ec1012c38e978600b31815421e212016de112d206e0a626caf1dda7754896f7185ccadbf74ad36ad8522e102b96e20020080308000c201404d040c04888248c229dc08f71045b0c084028d1a800b953f03c215f3c7090de038407809043bf1a59d21275d11fb36ac6f4e37f2aa818482090288a3008baa0c00e612e012b2938d16c0188551a20499f88800e1662dd9c257245f275209a79c666c0fe0d6a3a9edee25138d831a6774ce95bb3),(518,[],108,0x2e56c8edfa0d81a0f3fb5146f43a484848a44584060040810890a1107072758aa60d8079d3a942c4e6fd01552fa1d57a7e74b37363996829fc5dffb87f8bd1592585bb2e80000c2240808820400060021313c91d0c0a96f07d924488ec90c00a9bf111ad336740a1398a38e88900a24c80808054b000104210a70d741035b23108342a2e310e719ee7bf2e44b1bb44f7287b1861a041e95c2128a1266254865bc6e56634963ee150d039c9d70843022e8a8685137d849c73a20939238a42f437527db62d9869bfe4ccc5cdee686604062a1f152b081e8625c328806831f32976bfb129f43c40088040010000208000c00000001a00e3a2014d19b485913c934f9a02018428c755052642291858e1ce21d0c4828695858880de52056011410651225c0000080001a200aeaa2f08e8981c09970a47c1cd9d4c86b1a810837ec70084c6191e49561c8912eaf5bd174f6cdfb3b0100310a210d09cc120494888925c9eca041c42d01101c9637510db0ea464e3cb0aebb5daf6dcea1d977783b5d2a5a22742315806403)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b60 : ∀ P ∈ p60.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p60 (by decide +kernel)

def p61 : List Part := kids [4480,4192,4120,2368,1284] [(515,[],104,0xb26243b3bb0601df58b7b3b471c01072401cc0708100604a20050d2d0c9741168c5c7c1f90d42adcc38348ff45aa800e0625c3b094d402febd97ee954712a7f6b2282841b101104444441012f1821652060a5ca6390b29a3c10460c7461844e84703b82369c9061c1402060802c201000020a0518468dca817b915fcd568dd5b0629fbd92e3a0c777413f25bfbd0dc8fce276421c8a41abd30e7f1520450d83dd01f9bd5c3848047c2db1769dadef0520270ce2994b8629da886a4c6f655e64d7e8d4d5d0104230fb2d9a00828a707af1045c4bc3c9fe0879bd3c54e950000000a00000000000800808149a95c41cc79f3a1a3c622665a57fbf6313573ceefcbd1d1466656087db1ffc95736c276987454c024030406810050160904900811899c43c12c358ba844a002441b19d461e9328c2fe8a05b65326ece9d772128db23c592a70c0b54ab028b120c8414142144820982146820e4317be268c41908707518e0110df829b3a05f01391b80358f16a9e259eb7f38be7c86),(304,[],84,0x4cf31db0f30233a4857871227922411ab089497b3405880001a000d469084c9c72ecdb86dd006fd700c95c872dd14f5491a78cad80ed1000a104008402000961262c60ca8846aa4ad96800c7ba0ae2c61ad006608d4444e3100a84600b4583280891802507016f4285bcbfaa4d580b64d2cb695c639f59eb0ca593281b30d1d352a2bbec68a70605238862a180e3533148aa8a66a0cfb759f7505551f2592176d1b054dd379622cb1829dc6dc9dfdaad1844a0100011000000000004088e1cd66c7dd64d520080024d026c70a0e2a84053701ed43cc1f3e6b441d305044800300a821b612182a2bb1f144b46560164400003a28c0f0118e008d24d11331de37961eb97da46a3700440014c626030003003629329082159ecbd8c680b15fdd46114d69c97e0855aa1ad5965334caf45fe2),(290,[],71,0x1e5a1b49c5973d71d507814211d61001c481700422880217a414d39f5294972272b45bc1b2a6aaac7bcc49ff9142020100004004103973eb3d1b134eb59620f521516a08688baa1200b80004c520d203ca7088323675845180d516e0cb7ba4eeb3ada3109728114149232677b2498c8afaefb49a23a2a7399878f8b386250140a0a67d725d5a7d83a0a27ef26cef39d08f3c8b8843cd7040802441005800008102baa44cb04a48005c69c022035c951e49dc58224525e92a2042134000328028a884f7100cb200a980a8f001325c1021d0490080005bb387ef027bce04bfc8031018020090a1422111cec203324e1429483e29255e448de4e1d2c4de03aa985c454),(274,[],78,0x2c0eba5aea407cfb2d32a78aa751e10aa480037060556228420040835234bc3922a306609da6c4252529b07af1dd36bc9900042828488080c6044311c208064d7988a540dda6bc05181691c200814e1409090020d433e004c50fdacbef602410162fa9dbfe3a83d5411a20a1c251749da1832689867cf1032748c6c3325d272f2b8a42090408254e73092be23727012d896c7edc58d260ae1618e3991704442977aea3c9c3e500908000820000080002d9290355e0a7014c352622c71071555f0f232ecd198f8e586923edc9e7081a28502902850502010d9242a5416500a0e6f412156281431120234830d5771941738c5149a80784c001944d00140400a1c458b82601552e284ace52ae92df0b55030e8a44607d1446d929a41d),(259,[],65,0x114a81cbb1022632220aa022308aa713865889cc0498a4600b56cadd3046b43ab79e8a5c7c1cbca2a0a010e520851480192b50092f90059c51460b46259892def0b9244201040004000169deff01fb0cf8d0d662841924b34296b0a689ad7c2d1b008f001f0c41f0723af05e98d5a801031231ee54521bcd27a403614100c40a6d20151cd12ff1003e06e0201004000000000164b46811256539be65a8a2cc7adbae93e810a2641b09c83e5a64000220000000508d8ae089d6bd956840cf72371cabecf1fdc27cfdc8877d8038000084040200c7e2e0669cf008ec81e9aa98c74ed9dad700669c4978751b07),(208,[],39,0x5c3000144940e8c9ca13680a406acae008a59a449388ee16e200c19208485e00c98665b431a458b210789404089e081123d147bd006203823c5307a2fb829e323379ac6352b664214606400d98c33c1425010f2312480901909241015601920619c2c66195049802000280295b7cf2b88d5609217a41bf2911f3a30380900e20c0eecc606e360b630164c2321fa),(196,[],33,0xcab8b6233141aa13064f082002babfb1385ebd07f4206884254388916496458cc14769c34c4c4a0e1014d5626b14c92722910a49d90ba54912672fcd10e1fa4c4e907303ca590040708064014329c42a419d32f42084c0c80003098364f6224554a92d5a14135ad108a15002790e046387a819465201134),(194,[],33,0x75c125c8c091023611b12a60e9fd00294d89c51ed20b32602208204328711221900013c2c4ab40108c2f82dc8b44d9443644f5cec0c8c13ae89b489734d800be109bf0444b1d2000203022430a232279c69271eca24181001012371a32a42412e3301154d1182b626010800e4ac1a264d47ef91d81202d5),(176,[],23,0x31af2c7806200170256645fd48923000009cdac0ef489c784a2b0f02a19bbc8491c29742082ca08003a4899a08ad4f11da020000a3ae1551acf4033a8151080951c9480257190cfa00013a80848161474fb8206),(164,[],20,0xb07060a250655a7c3aa7bade7021844001aa9e7b8330050c48c67ef8704020757396313d6357ebfdb2afc000006b533065abb9401c00081c28433be4b5cfe09034049c821a4cec0d8),(162,[],20,0xc65e8516312e0c8935b0680da80204021103983b001849ea5b8cdcd2184a961609d693452689d42c9cab380001639de2ad143ef681427863c8520c013740000824833da2bcfebb600),(148,[],13,0x18798950957c96d3305c6018a8500028d7c3063204d7f346debf5abf00072190121cd20a280a2d674a29e4a0b729e00),(146,[0xcba9876534210],12,0x2430c8c265646e90205069891c0630001e432e04b906388ac6a0006306dbfaf02229d24c899011d2e33542a),(134,[],5,0x71713b5103f0011316eea26c53261130e3ac),(131,[],4,0xc420b619c3c1b29061aa20a87b469),o 84,o 82,o 70,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,2368,1184] [(532,[],121,0xaf63fef28d3dd9646f3793c65b47695305d046400450c850006ee33a0241523c00885104448846a9c08062f2957b8d0713a1bb276506d46ff5b47a0c172e26db92489e63066278f1f28f1e161010240c034800a21900040080502095a38c11cc02ae025236e9212e544a0202c6289f28145649905ad3d049444c60000cc894000170400c1284668381c27c318ab41d25401d8940a9c4b8054337e131a57b036f1394e381ddb2601b41b8cfb00f6882e232137d56e50bee18d16dc070f89306c2a96168a89b793217810ba787dd37168a4e204e1b9ca66fe0a639152bceca77ae93f5a1baade27f776e545a217a1e102666b9d1305881290fce4b9af3f93e2bb46c00000040120000000040000c00100070ae35c48635a6cf9a8732110963ab7e998146c25b03708427c50449b98bb5311ee6d53a7ba360e6127225e07a11018900000410c4010000014ad400854f034c7b311408bb33f7d752059fb3310d0a019a310a32a184d5a942190818e2940670a3b2cdf06881054867c31f29201c100480004e30828000602020626861140ca6ce08c100a8b6094842a2a628109009ff2c95608a12282c7230002cd725a8e988152c827a13710),(518,[],103,0x2e12bf81a7ed803ff4bd9b9b9f01d010360800203124a1b906974c409c1149b5af1d06388d32d1932220d295fbd709e88d42ea16bf4045c316501d8e4b53183b609401200009600a04064888855855b90a34651ecb02530a62d17d022209260237044542d814c2d00404d3063708133808c2b854034726099301070181a6408c50c7432d2ff895b52e32c7ed5320aa2b4fa1091183273202a0189a9126470e13c2c52288c1dfef6cc862100159a8837952454999328437dce18a7953cde78deaafcaf129f2b972a5d3f56e02d5c9916dbdc468c4bd8060ef365f1b1080402812002a2c00010004008cce02a811bd81a4c45530f7fa8c30ac4886f146060e190aa327382d80130c708c918ba4e41e0880400614228a40018402000228964b524398211d3831f3785290ea81a12125141668ac30a6f248b2a462f5106b447af0846d52024a00372c5120c6002ac82054da2ba780260592518520411a537f9e1e2e7df7f54f3ee6baad346c2b492614128d8ddaa89cd19),(304,[],84,0x4594f0274a1fe09e2c54230c9b00ccc3caa40b3ad1061003232281051140004bfb2ba0e35d9377b5ed759a5898cd23dcdda25ab490800100208a01850e4610d6036a1de745e1041000b16350cad461003a21b8670b0a0f3611068656871225445b08988d0690820a89a0ea9b1ad2b7274469361d2a47170822d208938fab0f2101272d58526d70a4a29ce7a881c723786471945b44447450e9c8e0201beb251b96749cfd175f306ff5bd32f30e0a49eed03e80080100104000312000003f330880537c04287d4356606a530c077b08da2f4b2229e1e211978ca0ef59dc80006400400003608005107c9883d2908609d799035db6003080878c941652e9e45cc4d24046f3466102548a80c92084d007104090a743a12803b0170a0201fa9e38a2b363f045f0713a05445698028043a481d),(292,[0xcab9785643210],62,0x3abd12a95d4ec6772e34a6300093949307086413bcb1a835ebadaf404ee02fd571ce88481565d500a29280806a9107a435303090542285b480c4f78110421020e91048300ba61d604a1689301062282dc0b4bc9db9fa38ec0762942e400c1d4a4e2608c2a910e333092175248ffbc9597855e4f44e64b995f39b79169d7ff3bf90e8c93b0200200010008001e2444b3f140405450cbd0b024f764d082d431c538f9f1d480c0420080000a287436f7f5e004d310639a98f0e12c47c162fca351c0305000b21c40678db81239330cac20800f01a9e3ba2991402a554269e26e0c423),(276,[0xcab9785643210],40,0x1aad2e420a00803ac4497f50c139a0d0d8435162e62a2b4ddc010242484232452830b560a1052329a09bad020057245291ab392bdad222ed33b4a1cda0cd7847125ddcc842427b7c55936f9a1eea18c7317087866e05808200211a331d2092786a48bcce2a2a715f04800028800026f5d758e025700718a88ccd68237a0011222d6234e401009cc096d05fa42d25e5a047),(262,[0xcab9785643210,0xcba9658743210,0xcab9567843210],0,0x0),o 22,o 7] ++ (
  kids [4480,4192,4120,2368,1168] [(552,[0xca9b435678210],119,0x77eed9da1f2c106ea7ede05b0a57cfa09b83008a10011840c85166a20d0e2c8031eaa04f49832c27192203616249255ffb2e709a970aca64e69bca7417102d21406ad960fb14e59f634530420101038090090101a2c1ea62fa0c4b6c64b0600d81c92c801c0a2a0950a1d320402cadd383a17040402415360850848a6874e4101c9a0a8f19a413ee02d4c9071014d5048800a1c4318f5a8c362f03e7c12f70146053c3892a09a1eb8cb6940a701829c0f61021a1cd0951894bd5c79b00c556395270ed710519a8053ec6ca4b6df620a661e85b8462c10826f5a1cd68e53a58a1a1473f6db03dc9cad3f5bd49f510e75847bcdb939fb3282663c6d590ec0102801000201105040011000000805c98aedd5c8bc444a4861133b0ccd8e2f004b8080b8309a4668287c52d53b3408d54d450075059ab2453c833d0a8c230410008081000c10440485004a828035d3c8e279c480926326c501c140118411456cd344822a2681c00fdb9cb6ad6509d81fd43413776a17522452e0802b140220060010b28c2160051210a32102e125830ed49885811ad90017f2854aa59098b1408c15fdae54850ab4a333a8f28c5d508ac0e0),(548,[0xc9ba564387120],119,0x61efa2d8c97a0f3da50293c507ff4f3684801440050ca1a80fd0342aa57b901476161c31e2348c400e1482a10313c014ec8bdce2d1fc06802ce29abb32c32562215c49e8a334514ac375da18200014032044009112001042616b0a960a02088254ae0ddbe14211210402490d0f331a4da90017d73ae4204230176814908a2880b80560880404788d41268696c32e7e0d9126891183dad7274f0b72213256f9653242508aa88cb75869f38c498b6cf7c5a6b20593e593426011ac79cc3eaa04bac8f44c3112765915e00df0c4a2c486734d3a39f73e198efc5cadac9e84ec26eb5a6986c97d12badbcb53b6c0f88014c13175303f575865afe71aba78bf004800108008002414000020008001570447581c464011d4138f8a0a2d177054b3304558e46b2040e32b11d8b2c1302020d52d989c4f0c0413a33b62050c10206a00280200088312291880e46303a102b982515628a181a046718b018e74148c13a072cc8015521114f1bfadad50e500ac87f1ae9520430400181014c80201a1449004072e29e3e0c115126cc328b9068802d081842b6b859edd2aaea2114419a2fda82cfd08eea8188fabe0492adbd484ae3)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b61 : ∀ P ∈ p61.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p61 (by decide +kernel)

def p62 : List Part := kids [4480,4192,4120,2368,1168] [(518,[],99,0x18f58852c243f70337b94e5519ca000a44821c240e058190f4c20976a16d146008324300e074eb0cb8da120a825a4c178da05b3fe6474fa674823a4c8dae00082110230822050094800233784b19311678ae4b0506db093f167818239c20a2282801e002544054820626041aa607b4439066b56222201854220909152c9aa4c35a65435d0f2196adf886c0b447a698a17961da4190e70e60e572607957c22c1d4ba3f6f061a06780f60a5010800b8882293824cd65d2783a2c373e615f09a24a99f1f35ec7175aa657481565b35c1af81eaeb0909400400089002090080001c1e84363ab8a149029c0fc16800424209d94d80f1d83847e3c20848150f88941661648a3f0800c0018008424101500000a86043e909f2c1358f55181cca088852e820de12202015294047f1c6d7dceefaf6826e9687d760634904172016402902180213f2844a6d1b30143889b020017771d87ea4542b4bbe578d97160d4b74e006cad30b5d15793),(304,[],84,0xcbedfa104485871143ea800e19122184f13809c8c2491e26c94520004f03121170d3593bb9afefe3a768563c62c3b4dcdc391991280109220014840010701320062458e8951e7c2078c16c125d15420936890b2010f10091a18b08a008100400cbe664060b10ba44fdf183620e88d62192799e5b52ef002dcd6d49621a9443d21f3a270b9e24511d770bc8a60e96800c9ca06088c9e82647cc459fe539bec394b05de3da0aa956bb60c483c538bb8d08a360702400000020000200004058a150d14c85e558aed990da781ff95ff349033c95f9946de0a0013f164db8a2c14400400e8011040400036023a9ca02a281ad85a41e0b7480901724e84b2272d04d4ef5484817eca5b45c08f067a31008411a248a291070840c224162003df00fc42baf107c966a70386853b441049468f9595),(296,[0xcab9784365210],68,0x56af113e879d36a3fa00104340106c23134c32f202eac13c8208efe1a37e200bf6e03bf1ed79523378b4500420040210000000a1a8861adc51be6085a241839082072cc7014422281eb04894a98abd092414812234e4e177a99edd2ec2543861112064c0de38090109ca9db0d09e1b07dd608a9b2882064749b4a3b9a4a1331a5948f83a61e5377d64897f186e213bf7e008610808000900023900cf3161ef4d8e93a48490d0a0d461d4eb498449288d0764518480800008401c00663767722242be130a525562c9418a008ce47dd7c7dcf8350acc80000894002880600574994402092491c6cd38a58d94b004ed8305c776ae5995599),(292,[0xcab9784365210],59,0x635c112e14eeb1a0cdc0622a2e0909c403d2b8a8169cdd3f3cb970b37e0be39ead61e877514081000c65001d57a5440a504284006d40de4043a1888e046550a30d410a246345c214568b8da94457fbf7d1b520605ec3a6980195c3cc0e9f102c8170c876c8793af84a060f9d5c4e5e2a2757e2c86e1872e72219a85291d102000000000000472fd2597ddb14f3f442d99a6a16240c25e0ca110ff400c000888300449984bec2638c360304a1f4cd418040b9d28b4e49ac4a38b61028000694b2893902cb1f20608e1811840c88ca9da0892fc336d68e),(276,[0xcab9784365210],43,0x28c811390a40472e016a15941a0cc2a115424952e5c4ac13936d310a4aa361698ca4280290920604127202008201bc0395e3aac0558be8b67ef1d5ad0f93aa82c0d5fb32a3ed41c1083301ba978a183485800654f31ea19a8f026e08080180801a3c494e0a6558549009e29b982829936000090312037382d3843391ac0b82011163ece4d890a00d4742c8a12c020206ea0f4f561e3b899f0d4c080),(268,[0xcab9784365210],23,0x48c513d0928042480d1005b4f699a00140568c1e34086202849a6aa081006c038825a10ef69c15408f0290303029f288f6140140d680092162945ae5e814f00b82120cac3ad2b77e228501a8c4e9c4d958dbdd9),(262,[0xcab9784365210],12,0xd2e100eb50794772080609603c24310dbac1420f32853209dd100033ab221c4104a9aa60b03114ca3e83f59),o 84,o 76,o 70,o 44,o 38,o 7] ++ (
  kids [4480,4192,4120,2368,1156] [(1058,[0xcb9a876543210,0xcb9a658743210],148,0xe20cbed5d4a7a3f086ba4ce81344227e7170a084906e50c0c010850104136005193488209ee1a680086353eeb0ad8caac9eb880c2218a4192799b4542153a10e66d9a6fd10055f7fe8029fd39c8e9b28ee9916baaeb20d0f40e07003500c10300104020800008c0e60204523082228c726b4eb6c3d473bd5a42919b13108c268c857b2ca0c12d018c4401b11b182901a88819057094028006a8010447a3102189b81840110750a21891729064800804c01082401009366982c9526e467e64770b465e95d8d4916cedd6580bf36220ab162582c168e0f0d67019760f08401320c524a91b2ad420d9aa95478a446b5d61f149a5b0b1a3433b3db1184b8a0504a9c0f39fcb0b01b17c776f467268a9599587e3f9720541eef3287b65766c2e07cc2112a2685bea7816c4eb9c8796f973d418f59421d2d9eae1787f850000002102801080014010208080000080000eccb164eac6f283e80816d8b2373f72c65fa89da03e40d9600848162a81030455242d5909f0f6acd52d07b846a728ec1441a7d4df752ade0404000280158710008000850002090a03a2c63a3a17d2c2200e6a34d6f129b30b6413810321c8c8905248304b482491229a10d0610c001c2402a2314986b61cdc9648b4ff7c691fb74712004821941900044a12a901800222a804540a99e378a40c012c8804410da31c45d5019a0d09216d6ad99499719306802c4ccc4714091118f12274804c78986c1241b3e7de0582cef02c),(1042,[0xcb9a876543210,0xcb9a658743210,0xbac9241086375],153,0x1710e4733575a6060bc472179756f2eab8dc38828c30700c160c04c54303084d04149c3c0c8c24904103d064e914981a7272c87801106080086b5e0f240781b1d3821249408e890812c8ac36412e8ba2c81f0d4256f11d79c01eeb62952f16bf84a01100206006c004100000032204104030242d2f513123cc681375c29683024448578627ed004270212342da0544f184ed8d346269e4b214d15158428e460ba051ca3203501612e20b2480444011481804f223c200e2e210e080068a4cb951ab3cd542c6840ab5cdc657f9d78b095f6534ca04ca022320be75a21e2b0fb4e500910c4d2f00b9028f0b95b1860857bbf191c55847686f400d9fa59d2523740c5508761a1198cdd596c0fb63b8680b65911fd9251792c913fe6dc283a0b52045bb168327a30b781284742089bdda58b5783222d34d0ec3bd9c852b7e183bf56648e036225ab810008000600050680100a240c0c0010020042233180840861ed2028a0e84599b982d1d298c881062d8a9a2812a4435a0850c47c1a198c1acd09cee81f1202744d06d99c8b560814d9af16b196001000802004014280001008220020100031245d62299cc5005c488416d66188d54a1118434030c3338941006b8d079c322c862d30f3a242b123ba16b426f5ee83f65d9eb8346bcfba2967ba0c41804422108040a2493a5450162485030040684a0959e463b8cf288120d0d6d0e5b018701b2037b784178db2d4ece58220483723af35a475abf14ca34d8c6b2268a558dcef0c3e6c6132d17)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b62 : ∀ P ∈ p62.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p62 (by decide +kernel)

def p63 : List Part := kids [4480,4192,4120,2368,1156] [(1027,[0xcb9a876543210,0xcb9a658743210],128,0x79648c536dcf7593bb83c4fa7d7b6c290490e40110ae81940812504200164141826419f2c2405a0af5c9abad77c120866c3070d96133ef66ada299b13921b62d6de49b16b80d397dbddd2e51adbf5cf2c514100020400801100088281000010000802ac3c6bfa4b6cbc643928c887a2c12eaac8f0827f2e6803f455140165ed030184956e58025631d200064800539048f21b0291838c80842133d801b5a422a80e0795d626c5815114e3fb150338b967195a0325cd7f033268c28ffe0d2b0007348599b062505e88523c82c5b043a660ef04d01633a0cc1fb3395c01049400e060e9b70c3d660c254192561fd4223b102ed791b796afe196ba25283513c5c0220c0a152d085f2360e84ccf8ca4bef3f08004100000000001000801020600000d05a862b22384adaa032452a5a936df6f62c3a488195bc2bc53044ec9c9436e3c6b2be3b78aa5ff028876b085b8bf56d1000000444600000080018840004806c22621c68988d174f131e67424e99069362b1eee3911de17c27f36620fcb37393851726feba52f7053325a25a0f481606941c012206000860200050801824203448e0ae11593cd7961930052605088a029bc24ac3c97140098b0e895fac5243aa4255ac68eba6f5fa316f6fa9b39b74d5),(642,[0xcb9a876543120],116,0xa62a753c730ca5579c4365b642733302b4184a8040a1a52028d331260349c42e2a074104c080fd20800d9d0f9abc119425ad17ec4cb4500a0605b47596e21bf3121054228c77fa61e010018a041200b400834c11830400dcffc6548482200fc50206e38603b2810425922d6800cd18b08a78824b406a0c4328900caf092004c88a1b08780228c844e115036d1f811500480b0d31d87b2f0a3d8415a94c1a29d24f2143a884c44a2ce2108259550283dda70e853683a3b83077ea2e482612ea0e00e60c15d10c1fc594a3b1dc360408816681b2254042ae234d364e370d44bc84214105ecf3f566047048097d2299ad448f7b5b089771828000800410000800825006000400138e95c938131c58121af61368a0b5320c59f84cfd90a011a94819815cd4e59010a8f01c29440233191a0d930824002008010600500008c2200649311184bb3e47925254cb23c1dd0822d82d52369650938b9b6009dbc1849960ef8aee4d78f0a50b4ba02bc81101001230420a00400010a400041ca9ee26542b514ee9ef3cb12e642df25b863c992ec3c964078cb6b1d9529925d0063fd6da0bfea035a64b1),(548,[0xcb9a658743210],107,0x360b98ef6cb0e3bfcd94275d262904061940315ca42041201ca6cacb1d148430842a591413c401248245ea57b96fe0f4e70f0a3c0eb3b393c53f8a9cc2bb6c74392e75120c0c08c130a8001600010802201a4270a04968b1b00d8dc6348101c3871853050d578490e2d1231218000424024010080a25fbb80580e2ad696597d4a6f01100808658affc7608d8887cb4fc275faf7ae8b2f78c0a17461a2e40286c7b4a91b69a9440570d5462eaa66f922ccd2549031588411223d4220fdc581e7707c2f79bb02c88ce2c68b5662f214e10233cebfe1a82e4cdb9a2efcfe848c7be3f9f137098011100151a28002d00050080a01889564004006ae21520454d3c8b0288fb00944e50482e8349021331241670706bc9a05f543191a01b228000601057240100900100c4032b321140b413614a6c54542c821082c035840026895d2410cca64d6955f78df7bf9866b01cd03288000968261819388102ad03e8ae6a7e50fb304448e387824a8d3dd538ee838303a6c196800892ba89110344c6bafb20fd73e9dc),(546,[0xcb9a658743120],101,0x171f9ae6ec9ca4960fffb7b2614181c8280140842398a00ba5bc80d13c03855bc823107322d204337652b0bc265f294f30b92781767d5c74d54d23fd10fbb7f08c30840721009304008a1a44d31a5997c0174a27ca0b26044bd420c268311d1238aa003164cd131092122880298a128e408280666b032881a4908c6881f34c15757b472dcd3d6083eee122a68e56cd0362782829ab042164ba2799e4c4fe22c08c25eab25044006c805e07b0128328b587198b130eee9c62c37c675c9fe98f763ec31311758c11941518a6b2ffb45a9f1d54f075b0296980002000001202120290000000bd7c63562d0ee82d280ff0bb1b2de4f40a907c59360a193996ca54a2035e01da49309a969870200801013250c2a0002000b868a0a497b64400e0f98681c03074405f0c004940512f00e5c16f5b19c33043f1ddf8f84a49743345582900fc84a2061884a30461842a92480bd2a6460180808a058f371baa3cc16578d6162c86e1468298ae07ee83b35d947),(532,[],119,0x4b792cee6749a3c45b7b2f4998a32f22b9810107845aa302a810280234c19a888df8e0914291ea00d92079804ed111e659a651656799728f0959a2fab8e46d08be4da9a9dbb28654c041e4a208104000212804037220006228029a611f5d868c830198013e0023ab8d75840e07a4701bebe2161e683406803200e3f8886c085470040b408d187810fe3802080529170751a006c08a0b687cf996c4f61490dd7a0a421d1210577450a317c7ac5561d71882a24c1494148d3a145b8b6c0296d9a8b0e220f5a019f330288da8a09010d2625aa5458b1280c26cf52414e02d3464128201825f373a41a1e0af113d078983c1c6ad4fe6c53246c010907e277a0000108101100102000001000200807b3ecea07092302bf7a4b80ae30208a519b0ab9887b9256999a2fa061cfecb2a5b35665602286a19240d69f122028e0920082014000a140a8002c01162a0cd8b8bba548360958a6f107112d04202109c092d3f96280145e07c87f6e360f09c4aea5b597ef65c0ef10683842c606508c40804021240b10ec0b8c6a53a102813e286f040168d03a04ac1d568e9d80114aae0042a2200bd416e14ce220bb66e8e8ac6630af),(530,[0xcba9876534210],112,0x134584aa12c67beae8183b7c7e28d1a7200958649382c8849d1031042a50563401830c01261860ce04386a0a676493ecc4d5b2d34d50b555e1eac0cc02c7e8f825a14cefd3c4000000c0ac1020200200818000006248af1350838c1ee1e6580db3053b96c32041221b4fdd227e104d0444445f0a002621b21d6181180640a919007527c9044d229400e67936fb0eb58ecf4ea04782a12cb8815ee8093af85bbd1002f94c115d1c351245d106140f2b34867a0f89e10ae3b4a3b468d0ce5552b3da446d361abba5bc83e5d6f0ccb43e58de0b0f7be8f24c1e47261cf2bbb241a06d70d7c4158a712c9cf2b9b1813304010009a1081040000200042811802c1e824a120b9cef08a88253604aa815d250734a2cfd791d7391a25ba699060e24c70b5f55eb18422e00508094104003110020480008264ca633200d38ccc0125da77e24c08a0a0f22690b8066d98a104f2391ea26a08293144e1c38116c1d68f90520720040301a060088bd0180e1685b8994a28705199d5000082f160cfa063cb7880dc93c1c8354679a09816d34fb7596dab4a6388ac54a),(518,[],99,0x78a6c6e7ecba83ea36990c0eb19159302431522176402485100d50d8497040295017424a49bb0d83a9be6cb7597b007c0834f816202b19daeaff2e53669582082802203130002c004434002cda129830d0f9f82cc761158288063024280f8306ca2b04ac4d100918444600203c3000e270492a4864370c73c8485e6137baf2c31d8105f833b77be7d5001e12a02693a8cd2e79e5a4752f0a11918d0b66120a81887b9a05ac72c76b0e1d62beced7308b33b2dd915225e05158c2ac92fc1d018d1f1782658a69f3279ed485e57e9b18dad141e050081000008020041040000064ba5dadfccdc9901904a1b37c15510b81e038620d2c03cc5e44aa955ee6a96440c4dd03a1a860002417800e005880830c0a731fd90106a40370812f1c684e0b6142807404d01dec704758fee103decfe9ddb970f10c702c088466042240c001050140701c83431b51b004a4584a85599900ac271e6228807bd79ad8a5ac28e5d17d569d85d05be3),(515,[],92,0xe23b925b71803c9005f934c5040057a0ba1cb1318e260dafb602805410342c0404912f70f34c001e4d606a82539ce33f1ee06665e1072c7712d000000000809008810042001732f0d7c1b0d010eb7b913b3bf568513c247358a1144c2b0202020b2a070aec0000200f0695de49178e410bb48c6e0a99c8c514fd0cd385f5c5ab2c3996a6ecfd08aed6817b21384e07832841f58437ea1c07c662908512d2c09d6672ffddf1f324d76807494f7fdda44262fc930153c27e30d51c9b73f08a71f1b0b820d40000008200000004080000a6fdacc41d8721ac050ceda133492d4cc24eff68a2d9fe2d4ffd8395edb79a337f219600520a110100800825200085ba4754482b10a71508c428f829f5e814c463038259d715dacf344fb72b80e36745a10881902881856128845200c702447955a3288531ba9be08740a34350aa53097504be5707b3fc53364a6550955f8),(304,[],69,0x3b4e05eead436a6bd174122394050e82a6405f084145d48868c566c10b444e821d69e7c72d98bbc316296b03003100088c20000067e825f802881764c22b60b7818490b4d03c0040296e89dcda5c093c44340280190c573340ae5bf48eae21193d0c256844544107e5591e909887a6e7a9211fbf53080ae016454a2f7b07e93297d50857e35b4f3a9f4a6d26758fae1ffddad4000ac0800020800c1f4401b164b8994f18e2044093a8c2cfc4661e0858cb4f0200e141120c2244216e047531488aa94e2400d8483144e06070a406e098ca30f6d1c2c00e4810800b94091502242a5bb5a30d1554e4d094a76327646846255ac4ef04d3486161f1),(292,[],61,0xd1f97f0654f45cc640052696bdaa098565928342000992f09561bdbd672c906bd780950bf5020bc0893481003013a091920875ac404d0b14805e8f33a903491090020c9487a5260b65a1905348684e11a10031f684725b4b68ef1868246ab966117334ea0ca309af943767a9f0f0c6ed469154bd4ceeda8969d69b99e69645864cc0000248020140000054e805ac74a3c0945168027e2f4a94844865431044cf12104004889118016f6caa80330701b2414642911108e9f53f8d190ea17cb0d20050180220a789263c432bc6a28001a366f1bf404cb2cbce819726cd02),(290,[],62,0x29c8579773ced54d80028121298a684c5b340251498404cb8f18ee37bdf3426986ca0bd01a387b130000290020284110448a13cf3f004c465a816f905813da14a880440a149314015410afd3a4823280faf049ad9a504664f9c8a98fd2a043c108dc0995584bc15af6424a88c8c4aa1bd4bea0103ac6932c05813c998d2d3a4eb0a542ba4400100400030a80a8ae26e9b65201912786ad34714514882c702c9cad1c1001426000428000007232014070ed45b7c11889e80022902c667a6d7c9528882240588100270800043494b2df625661a3f855996db9004d497871801417be),(276,[],55,0x687c68d7e2bdfa880c0d40a06240a9c5056a8d0319e24a80dd026d2cc001103407c3d90020032040044c650f718407904b0144130066c8c4088046a449a435661450332cb40e858ca46ccbad69a3420c6c907c32910b7cccd2250a15de48236422946f1842280b4389fea3d967163f199ccebdace11000012022800504c270060899d1a5181247708fc1385046cc80b9c00010040408005af34d1450cd4613e40a8245044a1c8529885ac3b9820800258c660803c276804313c2127711406eb5795da51f5d92929),(274,[0xcba9876534210],53,0x9e161dcb55ef00831092744923f92778040502633be2d9fde1e60f427ad6356290840000290080035a356e94301b0649cb318149e5007040e3c44405885d108051df41bdb2f613e401be1a1c9843e2cd1a09935d2f869754eae07c04dc5365aa4011b9f3f3d46425b87b02ee950479740010001004428f4719ef6a11a1a7ba3390dac45de15666975778e40750010518004a414f8313056026003b8290d1a9a658fc6a4fe14a000128858e002a0a6600830ee499a1fd0a085911ac298da8be2),(262,[],44,0xb3da346a71209d5e00e200960a1081449d11ce8d7111c329ccb844ba3882301000007384a8d384045cc14f3e876c090463a5002c29388466f257db68619dc25b0a3b8e219a44b646601f2ec451f1f636e115b28142ad75d40996229d06500e00000000771b141a1485e1e37716676b17a5e3ca91080c040000c85101007b1235e032a2024c810a5ac521814680401a614983f3bc0fb4b379a76646e00cdb7a5),(259,[],40,0x62fdffe8a911918542992c4a50bc206b18ddf6d68d7ccda2de08803398146167c842215171cc2069031b0040809400550f3378572fa585f8060a51ff1519b0a408a6b573cc64a9113151574a8a2a0b4564a44bf728000a0800206cb0a28b0da554d0cd0926c563529b94140c020302e8a3a92442e9b06c3020d292f9cd02270068102d58d08443c5204307ad82496d6c38),(208,[],24,0x931b545a20cc208331c249a10b307f0440001093be5836c1000c18c2a04470d8db8aaae5955f161891da10f15351b2e07d8297001100776c4063ce9f0e8e2108000155c5fc00122a7937a05801108114ac8086846852b7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b63 : ∀ P ∈ p63.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p63 (by decide +kernel)

def p64 : List Part := kids [4480,4192,4120,2368,1156] [(194,[],20,0xb748b28076d7e01b94e49b467920004cb0c45c18230a814e432622f6b6a5d889825a76159df27c48e46cc00000ee870440b141a6800008890f3f7d557b8cb8148336140ac306121e5),(176,[],15,0x665a68820a5807650e070200cbe052046413305a10204c542a39521ca79461b222011058100ccb2448246aa2861ac462213ba1f714473),(162,[],10,0x190c2870ac117222200f001ea158a0bd309d2f9f910223355703007264003648e5cacb94),(146,[],9,0x1ec30c6b072202ee10004ec3744156790172d999821518cd21070702703222b0af),(131,[],5,0x153e14401e201852a2988f1f098a002e41221),o 84,o 82,o 70,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,2368,1044] [(1034,[0xcb9a876543210],123,0x3973c573580efb619f89ec6243460ac0a601001404094111c5750249b0205a40354f7d3744831886415500013b002396a21b6a02860b503006610c44335ede685f5d2c4bc0418942d7101146662203000002082420c08b2a0000400410169ba84e04723ba7ec02b6f6119b3c0180accee6514f386cd1418a2606ca845a00901d25d60c302be25a054b9640400ae53403050a11c2828031128913d9b218ff22aad5861d30852eacfb68c1b253c8137ab38e5280463d420f5995c8c20cb87818ac44ca32ec10c64c9888a10a545039da310415470822863d0684715bfeb0a0d825e0fdcf656d02320ca15f542b0e0b54ea2aa2a287db07b5a04ba766e7c377af595b7c9af13140400004208410200280004020008182d2d4b3592308d883029ad65153c3ce9a54920269ea8d7bb593c61c5b4131934d61648605d60dcabf461d4517870a1a044e3045084034499840280b8090303212384700878936c8a500d60d0c4b1266010e894cb708c11ebb45d1559323f6825acfc17adf41efbbeef5be5df90c400104154f0201102a42100108405002a2983c140f12cc92b314938a430d01094be04642ccc5333235e2c2470b3a56c7dfd406500348526ee3cfe30b),(1027,[0xcb9a876543210],114,0x375c0a874ae7ee4d5d596f918d8f48010c04018a1903291314011142202e08bedf1c183804080844b38354f120a7bd4d2fcc8d5588b83d65264bce5568a0b9cd8799f79efbf7ad970048801400220000106080c006100d0d44720d670dbedae15dc92c1984db46e83ab9541c00f19602d09e00002064001ac204a140460511391ee057e0f3984720912e0e783130bb53279ac81881809a8dfabb85615c81ed3e1eadd1309cb15429a2a82022a09b2d518a383c71e8ecbd34213580382a9bba4056364ad445a7eae24168be9aac852135d5e6458c50f86a77fa7b4047a0b4cab884268d7b184308948f1ef43b0f2352a054960c000008004010100d000000000000171e9d2de45153149cf8f7363ff115b44266fb383e890d9e56a3f0fac70eb74e66539016c935b08e65e1a30a0486000102482040000802015308520a3b66374cd4e53d280619a30919931dd669090880b3903fcccab5c00d05557528aa88760cb94cbbc1016a4281104020c00802804000f32e850c44b24753cc8d5a1fe6abc293c11f14a6e8afb6afa6edcadeba3a1e28a7e52fca22be57d437e4695),(530,[0xcb9a876543120],120,0x8a01137cde2c301ae0721ca954086a3424c30b0184b90695ac06303856260a1230f4ce2a02e00053d00506a919d201a4aadf7e995741790f817a7fb08337f30ccf33c0f5b40ca6b38c71b240070a07480145520020bc001208823e5810c803840281f44801ba20d47c24080068833008092f4c005dcc316980108940aa042340c0822db2200816506032b85022c8820f10520442c0a84b3ba20c63adafd0a7a2fb23c9009c3af1f841336a01d5518588ac0d4041e13753cc9555bc0c484f6b064575600042890784b6e2a10c321371ea0baca415344c4e8a4e433ad7911c34f53528cf0d87cbb492c32c3ae26d42ac7f616b157c0350ba4a201c92126824ae000408080001008200000008040400eabb7765bdb4e52531cfb2d54b514b3870d0954cd2bc3031d48bd09bb342aea211c00a64ee300a51263531a1e9524e09671490c5080188011800c9a08021d68841092857e23248c47f361125a07090882d22367a7494a51a26454776fd35d6d239cec8bed7610592d104b11c0200024000a84506122200205b0c61c1b4c12bb70718d06d8466c6bbbf012e54705662a349a1b94a60d73b06eaed24c6aaad539a462b69fb1e),(524,[0xcb9a876534201],107,0x4e8a7c5e3ea329e43e4570c5d1b0951240140069420392644a58dda85413e92b1247ac00b25084c075233d1b31333449cc9fa27040a213d2ccaa360a505373e572eb482051220a44c9a000200402000498240ab8242082a4a9e1702cc6027c1067422cc14a7e2e6bd72be018053914181004e30ba8c410b9206848d424a11e038002663488da0cf8bc2953128a1cc3e353c360e32c90a35ed0b0110234ec30978b9a998b12052ba802d452b72b51db696ce51f62bf06714c0025350acfb1c2e0c5c4d41c1d248aa18e964a38c2a41a5ef550fa8f5306b3f86a590d864e48b58e5f502ec040000042002010000000005420642a92b71fc9a487c342c55018bc0710a42617782c236e062a8e7485634400d605c17162766a95c8001018100120b0081300c50404193d9c455a4021c8d116e70272594a0a17a733403c4f323cc065c84fc1f1c374d2f256fbf41fc052a8e208e42a8114814c04082109ca42820062a14062846b441086802404966e1dcb50a0a54f0a41e861853f24722e50cdc057ce6681b0),(522,[0xcb9a876534021],104,0xfc9e469a1aea8f2d5f3cc656c5c0a98018880302051004cca69202141ee72620e43a4918211104c3d16c5411c6e13f44687946e53a3a2b758df24d8cc0c4c6aa62400d1114854266400404c0290287e0040170b491a5ab801e90a126100461189899becb8b0b0010c31027c908ae678d6680504c0004ec0024b1519872192d0c307903a6da83216e37a2b555a08f256f5439066e67021b51f86a00b2aa038574688881d8860b7011ac501e9c0a95d7c763a724090302d84ade867816d83706fbc81055c2384c6496c9fdea143d7a4ab19566cd9fe4db4a60ad2558fb7c0040121010014001001806a005fe93ecc00a1a0e10c066805df29a8c80e142febc260ce0e115a04b26a8abe05605fc2cc50815d80400812444003c801802812402e8025288127b8249e528024b180b6f3cdb8249c20121482498ed0c5f07404b71a5cca8b8ba1a880908060aa022d990241129c80c22f7e95106c0260e580ed015f39caa6c4d7d2668b79cab266359275682461e110163300c1c0e26),(518,[],100,0x4bf6ddd3bb67ba585eea2c31f88781860584399e88511950e53280a308838044143a6260f183520bc1cd3ebca55e1533a9309e7c00011cc2f34e3ef8ddc230010000089928011043386004aecea43876041b44000c192f085e03857706128a010c060dc921168004340009155039608c04488030a8026d26209009731c8c6bf8c76d2c80e706e0287e52468180041a2d70e184ac0e08d27a123c364d1c41b601560c2bc0406b8bdb04bd70fcb072095186bb094d610100429a08b3ac3262581b0797c7913bb6c231a92ec2caac2f7d2ef77dd3cfd008000400000004008802000c76589810d7b2bc8db1288ed21474bdc83c68834a1663bc74031e2796376f718221461e493620250402001250d022000000d4880a03dc88d2a079d7d3a33294823819652d22055d941c0d28aff8c1ac75ac3c9683912c8f67440090a6406c020000158098889834701b10258f782880d208325ccbe9a0c9f20bff9e7fa3a00963a1a4731d411b6e27a14),(515,[],95,0x5db6b304608b680d2fd2e6afd8432101dc29790004075e844a50a11045a0009715700094256a0dc3400e6a0c120518e10944890d4645b8b47e1770c3810020088012102000305210a9a00f8ceed3de9d1c8f5bc138f968c56930025c1e0406c204181a48002b0c98c1200971a4464b6dce08a48e4c2d4c45f5233837e5e28f192867c912e96849047c6380627c73c208a33b647386aca88317692b10bb1b13b63a6332674135a975e023fb5a8d3cf4413ae42c5b832ac9ee68a0c40769b3ab93a246e524c112a623a54200030002a0110080490a84003471850a2810c40229e8b7472e22665525990d96da11ef047fc61ae00141201837aa95a084210d08021414092c00e0ce8208e0439903416ca59c38656b0a021c82010d9a42fc601d5aa10a32ce9213e488e428a0080884502010829011008013440892088484b81848d43f398e84aebe552e955228bd12f5776afd396ff2796b4fa65),(304,[],82,0x387c3f88e25136bec3a90a2431a48de038105498c15010164c0480990a81c099947b29cefb5ce8622b1a0fa7a398092a6cc263fb108a01004498de0018d13a55353dc2590850e80b0870154628864215be50a18000d16ca028070007d10f10c0201311742f9803bbd5aa940ad43a91c41560e4e1a4c96e82f3163089328cc6edce0fc51210dc72592cb2493e80b4e47b83db28e33c6969027ef306e7b6f7b025935ce4d7954aaffedbe53452e7906000000000260408004008f709f4680264891f48fd28ba9a1db4070656f3f13fed16c99201cd1dd60d5442440405201410284d66050ae28403c0e1016020a9599da7043ca01113208b165cd59f32e68aa9f8e200ac24b0a089210043254690f4421245a78e62109804a98a403b0c28c810c7a184f50be091b525a28),(296,[0xcba9658743210],66,0x20f2844112ffbd3338db0507013248a108412e302e926d833c6419cf4a3b34ea5f93677b3f71f6c3e11c010106001111a000c593b22aa80b93990d834304a46080e4800531c60851040360bc118640ea1c21054ab93e7df24ed93bec0004bb59b2f51e91ab375d152a936948a7ebbc184080ac9468f4a1155c96dc7442cca44e8c6f22fd6d9b0b5fa53be630500a40010001081009f066c0192928f8591903f023230d006a1a001f2a4fd05a97819078a0110204282081c080b2297af162e4c835f6408a1c103b76e629703bbe90e034249844c0444404721418acc2604806100f52d1bb060c5cacf329c1a502b6601),(292,[0xcba9658743210],61,0x58563adceb86c5610a500112081974c4a100b22f963078985fbadd03fd3ecee573cf9dbb9e7404000240000b8054c1ca648d3503722e8b210b4d3c1732f38100102882426002a32e16b28d4dcface306cde4dc03afb534692603e2e401070489aac2d3505087a712be474d3d1aad92bd89046f41e90501c09a9e437b7c502b04f0000040181000000587e4b31608fa9cb80641b8dab36ec900f112cac8b7e89208048800a10c0604b41b03728200857d5a50649398587f84f7141ce6519a2c04a410418484061550444901c290d08a77437040e3cd442275a529d631e),(290,[0xcba9658743210],51,0x29046e5942241728010400023500bf01608c8166a90a3fe2a93936ebdb05a2e30c40904000048074a124519c2504408a054409b1a0741500010181d041480a4e09278b522cc3018cc8630887de86ddd31b205637c85b430b00b8ed8565ec0f81744e80a07be91e2d85d979efc22000141000818a524128e3a31551b829aa1dbca6ce51535da008080008c841349afbd0a6b0584a522dc448f12ffb6280d436308875200818048cf00bf0b8833dba9b115490fb8a601a4ffda4),(274,[0xcba9658743210],45,0x40000960a393433537013e2160164354015c44279a24f12c06cd8c3c08020a6e08268b26a88304d05a096415242a80502500422b4c4c45f84378a3a34b049624acd104ab07720132c2ed8678b03480f47bbfb066030be72dc32a1c28d97c907010a049107428487d31485a6951c929e01fd8230046061711000400624441084c00c82825d2e0e61304f4164d41988480a1013321437012a08524f041d86f502cddbc09),(268,[0xcba9658743210],26,0xfd5ce949422d8d236018b3cffe2c4c1aad84104084fa642790400008a80cf8508ad0521bd2008033fa31120de3ea52dd5492a7a385f9a520100056da348c341f824f1aa4208406039e100c633803f16f5e88482184e58515e2717251e3c8),(266,[0xcba9658743210],25,0x1686e3211180a166342ab452703f611d2005286a1929c290a0b48e932498b44df50e0eaebd3aa9aaa79352390fc9e23c08406b9dde30200212c2b29533fa384b9b308280c0180995d606834d5ceca100003a53b060279b60529608)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b64 : ∀ P ∈ p64.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p64 (by decide +kernel)

def p65 : List Part := kids [4480,4192,4120,2368,1044] [(262,[0xcba9658743210],13,0x9a4302472cab17dd00057b41f50400480968412de88d886fb5f2f578c018adcac008098180b9036f4208cb2244c120),(259,[0xcba9658743210],5,0x1c2099550281d39d3e604a0e0083432206907),(176,[0xcba9658743210],2,0x1913998d20c9791),(168,[0xcba9658743210],2,0x33534fd9f07941b),(164,[0xcba9658743210],2,0x2943026d0358422),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,4120,2368,1030] [(517,[],95,0x1b2bd963970b982a80094b6a2028e29225104412148a44c99c000098b5c9218ad242524eacadc304908283758241b9be8454d15e73afe57c600e90a0080090242009012100000407642a5fa61f491811dd9963d2c419962411088953774280051083344cc39e020272ca48951a1192067001a95a084226258c33c1b9932dedd1ea4779bc89b4254b100f1724214eb8ef080b749a436d9240dd6e950967ac4281cf20b27133e45b058292cc0d60ab53732fc9ac7e7c85fa5485aa39756fdad9522b7bad4804bd642fcb7600800480040a0807400000005609d4cd570a4051541cb37bec8b2c7d66d2c1e2cb4d5449da3203df88a0b284161b7058808020986a0090002000000412e51c8e0916459e8860731908330d1c436038bc69e3b069a5fb8f47a5d6e81f2683e01811014151854320009848300c04fc3908e5001a3802210d659a783c39fdd0e9a8c7c74e2a3be807b715be7b4854861),(304,[],64,0xe4d48ec3604d6bd21d426a1b1c81650c20099464a10e18f1bb77a1e14118a8f8b561b398948733166a008801a15c4c2a9414312844a01110916a15ac0ca290008800088cc530a300306245620a4314b37085c28c607f89d41b3bcf2a3c1e8285801222c0679a261de688e178d8c1ddaa858aa864300b2fda98cdc9c97919e962c22283bf0ac532cb0005402104000010d9a00692a08767e77cc2298a5290e28117800f48a08087cd269001c202c580004848de103d3a48bb18031e0d8c023d8398dba3e60a5f898402328000604049b0ac407d8692aca6043debbfc3c46fdb5218450c512d1b26ca),(292,[0xcba9658743210],58,0x2d59938559287e8288022402241d42542472a63248a50a048ec5b58c2646c0bf8b6ef64680c614a8800c0003402a950d4c02ac50860041a424bfce822d401e0081880b30abc86d4299a6d057a7e579744e50056f0f0075c56104c11475bb741323ca9a419123d8f65044be3c4a4efd383175280e562e864eeb6ea260001000860023424902939e3f94057644e4a68c8d49d3402939632d72e02280201000ce02974d55628684613d0258d290730d4c888e4e02cef372648a21448108a76451662c98ad40b632cda33782c7964215d596b08a3),(289,[0xcba9658743210],46,0xcd11cc3a09701214514c2200960a980277242df8c14a11de2350ada3a008b1080b601d54114312135630676141c005200853082ec9221a11454b203058fa9a34886d46c1c3889d028252ed0d00841434245e838ddf9423d4b6c7aa09943f60b00e4000000010241849aa819b620b5d00f4fc117a538932129882981521189500950b4a18511254a8ce023315f3a20f8424a0809f43234c04bc02d06b0bf1ac5eccc397d5dc236),(276,[0xcba9658743210],38,0x1948e5fb43820cc26d013548a640f221098ff5321b8822ab604028795218a246020069f10800da40101910826d980abe4c85aad1a9e30005666633e54b41412cad03ba06af36be6dc13dc901912de52efc0002c8224847d458728769530548127e4153690a0002800612fe24620a1ece42f69d848f7e98640a018416279480e1803a5dd3e7856d46b0e9),(273,[0xcba9658743210,0xcba9876534210,0xcba9658734210],15,0x272ca940086b61d732001916cd1b830a1c094208ce4230ce76153320496d02090001a950b0b3be840086704ab07354a796a0130ea2626),(261,[0xcba9658743210],7,0x7420a740400ac84174e91a02b5ff17051149002701628672b24),(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 133,o 21] ++ (
  kids [4480,4192,4120,2368,304] [(268,[],50,0x39e2ab29855e3f42c8a2f8988423085401000cdc77b52ced51e21fc4adee7e200300902421069c05c334a4aeba04e64c080121c880e08a304009c247c5014d7bdd9f811a7517088cec7a322a9cd6d93e62b8cefd70987ddf89f340eac64a76a7eedff2f1812d461100edc00040400000421109604110eb1a51929d26a1b114985a37e058086330003e0de98311cc20302c090063a01b30e7bb3159d8f51800c2865500b01b00046a296abb0549b4686ac1e6b10666a),(262,[],41,0x1f197a33eb7025248538e1ed2c0863093bea5c86af3520f59a30002001300495831341798971df9328c8289068440962a44898432476aa9d9140b1c360bc14270b9c6ce260e207404f78b498a555a84f3bdaba07cb720d800280000807c60c3eca29ad5f543821312d6320834100101182d926e300328196c058075c0b11efab2a008d82601880a0224d505eab5739f8d4824e8076),(208,[0xcba9658743210],8,0xec126d602ba11c407c8249b4a00e6eb6b800e4af160ca14088810c3291),(200,[0xcba9658734210],6,0x2408924c00f6c1c960716a4cab040c884248dd54aa90),(196,[],19,0x70db940504050f3634226bfa491810087e831628e4884163fdd68420097fd67e08a9778fde1f5fdf40080580225e0781f069020118a81b3369e3021404280462a2b1a28063),(168,[],16,0x2c5e276258945f2267bb14cbaa24480022844960df099c82206fa635dada2576a6fd189042614666452505118ac67a4637da1848c59324030269),(164,[],12,0x92d400314cbe41a288933574e8c110a53280bfe843d871e247d0001ab5c3ca8c6301400cc981008a133ce30),(148,[],9,0x16f0a32cbc5b021a58458c2055a778d0735cc62500063c1a803002e0b4181088c3),(140,[],4,0xeb42a4a087b0c1a7b43b20f9c300c),(134,[],2,0x8289b6c2b066a),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,4120,2368,292] [(274,[0xcba9658743210],40,0xc2f2225c9e294453bd388693284287c838f2e5b96e5b1d74f904121240007be8a43d7db1ed0489bc4b0a66480084709817bccd395bcbb554840d4404a069e04afda78d7fb9c32c641ff6d6d3bf83acafe1ba87e6e540240220201e52ad46038ad0590200a01324c95d2209002000d0602d13a30470c418a436c995f1f9a1464090e358a00f69040a468d015581386f33b0),(259,[0xcba9658743210],34,0x2be9b22120c4002a66846d0066dc22b886d32cc0e9b41c80083878c548302c315c3c020158000031294ccdf013341834e8e8d13092144becf222112e91a078b550eaa6e1c7891b4120000000136c1809490e70b3dcf859c6a799478000052c09853a088779c22d837d5c8100212a80acb18115c0a72950e1476b18e),(196,[0xcba9658743210],5,0xbc148b0b1d54734b04b12102892c103156d4),(194,[0xcba9658743120],4,0xb30624b93c1821c7205a1491c2893),(176,[],16,0x55f8846253000aac35400056bc0369003071c187b6eb391cc801355667f283d0c740001bed8a9aa35f0082216146580cd25055592a2edac125b),(162,[],12,0xc440b3808f0ce5380c550020082645b86e25408be97699689e408040075710b26188481877c00155a50937a),(148,[],9,0x10c812845799083a84d114620f6a52a3fc856fb0072bf87b4003a6a1e481970963),(146,[0xcba9876534210],5,0xe3a2b5aa94092b02734a4203620473051330),(134,[],2,0x28d143f30094a29),o 131,o 84,o 82,o 70,o 67,o 50,o 35,o 22,o 19,o 7])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b65 : ∀ P ∈ p65.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p65 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keys_eq : nextKeys data5 =
  k1 ++ (
  k2 ++ (
  k3 ++ (
  k4 ++ (
  k5 ++ (
  p6.map Part.P ++ (
  k7 ++ (
  k8 ++ (
  k9 ++ (
  k10 ++ (
  k11 ++ (
  k12 ++ (
  k13 ++ (
  k14 ++ (
  k15 ++ (
  p16.map Part.P ++ (
  p17.map Part.P ++ (
  k18 ++ (
  k19 ++ (
  k20 ++ (
  k21 ++ (
  k22 ++ (
  k23 ++ (
  k24 ++ (
  k25 ++ (
  k26 ++ (
  k27 ++ (
  p28.map Part.P ++ (
  p29.map Part.P ++ (
  p30.map Part.P ++ (
  p31.map Part.P ++ (
  p32.map Part.P ++ (
  p33.map Part.P ++ (
  k34 ++ (
  k35 ++ (
  k36 ++ (
  k37 ++ (
  k38 ++ (
  k39 ++ (
  k40 ++ (
  p41.map Part.P ++ (
  p42.map Part.P ++ (
  p43.map Part.P ++ (
  p44.map Part.P ++ (
  p45.map Part.P ++ (
  k46 ++ (
  k47 ++ (
  k48 ++ (
  p49.map Part.P ++ (
  p50.map Part.P ++ (
  p51.map Part.P ++ (
  p52.map Part.P ++ (
  p53.map Part.P ++ (
  p54.map Part.P ++ (
  p55.map Part.P ++ (
  k56 ++ (
  p57.map Part.P ++ (
  p58.map Part.P ++ (
  p59.map Part.P ++ (
  p60.map Part.P ++ (
  p61.map Part.P ++ (
  p62.map Part.P ++ (
  p63.map Part.P ++ (
  p64.map Part.P ++ (
  p65.map Part.P)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

theorem all_done : ∀ P ∈ nextKeys data5, Done 11 P := by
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
  rcases List.mem_append.mp hP with hP | hP
  · exact b16 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b17 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b18 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b19 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b20 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b21 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b22 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b23 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b24 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b25 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b26 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b27 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b28 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b29 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b30 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b31 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b32 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b33 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b34 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b35 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b36 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b37 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b38 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b39 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b40 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b41 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b42 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b43 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b44 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b45 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b46 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b47 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b48 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b49 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b50 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b51 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b52 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b53 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b54 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b55 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b56 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b57 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b58 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b59 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b60 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b61 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b62 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b63 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b64 P hP
  exact b65 P hP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_five : ∀ P ∈ nextKeys data4, P.length = 5 ∧ (([4480,4192,4120,2368,292] ≤ P) → P ∈ data5.map Prod.fst) := by
  decide +kernel

theorem finish_up {l : List Nat} (hS : Shape 11 l) (g0 : [4480,4192,4120,2368,292] ≤ l.take 5) : Painted (quad :: l) := by
  have k : ∃ P ∈ data0.map Prod.fst, P <+: l :=
    ⟨[], List.mem_singleton.mpr rfl, List.nil_prefix⟩
  have e : nextKeys data0 = data1.map Prod.fst := by decide +kernel
  have k := level (by decide) hS data0 data0_ok k
  rw [e] at k
  clear e
  have e : nextKeys data1 = data2.map Prod.fst := by decide +kernel
  have k := level (by decide) hS data1 data1_ok k
  rw [e] at k
  clear e
  have e : nextKeys data2 = data3.map Prod.fst := by decide +kernel
  have k := level (by decide) hS data2 data2_ok k
  rw [e] at k
  clear e
  have e : nextKeys data3 = data4.map Prod.fst := by decide +kernel
  have k := level (by decide) hS data3 data3_ok k
  rw [e] at k
  clear e
  obtain ⟨P, hP, h⟩ := level (by decide) hS data4 data4_ok k
  obtain ⟨h5, hP⟩ := first_five P hP
  have e := List.prefix_iff_eq_take.mp h
  rw [h5] at e
  rw [← e] at g0
  obtain ⟨P, hP, h⟩ := level (by decide) hS data5 data5_ok ⟨P, hP g0, h⟩
  exact all_done P hP l hS h

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro l h1 h2 h3 h4 h5 h6 g0
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 11 l h1 h2 h3 h4 h5 h6) g0)
