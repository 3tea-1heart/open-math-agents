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

def data5 : List (List Nat × List Nat × List Nat) := [([4480,4192,4120,2368,276],[0xcba9876543201,0xcba9658743210],[266,259,176,168,164,162,146,140,138,134,131,82,76,74,70,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,4120,2368,262],[0xcba9876534120,0xcba9658743210,0xcba9876543120],[176,164,161,148,145,133,69,52,49,37,21]),
  ([4480,4192,4120,2368,176],[0xcba9658743102,0xcba9876543102,0xcba9876543120],[140,134,22,14,7]),
  ([4480,4192,4120,2368,164],[0xcba9658734210,0xcba9876543201,0xcba9876534210],[146,131,22,19,7]),
  ([4480,4192,4120,2368,148],[0xcba9658743102,0xcba9876543201],[138,131,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,4120,2368,134],[0xcba9658743210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,4192,4120,2368,22],[0xcba9876543120],[13]),
  ([4480,4192,4120,2368,7],[],[]),
  ([4480,4192,4120,2308,2178],[0xcb9a784356120,0xcba9875634210,0xcba9874356210,0xcba9786543120,0xcab9438765210,0xcba9438765210,0xbca9864210753],[1282,1281,1092,1089,1030,1029,336,322,321,259,84,81,70,69,7]),
  ([4480,4192,4120,2308,2114],[0xcb9a658734120,0xcba9658743120,0xcba9876534210,0xcab9876543210,0xcab9786543210],[2065,1282,1281,1156,1154,1153,1044,1041,1030,1029,336,321,304,290,289,274,273,259,176,164,161,148,146,145,134,133,131,22,21,7]),
  ([4480,4192,4120,2308,2051],[0xcb9a874356201,0xcba9875634201,0xcba9874356210,0xcba9876543201,0xcab9438765210],[1282,1156,1154,1092,1090,1030,336,322,208,196,194,134,84,82,70]),
  ([4480,4192,4120,2308,1282],[0xcab9875634120,0xcba9874356210,0xcab9876543120,0xca9b438765210],[769,644,641,580,577,518,517,336,321,208,196,193,134,133,84,81,70,69,7]),
  ([4480,4192,4120,2308,1156],[0xcab9784356201,0xcba9875634201,0xcba9876543201,0xcb9a876543210,0xcba9874356210,0xca9b438765210],[580,578,518,515,336,322,259,84,82,70,67,7]),
  ([4480,4192,4120,2308,1154],[0xcab9785634120,0xcba9874356210,0xcb9a876543210,0xcba9875643210,0xcab9786543120,0xca9b438765210],[580,577,518,517,336,322,321,259,84,81,70,69,7]),
  ([4480,4192,4120,2308,1092],[0xcab9658734201,0xcb9a876543210,0xcba9876543201,0xcba9876534210],[532,530,518,515,336,322,304,290,274,259,176,164,162,148,146,134,131,22,19,7]),
  ([4480,4192,4120,2308,1090],[0xcab9658734120,0xcb9a874365210,0xcba9876534210,0xcab9658743120],[529,518,517,336,321,304,290,289,274,273,259,176,164,161,148,146,145,134,133,131,22,21,7]),
  ([4480,4192,4120,2308,1030],[0xcba9875634210,0xcba9874356210,0xcb9a876543210],[517,515,336,322,321,259,208,196,194,193,133,131,84,82,81,69,67]),
  ([4480,4192,4120,2308,1027],[0xcba9875634201,0xcba9874356210,0xcb9a876543210,0xcba9876543201],[336,322,208,196,194,134,84,82,70]),
  ([4480,4192,4120,2308,336],[0xcba9874365201,0xcba9876543201],[296,290,259,200,196,194,168,164,162,134,131,76,74,70,67,44,42,38,35,7]),
  ([4480,4192,4120,2308,322],[0xcba9876534210,0xcba9875643210],[289,273,208,196,193,176,164,162,161,148,146,145,134,133,131,84,81,69,52,50,49,38,37,35,22,21,19,7]),
  ([4480,4192,4120,2308,259],[0xcba9875634201,0xcba9874356210,0xcba9876543201],[208,196,194,134,84,82,70]),
  ([4480,4192,4120,2308,208],[0xcba9874365201,0xcba9876543201],[168,164,162,134,131,76,74,70,67,44,42,38,35,7]),
  ([4480,4192,4120,2308,196],[0xcba9876534201,0xcba9876543201,0xcba9875643210],[162,146,131,82,67,52,50,38,35,22,19,7]),
  ([4480,4192,4120,2308,194],[0xcba9876534210,0xcba9875643210,0xcba9874365210],[161,145,133,84,81,69,52,50,49,38,37,35,22,21,19,7]),
  ([4480,4192,4120,2308,134],[0xcba9875634210,0xcba9874356210],[84,82,81,69,67]),
  ([4480,4192,4120,2308,131],[0xcba9875634210,0xcba9874356210,0xcba9876543201],[84,82,70]),
  ([4480,4192,4120,2308,84],[0xcba9874365201,0xcba9876543201],[74,67,44,42,38,35,7]),
  ([4480,4192,4120,2308,82],[0xcba9874365210,0xcba9876534210,0xcba9875634210],[73,69,42,41,38,37,35,7]),
  ([4480,4192,4120,2308,70],[0xcba9875643210,0xcba9876534210],[37,35,21,19]),
  ([4480,4192,4120,2308,67],[0xcba9875643210,0xcba9874365210,0xcba9874356210],[]),
  ([4480,4192,4120,2308,7],[],[]),
  ([4480,4192,4120,2054,1029],[0xcba9785634210,0xcab9874356201,0xcba9657843210,0xca9b876543210,0xcab9876543201],[515,336,324,322,259]),
  ([4480,4192,4120,2054,336],[0xcba9438765210,0xcba9874365120,0xcba9876543120],[296,292,289,261,168,164,161,133]),
  ([4480,4192,4120,2054,324],[0xcba9658734210,0xcba9876534210,0xcba9875643210,0xcba9785643210],[290,289,274,273,259,164,162,161,148,146,145,133,131,21,19]),
  ([4480,4192,4120,2054,321],[0xcba9876534120,0xcba9658743120,0xcba9874365210,0xcba9784365210,0xcba9875643210,0xcba9785643210],[161,145,133,21]),
  ([4480,4192,4120,2054,261],[0xcba9786543210,0xcba9874356210,0xcba9875643210,0xcba9438765210],[131,67]),
  ([4480,4192,4120,336,296],[0xcba9875634102,0xcba9873456120,0xcba9876543102,0xcba9876543120],[262,200,196,134,76,70,7]),
  ([4480,4192,4120,336,292],[0xcba9876543201,0xcba9438765210,0xcba9654387210,0xcba9438765120],[266,259,196,194,168,162,148,146,140,138,134,131,70,67,50,42,35,22,19,14,11,7]),
  ([4480,4192,4120,336,262],[0xcba9874365120,0xcba9658743210,0xcba9876543120],[168,164,161,133,69,44,41,37]),
  ([4480,4192,4120,336,168],[0xcba9436587102,0xcba9785634120,0xcba9438765210],[7]),
  ([4480,4192,4120,336,164],[0xcba9658743201,0xcba9654387120,0xcba9876543201],[138,131,14,11,7]),
  ([4480,4192,4120,336,134],[0xcba9654387102,0xcba9876543120,0xcba9438765210],[37]),
  ([4480,4192,4120,336,7],[],[]),
  ([4480,4192,4120,324,290],[0xcba9875634120,0xcba9876534210,0xcba9875643120,0xcba9786543210],[273,194,193,148,145,134,133,82,81,67,22,21,7]),
  ([4480,4192,4120,324,274],[0xcba9874365120,0xcba9658743210,0xcba9785643210],[164,162,161,134,133,81,74,73,67,44,41,38,37,35,7]),
  ([4480,4192,4120,324,259],[0xcba9876534201,0xcba9658743210,0xcba9876543201,0xcba9785643210],[164,162,148,146,134,52,50,38,22]),
  ([4480,4192,4120,324,164],[0xcba9785634210,0xcba9658743201],[22,19,7]),
  ([4480,4192,4120,324,162],[0xcba9658734210,0xcba9785643120],[22,21,7]),
  ([4480,4192,4120,324,148],[0xcba9784365201,0xcba9658743210,0xcba9876543201],[44,42,38,35,7]),
  ([4480,4192,4120,324,146],[0xcba9784365120,0xcba9658734210],[41,38,37,35,7]),
  ([4480,4192,4120,324,134],[0xcba9658743210,0xcba9876534210],[37,35,21,19]),
  ([4480,4192,4120,324,131],[0xcba9658743210,0xcba9876534210,0xcba9876543201],[22]),
  ([4480,4192,4120,324,22],[],[13,11]),
  ([4480,4192,4120,324,19],[0xcba9876534210],[]),
  ([4480,4192,4120,324,7],[],[]),
  ([4480,4192,4120,262,133],[0xcba9874356210,0xcba9875643210,0xcba9438765210],[67]),
  ([4480,4192,4120,262,69],[0xcba9658743102,0xcba9876534210],[19]),
  ([4480,4192,2368,2208,1312],[0xcba9876512034,0xbca9867532410,0xbca9576821340,0xcba9876534210,0xcba9876532140,0xcba9876532410,0xcba9876532104],[1216,1168,1048,784,704,656,536,280,208,152,28]),
  ([4480,4192,2368,2208,1296],[0xbca9867541023,0xcba9876542310,0xcba9876542130,0xcba9876542103,0xcb9a876543210,0xcba9785643210,0xcb9a785643210],[1160,1064,1036,776,656,648,560,552,536,524,296,268,208,200,152,140,56,44,28,14]),
  ([4480,4192,2368,2208,1048],[0xcba9785643102,0xcba9876534102,0xbca9758643120,0xcb9a876543210,0xcba9876543120,0xcba9876543102],[1030,532,518,304,292,276,262,22,7]),
  ([4480,4192,2368,2208,304],[0xbca9867542103,0xcba9876542130,0xbca9576842310,0xcba9876542103],[268,208,200,152,140,28,14]),
  ([4480,4192,2368,2208,280],[0xcba9876534102,0xbca9867543120,0xcba9876543102,0xcba9785643210,0xcba9876543120],[262,148,134,52,38,22,7]),
  ([4480,4192,2368,2208,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,4192,2368,2192,1312],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xcab9875643210,0xcba9876542103],[1160,1104,1096,1048,1036,784,776,704,672,648,592,584,560,552,536,524,280,268,200,168,140,88,76,56,44,28,14]),
  ([4480,4192,2368,2192,1288],[0xbca9867453102,0xcba9876543120,0xcba9876543102,0xcb9a876543210],[1216,1184,1156,1072,1060,1030,772,704,672,648,644,560,552,548,524,518,304,292,262,200,196,168,164,140,134,56,52,44,38,14,7]),
  ([4480,4192,2368,2192,1216],[0xbca9867451023,0xcba9876542130,0xcba9876542103,0xcba9876542310,0xcb9a876543210,0xcab9568743210,0xcab9568734210],[1036,672,648,560,552,524,304,296,268,168,140,56,44,14]),
  ([4480,4192,2368,2192,1184],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xcb9a876543210,0xcba9876542103],[1104,1096,1048,1036,648,592,584,560,552,536,524,304,296,280,268,200,140,88,76,56,44,28,14]),
  ([4480,4192,2368,2192,1160],[0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xbca9867453210,0xbc9a867453210],[1092,1072,1060,1044,1030,644,584,580,560,552,548,536,532,524,518,304,296,292,280,276,268,262,196,164,134,88,84,76,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2368,2192,1072],[0xbca9867451023,0xcba9876542130,0xcba9876542103,0xcb9a876543210,0xcba9876542310],[1036,552,524,296,268,200,168,140,44,14]),
  ([4480,4192,2368,2192,1064],[0xcba9876543102,0xcba9876543120,0xcb9a876543210],[1044,1030,548,536,532,524,518,304,292,280,276,268,262,200,196,164,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,2192,1036],[0xbca9867452301,0xcb9a876543210,0xcba9876543201,0xcba9876542310],[1027,522,515,304,296,290,266,259,200,194,168,162,138,131,56,50,42,35,11]),
  ([4480,4192,2368,2192,304],[0xbca9867452103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[268,200,168,140,44,14]),
  ([4480,4192,2368,2192,296],[0xcba9876543102,0xcba9876543120],[276,262,200,196,164,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,2192,268],[0xbca9867452301,0xcba9876542301,0xcba9876543201],[259,200,194,168,162,138,131,56,50,42,35,11]),
  ([4480,4192,2368,2192,200],[0xcba9876543102,0xbca9867453120,0xcba9876543120],[164,134,56,52,44,38,14,7]),
  ([4480,4192,2368,2192,168],[0xcba9876543102,0xcba9876543120],[134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,2192,140],[0xcba9876542301,0xcba9876543201,0xbca9867453210],[131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,2192,56],[0xcba9876543102,0xbca9867453120],[38,14,7]),
  ([4480,4192,2368,2192,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,4192,2368,2192,14],[],[]),
  ([4480,4192,2368,2072,1312],[0xcba9876534102,0xcba9876543120,0xcba9876543102,0xcab9875643210],[1044,1030,784,772,704,672,656,644,592,580,560,548,532,518,276,262,208,196,176,164,148,134,84,70,52,38,22,7]),
  ([4480,4192,2368,2072,1296],[0xcba9876543102,0xcba9876543120,0xacb9847365210,0xcb9a876543210,0xcab9785643210,0xcb9a658743210],[1156,1060,1030,776,772,672,656,648,644,592,584,580,560,552,548,532,524,518,296,292,268,262,208,200,196,176,168,164,148,140,134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,2072,1284],[0xcba9876534201,0xcba9876543201,0xcb9a876543210,0xcb9a658743210,0xcab9786532410,0xcab9785632410,0xacb9738265410,0xbac9864352710,0xbac9864321750],[1090,1072,1058,1042,1027,770,672,656,644,642,580,578,560,548,546,532,530,518,515,304,290,274,259,208,196,194,176,164,162,148,146,134,131,84,82,70,67,52,50,38,35,22,19,7])]

theorem data5_ok : data5.all node = true := by decide +kernel

/-- Children of `P`: next block, relabelings, number of labelings, labelings. -/
def kids (P : List Nat) (l : List (Nat × List Nat × Nat × Nat)) : List Part :=
  l.map fun x => ⟨P ++ [x.1], x.2.1, 8192, 0, 999, x.2.2.1, x.2.2.2⟩

/-- A child without completions. -/
def o (m : Nat) : Nat × List Nat × Nat × Nat := (m, [], 0, 0)

def p1 : List Part := kids [4480,4192,4120,2368,276] [(266,[0xcba9658743210],28,0x682bdb953c054c8c1a0329431b9b57eef890248492e905345198114504408085b935155dcf449782d59e5dd43e4a2206617195a7b40abd1bfa5bb2940800048f5a1e2302ea30985f6d94081a208c04056970609b94f6fe88e0042120cc1528432af211dd116),(259,[0xcba9658743210],28,0x5b185e110400022c1e4418a96cd73aa6af30823021a45891a86c80501498802a9677097028a1c1d3452e3b8b219c68c2a6ff5fdf045c9fdc45de9bd040000008c46b590023e2423a74e300000240d8edc4cd4805e742c2c90040582002d0246f43018c9a155),(176,[],14,0x1b6c05600a10f65de3200270d423008900091aba508ea817c8849fbfce4720197f0dac5438da0002c01b240e21203b51f680a2),(168,[0xcba9658734210,0xcba9658734120,0xcba9658734102],7,0x30670f1d3e830111da0f60d1e3c0900b0f99031ba440fc3df8),(164,[],10,0x1cf4825a2be82000c6112995191e58392a51a5799420436ab8fe9009c5063e30060e3a82d),(162,[0xcba9658743120,0xcba9658734120],3,0x1581b60049ac0887041ee),(146,[],7,0x341096dce00c68c209bda720a64fce5600a1005074f60869b01),(140,[],5,0x19c110f1162c1054b0922e07e4424100d05b2),(138,[],6,0x3d40f19a8041d8116a203190490180104ad8619503bb),(134,[],1,0x46d393),o 131,o 82,o 76,o 74,o 70,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,4120,2368,262] [(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],3,0x729502c14361f10f0ce55d),(161,[0xcba9658743102,0xcba9658743012],0,0x0),(148,[0xcba9658734210],0,0x0),(145,[0xcba9658743210,0xcba9876534210],0,0x0),o 133,o 69,o 52,o 49,o 37,o 21] ++ (
  kids [4480,4192,4120,2368,176] [(140,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 22,o 14,o 7] ++ (
  kids [4480,4192,4120,2368,164] [(146,[0xcba9658743210],0,0x0),o 131,o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,2368,148] [(138,[0xcba9658734210],0,0x0),o 131,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,4120,2368,134] [o 37,o 21] ++ (
  kids [4480,4192,4120,2368,22] [o 13]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : ∀ P ∈ p1.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p1 (by decide +kernel)

def b2D : Nat := 0x19df1ca392be7e8f791540c3ab403aa9f997d254a0acef7f5773582640420812dd602954040b4868c780100585479cbb000c8e5401a06b88797a482421a2ca4429858e12583c148c000031988c4a512dd0fdc371302a6762ec4162ec04862110524cd8afdd21025468ec3480db3df0e93ecc02fb341e8a593605c0278d106580500886b00008180406181020800100ca0088210000204c04680c04843c02f7c5004ad83143c418d60280384077278a47a064a4440412307e56d82037391c3258a2e8ac214fb0616d7c35623889710202180df0cd0180713a030013061d14c0ad14a685a801aa24452032810000c00b8760911a29b306703a0c5088045e10a3102684a642562287b8dc1df2a2037045cf179c19e4b8fff23b16611753218c12a5cd910de377c0a0bd0c5a5385f1007fc5fc639a934152ec855331583ab9be62a1e7519cdc51040d63b90e8df60956b63b948f8a3a8c7196818383b1682daa39669065b0b25c9b6b94c9739a94378426953945714d4711e4c07f6c4bd68562f73cdd99610985decab8e14b3da5e6c72dc14bc30c34e4006e29b21047d3a113388a424a676b0fcd64a4508077b2940b8cf78bff8014400165dfbe8c201c95dd91005820010100200026000006000825014001000400800000000eb80103ce1b912709c01afcb64ae046a986799f1cee574367a378ed3834ff62abcdd23d1f2cb51ab66527c3c047a326d4bb4d976033dc960c403ac6503543f63e44da594af89b58f506d5c4d3afb3c0404413821056020700050028a2008060004886027a408a2a02092000f30b310a182e238a04608234d0a31b60580a41611c140f5dc04900c74c2a91d38a5ca8457498e0f0f301569600534614518d388294186e778611fd22596e002e0172563c64083ad8e45646da3b8c1c882888005502304401c510640309c9d46608231802649c540888d5458581023e7346fb060860c1310482466533212226d80aa2605d382051e1299af61702b23eaf0125d0514b64e62548b440066ba987f5fbe3a0d6303d5d52381d1d98408feda0f4a120ddc02

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_0 : Between 11 [4480,4192,4120,2308,2178,1282] 8192 0 :=
  part_spec 1 11 ⟨[4480,4192,4120,2308,2178,1282],[0xca9b876543210,0xcab9786543210,0xca9b786543210,0xcab9438765210,0xca9b438765210,0xcab9437865210,0xca9b437865210],8192,0,75,210,b2D⟩ rfl (by decide +kernel)

def k2 : List (List Nat) := [[4480,4192,4120,2308,2178,1282]]

def b2 : ∀ P ∈ k2, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done b2_0 (by decide)

def p3 : List Part := kids [4480,4192,4120,2308,2178] [(1281,[0xcb9a876543210,0xcba9786543120,0xcb9a786543120,0xcab9438765210,0xca9b438765210,0xcab9437865210,0xca9b437865210],183,0x3125ba7c2862369ec09fa6eddce09f122370b550eca568121b429080148800598010822201140c631d41a84a1401130148122e026fa44ca286f200d0c36000001c0709912dc856c48f92b9f17fee48df9893ac1e71d197b05a7e82ee51607098d8806922ae6fe51f168fc06ff7c6d42728e0000040100100016114002420282210101c8a02840f805de2911d01d915801c531d27bc033b9dd682aa7016e0206ccb0c5a12596ae2598bd1033842709811808170c480bad601442549587311088aa5835144974880308405b144d950ed30b5650c1145ee2a943158105106a80230509c0048e2faa2823bff8edcbebc6e6b0dfb8d3457ef871c64c8464073222b8802e7299e332ce9aa6d8e43413a273a036bbd6f3302e45c7ee8cd4b9d249b7067c0317585800ff94a57a6b9fe0592862849862672980b39f1f0391151f6fe5b555566ca5e2f78720a5c349fb2af7937b78acd84fb398ba3b7eee8171843bfaf2d95bc46d7f26d6878dcf4b9f9a678ae0251daced2bf63e2070d0ee591d38e51833c89da1b400008100280001000000008520110000002808801004509f9c746783ae25a37e15224513ccb1f8e0ab42fe5bb14e9055fbb7489071f3148a20c93932e2f493024c97b6e6ccbbf055e0034eb1d83253eb826504e9fcd295098216cc5001040a000034a000600a104040f03000282a018000034ff943c9382b9220de3ae8850d0c13027e042ad4e684183102ed15e102293e8641d4063298343b2a0d51b0a93ef6a2deefc32c5f54c35891fb4adeea88f52b5bbe832b65250461d800898080a40800010120240200239004da48a1c0e2244b9eac1c62366e8bf4a51332535f8040800a28346e8c4012b8fc8aef407a3ec3655b6588bded9b9e16be2cc3a1239a568118eb3ebc51700393202350c1508814b082)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : ∀ P ∈ p3.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p3 (by decide +kernel)

def p4 : List Part := kids [4480,4192,4120,2308,2178] [(1092,[0xcb9a876543210,0xcab9437865210,0xca9b437865210],159,0x2299e405f2082ea1289a905607850088c7e1366448018010c84916c2840239146ad1d920198885030cd07bde69405022c0d989550244413acc0400d32117d7a5a6f6682c2410c6cf938586f187d5f0e7e27c6a700f6fbd13341bf6f3d064cb32d78d5aa010681004088000c88910a1840024a50048215098940bca54462f166a095a30c09a3615f744b050cf96172aecd5abdc058801606efd4501ae0a5a8c68070ac0014608900000a803588928265c8907100b7168309103049ef0c00d094445813204a1b149a34066750002f77b27de12d2fa33abccf4d39bea680005ed138d3c8d86fb968e0c645b0da3515152615b9d2d7de09de1419cda4b6be3dafcacc156294ef58024b54681fcd4048dea8a32530350f2f8a650c657367ba835a9e850ca736c0ed614bcae8f3b296af2c07b33887dbab105a0a00f09beee4ebcd1506ec681e29b1563a1a32e02395c490c15e43c200a20001002000000000004001000040080012007c325ce5c583faa01516d977c842763d40ca4922f55711195a33790a4a345646c04c2e925d42b48702899f02b45c16502c293507571f61670b266e000008a000042024c000040d408104c0200413419a6f4e32f3a79a060151540452ccc646b7358810cad7083f82ee2c2c37b2274000210c9959cd30411a5a5777c6295604b98640bebe7d66ab16a3ebae00980030eba01010b200115928a2350042300ee33846291808b7c61c1b0348050220859f62168011f5273e2e3256a3380f021ab871785097455040424021f04b3b91b2f7a423683d2b874fdc195717),(1089,[0xcb9a876543210,0xcba9875643210,0xcb9a875643210,0xcba9874365210,0xcb9a874365210,0xcba9874356210,0xcb9a874356210],116,0xe7e0634220db0ee03c79e41098e4f4b48404244082e12a7539816c028500932918b0d6c0cd582026e010410b3b868e6b057411406098c8a46c4e221fc2544b28153fff11ce2768af40984054040c8144440a1002080202f220e0bf2b26003ba7065bde57ce110711a250d262b02ad54b6cc7e034611904341dbb0e1a8f411a04006901802028be040118410ae04fa180480b9c81b14c03f6a9c92373120593467e04c6620e50c201429c08a482d6521261098d42319123c03ce130c6dad68a075992afb314b08fa096f7a8c002075a53d38fe8acf74dfac825b6a9ae8c9ad34eacbe55218e070cd38e9feafbe0d4382e35a061c6ca98b40001088001544000084008010800bbd22250b52a28b4dc1a357f650dd24e0cc4724e202d07858dd1f295f3251ee90152ca02417a5a48162e2e4110d01000847024810030164a0040e0a264bc65300d856b64d8115e3848a40a4e0b59880228680aa1803a0edbbda9915af9cebeeb1bfa7590a0e010b500c04c2c800ad411c92c00e008f4a243d0101612123e802c39a1f3f65c640429e954344ce0607593da2e88948e9450572b41b840f036f27),(1030,[0xcb9a876543210],100,0x75d2760d6f8482a3c0472a828824426885af480ae3c032bc42000a90730003290002144031d3c0d559f74797facd28935841388159de7d0a69f0bb9033e4b2a26000200a010442a094001010095061b31e471341d0ae362c101e8ad630ead92c0d48876f0b09228420d8292c228300143804609331e2516111c24cbc1cb3cca3036c4fe3a83bf2d37bfa3d8d6744a4de84e22634c03f3e874b313c2101f5bf0b01de089069c4bb2986113dcf06d8d7d631720a83e4ea06f592ac81f7ae9ed1f8269e16a68fa0f4c8be74f9f7249d0e97f99876949262804012820201001480044149c768ea859088c986a23b9aa40d79b96521d0ec29e81a38a499d2bafe86c89844ae80ac2988401813010012b2240800084d59084a81cfb4905d1402f701040c034c5876a40050e1cea5b0625030c20c58f41544032d13d4123514048d004e0624aa0860240084891724c31f88241c11a261802ca6325f98389f08e4efcc4efb262dca272395aa21a0b),(1029,[0xcb9a876543210],93,0x1aef5b98a4c3d25ba200c93d22de41cd0a5444944c2d1002600d80102454805808024b7cd9baf67b87a613485da2bf9a0ff14d2b7bebb81ba936906880444580000201002a0234927ddc525da58617b4292885112c448610674101f50f600a992a8e0201d025ed32a0a689162a0184c024109628ce33f5c64ba3415f4f7fc98ee759a41951f1d174248244ca4a4a4d9582550c3801287dad28b3292a828a9ec11dee4faf9e3ef640e5b933d12424a08fb6acda920ad02a897a9c7140097d928568eadf23a8e106601910211200400c20000540dc24347127546b829e5cba6078a2762b1328dc022300813008d1b5ca396ae507d9e405004152041d45081040100786d955495f101721411556ee1083a91a008cbd7928002178954650134c719a648c4c414102428a022800001a8329a5c465e10ca6832d90214621889e216932913f1b39cc80a412b72697a02b681e7268e),(336,[],68,0xb1d76cd7aa2b15aa490c4440a4f8224f002b321bb03009d90afbc9bd8a2e655a2f52d55fb3a226f6e1697194041048820c4401469614ab724b2a842e439024924073b21a0633c82ac4800a156c18c3140234600e21eb8d9c7876bb2f0ff6818459feba8b990d96b7900856de26d6d1de356002d404d4b268ca4d76196416f9db3b94d22a243b64b4fab85d0a9e27e3e4e2040000400800400093abc3e3d37f20ee4d8be64d3fc2a50db4c0380352de735a0140d602c08150106040a00e8330081671a33021f00512000d9d87053585fd23612ea309010000060028618721069c7a108129c088fbc165172070e40060691129039d08d26),(322,[0xcba9875643210,0xcba9786543120,0xcba9785643120],43,0x54df4eff7bf394390905ea010010064287935218d061ab181908e120008c15b008056a7d00622d854120353f81004080200552b424f961410a6ec3a12d5d0d59681b4c3314422b4a11cbb15f2f0c15ab9bddcfd3af0265d39113f252400200000181acbce0f6d029851145e6da286dd1a21a34d4848014b101664d9b9720216cc20bbf9a6165428024a21300a4e20a209a7a51a2a798d43b29a71e79),(321,[0xcba9875643210,0xcba9786543120,0xcba9785643120,0xcba9874365210,0xcba9874356210,0xcba9784365120,0xcba9784356120],17,0x4b10094ce0110aed100bf000019c0582e612b68624a93e359d05f0670dd24963ae0cde330812f8a601485a9125040431b41219035064140811035a34755),(259,[0xcba9786543120],10,0x3705188121cbc00116d3f860e6c7960b702933ce5980000d765bed28952c161322078f974),o 84,o 81,o 70,o 69,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : ∀ P ∈ p4.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p4 (by decide +kernel)

def p5 : List Part := kids [4480,4192,4120,2308,2114] [(2065,[0xcab9876543210,0xca9b876543210,0xcab9786543210,0xca9b786543210,0xacb9726140853,0xac9b726140853,0xacb9427160385,0xac9b427160385,0xcab9438765210,0xca9b438765210,0xcab9437865210,0xca9b437865210,0xacb9825140763,0xac9b825140763,0xacb9428150376,0xac9b428150376],149,0xf73241f2977c683012193cf623540765feddaca0468293fe432808901c16080720906c00a38a458363000080b9b20a114c2846325c14b82101d669c1eef6f4814c42e78645b1a0f3e105e028e1f28fb219dc72d5aa35276d34c0b0ff04060080804a0108902464032102444010c00c794563e9e006718a2a1c8d0614e451a8096200045b0a832d58250aa4442103a34c868b4b3081059c44916461c1e586b12aa1a33049301870a54111510098c0d041423080f24220063300606d7b31c6aad0936006cc6553cd891247d91e42276a27c3d7a810a409c875b0402aa63f535baa0cef800040180a7eb5020419dd60820027e83ca400fa602b988efa5f0588b43157fcf669bdfa80068f4da95643f44bb3baf1031cf21df61f307e3309f8a3ce07f4bb21bde790196c09245205ea2248fc3ee0b567f2901cd3412ae4a080030000881101014000100000040000a0840001a33738bd47166149b640bc3143873288dd886f122e510b058785866001d0946f298396a0f9394998a3c0fcf1538b91bd5352cdd2ae733d0010201844040022030001000182018a122400d90ecd3093dd4440e7cc37333181332042debcd20109224e6451173f8e81d21d6e9c1b300c6f9c83a5a7d6864d51341d4937446fbcb57295480a80201c608b5013002148c881880003004592a34c750ce8814e608e50b0890016dd65884da8c0191a26c4055a5113412a4d63f033085882e2f712cf080b13355b9cb8436469d76172)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : ∀ P ∈ p5.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p5 (by decide +kernel)

def p6 : List Part := kids [4480,4192,4120,2308,2114] [(1282,[0xcab9876543120,0xca9b876543210,0xca9b786543210,0xca9b438765210,0xcab9437865210,0xca9b437865210],211,0x474d0127e9c4431a9252d605d014f05cda44e0c7e803cb9e31e89a4860864646000923240890561108043ba04c94902800f15e17c2b413212727149a8b1910c9350480ed0801922505508da004200137052140fcc063b2a47279bcc008b0b506cada43e28420aab14234380ba2740b8824450a024e06d710e4242224b8010a01029cb68794338100100018a2008623b09901c48803200100c2126000000044498f508d9308410e822b89c45dc008e48231cdc110b12f00fcd4291040e412d51174eda1200019a849067355daacd40452f35a44800c1c701400102c408b044c10414458500460a1c130133b194c94f64060bd7308ca510e9f527493937420a403e8861938800c402cffed5b418ecbfd81826735a0acac1f9a7507044e40445269076a0200337c561f4f08c972a3545303dbcf02614692f0392b0079040f99c19aa0ac2414cad31ee17dd4d0de320a0101a0e90b0e3af8988cacc028653bcdfe3235504c4270c4212a1f99630d4956d2294657b4bbacd7212498ad91109565a1401562b5eaf473397a74607f817892e6680253ac1c2085a0c2e3ba5b0129bd6f37a80d178508f5ed4535a1a8119de27ccf96f6c9c18e1e9078d11f87d2a46aa3c8c00008080080000800202020008080000b0021080000000080440823b61a320fd5ece32869da3fe72b353295838e9bca8ba64c65545b9489d32dfd361a1b626835115985a210222900ec92e685f081c46e0383092bd4d81868e2c3c7be0f6678092941e2ab5950829901850250220000302200080042088000200880810900590c0000060b10a523883199f2bfd684a0b20a3ac8e6482d42cb049a7aeca3214a321234baba1731f4cebaa08dfa84510958b05b028a08f27c052624612ef45f671fb3cebc5cfdc4a78d91ec8870894079822f5f8248301355108010a2c2007f480014002569ae059600040098800090b1a00008c8c1e32517e0021bb52563428a3a412e1355ac4d5fc2530033bc8de63cd0156000c4890f5f1010084003ecab848062100bd132c5522a68a337d99f00d2f6eb25d7723d8c352a251b4361)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : ∀ P ∈ p6.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p6 (by decide +kernel)

def p7 : List Part := kids [4480,4192,4120,2308,2114] [(1281,[0xcab9876543102,0xcb9a876543210,0xca9b786543210,0xcb9a658743120,0xcab9875643102,0xca9b437865210,0xcab9874365102,0xcab9874356102],181,0x18f813e67277df4579ae4aa77b1f0e2500a76f8da93c8d80842440490a09c2ac0283a40086001050009021446019504ac1a4b12f00a08a8ac05d7b852a582a89101448880cf234bf4b6a1b520e9571a413b3818f3cff5b2eae889ab0c09a3cb1f755a33aab49c3f92654471c2360e13c93c22400803052300400037048402926800a484082120884a20fe112084632d63d2460181c16c91c8904f1c9680290700f5ce36832a4dd1501e42b55a24d190141da7231d6549040468840515261092a2280124825230010054892034361994808e17468b112a2ca5a012806a77421953b470330925ffbe591a20c0dd49b24e42426189d0e362ebc7d10a1bb1f28c57db0af4dce5439e509c63099279f7558976dd84412b7d19a31e0a5155f12dd012a62242a2ecdf94281949e508732939028c51152c93ca6b8d4d42e80115f1dbf16432feaef5fcfdb3bcd4af47a44508a9a75e8e0372993bc0adbfec0ce1ff3733a4a2b6e0e51b3c9a143e228448e15c4b68c33c568845bc18e295a9ec99f8a91f75a009008803c00002081800000810410850000841000d024e833323c0ff2ea9ad19c45e2d24129538bba1a008856a90989db80ced3301a04b4b70a1009820fa0dc2ac08937ae87ccf585431c9068696bba210492e4eccc658d4a16800010124c0e10209044804a326a240411ad000004281051ba2805030b24c9319a34a8602a03c62210ef6fc49647eaa300406438c30060c9091301529029800c7348604268663adcca9a43dbcc3ca6f81a4e11a9d1d2c9724217a30055c40200071022444589cae1810401588024430020a3e801598ce9c770080c518128201303b13b3205a0083249b0d2f177440eea0672f94791b8e3da18d04649296ab0617449e01dcec2143948b1a81eac50ff11fe8e55ab18b),(1156,[0xcb9a876543210,0xcb9a658743120,0xcba9658743120],162,0x738b79a2dc75adc72ebc0c89368979823d54272d903010c8e50023466ac0748280401c0040ab010f4103a24d82bd6006004f601c0aa3f0d6445131200860794322d40f74f962411bcb62d0aaa0a60e2abb1df4a7b36939887820bbfd725149f4437a41d713ae82aa4400601088200404418d5a064020840888504c550637410211802c760608a94c65a5c490c8e513d4092719745260cb31b32320101a24d53e0558ca0608a091ecd0c13ced414c3007222c210060720d4a5083cb844181b0c0a4a4d1fe23243614a38336d665eacb018969dd27dca6e9d4563ab9be15f13d974c4b4e69420dcf02b849972c12e0b74f20c89e404e314685e29f909d84d10a9819679685a244b14bac08225aa18d124796c8f05d4bd670088e00e30d3b1638e83c06e3b71b30428663a8cb3e12e427d101fd8aec91d22581e9e74a9535aa6cae72418533eb8bb2f55604b1b3d907cc91c613250d088d381300008404480040000380080080400000000200003e4a5cca085603fe470eac01876a05006a5d2213b8492303325e5bc73e87596bc0904bee136050bcffe6e567a897fc714721b6da71ecbc474c9fe231e81021204822aab002018000444007201010406120423622c8234512ec5394ec0e0d2a104181cd2413804021a84c81501f9965a1d01087858228c269a89040c111b405a954a6664d57e40e440ecaa578fa59310a1514300504b28c1238430000a114146619804199482a527018d34cf00165335a050068041804ce4cb5aa9fbe08e6b43f811503eb26bffb29a507fe28463fb20b7f6a778dac20e8421423aa803187c4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : ∀ P ∈ p7.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p7 (by decide +kernel)

def p8 : List Part := kids [4480,4192,4120,2308,2114] [(1154,[0xcb9a876543210,0xcb9a658743120,0xcba9658743120],156,0x7d9e226da0bb44c6390f5fbfd1ffa40ac2fe5280480403d0c4866c0001a8646a11fc221422303072643e80d29208214185198916002d9a09806cb961ab2d6377807dc4688362820feef2d6929e9973516eb45f9f23895a2003302a85044cee6bc6a449083000000dc80459008c0910641940042008322a64ae05b8005f0a69d5384e512c408ea5e32182364a397412054124a721a46308c40aa39d10c8960386a8d301414400a7001d44807516e432c2748d0305000c2bc1ac2101a803938006909c50aa981e61cbe5607c48748354a78b603389356cde76af7d15fe0aa97b241b9ea3475b3e37d9981b2c62210d209c0154ee80c71380524c18bee8f0bd2040cf88308b1a0452b680dc1a133e402224e47c8d504828c7d004cb3711ddec5cdeccaf91ce83b6815e1976901e749fee2255dd7b5d8b1da2365a4cf024770dcc8957a152127ac5b442dd5a984800a03c09000218840000000c014400024810026dc5583d028b02420c4b203b09e983a4da42c887504d8180dc6c46195b8b4152de0af8f11668e92e20e41e6f6b546701d2286a1e4ba78d8a369300224e04420000810030c8c40001200000a004192dd80e894139c362044313078d2c200b41c1340d91913831c04242204103119e8698c3481701e061fa204eda200c45451eb133758dba61bbc0547ea6b0946198127900011c9a0815a400182c149f148436004054406c0a48220d10a5206e3918960b3a46ae0e271d1440bc0325d10b5c47c3ae3e7b1c12478d8efe745dd288b10702652879f00c824),(1153,[0xcb9a876543210,0xcb9a658743120,0xcba9658743120,0xcab9784365102,0xcab9784356102],135,0x54fd726ef7a7d4a5fe8658798f09ba4fa8b1c1420051024d7a0c59860ea02850825408196ad714792001430cb200028240c946c670169052d2df2f58cb334b043054511752e52b4433167836ffd3992dbf221d6a391404200005200430429c0000094510800597278932f1a07719420486620935889eda8e2d35d2c872c23634810548caca0146036af1e4425093e46235001b5a29b29e01b028040003468015031152c142a088c34529c19edbff750a3c186fe391187a02fed80555cd32b803aba3372370daada946f101c4402be563786c81955576ca140a5c85f4a33fea3408d1015722472699135a26b06f6c6f097bac0bcf1a93d95c49f64fdbc0d4e1f5b09349b79eb4d9c8c17dfc2b2f8451a46bd65f1dcb8187a1d413966a86ffef10192000091918010400001528000084011580953e400d0a502197dc502c67a02558b6982ff10998810923477fab0357e925953b2413e0b11126b68ad2e01206e279db704141001e1c980622168104004100d400833535360004ce220102206176551e0274fc305b7c01088d020781a0e308214487e041a005e924c104f70c7731cc1da7471312a80504401030041c201602f4008824811025c1415d9f97378102122213a626b481c04fc2c7220d29e8bc7330bb04980b77930433b294ed41aacb914c5e49d6d31b19c0f),(1044,[0xcb9a876543210,0xcab9654387210],124,0x4ee57da300ef4705d0ec7d804a42b3a0c830400a28000242862c6612424b42e204819458549fc00384390880494a43fc119f655436303a401dac05c34728762e2f29a02b30a9bc697aa3649c4f9425102404849080020700458014022081027c008706767d1d841ba748a5d4b09a6b9121004204b1b0943000c009420fa1d5980081c2893507254a8ec0422e00e2807676c15728a688a955013b19e3b2ec948a2401860eafb8b8836a98d090324547386983e4192464c28ac159a1eec7240c0d2485906a99c48bb0643e4a5899284b127815875da03340029e212e052751d6b3c969993408444b27c7840e0e029f6b8db5e5c8193f3c25dc9cb0c2e38761bbd21478e8382346681810008c01420008a000000002000000346a731ac8dbfd54aa1edca699d35432e4f6234e3488611d78b0ae9cc1b1241a9ce12423c59e0550c790651b2c6e9400000030000001010041000a0a000082deb21c886a498aa6f8c31011143eab2db042c8463a6034df0e42b071450894d4d26056787f43f92c11638438d1a525081542c000001008220200805204a1ac5c0941b061443d4cd0dcd2d01db115642bad28237deeb03b69fa7248ef602b356b502c52ee4cfd85848f89c28),(1041,[0xcb9a876543210,0xcb9a876534210,0xcab9654387102],109,0x5a0881f4db9cebaa0e6205221c69d0800cf801522f8418464a8c4000107f801395228054010082199f7475ff6c293c29db6f362158d3e3c0a972752c308906be8ed775ea0c486400e192004828941890120490a49ae8400061a08b51296c4bc820808a8182130401d849590314ba909314d98104a825430022c1322909270922e4408ad464a8a9423b540ce954c72f14b6494073bacb31c739706b6758847ea3b61271e3700665b3988125e08a472dc244736e3d0306359552cae6d4f10dc5ccfb1b4bd539ebd2af19e0154dcd131e0401801d88e2ec71247a0b11415e2438a14064a23b491441120000800580000400002004040064e51b2c93b903c36caa711c06276398dbf80b9c461c1c622a2e0d7144a01764651dc4b7112533f2230900010d800420200048422086421751b792bece8ede39b166f14805a81808845a20e639ec4720002d1afb4ecbc96742ea7ea92cb1ddb6e180406030a200143006320c01c0707178a2000a054e74826c95f24649edc47ac301e4576a32751c439934020b0175a20546667b770d),(1030,[0xcb9a876543210],101,0x5489c06627d0384c161f234bc00e01155204d1008cc00a106a688185504310678809952a7cad6eb329a256b01b1e209e5e7251dd04e3509c04ebe6c0d43c1e2204e0241101800a58a0610016c2986e0113d3a7853228c381640e83e053a415e14181808502102000010bc4da46c01ac5298a5c721fa5019920888520c0300a0d004cf9293db4731040bffe05fa6aa405ea054ec188caa86308850a5dc0aa8515ac0c1215073a535c54a62951589d1559f2f6d7d51ee83434c53e4b575e2d2612d7f3bf576de507d4ac427880bbf2abde066625869ba2100080a01200020080084080002390a2ca23bc4112a0ac00046c988851ca69ba1bd1a44dc623d8422293d102e864552312b35809c8031c04020021840510012790b3a216d2eada0259136fb091895a381ef843d00804020c16c4bec724e9df3ce4ef74523d900a08c0400802888c4017241941012810b80e803b0472040b34e15dafc1bdbb25bc5edb17b84796482dc89f0e64783502f730)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : ∀ P ∈ p8.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p8 (by decide +kernel)

def p9 : List Part := kids [4480,4192,4120,2308,2114] [(1029,[0xcb9a876543210],91,0x3e6c152fd844574d2de698ced81236300884080e661ca4007599386660228413306248b4c006fbbb2172de853bd410a5e1fd653a3ebaf05a6ec0c0e0090812c0100006d0830780b8846126d4ace200e8b404380a1390e70a47249d55900e3b487421900804e40104ce1096607b49b4ba2335107576d5b4822b4e5a52721488852d604a5168db9a221400c1ca4a14e513e5a3a28203970b346dd33f18199fe7ab07bd984e4760a18036c71f13b2e1e769354b896a471c89250f156b399a5fe189ab10010050001000a080000028cd4214b5c51c8ae5d62f6295591cb73688ec614ce18708747dc760b0efa32a8864085008908080008700206812107a6cc842d9cc1a9b7248a6a4110d91c8e9239b5449a1b570e389094a99c1bdb10fa2100e8450220001080940e83948273083150984b605e28872e44a7b21d5a953c3bc04134331208812dba73f101a),(336,[],82,0x50e5dd72d2f49cd0d56301932c2121b842813d00570a10573281891a30128d25df35332b20316da83c52220be5820524c6a4f42400400108230830830a06bb2fde14263cf0083879a41aa12155c058f34012077128c36000a12418060c01344504c6030419de14f9fb9c3b4944bd461d73045cc33ed14287333e1f52b28694806a0c4721886df0778ec02d0fce3508749cb713a016098f8c3201f51bb5ca3900abcaa00038cfa1d986407c4a0a030000010a100010000a080900e4b100e52b443048673a520b0c2b18a2fb1740f3a6fb5125732ac440901a2084c9242000220100000494c52070038652032400028205b89e04dbad1afda14dd59ace1b88dc240032e745440452101121efb30220a66c60792b910aa624e08894ae94d48a78147281d10af6fc41b960),(321,[],77,0x15d54ce62c86e124ca0840108f20bb91d0aa40152052845800002829154d233575404521df2cbcee34bcf91a3e2724a080820008b000a010208038c7f0884e703248e2c111326443485423e687800d00888907cb0457101787bbb2974104810249a89112b4f7b0403d51442008e030c9c0b80afa1ada8e4161ba57b32b0643a9c8635306922f46590e3de4d4a01344e920fa0e6a6395da65a3b3e31a75850ca3d3fbb89b0240141000028100008700cc412f19c120cc423c002241e3ac10bb02c6d13d035fbb08add894a2c20028902210046001202234905c622f8c28b204422183173374471104720df36525b1b0d822222366602999087028a0a804887eb124a87a82f510216e2a26932802d2dfe2c59208ca0b13695),(304,[],59,0x4be3eab134f85578330e8f01b28e0cd19e001d80240c2ad788f0ca6f813d0d005010657dfb1880040c08385c98edec0c36c0042a88c4e7485410851c0016bc042124144d49082039d354e9e355e1555f1e52c2e3d44c2a9b6174a31638c4e98d303d611ee565de0a11c869608825fd9440c52e501e993b80cc963aa85850000012102000001d2408257a62b216543603ba6b9576dff5f0c303921020b021000014231308399b2da0309a193603126b8c500a3f81ae0a8f660008bd902464a3ac44a0485b0022087b1508b58e447f133a8add61fed824),(290,[0xcba9658743120],46,0x3fe3d313e0f7b2585b03a4d522009051202ecd2e26952fe268fa94c969c04000840200d825f00212a0d870d5b456551d85913a802808493311e6a4e4e7fbeaddeddc23338107020f681733000746456296f0500b07b5477f6fa729dafe2099811baa2011002000011b12c2592940eea1a4a288d352925527a010200a025409b46b14360cd8dd344d122d4cef066b65390e410448a5038691e44800bc42535928083a7d002e8c78),(289,[0xcba9658743120],44,0xf3b48057c84028744cb8d4e87830005200220ad49388d4f41a0c9c6a08080000484e44504e734047070e8ea1254842107989a27206f021dce06a774e1a20165a9684eb6cca2f16f15728f84da903550fa1692e992ab6e32027322545f9e001100000c0d8c6bea60057e8aa2d0435316636f9c11050818021042806020c67a105564f80b0419934df0e5a0310a501001cc635a8ebd66b2ef06c9088ca754cde1),(274,[0xcba9658743120],37,0xf795ff0aa0252014ac6e06fe028713592d7c5f6d6d6aef08000328038a1f00b1c54e4b111c00bc8151891003b13280ebb779714ace90fc414928201d3910aac67947b19b3eaccebc31ce92af84ac700000000008866b328bc8ff5ddb3a059bb4e12a080800068f872a0b7061a884b1f5413baae910540020122513d6bd18e820cf583ca48fb6),(273,[0xcba9658743120,0xcba9876534210,0xcba9658734120],22,0x15eb86066022e0390019028313308700c08158250f0282b1c95518194e8f728f168f1182d0b9e064e699834206e7a800001256a72f52fce23fd300008702490151b002af002423024431017502d89702),(259,[0xcba9658743120],16,0x5fe71e046168d8a82f011806a738430920010bd8f5f76c37100307f80420b5c5cff90200d8cef166158f22820d65c854a204062058dba9d59ad2),(176,[0xcba9658743120],3,0x40cc039051c2b524139aba),(164,[0xcba9658743120],3,0x11e9a80e4a4d113c16316a),(161,[0xcba9658743120],3,0x12201999e70a51603121a2),(148,[0xcba9658743120],0,0x0),(146,[0xcba9658734120,0xcba9876534210],0,0x0),(145,[0xcba9658743120,0xcba9876534210,0xcba9658734120],0,0x0),(134,[0xcba9658743120],0,0x0),o 133,(131,[0xcba9658743120],0,0x0),o 22,o 21,o 7] ++ (
  kids [4480,4192,4120,2308,2051] [(1282,[0xcab9876543120,0xca9b876543210,0xca9b786543210,0xca9b438765210,0xca9b437865210],165,0xcb131f01a83f0a1737160717b48ada99190a69928c440f024f141148048408208980114c0aca297474159a03e1024f44af59dcba1801cd6108a1a2941452c437a8032c81224f42ff6cb05c8a022483686207d3cc18bdffbfa711952b57a20523bf632bb1b42fb400000002110018200000081100021401480808a00105460c0770000a8325709c7332ab037135878ae8893793936bbf7111bfd145a0b39b0ae129c871c36408c0b00140008d218989000ce923080518000848a380585aa541f900b1b297631086e699942aba119023c29b9bc752fd6fb90c097de5f1eec78a857def42694d0811a81929ca692786ca19bcc1c23d03103ec02513994b402629a45291c0c52a129132558f268480a669492558a8aaf58c50dd62a3cf217903b5cb1e4477e8e92437f915b2fb634ebde5e82204948258b477dc30b69641946f2e02857f68b037c0ca80c7b1cfba2fb6c60a85298af1eab9e71da5c48093f24b02000004002000208041000000000000000884000224d2175d0433cc9af86531cec7187caae9080de04937555ed933f33485aebf52c92e75611fb41e8f5e0a937564460c090e5555e8468029649e4d2a16ed92a10900020022c40c4080190001c00000620004024007a4e4cfbe019a9de14a11e70170cdd8c5645f00871c3f372877441cec54a9b3c30d99770702d06b0bcd30ef4281937ad5b7b12d913602269e06046a1f241807000020080c446919884878102840522420150f2ac72e84e29301dc3513b934144c9c1c0c40cb10d95c2eccf66c63c665a1dcad40e964edb076e6b38d608a7e2a9b5861f8eaa08293b9ed29507c2dd513)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : ∀ P ∈ p9.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p9 (by decide +kernel)

def p10 : List Part := kids [4480,4192,4120,2308,2051] [(1156,[0xcab9786543210,0xcb9a876543210,0xca9b438765210,0xca9b437865210],129,0x1839ecd66e80da36e0e31459121dc3ff115ae8407386012070419a387902413e6502829482345e4f8340102200325240c5bad651db887c4f8154382a111dc35002f4b065e5bf2cb731fda72da1a9e566fa65008000020200804492004800401160041e9a6f1854c72911847dc0c798f10a42b855e067651942e61209603d07a1a76ca305204348e07c28121050802e1b6c012059651c098980abf0a1429d680208582e2f2692347e9481318e35e41bd4efea6032b2de4760c1e9428208650104aa428a7c84a19c02a445586969782555a8c41bd3ab8d5076a090b7df0164ebf0bbde815b722c8ccf78c768a114f1f79e03b172dbeffc9787a2fd82ecd91d6c27b7af5bfb4bed7754b8c1974bd0732d3f6e758008100411010022000008000401000005bab40dd67874e4ab45abb3b1425ede86d9888a3b8c3327310f81d332c00330ff4e70bd60874f239e6c7afb2e17d23eec480928010002000010100d4900400e50096928dc5f70cd64f506e1515f17d8066885b5fb2d1a3b845bdb4c812e2d900861a6b5d7f4ffb4a04b550c0d4c64fb213450b90c6000002040028021004a086340410179059bd9865acca54d5e12228e123b40344109bef2bb3a06050001512223600039983a0dc7b440bae8c63fbf69e7),(1154,[0xcab9786543120,0xcb9a876543210,0xca9b438765210,0xca9b437865210],140,0x454f8e7ccb37214c7dd7f18fc9f6b6289920c00c3410ef6458018b283c109d08a222da815724b090011a65e045601cb620755c90402dbb783a058946c359e943415fec31d41f00c0fcbfbb2318dfda43560ac007294de1d8045028104204018008e2020808218000303d0ac924f2db8f6341705d9f5b7ce1c0d022992d56e79ce1682930185116a300329e8554130424b20624ac4810304451a619018412020d28a09209250328d8ba9024986e2716d82d7d166e697ad93a722cb6cb72e28c12e7679a08ec307f2c578f0da0036b4e422a9b6a0a3d113c222f7202011532e3ad0f194250580d371ad409d168c2b600ec058106b2b005bf99227a616816087b13c41cfdca2e7fee9c143963ebab4ab4fa464530158ea9d2c78aa85888cc2eaae5224ed89b36b79ebbd3308000000004000000800040002100009020f186f24aa0208192460e3847d9699496c5551555f94c4bf9db724f7f3dca482eb10b54b63c74f43b1eb263c2a888b810461440a4210201040181057000008022620600820898c7c5680e028308a296e46019c99d579a203675285be270ca0753416c491968f76d55066614829d46e1a0a2ce5d54b8f9fcea016d2835028000a86b246201004040a589000806282e42bb14110d399eccf0dae1876286670d64b613f2d2a4130030309c1f5205c3b479519cd15a427db6dc45cd6ebc62dac9ac106),(1092,[0xcb9a876543210,0xcab9658743210,0xca9b437865210],127,0x5b1df495744068e80c5fc76834ad5914483c0010125c85c01496a69b4d0186006a027b1b5b46d07fc292220825e0b3c577703ebc5049c2080652d750762bde415987d0b23b6cb12977f9c41a718b4d64210a80044000a0000400280050060842b942e243372e9480a6d5aa8a4401e74a1150762096bc1e184b9a52d28cc38a469482a0020080a8284101542001000262d6ca3cbae2f224292d894228591f3b27fc1f50288f8d7a29ad81ee91107644b4401ad27ea6995056df4f05ad87f83036e2d8502216cf41349d51f650710817ae808acc03923af280c0d1831f21fe7c926da2bd4ab016e3ed9830d7d023e93453e8b150045aadb5448114350314d1f8712a1e3f710740df7954aaa419169800000004000500000000000000200813cdc83ee7c184deddc2255257e11bea4096f33924094aa34dcb3287583e3987a6d2889616b9446dd21c2939a0809da624103080621280028400110110240400165f867c198887f2916e59c54b03e035ef0539b05494c340acba21f18f6363ef21b4373e495aa11f092b93995cb43eab31e61a244500c00400810408054008311c21c3b650fe7f13e66df3afd15bef8e18d4166648e87750ef15f43063f76a766e5e9da1b772905553f403b66540a31),(1090,[0xcb9a876543210,0xcab9658743120,0xcb9a875643210,0xcb9a874365210,0xcb9a874356210],117,0x1baf45991c367242651b91f96cb6298a20406e9260b8a0146105b0047843a8b978000c10228414e08271883d8b3e687a808c3282c1127b4d872de4483cff1b42c722f5046d8602e910c8100008c00b2b230a812854004000bb57c931a00024c603409c551d5471baab88839d0403214981804bab86009861000006600cc21200884c5092692485aa9100d3818b6ce2910d3823e943cea1f3f2d0189f50d4ebca90022c28392c0072126f59054c8d6863d9ba591a8344e000a0a1fa0b112e7f22e00034b5b9622003dc86b087867841e2626bc09f1b5073fa4c8cf2bb3733c4a591db94c82b88c21cc95b61b7c34efe492cc8590fdce8d5bff6000009040000000000800000040006ef2e809f35ba9ae6d3b5237c5f77481fe53ecb2bfe4cd786316d2e3ac72be7c9a43fdec650148e97c0e1e1a80900010040054002026b00000a008722b766a91a1110e5248622cf0569d922ce96853c222d16212cdec81f16d3fd95f764f3ac09837e6b0d60c60951e04408103a83003a01401260013530654ca60c2be4a22ce5990c61b58b84d05e63614b25b9a2be43064be3cd885d86ff4546cb88e233aa63d),(1030,[0xcb9a876543210],93,0x2f8374ff0a30e01a60853ab222150004c11626883423c0822d1697d9070e038c1461d3be86350c9de83417e39b4d528e23aa17efff549464b37614200000144780840414802518184ba24002120e4d1a44a0356b7af80e1e140a181c64430002006828013898212888872583e0928c36003626983600ae8fa44065d68db0e246b0c49335304628c8ab0e82471a8d36d6aea09a2aaebb6747630202b2a47325b6ba35a3aba434e08c369682ce5f95168b5675e0550fbc60a135cefa652dc0503a999a993be4a1000008010000004401010cc4b63c88a4d6370ddf90839800e7d1e6ba4a34aae1201485cdaa68c9bf1d3c0188dd4400110c460258819414052a04376310854929e15a079286cfb2142e5e684f124090b05692faa29b7d82d4e68e6ec198090216020480000080464f9931c747670129a8fafd0080790d07375ade652287a9da75778245f76fba765fef8340),(336,[],67,0x3aacea0cf653c1866c81b3e3470aa800960f4002871a0a2ee83aa17276d5b42fda6edf4d36a0f31e36d1180104000c40001154fa5a5ee6111d85449283e8dc822f7f1a020b30200511202047b899f0fd1459fa67d5e1704bb3cb2382873435aa98ce83080e21c1cfa2f0209a2e736d86479407a611044c24694f84d25d8b2c2030563cad758e0f61ad8dc7f6a323d02248000084000081a8061bddcd75f200b7669dfc8d2ae8bc316690963f29e50a3210016cd812420100983c0000d816384def0a604412a455fad845bad3e0457b3234ab40210100408000c891180bcbb5cdf762f6b652cfb03bfc4c92685ddd4facbb7fdf)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : ∀ P ∈ p10.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p10 (by decide +kernel)

def p11 : List Part := kids [4480,4192,4120,2308,2051] [(322,[0xcba9875643210],56,0xbfac5da779d8f5140de00a85c80f41a20804023460100d7b800fc07dccaaa26a33622a0000821a20008006006044d53a1b3bb105209b616402502092338880d9a7476dc873637c1ff9b6bf434bb81d09e70f5ee25391e21106e160caa8be26d0b41f709d374b0d611f45204b3c422a7ccfe39fb0e3bae200080018000082f766bc26269111f7055e438dde48269597877dc9291400a090c00001c8300f072f030ca9d954683493c22ad63ed2cc33c2100c7118a5648027b30a2010027fc8ff6e611cb14cac2389c7abd200),(208,[],20,0xd28bd02a8be55240c6ef013e500408719d5d184009835366c86b36e8dc4528190440ba907e2836f635f6b02200511b810c7a99dac404a01180b8634b68404000886da647db5557589),(196,[0xcba9875643210],12,0x1a1000695ed9c54a600105135430a82fa6a61dfc29403454ad1084958431f4a008777bd3957028e45fd2206),(194,[0xcba9875643210,0xcba9874365210,0xcba9874356210],7,0x5e1a4aa1b49680005e03da60340f834132d4900042b100d9066),o 134,o 84,o 82,o 70] ++ (
  kids [4480,4192,4120,2308,1282] [(769,[0xca9b876543102],117,0x5eeb327e9806af152dbb70cf1f18c490289cc02c2aaa12818593c118111132a110089c82aa2a939040762e6481b68bac231e8954fc61b83b001292223437c9c11dddf7207fa401f08e19041400924040020550073c122404275759e12d15c8ec8471841c0250011afa435b4d6cc2208a8c3042748d37005482c50120c25766800a200002035d1be050f2d9ed440b9e0eff55d695a72ba7876b69c74968fa4d099a04648483b02038ff61f73c1a4d25dd53a6cb5012c66440da570c3775cb62a0c77805561058f50807bc04f2826a2e62f15afe16bb20397ff700e5511666c718b934a4c8ee61be0b6e262672641b2f96b7e37bebb030828e640004080018000160000040010908012dc73dbc31e540c437746e77930696f299836815a781d594e4c909b46001e4088d49ed9d06249407654da994938002e01a510811800102ac01611202c3e8ba05528b615605621464d09a0859045001891915c4b910c40468534caba966081233dd6892146ab401b74805951a2680040288c080820b40008c52532080f89e0a19fa2bcc38faa03e3388375f5892caebb83ee92c30878a167b16a981eb24663241),(644,[0xca9b786543210],108,0xfd6903eb6eae9aa08c35fc76d860103900096802600cc030a64324aa7c08886014116a0208519b49938bbd17b4d8782e5cb145ccbfb1dc75b540bd3356d832b3b6453630008012820700008023088102041fa6c2c5c4030a93240a1569042678460908388d8504947562a4636840189010a94481e02048d9f8093be27464712310205d8b40205e49f63e8a27eaa09b794dcc8d5d49900ce40c84223d2028810beae3c21f90b6060fd209eb0408206063f3e5cf3858ca0796945c1cad4d5524d579199719bb8f77d89243f33ffbf9a1108cd76fc1eb4c6518c156173f22a0c5dc215dfe4547600e001000044002502008018020f804a4c227b049527d8e4b6344e971e00b64c929910658a3786a162d0e725e2718f3dac91b0fe525a800812824204820000100a1400040708838b83b4848844c24229c751128c08b11b2136048131c2704bab321199d2bf2ffa33a31797664184260163e30888200100388110832918e9c0831648c92db0238a865b46d147902d64c0420d3b228a7d7d028942ae4d52064a900f0f),(641,[0xca9b786543102],106,0x13631896f3ae5f00211f3b50ee310e08d4004d51a8f0d194ac41732c1d827b84a21500430894202359d19d76c1cb1524421cf42d585a71521d983786760072c8c24a518113649400260000100801419e99320480de0664e66990452b80c28cc920381c03b7843f2b016605ac1810f80a4601b2890e0084241489b8c1bd6a219354a01d1a63324367837319c622158047243f7eec5e6035f097d9837ff0edb8b01808ffb0e3e15115a43e6a41d2582a812e2751005612305022ec327537f1ad95e2daf83c115143fff7da3e50ba6f3b384a3db3a7ebb9ce8cd9fd7e9bc7767453e4f00c60001a00811002002400000318a5c7682086080f55c02ae7fdb1280274051522a79294b67021498c21f597c4b18732d80db39552b20050e1001006000480f0e482025e83012b5af0615ec2c04018549bd2b1647ccc852d94006132a76fc70b13218ffe5868a53171032c0840808e68004d0a0001c2021038e7dd944077a8b05d1a8835d2204d7a0b18d56be2a82dff968a120c9cf9850c014c413608ee2),(580,[0xca9b658743210],112,0x5952855a66bc992c352d4630456a004931d02da409420200d010429073948e2d405110391884016ca1631104770fd9a3af363138d988459759a39e6ba72bf717295624da5add021000224140040a0008824000024d2a5754beb4d3e484d02c1b6c0d814a1c15203c78c5b5a65da9a9ad43589031020a80c3848493432344180723c009d57e283b3b643054aa650d7c4976ea35d56cda1aa925eb808839247c8098b3a578778143387e5a85a7d56ea122f24d204c5373d744a8c3239649090290578ca00b448e432e3c3c900c756aa5a74996bf7f82b38061b1e802b80c1820959a1e499a8a2051a1c99419ac2c270200000002000040410000804801057fec5e749c57b500cce762014a21eb9a26045a00288a56113433d0fc5cda4df901430d1c790510b11c40800000488143406938008c922204277108113a9c371006bc1265902273c8ad9260b48c048307714c0416234cd150be7b6d499c30c92f882504ac081d264841880b40808a0052d052330211012a4124b13e41a71d0a90f10bd6812023c8adcd71f3d8a0127bb479def5cc57523646c6),(577,[0xca9b658743102],114,0xb534b4e827e8eba14204adace07c811312289a10a042560d10041c2048a81100096a906c626032f818d2e6d21611a46cdb444b945326852503202b95a668c1a5b5b4af06288fed02082008502008b8a03040a082241a55a58da1b00cd1841221521c70fe4b45b07a598874208090d12449b4a20645424b824000c3015b046591d472460c09062ee4c33ca836228080067b432939a442913cfda43780fc6cf7e01032564014c480981d84c549638e4868426bc2c0cdd0e18c83219288b5edb5b7f131bbe4788a6c013318dba0c4a35a787d34e57c70fad4983489bc9d5ab4b2ea44642f8def72ef47a7bb3caa228d08c983ce01000c00400002040000200510141dbcdceb8ceffb4ed34e264683d8f9622401684bb696239ca03b26c8a80b94c24cfe572709bd8b28e919ab582e0100020000000a1005008481283061a40841ed96346a2e1b1cd7aa6405e258d18f8c00045b0f22244891026ad78f39bfa4519567164501430087a0212011500008418a0000261a5003f3b651887fa5e20546aed62a7410afbab4e00447408061644a33301b11016b94faba630760d290),(518,[],106,0x3b2356c8312dd1293e03ef3385c0000f1102eb641f4503842c98f9ff2c193a04246000ad1034c0407f4aa3de84b57c88c0e6452441957ef1be1d8970d50a577f0aed991000c8410000902200114068d0b11a01e428db83b031c1a9250a4ae5f1502203162894e8818060c460e400102104023518001201cc034638e1a08af4622124e23f84f1bcd901a834bb186f38532969260bb6034a50793a3ea51157e9215cfe5718632ef3394a7d92ea8bb34471f237d825250c4ae1445ff94dc32a32da87450ada7f1bebd35867f2254dd50efc71d2df91998fa146e20d744fd67e5263514800080004040000100241900c01eb81940a02ef0c2a636c98d888251b7617ab100914d003a4e62a8930986385a0389f0d92d1888e6050200c10488a928028500d00400b632060098851179143b4a6c31059d332a8710212bd50c12dc82fc16cf954a8f136a35678ed77b18a0c464c4e643014010a05585f1c0cc4082c00c102f50c5681008115035a7a588c76b5620a9a2e1617eee20ca7e21eb406df91d4a),(517,[],102,0x14b58bbca8f119547906a340858cd2604ab8ce46800cb3420150c0027255040240590800f2ba0ab6fc1ce93d42c24394d25846371a49b105a87cc17380485a24281080800210a00a0000210e091ea05d0734847d97cd366bc6d86264e41658412812f594ab1d0148493018192ade04918ccb4c584e430d929b4081c5b1c8d0094f75050f4800f9f349be0642b22d0d98edc24005702b7bce0b7573211f0810a24e4e59554f1e270246432ee46ee6d90221054edae80b6f78871bba24488ab94993349bd36688bad3f06bdab2ce533e58e5c26f0e45e7a46e9d0300020000100000505002284300e9f66a792df0a280b1b300e1ca118a1c62bd25fa52a58501ba1d91471550184240c876442020c08c6012e089020d100282430865c87b84149a03ca2ab190f1d203195cd1f047c600ff14c12bc26dcb0ed16bdf429564a16fc020180039e07190003ac182989b331a5b10040007180099901377ee8abee95ae7cdf243b5f66da39dbb7418203272d03b2644),(336,[],80,0x2b9fae465efb5aa03db0494d612d19701f61a04836b286c286844094011741c38b4aeb0cdbe7fe77d35c25d2a0e4c1c20bd6012044001004000004171e489055e46939acd948ac17317c2a31665e48084831ec4138500101836c374e120641ac30ae00932d8e2250722f90add41bc2be135c15f896ab0483575d2a2c6f9351931a1581e25120ba07e8083b2cc78a0714b527cef682509745a638a32a1151bb623d16df3df2fb76d933980010280044882f202000530fc4b7893790569e1d8cc214eb3234405842c31a8256b70307500a0ad10211012a9407820640205984221440681978ad1e14cee0d06b200d512bd86a7d435c224ce7aaceee01030a84c20135205469da58f54b2d96085621862c2ca811b5e9888642f9925f825f5de0cb929f16),(321,[],74,0x5a39a1f7dc52fa67ac4a12831dd1000e05e32d48112801289058043ce1fdc6a7a346c4f4b2f3176ea6b7eac5668a88c1128902086009031187b34d2525219505235302c0281b40036e8626441040a81a04b0112628484f44416a013aa425d9b43fb17fa20f58a62c826444100a290844661b2046c80455a0eca30efe3dfaadb3e1397d3ba103bb111c3e08a7596a6fd19c237ba786b8525fe47710227c00411084000082120606ee39dee7f8c33b504ec182a429ae00928f91dc21144190b1079302220c012004084086007548af35c83c4dda06ac4d25c1620272441d201467ef8f90dbd75e4a88d04219113010340184ca8529a9336080ff117cc29f30a6d2e4ae54d8aaa13ae54a45b729),(208,[],38,0x4ed5c82658cb83a11910c0115b1bdff7e488d5555147fc2418001040849c2938acba4fcaa2d63d01328d350351348902f4446d76f00d7c18712eafc856328a20064462d5dc937052ac06627c93031bf290110000400122383c1388ee0e7119c3931ec221118420127920c23e922a400468193418a73fc11042288032b2b2514504a79c112b2761ec233),(196,[0xcba9875643210],25,0xfd1fa22608182cf1b3943022638167585800c0402d98899106052000dd62bc441d9340be343ab9a9500313171f915db4a4bd75329910000032fec5783363fdf150b00024066024361b20e09f856922074b4c940a01aee0caa38f8),(193,[0xcba9875643210,0xcba9874365210,0xcba9874356210],10,0x2b4190013a5b3c80dc110bc0021d5053a140345f9a8a054e47136081c3a71d541430ed4fa),(134,[],5,0x1a45b3f152022aa20faafa123a424c34417a0),(133,[],4,0x80f840daa57b4d7480b8f2c190223),o 84,o 81,o 70,o 69,o 7] ++ (
  kids [4480,4192,4120,2308,1156] [(580,[0xca9b658743210],115,0x1e46b1dfac9c5a9a569730a29dbb143209189e580a869802822b4600004122840014600700ce2b9a163d262f257dd84baa55fee6466e3c4ac422cfed9b96480a3469fac73ec42851040110080000078a0040000120200838551e45744b028a34cb30891b3c28e30acfab1e40c182092a2a5713b00841920821c8886159b2a255921816e780b8b184e4a104c889350c81808727069e72fffb66949330b7b9a0912f0957a790422c28e79e09acc31c8c42a14a53a3bd07b00924dc39595b30c15245bd660c09af955520983523fd065e0d8fa1243f104e3052848554a094202190a174c31fcb1c87b6b65c1a97d913409883dd83583a8000020014404004008248210082052d600eac63c30e1e488070c20705f1f250a384acc02ce9d08a095c50a60c1c7ee0df96ec4b22d2a0558005a4248104280009920501440c004f4a080586382d9cc5ae0b53720b7389090c108601dc89a24ab0e480e62a94defd8bc86d7338086fe70377f12a40195210824804094046800b0c42323c84396c361f6646a224b29a56940fb4cd14e60ee715948f7812236d253a72560fd792044ed6332009),(578,[0xca9b658743120],100,0xc52e58aada12af8c73b8f0978056888eec03132b5115a241a16293101126808442a6a482258df86328032c9f92eb902563b70c4b9d900c6f5c35a91f884050822200a70000100c00920001b2c8c4a08b15d2f629e20ab26c4dccd11014408013cb00a2088e8281002a8a2a8126a61e80001212ade0101114cc9488122da7213b7bf3594ef9ff80ab789a761e43ef5fb6294048cc7ce8d0ae1bdb0f18f02963d008a3b2f45e3e1f8a71923dd4c26353e51a69e19230feb082036eb1d5e851d856804d81abf3eac26504bc575b61ae2d85b7f539ae43011c23583000051800080800450031822087492832551a6d2c68c2cc82827be2231bf4235382c638c82086eca825b3221c748400420c4280060000620410b32d33422211c31e272095808949819d10041269bac100aba7ea0ba644c277ae73020cd7498100163b0803e86a8312c485d88ef6804b044120560491a7a07a6cb64436070584f8a00122683a5a11e4fc880ea0f8a48eb36)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : ∀ P ∈ p11.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p11 (by decide +kernel)

def p12 : List Part := kids [4480,4192,4120,2308,1156] [(518,[],105,0xb9750c9e7241a76a52cc8929f2022ecc906cc88002b20cd271e83aa88112008bae8e808996c7091a2b53f73810543aaa0cf5c353a1ed195f5c1d2f55acf5fef18a2052192140002a1400010004000fc6320d1387e0c57ada62c81e3a4b29010241f1508341824eea8c3c2d0e70008131c081e240910621e870078602260d2108db800cf8d53b51773d1f008b1722620144405e41d0d84014e8b832c4945510c0c7038348485932b595811cb1f4e2b4259b83d4a402756c33a2a64e3a8afa685e1977bd4680a3c907aea2d21966ac568ef027c3d1e2dc2766bc66eb0162a8c802003a820208002400200201147640a0a21e186c043dc1de92142e3871501e74580029c2025092fd80e02586146a181d50b3b88c542000818000005f8002842083410cbf2304e4dc4025e61ccb0802d29fd0992cf80813310220050503236767e7fc9d561eea33f39f06551108400404104032546e8058c5723b87dd45568ba6d5c006607b09a12e44cc0fe92328ae4a872118a8ea4f682c95f79c70104),(515,[],89,0x1b320c841cf58dac1b9500a5604002d4085454205006fc02d10291db90554257b8022a06d458380c8279a3313d8bc80ce8f20eeab8d3709a8400810b600060820004001ca63c4201b8448cea70ebceb65534213f64c75c826fa040252a306240bd60440c9289ec02c58e42800bcc49b66b3975c43f7ec8a30152aed9c431d29a1c1102b17b286b0c9750ab018ecc0e6e4e003045898b7eea3f2b08d8e428e3c043b754dc73c437473f2ee9d5817c25d07f112ce915e321632475d722bb500000080002200000400207c839b00ac447c04749f878a89745768734acfc87b616f1b6fe7efca2be4e5737bb035680020622aec2000a423254166a6c04088e7a12160d28579a1a57440a45412d377ffa282f05bc806264b5344408008201700390050b295d21991e3b011800fd1a294cedf39f8523209bc6b0b462f526d4afe858abd3ceab),(336,[],70,0x1c5309cc345e58580cb8641731080da44860006e831343482a9c497a799ea8369c8fa8bdd6a748ee30f64ef3903020009280818884b4042e2524552094006ce8b56497062033067a2297008868b9d842111423fdda14180820a31f9a9f36fe4ef8f1d044865974b30dab5148ce8bea00b91040522f30da3a5444a135146cf05d53e763fc2e0bb20b75c7bfd31dd80cc17684c0b89908084040140011080247cc648320f2a14b5a3b09e90cb5cce50a09008c87a863a3b1be6082089568048880026825552246ad0848e9c01002a026130774a1686ea758878ff14cc000416001a21126c826e22204d16180001220732b8784f757f87bb0531359d8428612),(322,[0xcab9786543210,0xcba9875643210,0xcab9785643210],37,0x14a6bd477cc3c0c81a8181e9ac081607b65b0ca8209040e00400248e65d73a1000da4300dc06002211148fe0ca4305d5cd52301b8005b26805014a498c07808a740556061b954cbebdc9d7ad3a1ced8000408500ce24c0145b40e18282fbe30c9560200201047c136e175f43ca0e08515c775363084eb029d6948844010e2c1e2bcda34f8789c),(259,[0xcab9786543210],5,0x882b6a0733c1d05b0ba730421a06365b05a0),o 84,o 82,o 70,o 67,o 7] ++ (
  kids [4480,4192,4120,2308,1154] [(580,[0xca9b658743210],102,0x29ef62148b4c515a2d557f1c23cb554610c01d4263798f12419440028138e98844621143329903cc0ddd665a4231aad0cfca8c53ef1c85c994573a282b3aa1620c18a4300062404040221100820c08613d1e121aa03b4180d53e3824003fa1120ac9584e894665012609022809564c180d026243ab6091374a92844700c1f2062ceef5d91f2a790781460d0c814e043f94014b033889b0f34a99ade14cebc888738bca653518e947a486c10b4874c0d2e3ca0ed172dc0bd917b48fc3eb780ee590ada990a062582c3adfc248c71dbf0741909f3a110e66cc6a8208000008800200041614104016d32a44c9dc420aee8207b25351513ce6530209048c8c24b0c7615851a4062864a23210a2663c60045211080c31a0006005860a4ca68398018d1969f072084400189208c3483020f140a3233a679d2ced81462707159283af87a34408180248851400b0840cc000ee9e976055e3a2011c2f065750263e17e7bb8e0ad854ac6432aeed020b295398e1023f08),(577,[0xca9b658743102],99,0x3b81df04109eefea7d8e3a58e5b0040181288051120080117b40dc734bda4ac45d3965f000acffad41f6f1230f8efa26be2689839c0886fd8e56738ba5912600002c88881003040430644208b8720a82b87b951118d15607775044008f1581c7201442131040292ebd19b704a00049291571f8ca285080082366760086f92f17ef1d98b67654b56f1d6357161a895c28d603aed73c06d0152b2a851ba013b884d0a9656cf104411f0a83400f0528f7b7bec39e91ca13fffbef5b299cc50b8d2ccf6c1d1080305c9bde7af5e2b2a1378aeccf01000010000000000008000f01d7760523eed893c1e6386e153a59968e5bcd4f8faadf2a008526f9f2616cbae36d28d8e07914242d0120e4160122019801d05b200d828334161b0b88fa03252c0bc8204885e853800828a9e026b07d30eaf155a2c7c9b40c41480092696b1120512012146782fd2c90000cc2f19b3134025907f10508b3821a97a4e5d874144ae85a0aa4470f4a82),(518,[],98,0x338b1987adc4db3c7cde004d9924f42009c227840f4c1e743c3080c1f10d6600182ce860f041ded35b2e32333143a13dc742a6ca21907bc24d63c545dfd820a2c8020048000405334464f0504df739a49be01623222049c09051c8e22dbc9d288389811020007401164178e75cf30a0876bfe00ab848a086288007d899cdcd17b4601a48c703d657ad413448287ac09a2a1a312d00bbd4d4d9211b2bd1893128b8800cb299b6987051076406924b8ce828cf2b4b7fd13cfe4e139a2dcfbc1fc1407f744f74f7a20d6f27e62cedcd7cde240000001001d0000000000700a99a86f0eb00b69fd5fd643c0261bb98d800d933ff4cd208271405c59b38aca643e4f5607210b42080704e8408560003026110f4d74200063cea26b107d850985618510417728e22c4695ec3a3041be333b1341c36940024039000211051404620003fc20c12e8560bc8878876248973b885b94424fa20f98038c3c63b17a783471eff682491d),(517,[],92,0xf7ce072b0f736041e8ef2c6880d123410503e6a016a89773822d0b63280001f290440045c387fe40cff34bb4bd88fd56018bcf7f0158fcd145a4084d11b005045a41008602282a00808202920146b49bc85712a2426213049aaf714d2e878d4320495809483082e517842ac97000296048d740b3dbaab2bd4fb14f5b69afe8ddeaca2939a0f6a311618e66b55b545e27d092ae98505d901d31fc519e0e15aa8010f7717abd4fd4235dc24a66cc20002304337f8b518848b474ca34336d455195f9a8d2c00498010400000020028050812646643546baf1a8d280bd202458931d81dedf6d298b98966329916dfea5f9d19270400044068048300412322062f0322a07021011029c14812ba518e04f9049990044de10db2d0ca9005a5a227652900216834305c00d21200053bdcc9688872053098d327aca55494494333fa092d67e2484edc529182de1d63e97d01),(336,[],70,0x1451ded5d7f3f2d6cc8128a5653a50a6908c9b5140281224402590bbf58e86e60658eabf2a866051a138ff54040c0150840008100fa1c2e085e430cea3b7ab3c406729a012704d84f26138f0005280c16426590012fc0507912b663d1009f5b846810b728e2e4d612262990098cac152624522302184d8abb9c567af7eb9c08e09214dfa393fba989c94490ac6b644fa2f75d10653021900000000000003569ad80f394b0e4685c04be4709fec1a79252801064884d5c080000010a402010814645b209c0ab040912a008ab6540b89674291b9a0d19a0f947b4a49450c12820081001a8a81c330b0f9f2d111dcc467b1e582e1934482bc213d17c06c524),(322,[0xcba9875643210,0xcab9786543120,0xcab9785643120],42,0x3a072f160fe41205942582632202909e046e53b453a7f785c826e81003230101105f041b2d6cc3854b604048609800216ce39956a524cb239b10ed115f2d8e369f480717e034a9060b07c2639664c8eb74aa507d4c1b88cb643080008080694e3104564054dff206791dc6cd90f6480010040040cf69228cad6e70ed3500204aecfdc4e04b01803239092f0cd250f91982d98ac9319cd88d1),(321,[0xcba9875643210,0xcab9786543120,0xcab9785643120,0xcba9874365210,0xcba9874356210,0xcab9784365120,0xcab9784356120],16,0xc0f280d91404f867ba3c000023e1d538a1284216687bd0c22e1f87cc8822916da27f0000d013225f91cd910262392cc13fea002a36c02fb1b550),(259,[0xcab9786543120],9,0x10d81ae024660404ee809f93c4672049f701b97005c0a559d102022d91a8291298),o 84,o 81,o 70,o 69,o 7] ++ (
  kids [4480,4192,4120,2308,1092] [(532,[0xca9b654387210],116,0xe3d69087adf88ed179fa7289bb8db2096d299e000928043411918042375f6921621cee415d2c3826a61b440446eddc40c2b5d96f6e768346978dd27235e07d7980be8e9662424b1754130100160229910c40410200083226cf4858934966041aaae9c7bf641260928928015466a3821018c0c78101018004570998200411d0d700a04e07012daa80423cc69ca0120520407c6dacfed5ef8acdb7aa51dc3fdcd64c607c253cee1164b29280c501f9026fd0442ca210c5a51e0ef8180a35989522f1630baf96cc237262af4278528165b854341103cda7bb18716af3576d8c60a2240a1c967210f13efe17ecb59813215256904571cbd72000881020000420000a6a0002240023b106e0659e8d417749046b0c99168636c55748da09a2a11106b40987a32146bcde2b2c6f5e49159ad5126028440a050000061001d048191321556ab6020e5b1d0236a0526e6e8c424119412a10ed89008420130288d60d24160c58b064f897d43d85869a98000099242220290530e42130ab046fb5c2602c59dc2980a1ac001409907e1a62f28d177b62333980264008c421ae7c2263610344712494c506a),(530,[0xca9b654387120],104,0x409321a92b1c173fd43deb7fc800860570e0090e98800f60b8186839aa8007a2706711a0890602758d0d3b4f51a55c54352a321341926a59e21376b22f3a380a9c40022001960004f00004404202083c128e408ad305f169bbb8bc1c5059f64019b10c447210a821cc31000200c80604cc4210048e300ecbac7d069162033cc0491088d519bac0f0580bd019f5911ee981f0380fb36c2d609480a55c033200a2a5e890866af35e38424242625fba00e6790d49ab9e956adfe46158135e4a7b79a09c22c715af32dc887cac994a47a48a78888a844c26fc98e9e6cacf82008a0102000200001404024020ca40c0ec10f4842368e23c21492d05c02146a52476cbd0200745bb10c2bcf1b443764af24c8ad91c822023038565004450048180c10d8b542052827a120c517252415981502442925c8828480e34d10acc73bbf06d4410b043a0f93420800f48b0a480d38a000c0140927f70944f4a60200182b1b42f1d9068c218dfcb44794ff24218cd55b782cb08161563d65c34),(518,[],110,0x1da0530485a71a7901da1ff1e03a0062473a09c1b00d4926d08192065430000458e8004a982030c0b64cdb4fec7005362089f3b36c09aaff1764ce8b4f786882e834cb33ab806a800a00020088085200820020ce0100467e77e5c7c4a64d94de667055b9527ecc3413205c4294d0520889088400009e961080e0152a854199d18f60c98086009412a200de878c4425722f8b4fb88fa3572115bab802620c21687ace35955df3afd5228256cc1e601662431610a7c45014391a8da45e7106442cbbf89e6b623a9d882080fb80ea3c1811b91783d5f2c0c7dc698227a76299e408c323315b9ce9ffba8d104000001b000000e0000080180084b7f56f81d16ec83574012b0f1981b9aa46402724e024667290333081a05d30374b828512c195f1544e80004a000184040000094004258101ac46fbe144e17122987b0649d7a10052c4e60e021f010ba69423fe1ba11faf2ba4cb6e5cccdd61416b2a04890481202c20000a80410240108d5305aa48483203c45439cd03c57b7efdac110bb3bfc6411b64f0505d3859f36b739610c9b5af),(515,[],93,0x2e3e67745ae99432d6a8e4e0410548c6218158050a0813e85054a148d1602404208261348080264636452a09a0a249b2d63135018086dc2f81af00220460800402400060100d7aeb50a3810e8c551c9e70b98770a4c296f6038e83a3d86280fa16342d2c34a0012218aba80e4a4686820a9e80673398a9e28b5b2aaa9cc39372a5cd0b0692a8cf81c59e539647b6003e2a93edd565836e5a80af3443d84c8486c986881a001d64fbb707c0a6ef112d67d9a8e4d36286a9975d57f384f7395be59f517f25f9200001200200000000404000d4e2d25aadf8a4b7a8fc043b7d5fa51c766fa46fe28f595e3de90ab9bbe840d13727b6006106c400205002110060a764d549c39af57aa434506a8be2bc0672172342082061c400710422e70370aadb1ee6fa504dc0545810141008665989498148502231511b80c931456ed6203de38262c12591dd410556ee0cdb6b7ff1b245),(336,[],80,0xdc7994473da305329439284260a9116016cb05a8d3b592440c1780249a44f4f6968e5ad3699afd6b6f4e92207d74be795241240c0002784208926109185381d8832c924c8cd058a03a4c003487211214020584030251885452b4fd6263bc58282700a009b246759a206ed10ea684143649648d941601816a3970c69476d46cd1d33485ce951359416bbe4c801598569900967439ca45588109a54794d81a0867848ab823d41e68c216970100008004082200a0020052925a0ac754e451a444be761f9a22118a0b68ae18e6303232540d586c11000010081051141081c2ec59c6176504420006e2a05024c0812c032052d4f54984ac40372e3c8600033fc90c5a6720820179a0c016b1a0100244d2de916580f2836c25163fd71c901b6148098561ac),(322,[],72,0xf00e9a1f33d5ea36e56083c1009b046861368e3402cd6481868ec94ad9e239873eb62c82db4b951907b60f7afb20835a80260000a0028220a55ed8d759422d1c2c20075149b615501e242b48048508105100198092e35295678cb88eb37964111815ff5b9bc15613b0cffb1c40eb3a08b83dc558f13b04effd65c0380022a2b52b17af94362dc666ce0783428fa038acfd42a114913f36c2300000000a0000402280da92c200b22d26d845287f0364e6fda6007e166ed704b74705c53d000020a0430140c129deaadc1d08089238920b3d1003b4a288360494036f111ebc89733194869131db61053404693128ce2090c84ab3073e5e6d659538084ca319e69c9acc71fef2)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : ∀ P ∈ p12.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p12 (by decide +kernel)

def p13 : List Part := kids [4480,4192,4120,2308,1092] [(304,[],60,0xbf1793f0810aa3451d1123245700c9082e0d4c2003f3271b47d21882389fc5bb830659d7c3a001422028830438312314d4634ba83298808482148940a80006881a0021044dc696545a58ad60e8d6b636f900ab4e40a11200e52f152195880c431a9211e547ce91d016d88b6e16fa9aaceaab36ca6e72942e976372c69797937080092002500010a75f4cdb483450157346d07c0ba240d0ac41a19a67bc931434c220015041ca8c82c947a0d024800919da482780038218a6b29cc2b6c9841614113c2683631e083ca82c946501035f48d188280879940af6f73),(290,[0xcab9658743210],45,0x7468a0166d628a6400a2b20aa013a248462e91b88e5ccf465476f1d980002207b4714db0c202440b33150200a0962843a2125b0a15e0c3283dd5accbea35ccf9b5784c60c6a659ea227d809131488f2a7345f1cece39ab2fb34eced30454cc40000010001016323304c7430c8189c6107ba08e06a49380443000204005484172b11446614da00a0fc4360a12a45c06c003aa0c1608c442080395aa058844861074382e),(274,[0xcab9658743210],36,0xa7ef4819941208ab1bb44b004a444d156049138004398806381808150c720213c143a546a044023144928a0c81dc87382ef2060020d1b02b0670a5448f0872d8266cc47d468ad453d723ff2cba2040004001f80d09701d01e8175d61eb8aa801920a085d008d5d02cc4c25401180098175a4406a41211b1951ca2b4e228e69716d491),(259,[0xcab9658743210],12,0x509087e48b689e93a040b44b94243d57ac4eb905bedd0aaf54880003644f38a412004bc110e348c8103675a),(176,[0xcab9658743210],3,0x20fd50f1cb022282724731),(164,[0xcab9658743210],3,0x24750a6386f3b1d003f80f),(162,[0xcab9658743210],4,0x1a5450305aeed2897c111c23c5841),(148,[0xcab9658743210],0,0x0),(146,[0xcab9658743210,0xcba9876534210,0xcab9658734210],0,0x0),(134,[0xcab9658743210],0,0x0),o 131,o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,2308,1090] [(529,[0xca9b654387102],98,0x119ce990cfe891d152e8c2e460262208ac808401da100e8090d6016cd49908440932985b11a13035873054220750196423a5f06f1e044940029f82cd8a70000880a02e40432a4001a0078800c590f46ec90002f1039af64761100901a0400346a4c22442906472ca0043d90000d8c06650a623017b41008fe10106b0277ff16c8460044581dd2c004a0560b06f7fc8664116b1806408c92944c789982a40c4b2e1fb0905bc0016995ac7cc52598327587041cd58c509f234e0148cd4f2e5a75dbf1e68ada2c7052bf5df37886bc34342080000000000048c00000000800423f49073c484e8d41927cb325b540f8b76341c7dedf0541760dbadab9ba146422b6fb4f89b040609005220101a2b6281993ed608824232114145265e60413e8b2902400e040c40d54fa7c9d84dc76b564d14c98281008008019802a85700b441033f84bd52917844a81442e5b324a1d48e44d8e963f9f19e321fbac7541906e10382811e8b1),(518,[],100,0xd442ce96f5cfbaf0979cd647f680732909092b81ad446875889668c4606969402001384084059c49010c935daba05593b996922a9c93ef5f17a4a8736dc3b4330034100240020802001500a006b0be4cdbea9a65d9760ca008cf00a2080fec63849788974c2c108864809040005401ecc32530d50896a63b0c081f60117e62f687a36afaa5b2da8d840e3722b374cce485258ae4e0b62b3354a060208712adf04102454c0b607063e81256545a99517de9592eefd5d43b70c7f88a4f487c0b88da3cbbee529017816ce2efce04bb54c9b01aadbcc011010208000000008001026064c9679516b23c16b5718048f52a801d27fd22ce4944de0c890cc26c0a6d91a190647ae25940a040012008d100911de0000ca56a3f81504006d6a821f54a13061f1285b12e414a221c32a36191713191653f455df9917ad07bcb01900020843117861c0080420d8266313520e8839c0cc2b4a23bfce7a643de321c695fb44304e26fcc3ec69c8991265),(517,[],94,0xb0b0c362101bfc396859ed8c5be22009400d608f463ad2040021618808c859422000166242bcd2f4028385da943657bea7756f434bbc157cc1bde81a284000700810000181501295522c64334ea882b8521b40500a69f883089f51804abdda02423818495104869ad0400604131f985893a06194126928c7553cf5c9055bc522f56c738d044b9b009a51074298180d251c11b091618265e6b713c92280c53fb038fbebc52d263cf6d51de0f1df7c94bdee928268da473b784076c70b6daa959f559bb874db078a803001800800048c00100000291c91d24350ed8e8f318bdb70a100ee2ec70701987d2766a04b12116c5a4ccc7211c40200a04002f9c0001c00006d1175302930186d1c8fae8a43c855935e50003d380a0940211177258554f5fceb582f6c0007312a50099900009262444da1301609100b340db244606d8224416a5402cfb5d493b0891061ba99972a1733c7ef8),(336,[],81,0xf35f90e66cd6fc23cc3e6020e200ab020038102249eb0877002476a0078e1e97785135f4d163d7c64d8ea3630885f0e63dce8b20420000a120ce40142a695c856c20011056d58011ea60638526c00e088481f092800b04806104a43301b0bbc25da6c6458da6f66f3680e8310b7f22a0c8e200c0aa6020ace12e28a484180612e49449eaa9ed4c1f84661f81de208f4828919511b842192b102b6df1ea5319c093352a0247e8938981b8132188000000030010108010290f3907405b168085960d623dc85d3e204b4268aca14602d19c41a182b4c1008084d062040042920719b409168ca01d0aa01e990688896422e7ad1a25a06c7964cc5bcf4bff94039118800048085450c0aa0670021bca5b141114bad13eab7c90eccc2a81081f70c44ae6d54dd12f3),(321,[],74,0x7e10eceb6ff6020e7e8248001aa2041c78895160ed485634b8409d2f4fe4eacb3797cc8b3672794495b9788ef446421001c0014002088020716587d500e67d02d88ca1e216e0578b64040835a4603cae0c475288e01486709068cc2b363217eeab2de2543685380cc88430a90771c800d46cdb4e11546421cbd6d23c9c4fac243212742450aa8434fcf79c6f02c03c413b76062bbbb91437899b8bf9c9800010000048020800949991cf4b0c7c7c4940f58a9396500a8e12a475f424a3be52321e188a0200008a424c92145d6a1502d40d44424020030008325a80200e9a4a6b70a387b1dd723d6060d84018021404004383818c297f623a9b4062f9be184196ef13b26f5c044d856ce441cf),(304,[],65,0x18433ed15d2875738e1999c302000c9430623310304d1835e778459a52429e5ebe3851ca72779f4c710048409020118a80585a9d052d5420a9f141a753c4d88950a0300800082270488fc15219d12cc39aa7bfb09f7e58a0e2cb53c0b1e4674a1521391128a2a432ed176052c0848248d3e41634cc39ff95292da90866a426e7eced3d0282455795236868000218000880000080deb21e10153be9070b681c65c49de8fba714a110cbae38450000c20460c8004c594a10b10392532885a2417a6785c743461e1e7bfe490c6100038422de0431046c0c25a810290271364e23a0259e8a712cbc881dad0b921d),(290,[0xcab9658743120],43,0x2869b28837e882d73085242784088b592f8ad0fda9b4d2dcb5cc1ea24166820849a6510cb8913678441682284c830c2028244c0233403a8b1a46382885200c68c2ee313076d512fadb7055be1d5c379a64cc3c3a7a86cd6f3d7beef120000000610a9ad8d2603949f7ec640061162f580460c282300843a40f08daf604a0c7248a058a0672c7a4e00d20084140a00a1676a4d1d39b26258a6981099c),(289,[0xcab9658743120],44,0x937f1fd4fae4d34449d31a820129424017167fa24717f870364ccd3822400c200059c18f216b474c073048d367f0001800880056b66443b2df2b4bc703b5801228a4c42d0e246908ed6449996a85d6c179a4a1eed5d39ca092b604f6045c00102200802dccaccfd2f12606d92e4b022a9447a121884380c031e5114380606025b0342748230c2d071c3a40062650825a639d1a52006b39d04b1b225650da444),(274,[0xcab9658743120],39,0x591236d0d00a225010c188380b406f349484ac014f6a523701100020201d5c6eb22da1855e2a2e028110a20cf2a410904519b24473331642190902c240e54b52817f1519e53d5b20762afd96c9a29bee75728700004000016d425753a586cefd6ee89de44168e1941800260c968ff520c00481e5048c182c0c8ea2be20e9c6b8812624200567f4077ac0026e904),(273,[0xcab9658743120,0xcba9876534210,0xcab9658734120],21,0xb83511f8237016386e8ce4637400804159dcc688f039005215d4942ec524cbf37d7426cd4d04014458520e40004404a51a8da4eb5165202800529d59e40a06b5ea0b222b80c086c797e879c),(259,[0xcab9658743120],16,0xf1c38b11300646be50ad99b960000442e00003d61b0f4211443a3c28efbebd224b0908021415e1c522988040011740857207200045962c3ac395),(176,[0xcab9658743120],4,0xa03daa5005281c8d409d2432185b7),(164,[0xcab9658743120],4,0x838007bc291078c602f00ecc0f51),(161,[0xcab9658743120],3,0x484a08a280f16139096092),(148,[0xcab9658743120],0,0x0),(146,[0xcab9658734120,0xcba9876534210],0,0x0),(145,[0xcab9658743120,0xcba9876534210,0xcab9658734120],0,0x0),(134,[0xcab9658743120],0,0x0),o 133,(131,[0xcab9658743120],0,0x0),o 22,o 21,o 7] ++ (
  kids [4480,4192,4120,2308,1030] [(517,[],99,0x37eebb305022cf7ab2a53535d2d49c3155c43dd42270affa0aa0482115401800503182001a105579ceb9d4e73dca5097e15a02a6b4593125003105676850082089c103081000860808901a636a85c51495208914b24818cd08187930c322a8c35b5c8d8b0173959c1990586a230461308e00890c1409049018920190710cbb48d7f69cc0bbafe407e5f04db0b1286d60063ba556f108c4f4c41e83a6a648159622d0d8e033337082663630038b9f9dd8233ff3cfcc76b11f8cc2b3dc4e7961195c7eea7eaa9127a6bbd88552838e457f84ea7280000000800100084000068002a22581e3d50aa4c7042a2d6564d9424096425304380d819ca6ab2b3eb2ad53101172bc06026c42208704a19c11a440051f3017880c0c4bc4604b012a1eb00e871cc285098fa026e3025b3a0bcdd9e56c1cfd341a90f505900055002e0803002402011d0530e05830148e84503ba44f8caac02a33e41d6ad67eabee3a11b95f40e158ae19c1d630),(515,[],94,0xa38894faf259700e65afab14ca430061008220d60802082050f03c785c8254851591047d00c3d9822bc4d98c543c257a229268cc2c161e6b5e83a0180e182008c0008013a0001e12829b7498cf9cf081607e604610558a5024738645f5e010821100a990849068d0002590c3a06400b1c82a0c3215225518ec04845281e0c43a49fdce06f81f1dc84e23cb560fd143c74f1338ed16245885700bba5243252e73088e860a1b195ea44404c706d10dfeb2293921e7142db25e72d4cfdabd487767615014f61d027da0000010100000000000002016883e3687da6930ce68bd44f7546e682c5a13fbf619e1e90609226bd0d2f3ec83b817eb9c008444088415405200c0400af5eaa9558822e8b0481e061d57babb310aa178c5e2839089bb5dd1e7da9debfb04811404610390840081a4098859832243f02524fd114e1054f3033009840ae01147938b3799eb4787f69e51fa75b0d88),(336,[],70,0x22cfbfa8215b6cf8b30b4c8ef50828f186c3d20d8422c90c31a432b63feca4350a9a7a8c89f49210804d19ab821f002084184486818781f7604784a905618e06e1921452a6122400f40200acd690534cc820578048a50421de693e01742265dc3f0912863d510a01d6d043ecc4930f05ed10817082f9b3e1a0808b52fc570549a41d97cd890f10db9b8ca3911c329c3b38a8442c2b000e0000500b0002262fc22eb09d100787652c1a484adb0c2c4c33902eeca9610d6a321840480841003121311036c7d0903c01391c73b3624b64588c68f3fba6d99d4b4f916f46584872048904220e628cc21505d88552c917e9e82d1688d01fb749d9922f483aba79),(322,[0xcba9875643210],55,0x37d96f6cf3ff2a12646f88c6162c011220662142213fa37497b637bd1d796de306f8011404201040001494e0bd0d060ba9a76a041440000484005230760882c3f6181e00639097c5ee249ecbe12f940d8707bd1e1513913650b05bc4131d025f8250c3e9b878e9e28b4c95f668ac521dbcdbe2e7360880010000119be4a2dde0f5444b0d72b972ae010409035625950001060400810000cd41a2c4ace4904aa5ed2c723c48514aeee0b2850bf016538c018ac20bc348a538ea2073aab100bd828e460f8a2742624),(321,[0xcba9875643210,0xcba9874365210,0xcba9874356210],43,0x5828211d934ec1001006a02653713108ce98a048644983efffc19c10410900800091969b6603bcf149c4d82700021454611a461401624f71f45fb114a8bee00b830ce0168604311ce54c9d20c31e646cb05b15133a8408bfb3e5574422040102000b3a4a87800435a8190685a05c0506f88043208004a1c5902f5f106051792307b678eeff669401821b84015b8c2487753d61c2d34189fc5c35a80)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : ∀ P ∈ p13.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p13 (by decide +kernel)

def p14 : List Part := kids [4480,4192,4120,2308,1030] [(259,[],41,0xb105d6667e35044247200454da04249aa714c465d8a973465e2009c1045600380e2444bcf48d2ee86200014a032c13c210a860ab3fa61338f7fb9f06830000acfc0e6413003f86600207930b9948db8404011f8e4ad80c08000008004839a01b4434eff068910419ae06eed6002200c10427c6a50420025535c6a419eb3b8db6c24220a10010068c08028d4aa49d33543eb222ced),(208,[],19,0x4ec7011ac7508214726425a4020412851c454d22200a88f25ef734c4a0ba92e0610921f60e6251c5b08084eba84ce144b30c00021d7f29b494393dd884a00948e6221b9609),(196,[0xcba9875643210],15,0xb6541983883146bcb70194900700a120803cfa70102abbe92a35e044a835e0a948010bd29834046200306460fe0b70d1a44c9bbe50e1),(194,[0xcba9875643210,0xcba9874365210,0xcba9874356210],6,0x1fb033212149fd0b4a352cb49c01d2491a9c3ca81421),(193,[0xcba9875643210,0xcba9874365210,0xcba9874356210],0,0x0),o 133,o 131,o 84,o 82,o 81,o 69,o 67] ++ (
  kids [4480,4192,4120,2308,1027] [(336,[],66,0x2cd6675ec7fc1761043015861c041400841300145022429748a8f466bb27923dc507aaa326be9a2e8aa004200280d019414bea85645ccb20a7a4dd25fc42c01c480b410c0014514090501b2479aae2ae03eb49f6789601e6a02e7de80dd7195205b11b05584078bf5fe030bd57688fd260845190695638e0a8d4db994fcfb4f14945a11bfe59847ff2bc2c8d304028080210080022a495fc2c4204dae6a32d3f12823212a07c741450a4a745c15003180008000048202209eb6470e6e0e3944c32d728581b64ce3363fe94f117f050003452800111000651e0cb5b94b39fce36cf3c0f8fdeb521211632086cab33f51),(322,[0xcba9875643210],54,0x37eea99ca3e50f05406246180d846ac606810808065d5045897185482bb72ebde380000012040000020efb25ec53f61047964c05e73e40a0e8943280044c284c08106365d76465950e4ab59200de2ea06513166880b43e4f21db154d382cae7e08312a8c558d94bebbb57944b29a667c0803a93800000000000116c8b200d6af8045e792e1575290b16daad5a1b7804000a100087894add05bca02173215c464b6104206de9a48f63001e04324d50829601cc06408df02e8c7c1b28b7658488829795390),(208,[],19,0x11940810cc2cc4132608aeb133201101dd13000810040c5b80d1b1fd9609242898f3905dfd56c84bb010009d8249abb305c410083dbc22141c15a0423003905e81290105ca),(196,[0xcba9875643210],12,0xf359022a1317a10000b8937b86119a20fc027b21840b4ac8310400b3203f907a7c1011825e06200c55d59cc),(194,[0xcba9875643210,0xcba9874365210,0xcba9874356210],8,0xc01327be580014608054de15a999179b3601a920804596363209854d0),o 134,o 84,o 82,o 70] ++ (
  kids [4480,4192,4120,2308,336] [(296,[],57,0xa1ae5b77dd252cda480f4782512c92da100004454892d00e7f0dffb8bba1e3b4de4984416000216080230b036a454d226e21a48fb42243b11c810000440a12082473e3508a6659fff94f1186f478c8513ee140d927f38a05df13d90c97c0ac12178893047385a42d28313526bef3f1c21427e75ceae9b972e78902000802201031249c90e82b500d001dad2d06a00c8c00b2a0b9d0c66110044081002882320496212c80673258cec0a59457fca78e4e426501ba24694a42410b20ac8950d80a02159e0942b17b1fe439125496153),(290,[],47,0x1a6f897f7240b09a0da432a082ca8401900b0e5dcf13127131c1a53babc0020040c020034b035c303dc8c3f80423484890898902106cde6429e2d8fd77c532a21e8055d38aa8589955bc9ea62a1f5494d48b0dea7b5a0cb3775db3826679dee6bc335dac0a800008149a6a11f2e940ca0152d01e881008d500ba402010100240001990c99a2add38331974d11442308ada705049300908051a608f4c0b4188591340a1db1c41c5e1aade8),(259,[],43,0x350ffc9eac30866380881da7208f2ca8048b3d2fb30665b8434f47082e780ca5ba380064030ac1001985281ca2c00180086ba58f469836915511c88b5d09f822029e7c801bae78135a13878bdb2af22843af10a992deccdc043756820000080001026284eb31c5c126c9b426703312aa70000200020003e706133fbf21159f1541ef14260642129f0a0200810c1ca137cd886652bae3f8927aaeb694),(200,[],25,0x16cf09d0c0121098c477f10d146e6fff010818451ab1a8b9c0a111483d7513e23cbb74a27fab78256305641b5501290aede36732ef800c000109b0ef082131d012bf0019085f703001a8944aeafee940998a1c21305ef8ae45eeaa),(196,[0xcba9874365210],21,0x4635f400801749d66ecc5a7f71002002d2c6a6672d0d021197ad7e28369f77c146a9a0c027c63152a2d01f35c410000b2c40f3e6d64b45904222094259c216a5665388ee01908b14f8338633),(194,[0xcba9874365210],20,0xb26d597e14680ab1556dbaf2b49e88921568613040654349a3603f421e5ac6c922a2a14aef3c987363f093410202c84404e941c8811a80a6540c855a5510005c899a064ec7b4b3958),(168,[0xcba9874365210],6,0x104247a2012870018f0a481469303c2100d73c0ac290),(164,[0xcba9874365210],7,0xc1988be913d8820bcb9eca40f6e89000b9bc02eac37298c723),(162,[0xcba9874365210],7,0x7682e835e610a3827aa6e624e5bd8e1300932c800ced010f9cf),(134,[],2,0x13f1844521881c8),(131,[],2,0x1933a583e2c1363),o 76,o 74,o 70,o 67,o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,4120,2308,322] [(289,[],44,0x5dea18bf5bb24c6d8ae4805a182650a417d6bbe485bff1bf37bf91b009000808306b6b97301468407d86014b80c68062aa33008081545c1636b1bef8c8e68b84910c44b52077dcb818e9d944434e585156ab4e87179c150b2d0087be2c4060800282026972df13dd480f27387069a8842d071a51c0000404444361a49492a81006010220bdb3deddb4103a8504a3158c050bb480870eb07187c5b50686e60d8),(273,[],46,0x17f91699047a188440bc80638de4e10d1e4f13b68182e400414931bee989118c80800119b08174bab122e027e44302b5a66d3d02f12002490946873a695dbc2218b19ac86210945294080d4326723755d04c537d54bfc52fab342d1038d7e3f1b61b00400400000156cce6071428396cb6b175cf0c7a6ca57b60c0000020e238348c254400511f3294a11a2400d731e8320b8831800224910e19c5aa3ba4250271d665667a70b1),(208,[],25,0xf297a77806620394402d364178169b5000205576af40a2e08a085428d2c5c0682c0a211dc437c04893a90ff5c3b1d9a1a12c09d57b600c9003c187619011509e29cd4a810048b8642057192e15e505cb08f41a40b42739dd42419),(196,[],20,0x8933b4903ca0c42ff052d27a020c40d139ddc323a4644120bbd25ec658a1d1959be0e4066924fba37655515420c0b4542340a08822808a91d6557d05d0ebc094209609aee162c37d1),(193,[],21,0x1f05fb0034a4c00ab979cb420a0003450121d0bf008251390d00047a4140ca0575661a58bbe89a33fa033837a01031052a477252a1de84b18021023ec704e4028a552038ac78102332d4cd221),(176,[],14,0x64e468284684714954500abe02a411298a6ef1a43609a7bc25d483f290100039438775d428400092480036f8631a401254f62),(164,[],10,0x944ac1023b9f101abad000f777b5648da519ab445d002668bcc264624913ca5028b09ca6),(162,[],8,0x67314614c72041148248227302d489847f40a98005867110c4cb143016),(161,[],12,0xdc86709856dad1d0000ef02a96108a345ceca880604afb220bb00188a5c621080016a357c400894504c3f08),(148,[],5,0x5a2bc72294007e5a6709904ab91269dc08bf),(146,[0xcba9876534210],6,0x2650373912925503b031ce023400b29b12b45f4442d4),(145,[0xcba9876534210],3,0x21a2310615f425641611f5),(134,[],2,0x21469943c103dc1),o 133,(131,[],1,0x349c854),o 84,o 81,o 69,o 52,o 50,o 49,o 38])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : ∀ P ∈ p14.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p14 (by decide +kernel)

def p15 : List Part := kids [4480,4192,4120,2308,322] [o 37,o 35,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,4120,2308,259] [(208,[],18,0x3b1dc22c0554b83d53462478c90dc100720a0c3a08515dcfba7704f384c19189b25407e5dc854120833707043612118000309282cc044fc6114440846caa3b3121b),(196,[0xcba9875643210],12,0x8eb895240752054080e3de1440215112dde225dc98fc05fe92e00074c05e440009d863f4031108e5176c4d6),(194,[0xcba9875643210,0xcba9874365210,0xcba9874356210],9,0x1c24200ae85e1240f24458c5d05307092df2f1e00f0b14420e003c2e46c00250c3),o 134,o 84,o 82,o 70] ++ (
  kids [4480,4192,4120,2308,208] [(168,[],6,0x12121c3180c432107d4501936f80d702c05284028036),(164,[],7,0x22a289054002346716c9bdd4c368249204810be902b2410b89),(162,[0xcba9874365210],7,0x55432997a080414504c0c66b5a60cb101d2f790dc1a20446654),(134,[],2,0x2ce851ca41b4910),(131,[],2,0x1404118da1a806a),o 76,o 74,o 70,o 67,o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,4120,2308,196] [(162,[],4,0x7c1570880f4d3655e0ac70b759423),(146,[],3,0x8811299a66be42c0ee8ca),o 131,o 82,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,2308,194] [(161,[0xcba9874365210,0xcba9874356210],2,0x14e0e33582b0214),(145,[0xcba9874356210],1,0xb10b497),o 133,o 84,o 81,o 69,o 52,o 50,o 49,o 38,o 37,o 35,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,4120,2308,134] [o 84,o 82,o 81,o 69,o 67] ++ (
  kids [4480,4192,4120,2308,131] [o 84,o 82,o 70] ++ (
  kids [4480,4192,4120,2308,84] [o 74,o 67,o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,4120,2308,82] [o 73,o 69,o 42,o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,4192,4120,2308,70] [o 37,o 35,o 21,o 19] ++ (
  kids [4480,4192,4120,2054,1029] [(515,[],95,0x5c267174a658310355347c7c31000282000040000996c0c20dd1aa886fd61013ccd2547842822d13e1db4ee2480271186404fd2a6ebed4cfd04bd5f08100002800030900000a124cc4ef87ad2ee9edf3fa23513943ae35533ee3d3da518480e186330e024840c894831054346298c3db0b6c6616d9db161a542cb38b73bfc37992ff42c5657681da0779e8c690230a947710b44c6c29393494dafe402077f52303999982847adfcf69978cb56cb83d04c0f54ed7e0f7e1242ebd872182e93d91e4db2f457df29394c4ea100480000010004040780001cbd628a0599768336a0d50661ca039939c0ed6189e11361b78181a446372dda5083f182028000081490040218003462ea4b358a408bb3dbcc26962200fa46d925a0c6a50c1b2063c923a4dde0a247fe705d5c3c33412d46ca3044b300851286010401024b04000820f51a4a7673ee66076d3c729a6364bd323685380730070c48c009),(336,[],55,0x5ce38541bc18ad28018645000141abdcf23444b874bfa5cf31f492a458f0904b56d312088642189a20082a1111cc822a84444410118141b0d81b11cc5024160681402758a16d0124107d951345e32c111ae0785a31811b870a700045335841d00e5fbb62818941dddae3222d98094b559028ff6b550000405028000095cc194088867d57a2ca1c55a9898609a5521056b4011800410020811d4615243236cff99030524710dd06c3790ae6b7f2dec3805a9b58120000c00ac80c9c9b10b18c03d08440537dab692),(324,[0xcba9786543210,0xcba9875643210,0xcba9785643210],43,0x1475b9e3ca40ac82053248ea403e51223fc9ea9bd637e78a480c3103009800029c9b8cbf97ae41e40964818a10d0086800b0c588b254599ec8a51a201a60a9c347c5758ecba825124b1e4a6fd5c0047ba8861a3f414970e645763b940000052020526a98120aaad8cb4179200e418462c2064740000ac43012530e0566001bd310aa7d44d5b1e462300208211001cb2c4bdd331a61e75413a19bd00a),(322,[0xcba9786543210,0xcba9875643210,0xcba9785643210,0xcba9874365210,0xcba9784365210,0xcba9438765210,0xcba9437865210,0xcba9874356210,0xcba9784356210,0xcba9438756210,0xcba9437856210],3,0x70f1540cd399d0f91c2087),(259,[0xcba9786543210,0xcba9438765210,0xcba9437865210],0,0x0)] ++ (
  kids [4480,4192,4120,2054,336] [(296,[],37,0x231b94a5105e280113e1083083233786dd385f8a1cbffa10011210990de62703189eb900890636048001c20b427e038c308c7d3646a2f098a2ec482e126c504018ef2841cb664e43b696209bcb48e0108020002b614275ab694527362c0e88a189c8000e006133528534c1ade81427219ee3cef5244b0a805211832ab2e186beddd8734988bf),(292,[0xcba9658743210,0xcba9654387210],34,0x39e8953eb0298a8081359c510934bc34eea1133464e10040080397eff5fae03bb06bc11000242290d9a2471f0108ad0c6e5f0234f0bc267e69d21c5e82ab25442323b675ce844165101100005323809828e80294502aba9cc2800002020d2e9823040b850196381fdee9a1035a0062ad217f050d586a88e220c2249),(289,[0xcba9658743210,0xcba9654387210,0xcba9874365210,0xcba9438765210,0xcba9436587210],5,0x11898ef053a26ec26cf1798b00a5548164fe3),(261,[0xcba9658743210,0xcba9654387210],0,0x0),(168,[0xcba9436587210,0xcba9658743210,0xcba9785634210,0xcba9567834210,0xcba9563478210],0,0x0),(164,[0xcba9436587210,0xcba9658743210],0,0x0),(161,[0xcba9436587210,0xcba9658743210,0xcba9874365210],0,0x0),o 133] ++ (
  kids [4480,4192,4120,2054,324] [(290,[0xcba9786543210,0xcba9785643210],24,0x326a7a0e56e070a801d8f3a7646ee3001402898b3431e11c405ac0a58036dde1c1e1ca000caa2eff653aaf44c0a4c955b6758d208004433472807bba177c02000800aba6248854e1f62ca1480a8a017420184391f39d67),(289,[0xcba9658743210,0xcba9785643210],22,0x1981e82799090100071684cafe3540242a69044b280106a710812285e83bbc08489a00dc81a37740eb1bb288c115f38800000b415413e294fd687400cc0098c01da13972a9504e02a8c7e8559db14591),(274,[0xcba9658743210,0xcba9654387120,0xcba9785643210,0xcba9874365120],12,0xf17ab014e5abc15406ad19604660908748a1b57250242f404020014f894e2bc08080696f8fb000f3aa9f593),(273,[0xcba9658743210,0xcba9785643210,0xcba9658734210,0xcba9564387210,0xcba9874356120,0xcba9564387120],5,0x110426003760ba0f913a954486126c19c8ba4),(259,[0xcba9658743210,0xcba9785643210],4,0x2831e04a054a0dc6b0af301936007),(164,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(162,[0xcba9658743210,0xcba9785643120,0xcba9567843120],0,0x0),(161,[0xcba9658743210,0xcba9783465210,0xcba9347865210,0xcba9783456210,0xcba9347856210,0xcba9783465120,0xcba9347865120,0xcba9783456120,0xcba9347856120],0,0x0),(148,[0xcba9564387210,0xcba9658743210,0xcba9784365210],0,0x0),(146,[0xcba9564387120,0xcba9658734210,0xcba9784365120,0xcba9563487120],0,0x0),(145,[0xcba9658743210,0xcba9658734210,0xcba9784356210,0xcba9784356120],0,0x0),o 133,o 131,o 21,o 19] ++ (
  kids [4480,4192,4120,2054,321] [o 161,(145,[0xcba9438765210,0xcba9437865210,0xcba9784356210,0xcba9438756210,0xcba9437856210],0,0x0),o 133,o 21] ++ (
  kids [4480,4192,4120,2054,261] [o 131,o 67] ++ (
  kids [4480,4192,4120,336,296] [(262,[],30,0x978321ea40c04682e0866099d96360f529829108000081cd47d14719ba3455320218a82420b74eb03830b82c40515e84d02058375318266354656668acac8dc000800056e80f907301eed285c5eac808086180c10c41784258865b43bb2a716481520264aa4abecca334a294b),(200,[0xcba9658743120,0xcba9564378120],0,0x0),(196,[0xcba9875634210],12,0xc6d70b84484eb5310063a24b410320a1c1ce396e50cb606db4a0202c12d33d3844439502a42405b2a81c500),o 134,o 76,o 70,o 7] ++ (
  kids [4480,4192,4120,336,292] [(266,[0xcba9658743210,0xcba9654387210],24,0xb6b8d1a0b8e548461a8b01803313635490c0aa6b08836f06106000a28adc06677deba2a0713bdd0ad1115607b4eb405c9606dd84101241cd2569ca60222b4800808c593400fd4e437787d44489629b740dccf22c2b035d)]))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : ∀ P ∈ p15.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p15 (by decide +kernel)

def p16 : List Part := kids [4480,4192,4120,336,292] [(259,[0xcba9658743210,0xcba9654387210],22,0x12f87f6b002452bd60b44b1cbb6b30b00e112640806929919051801cc0a48121893beb93543214b75c0760d8433b718000405ce626b1eb0cbd010801420538325ac31d8a474a0400d78f1e9a96cc8b53),(196,[0xcba9658743210,0xcba9654387210],5,0x2814e19158a8404d7a6218040cc04f88307e),(194,[0xcba9658743120,0xcba9654387210],4,0xc803403130b8785c0086794053c25),(168,[0xcba9567834210],0,0x0),(162,[],6,0x2302f7cd40019897154d419a1f01f8770160a905e98f),(148,[0xcba9654387210],0,0x0),(146,[0xcba9654387120,0xcba9438765210],0,0x0),(140,[0xcba9438765120,0xcba9438765102],1,0x16ee423),(138,[0xcba9438765210,0xcba9436587120,0xcba9438765102],0,0x0),(134,[0xcba9438765210,0xcba9438765120,0xcba9438765102],0,0x0),o 131,o 70,o 67,o 50,o 42,o 35,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,4120,336,262] [(168,[0xcba9654387210,0xcba9438765210],0,0x0),(164,[0xcba9654387120,0xcba9438765210],0,0x0),(161,[0xcba9874365210,0xcba9658743102,0xcba9654387210,0xcba9658743012],0,0x0),o 133,o 69,o 44,o 41,o 37] ++ (
  kids [4480,4192,4120,336,168] [o 7] ++ (
  kids [4480,4192,4120,336,164] [(138,[0xcba9438765210,0xcba9654387120],0,0x0),o 131,o 14,o 11,o 7] ++ (
  kids [4480,4192,4120,336,134] [o 37] ++ (
  kids [4480,4192,4120,324,290] [(273,[0xcba9786543210,0xcba9785643210],17,0x12a827002c52d73267b680000febb1f3251a6c628926bf0052304666478111c431eb26f3000228c409b4072a12a05ca6c25120520232c06291a19283942),(194,[0xcba9785643210,0xcba9658743210],3,0x4600178c8c402157020615),(193,[0xcba9875643120,0xcba9658743201],2,0x19d0c3c393560cc),(148,[],3,0x48110b29819cf0e1188020),(145,[0xcba9876534210],0,0x0),o 134,o 133,o 82,o 81,o 67,o 22,o 21,o 7] ++ (
  kids [4480,4192,4120,324,274] [o 164,(162,[0xcba9654387120],3,0x261e3042e43890af094192),(161,[0xcba9874365120,0xcba9658743201,0xcba9658734201,0xcba9567843102,0xcba9567834102],0,0x0),(134,[],1,0x1581e362),o 133,o 81,o 74,o 73,o 67,o 44,o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,4192,4120,324,259] [o 164,(162,[0xcba9658743210,0xcba9785643120,0xcba9567843120],0,0x0),(148,[0xcba9658743210,0xcba9784365210,0xcba9563487210],0,0x0),(146,[0xcba9658734210,0xcba9784365120,0xcba9563487120],0,0x0),o 134,o 52,o 50,o 38,o 22] ++ (
  kids [4480,4192,4120,324,164] [o 22,o 19,o 7] ++ (
  kids [4480,4192,4120,324,162] [o 22,o 21,o 7] ++ (
  kids [4480,4192,4120,324,148] [o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,4120,324,146] [o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,4192,4120,324,134] [o 37,o 35,o 21,o 19] ++ (
  kids [4480,4192,4120,324,131] [o 22] ++ (
  kids [4480,4192,4120,324,22] [o 13,o 11] ++ (
  kids [4480,4192,4120,262,133] [o 67] ++ (
  kids [4480,4192,4120,262,69] [o 19]))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ p16.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p16 (by decide +kernel)

def b17D : Nat := 0x78f17e23e4c4a36a1e57f2f0a6547fddb12f5a7b0e8bd65ab1507b1180f4fe7c2a4a5a62f3c2ef24e454a956b5e7fe0000300610010211c203195080a80a92380c81438180c332188c5f800448153b710cc804105b011a9d41c4019a08adc69c1163c15d52d80a49c81ce2050a9208246d3038fc391b4ae7406ef42651880142268110487002c16c5734c1a6a65985042d916fc004a356d4cbc31bea5db3c622797268e527d9c242984c3a27cf99382132bd21e6c0b30b8a842109c8ff9389e0ca3d2d30498bb7158c71c47abc8c99cb0cd40a9ef4ebc6adeaccbcdf6818e12768d9d88c772c3005f9c252083a021003411c080c0a101c001800008010e06200022a0050052101182200400480a4008200046320c200082140506c818854f0750703036102c6c4ce17d8f000063265ab883f4e059d110410152516e623643284d718b06b21ce3d13228216240192288507c385288b6d0bfc51d3b07e1330a645a494e052f0886144c0ec682fed312b224344b1bf92687886134844e60101910aecef9de104108230084a77a82400442a090a8004a88501ce04ac028c4000c0609d806ba286f57348655220000489a22400842866100080a0000087947c750be9a836e48a04d44096a1ea8224e61912845f0892f21089c5b52eff209a7300be513c5e6cd89431e44b4900dd7a431e48cff4556c450b75f2b0a1766e08fe68da3b7f7b147b4ffab4800a469c6d5835711b30b125e8ff0c6e5afcb684dafc9ae42f778a6983220032aa7b0b493506a1256d5a0f351846b7d5af56fcf1588044d821d7f0c80395b64a6e81e6286d6d14af3acb65fd23b0ec8243ac5400da349704e8f1160e411d540761801a41e21691810a1c71b21c04d40005ea1b2195ca6100ce20650301311e52d159292d2442e402d110b169b4b4e25bd0692ef869d35d527e136024482845ff3d0f9d0b606a7ae66d347770af82a5f26d8043728526937412a63a00f51e5be6d738ca94cd1b8d511c3eba17f45af9060811cb26aefd66ec7b13540251ac9d6181159b6efbd9ea7f4ad239087a6c44eb1705208ea3bfb94b6096abc717a3a73ca3472e73868d9785da580bc8cd4318e5bbadb37dce8600000020e00001000c6800010406143020c00200000c0240250000100010008108010980024002200000188842d000b5b9393421b0096d062c02ac7353009316002b51c381920c00cc598ca09fa0044608cc1d921773a732fd88ad704ed8e4d08a740746c83004087fd122060c000ca82112c68922400a29a081823c6491000398c9c2c15001205e8012e00c6d00e1786879a1a09b14b02f265445423218e60ae50119219e801a0a0b82303053320421d76083a2262cd909284018110080a491112e8856291c04040498141880450e68209040f8004ac2905880a2000080111d08a204a50200069dc488447204169044a2845025072344f203c44a0374402b0e17320e560072dd044ca28a84a50104a63b72b5da4c8280460c2bb11800b80945488519022047a410228902e04445381888001854d52689100734c128880a911288019021008884c0184bd41e286fd8561e7acf7d349fc3402e2403eae971f75ae79cf65266f339ade988dd9272fad40787c1e5d05a364100051a30e229007984400e3cc8014480181430411d160808082036111e44202d05e290100a048f0020e522109182aa68c4ca8c1180bc04d10c4182018c461a88141a20c003066b02168118411414811430895eaa30a1253824888a1852085a9b1eaa20f81895001e301a34820cf4105c646d148fc8b18043c51c6d5b3a02a318a3407d140b5c06b9a82633b4a10e490c71d4a9e09584e100c9095f906a8c59342355c77caa0dca1a94041fa82ed109262703cf6c5988d600b1c1660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17_0 : Between 11 [4480,4192,2368,2208,1312,1216] 8192 592 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1216],[0xbac9687534210],8192,592,11,375,b17D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17_1 : Between 11 [4480,4192,2368,2208,1312,1216] 592 261 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1216],[0xbac9687534210],592,261,28,375,b17D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17_2 : Between 11 [4480,4192,2368,2208,1312,1216] 261 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1216],[0xbac9687534210],261,0,41,375,b17D⟩ rfl (by decide +kernel)

def k17 : List (List Nat) := [[4480,4192,2368,2208,1312,1216]]

def b17 : ∀ P ∈ k17, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b17_0.join b17_1).join b17_2) (by decide)

def b18D : Nat := 0x154bf0bf41f82769c0d4baad6cf1110c89185bd499bba4ed0ecb9bb2abedb7dfa8d9fe979aced11af134fcc8923d824250a083450aa94905e8088b8c14018f82543000118a400a4c2f11008a918b2581940482d2741190021309cc3ae22043aa9436408083a106073180085824c3428d45a09e0215a1217326027345d8c124196c7818f6fc4a639a8ba1651178f637f580850a9dd6730c88332fba0c2b1f1b6dada426be1c4af9a445a609f77df99d4f5651e88e7e361d28b708c310dfa67ea40ac251c1fcc12c44472b8f77b05cc2f9477470276faa01400001b80000290e808001204e004004004880100900600004020000042300100840c01c40088800142ad1aeed320306bca70268ca40640e3d0dcc30a16f06850cfd88cf4525731a613a32a4c0820dccbbba755c382540f70017e5e0005c903a874865660ce1819c221d1f841334f44886220012bac1c84f58257480b362f484ec2c48268812082a28880820138691498ec8154e226a050069940b60c4ce2030140175466a5100e03d1a8096181409356c2e0eb29f86b50149511308a8408aa82d5670131c04d1c804de2140644144a8479848124368947333a0bde92b025f8f7232e0ded0e78355a3d45d741a80cfcaf993b3d8a9e74f3f7e26c8deeb3f572b5ab27f105800c632bdf83f6864677dc748055673c5e6bb63d238633a58ee401a565b35900add3e3803134cc201a79fc07644708cf25a994bdb6e089ba88f203a5175813a9be48b6885eaa900644174392a06290f05a12722f161e0869212107d25c621208838c813e7482330604d72c3e048da7bc11c14441d460a1bbda175f0077cb98600a68fbbda852ae6dd0808078c00e78e4442038ad88827a43ce1851168c7cdee658ae4a61c616804d1a7f3c5307061dd5af6c2e9734a4e9af02f6291649bc05c9851825035d87cbb90bf3b530c0a1a11a62d749b827b55e1832dbe0ea823414c3cf65664ff1cd48259ca8620ea2048df0baec7fda8e4f8e503dd01a004d048c00004064008020008008410008014020108820091c000060800005015030008009080400047724dd90c806abc13ccbb90aacd99e1875feb3f1de38711ef31619463c227b5a92c05473a1bea11d12168ae94804ba80ff602106c3186343c410cba5cddda224098064c988cf41c01848dc2d81020a1c14bc7cf588de49b305020415aa52108aeb9eb4b0c14c06a7295c1108a40a0847bec0205a6725c950086ad6208a4794418508000010050143060001410488800144271c804001180d30000e2a800884004028404088124000004081d494e1f414005166049b4150c01bd2055804000c43d23c1410c3020174935211f23054299c49a5e5144104040450c1f40806225802283600473b88c22083851d98680210a41112d1503a04d1258a40fb0ca348850434d7e651bc9ba6a74e5837db9d91593e837b1eed90ea4f9b534c9cfd0874b8d1f6dbf7f10b0d842921a52084002040090ddb4288432304008a62a009a010204b2424c0028c31d0222d00980986118068400095d44241174aed5594802028a4c0c502322482a910070865028a0807421c1144e091890e214401c404e3090058691b1d6b1b06137c00923a2be15dac59dc14df0c012bf58c293406c0401ca6c004c007126f3ea087271a2a6a44fe254fa4004579ec450847507822a3283103b5e974b0114a8d60c93a2c90cb6af5bc242b7082910d5b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_0 : Between 11 [4480,4192,2368,2208,1312,1168] 8192 580 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1168],[0xbac9863754210],8192,580,13,341,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_1 : Between 11 [4480,4192,2368,2208,1312,1168] 580 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1168],[0xbac9863754210],580,0,67,341,b18D⟩ rfl (by decide +kernel)

def k18 : List (List Nat) := [[4480,4192,2368,2208,1312,1168]]

def b18 : ∀ P ∈ k18, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b18_0.join b18_1) (by decide)

def b19D : Nat := 0xabdb569e50d16a8a0e2a51770be128f0b5f761f1eeb396d0039709d57dc35e90a18f582308340080048144865400129110204d1202a84a2285c890cb24343051802d8710002104121238e0f026d11305a4c07e40a30126c060e4a18ae6b80a96024181049127c90064ad0239f6527c08c8f538e7d36a5548b5c16a566a37ee54006d1344a13aeb1230078a9d0cc98ad3549c761ccf0019017e2cfc21c0c73d3b51806862830c14bfe16897011d6a0452d29f2c7f229a0710c027020214001ca04110281e800600002000420100004208a0600a500002084814d4b6080891ec2450b500e0ad9b760390bd74d0aea35516f33222d4e12d0870862062cbd1d18180f88891b63c0670d6f81428312450501c454e75fa4c56198bc51c94a5f06a210604017842c0718d5220c516213104c90008000c440c66290c050c9b002a80a8122c023038ecf9280812c56017b10d15604d4534921b39d041ddb8cccb686979b07f823f0aa0a1bcc02109814b99b41c4d04201fe009bf3a9ac33d84a314990fa4ed83ac600b944d6847175cada4ef3f2ac8243739548795721c8c62e913f900b13a52e4a95a352f0554ca9792282720ba1968154f614d97381147a12368b3882f061299ebaf6b0983cb9401a2955860e5b31d472c22d612115e6179e4102d5c7e1d7aaaf5c96cf930b49b2a41248421683a82994f582a4456464c18f3bbf0a0e28ff6b3c6d40325ef6727d3d73d666fcb80bb6d88e863537f5eb130e512967ea0f7cba3ac7ac2f0ab41f2c238ca88812e06bdcf7f6dc02948f47dc565c1aefff6c304f11bab0136e92f990f085c1dc0f1d878e1719b74b826f1e89db1e816ab0f603d4139d4a8789dc7b2724a93289cecaa4056918c500a000000000020040040402000040348410001401600800000213290000804108000208000303dc2184d2f80b482d59f45cde18a5ace0ac15f40f60246ddc806816fc815d19762629a05e4777c708aa4a1b2054322c76774a105cd170407ba170910fe0491032919825102249509ac36be87b4dfb6983e6832356855605994a7d86815f92f6f406d1ad129fe6ab0018d9db38686e822206008d04080228006000402078804a0210402002082200dc00011c00802478948113393828f073980138f2010ecae319244095d0929356854aa0024590cff521f83361c185210021437262101022058a252d0111c13301ce0962380510d01077320075e0a06d1492404056b130946c2317f8144dfa8b35a6d88226edf41a45f651dbe39030750213d06ad1be7ebd1d1cbad1a31c4060244231c824380a0990815c2a251a1e0840c220143604400c9150be200bc22953204271520a2d56231060831001223311e8e170c083c19084040444879194470029aa0600146380cca699b2a8f5469f16c612ffa02c10c1e325c7b4c24512c5b33d0a103e258105d7a118207e9cb4b1a305b95c8024bab808c945489f525000e26c4ae540297658a471c12d9f86390548f2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_0 : Between 11 [4480,4192,2368,2208,1312,1048] 8192 552 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1048],[0xbac9821765340],8192,552,18,297,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_1 : Between 11 [4480,4192,2368,2208,1312,1048] 552 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1312,1048],[0xbac9821765340],552,0,60,297,b19D⟩ rfl (by decide +kernel)

def k19 : List (List Nat) := [[4480,4192,2368,2208,1312,1048]]

def b19 : ∀ P ∈ k19, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b19_0.join b19_1) (by decide)

def p20 : List Part := kids [4480,4192,2368,2208,1312] [(784,[0xcb9a785643210],262,0x2817d5237f847b6932247f7e4b12806e83323731f8a02f65ca0da42c457b043ee403404a6178010e0898042c801909c9e18041c0008004f08041d96e9948e0e26c2b826256300b930059964905cd824008004cc00cec8dcc18dce0924508d80c7009576252927fff489a36a976f2f9881ce090f3732690a18d4f3b47b8d47ef118c9656c003f013454c7a06da54d6e9d5460139d6095bfb2b5edc062f3ba092535f0e689002100cd20002024118c80200020a00000080200000c1082045c30007108710001c931500b2ed20d09a1411823f5213fd65192448c54c7352360011c66181023cd6469890229ad3410ac8024f1edcda1f8f0e46b05df9e20861402107fa007282681a776d0484c00098554028203a206928921948c08100204908220376c24a805a6010020321cc95c90a2a060d3c1316195ca1921ca523763c9b9c227024f4415e84042290e0cccd24b88c51f2a210aac7379b8dbc0e8c1b12e1b6a66139d8b1a35bdb011e340779508393122a712a006210a3e8c7a4dc9840020171046da272a125686628462a333b1c679cf2e443531c55f94017e504bf48a786b182ec184a63e4b8d7f6fafd7d0a51ba458c117ee166150cdb000002f01076964a49c657a8880581a950147f43c45e0cf500bde69fa1a561a6fbeaf1b4a49ba5c8b4c6555ef7b5d4e1fd126848b70423f8a44681bdc237769da2ac6d76ac7b77c99756bcbb7e0c73099e8021bce78ab2f9371e82741ff7d5c33dde2968dbe4ed3be4ad52b6ff39f10f324b540ff400101a80120044c90500000000000018020c010144280002500109010081044009a510903386904c1b6a2a558ed19dfb96a18b2b7ac747a3802f385198d532e4441f329012ac0d1a002e2d7a68e603ebd808180dc82b9448100066e501c4b14503b48ef82858b35c44899c2d8ff79366b7f00c70881e28c0408e0ae8212bbbc5924ae0044a00409401000030002140420f21804c000ac0e202104c00893081102220813b4612b6e828ba902112b05ac8514000c2c3aa909834521a04599815f2035368f2900816b932ac210f90136d823b050424322890402113109107600824c4688d24c7fb4112daa213e9ac7ab4dbd65d8cd26e1017c29ce9011634be2dee3634a3fc9260c2804425269c04e6c80285130081012ca219400104814080840028008a83040900107c2322048320040d65a183b5d09b44518ad08064982c4d815a1af001c00cd23059cb3914dd4825eecc4d41adc8a5719f4f353c20033c900178f8990ec40940c6e0c6e2f02e9ad2c2084042d21f44a9185092200b823b21f18c8828991c30f4ece),(704,[0xbc9a685743210],168,0x18fec75fda51156b56e9f9503a9b1d690afe54b79a0010b017010098031c500324014127b063028bb02c3bc4468020e4066041ab64107098900f007d100791d63f68993c0c74de65129143f25d668b1fd2694e04bbee5978850e3716c73e9105c7f437527410b52e73230e068108202880088974090dc9007038818894330c00d054d7cb476fb46601c61220d789c73e072bcc50e0a90082538011b74083360214b302853c606004005395262641485f9c41268ea4105a028892246084b8882a18098833a0602cd061130a80091548c11548de5b4cac28a590dbb54612faba7e9c9e5861a2f17496dbd917f2b6ce41de5457117444450d377b0e6cc97ba639694c6e129f56625c3c643c28e17bffaa828bec05a0a2ad49bc9828a723850b60a9a44084009c40a55d2821d6687237b7acde4829c0dec4f52bbe69597f9beb1efec14837bed57a2df60afb4c65367e43daf464729cd55c6b37fdec8102dce3d60ed14eb150d400a908b20001040148541448100402420800000092b1165341025ae044228a6284ab8284a4608240fa249814830d952c609695030906e849b09576204b02209216730cd6864a981601a91564e89d3470c46ad16d1080c014e8841802320e0b09a8a440989048009841ae0714a81728a488c000c042021bad010022700482601104ca15720278c801b4560411162701352620b6390b806eb6d44a971f69baf9a49a308b300146aaf4362c2000c04205d8066000a24101078287002204cec8905b5032119a25a1118454060ca84468435902116add69514a17a06800fb228ca48f710485cb95c19e9451123f070ca620bf957516611a0e405a03b16851),(656,[0xbca9576834210],210,0x20e3fc4553af0616d8d2462439f63e2f269e72dd505dd24c7198218544ef10d04280d2231249181041569b00c244a809a10c284b241c04002042870b0874080c38eaa38058110322012517b074a424dce44164dc2d477b7c7f477e894ebf3b304c10d9ccc4519a9cdb330658152a10c0a65cae5d3f627026dfba12c398edf451fb8ebed04012090160803a284001602002a26001521fc58c10028a085515cda920b402956144c5fe02578d0022f00b580618498d55414090b950814c00074805600208407a51198ec08600011cf281456a8e01f00068a138d39c22648354218203a10128a00a0108ab3008090001cf2593018a102564da28320c6e060f2143697f259420442502a7f9b210768ff06f2383f96833a80fdf2f0ecbf484f8b9a915b723a406947646944b052c678b14257a033b15bb1a1a562a498260a30a5178401146157014686752437b4f21510a25bf2855d19132c1342d851b1106f140095cc543d9094a8d4c85200a051b40d4a2fab5128e27a301e1cab2bd981dcdb0fbeae1900658b646bb40084c086feb072c5ba5a9dfb316b8cec8efc6f56494b1e3b0f15bb6ac78703511234d0b581078d03c3fa787361f3f7a4242c2e1dd074a00024000050800000a04000080128040c0200c8400000048002000aa4a288a88abd67c52e6154b8201e6cd072c9886a02d4c1f03de7cd99259035a143e073a3042c24201e31cc0263111644032a121a034c38b09c429bc04828de85d34ba78d7790461db493a987078f83a0742a000caa60090289440892004800004380060000204087430680c536e81000d10c19a8f9830329d8d206125a75ec83ca442240180c5c5811508d044208921288236061a804181899a428b60817de1e7e1f36fe09a53e1df93132c16f9868d68497802545780ca61010a9643a0108d20090011047a0149c450310002ae202116054115bc006a12481cb109318a0c616c8d0ecbc12e1a401525201cc2f54ca68608e00380021f05f152650470f526b3ee0935de2f5247306a51280891835fc5988a98c354d072008548fa14e18551a3a),(536,[],143,0x5a0c2d3d26d4ca2b454b7a2dbcc20e77f822534d800454960407ca02181160414068058c0820fc504092e08003100b44004801240080d37cfeb33e78a99767f0b04b7f4789de1bb37ce9e4c73a993b705b60cd08feab9c9ddf608029000009c6185c0088800010462300089eed8d02bcac618407dca21b71de202872a66827126c22c0c40a8278c091c7346263b3d96000e21a028046806880851464518a314b1c18780009d20c00b302ccb1111250209d09c30b6aa15aad63d961a5028edfa6097e4eaa88fe24aefc03fc944aa083034b158b2fe118811dc524aba606c16c3e5bee689226637a824c013d000360116f34e21a708d10633163434acdbf8fb3644e52c5dd970699fff84897420022e7fbff662ecdde89d546b733f1b16a101d2d45e7bbbbf7cecd5ca268caf682b244d102100800000102030800000808c0200080001200c0f051d5a040c338c8a424751496d404101b0c5e90db51a2d0d783835c516ebd3f88832802ef14f28b271e3a2f1211f697398ee028503027210001001620414062200100093aa20c0ba19109b02881825d28011e982585a84e0d380133c280aba14c822c643509e4d84aeccbc1b2bc853b62998f7ac5350b9e9cb340c603400ad0b0084c2021e0c22ce424e4047810b83f22068dac611408063826019021851922d11c0acabb5176bef131c8e218c989c92c840d78c15ae0380c584890a8931e5c155)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : ∀ P ∈ p20.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p20 (by decide +kernel)

def p21 : List Part := kids [4480,4192,2368,2208,1312] [(280,[],80,0x155d7609b96aef194feb2740136452808633711148aa68032917184888664d121c52f4cf20d4123664edd949c0d504ecd35e80c0284b5019420880207b2d42108da69171721b120006b088e49991314725801490b04a070f3883525c030300a5f820476c4be96f829079348a39e17176e0f4660008e0b13b5b41675bc84f8482a4228019828f2c3040244b85081b51e55042fa15717bcf7868ea5b223e434bb3b3968f0f5c23a16278e102006c0822000008000461df02c2c18dec504310a85d13139588e7603613fc2403351c7ee32162118026000c005142208000440820b3958408924d35691113434c0000927c16f84d3b6473f5eea4dc3a440000220910021439839013fb1da2006d28c070946dac2809850a0fa92de17d5a8b50c338d05086),(208,[0xbca9576834210],6,0x257a1a4a2a550a86a4d102b33703988040e1f5294277),(152,[0xbca9576832410],4,0x11aaa14ab479e3f4484140244206d),o 28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : ∀ P ∈ p21.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p21 (by decide +kernel)

def b22D : Nat := 0x9bdef3a117d4a823366ee990294441fa4a76310b6fb259b4dba3c1294ceb6a4f81e060ee43720643830883940b05589cd2b8e1ea02822aa0884c061440020890743c1ee60111946368a462cd21245462742a44a2a32128421a11415d155f71a320c2af74046c0b4080186a22211c87581402983239abf18987456e78e2e561410d15194b16a01968234db3ccb4df35291a808c73eb69593207c626559499a18ef89c96752e062d811ce00c2b9d53c0e19b4fcaeb8e0dd163c9f4857e8964002091c28000c044004c510080849006488b015002820048a223200c4a180a8000208000aea19dcc0e2505e911207791a8a75a7a0fa8a130148cfc5db4b44d88d711a562b16dbb0c24e9405a2d146c0103031481e1222280630b6a488104400ab104e90040cc09b30060d00e571c40975002c33558a00780050188480456401cc2485f12c408938f94d04801152428a01a0313288100060830c8a717d0319a2c0215b1891fa21d05a00503c768300a05039ca2d0c2032008688302d2d88349f347b892c044404122c9fd009142ce4393ee0ba0ca364f3fb0e8f1515a8942d3e20651602068b88540b1f74487170aea28660b9751b5419e2824841104239cef6eb7770a103139122127d7c7f6663ac4581b36c8720993891f6c6e0cb15e03f16d572b8fa31d18d3f999984482a1c2897ca80d61245f23d9893049b05e9ba079a3b29a017342706c57f43692c52800c50fc18a6a70eaa265fbb4f4328d608c8789e4ae783481a568e5f3dc0a2f7a540a58a37e35ce212854b38f5c59d4da5c937388e0fc04ca85c3bbdc720157170344b2d7e6a533778742504075c9a56a64a7cca5ad51e1bde43450ad7ae4d762c2bcf5a36e8967b05182fc5c6711417fae24c3dce622d1d44c376180000020803018062120020002001080200400006001001288018000000204100001100090004ee3dd920e4bc2d8425f3d86f493a25e12806233835a1a8477b01999bb398385906c89cd0a8974f8929011002269581d7d28fc6920164988934a89a02a4110403301914c42a4c7b082f761d711d0a788088b04e8da1a61590d610851cd088e180182c86006645bd852d0fa08776c487f63d48200a504098020a002630102101608002082400240116085411a000814c80010100284608801693750e3f2545406880424dc84e834f5521117e5af2c9e70b8c55dd44012e4c308604b99439a29d700702254155f0c00e4186a49f3d28a39a0c4910017481845ccb1c1038bc18650380431faa173a01e4c7154f2cd25bf547b264ef1dbcaf33268e0ffc2c5507963cdf32b8724eef774587930507a1053442c701180082400a1042c04201115490560806404920640122a442a8a0000904c4e08800e0c20c305e2401050010059c15244ec088418095b80606810212004020440c191421393123a7a406ac34f53293c4ca109641568852b824901ce677618174c7318c334704b5a4241dd252f418732060f80a250a4bbb388697a9e2ed8b49288842f81966c731083f55a0ea11f7c7eb2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_0 : Between 11 [4480,4192,2368,2208,1296,1160] 8192 546 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1160],[0xbac9863275410,0xcb9a876543210,0xcb9a785643210],8192,546,17,304,b22D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22_1 : Between 11 [4480,4192,2368,2208,1296,1160] 546 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1160],[0xbac9863275410,0xcb9a876543210,0xcb9a785643210],546,0,61,304,b22D⟩ rfl (by decide +kernel)

def k22 : List (List Nat) := [[4480,4192,2368,2208,1296,1160]]

def b22 : ∀ P ∈ k22, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b22_0.join b22_1) (by decide)

def b23D : Nat := 0x326d25b34ac788ac468f0275bdb3735029fe3dba24018f5f47a2fa63bc557bfb520094b0d22f7ade44401ba488410c085c08e0472e17011806914a318e801c2003c9919700e841000484610c2820e11090d1a20d2b16200201f387d800142a032c02406530270186e21b07042500567a4d944f504a8484050c2732ecc04598b207464324ffa58532ee2b400f0cc1519a4884ab0e38cd8e12d2b98245f4c0ba8ae7d2697bac0b56b3209d2224bedb164d4ba01d477382c716ae1d42fa4c0e133622e416fcf240e36f54005c00000840181720410b0874004220040006481408d0200288000860000105002002080a2050448451ce97e110a01400172a1b458258af3c999841a0d10728709b20eac7f418281541b0596a2e97d2b2e88d6625e040280140b93d6023af321206ca4088044042c1506be8200527baa3a04c61ed2341691254008736412325180282020a90c451882340c560100710012c420060064000080233325b8c041b14443e842084060861e686be72b311d7306a43840df17863cc69d637835c5bc7ab4600021020bde266f5320426f393a804753d80c554a9262f8dda7279f2a165d99bb9b74980a44ffc21bccfede67b3ad408bd28d18204a8660e0fc3958c0cc399bc381590d18d23a091123e0011a5e66b22920802b7d42433238289dd9687235c2a0c9f812061004b0b66866c311c298b1a03859e5f5de895023791f63405414837969f4001381a90d474b20c227e2040e0a828d10e8cf42da15d1528cb0701542c4f33d941febf0043b689871d0232e36e55601b32775b81b52d8d31198da4ce6921a58a0fdda64566cef68344f3a5bd541e8f13cf82593a6ff1bc175886601dab3ef8c0da590ec93d7512f898e9a2fc1303db5db27bcac28e419c94763efcec0a2f5ed2730acc131fbc9fba8f99be43564fbe0e35343f1b59f52e7cb6c737930100082000000400088000000000000c180804a0081100400080000940c400000000160500080000251dd1aa273670996001b438cb70d258110aedadc350660b840b7a031d9901cdca3a106d63b0d340bd8470606b694c9415df0875070411848188f452c4b2b681960460012e8ac868b980985abf6cb5706f5f5ed95e7b284240eb6b3c63a29e7e40d6b868a8784ba32a2b643480660a840fc3493d455867a831801200402000020322104410850141009480810440004c400ac23000000583821440088000c020042a80d81ba20e2ac00a770c7580705f280099bf25d72e0005221040c50f8d241860cb1a8ec510e4321320350db45b987211292c091e21a8aada4c5292a1d8cc048802428d0f8c1915226e1003014b863833978d8513f03d5aec117ac82c9d8c323c8c6d31dd542facfcf08686b516f363ba48cdb5423bdd248c051098c01ac824a383a0085011d40666200004028142300b0180c58548443c9882685019001c2021e970218d708ae50c3c054301a41510040094312c295801320a088d2109cc20021a0b400344f0a8a0a70ac1bb9072ccb45057cc5644230e819e1c8180b859d427001d7110b9aa6701a663b4208a53012e8a2c09074164eb0f0dd33ec10da507970813c605a487902664ba414872f5f07b0676b420ecde4f6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_0 : Between 11 [4480,4192,2368,2208,1296,1064] 8192 560 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1064],[0xbac9821675340,0xcb9a876543210,0xcb9a785643210],8192,560,15,321,b23D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23_1 : Between 11 [4480,4192,2368,2208,1296,1064] 560 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1064],[0xbac9821675340,0xcb9a876543210,0xcb9a785643210],560,0,63,321,b23D⟩ rfl (by decide +kernel)

def k23 : List (List Nat) := [[4480,4192,2368,2208,1296,1064]]

def b23 : ∀ P ∈ k23, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b23_0.join b23_1) (by decide)

def b24D : Nat := 0xef04624d95bbb6bd2acc68d11fb6bae975c2d8f793aecba15b1f7088cfd2359104188830c02c080812c0830b0f0068a951d9088ce0222812eb22a16a40819374720b6690c08aaa821faa48087641a0020340180fc0821282002e4a5690017bb066ee818a45e0383027a03986e463ab13dd050aca890a8912316603361e1b377889d389b64589ff2b69d45e92c2f470ab482c5ff2ccca55bd8b8cf5a0861000400720044460c280600300001f06808500010444000008041402011b1cb19b58dc2988d1849628444e2656d0542fa16bfd794d4cc98390b5c646405403f4c59614e0cc81cf5f85743878e016021883ddb8c86c0975325a883b28f4269802821008dbd00000512cca28006320804895022a0425da220944100881c8b2c63c228a12067b92404908292b464c1bd1a504424969028c52490672fae00cf9d5fe12678d35801f90eb390bd79754f75a890699d70e259e04009d198faf5cd3645c10869593c4bc08911ac21475422d125a0a460e6de721306dc8586c7e57cced72985506dd309bc6508af706596055467840a8a60406770320c74c681c04c13589d1369154e356e5a144b0096d0d6d49cbc824c2adf6d86e3bb8d8aa4a9d982c9e85dc87f40da538a29a432c14a012f366703f695f599668fa130868feee44426d3ac939324fe9ad87c654ec58ca3570de6eccc36265916bf559226365d6149edb4ce44b82f3f6233333d8c6b62bc7d7aef107f3b5980104828000800008010120000000004211200090c1400100080000020024001c19be39b4be3033d77002ff5c7fe59084225d051f518277a221918a934001701c1c4230927068440c3530e2a682210300c8c143886ab34841028c7ed02008424b212e020170fb03c22075e8559238490508c10037823ee17766096872400230475c110104188200112300801100003000280882101ce08023440c025480029c11c452618018f9f608038b050f038108a219be017102000e04503a43b0322c082b0832a8ce6a001408101805eb338c10401d5030c1ce5106444130d804dcf9f28401f302e0731ad33c7df04a6c9f19c59de42b4e628dfdbfdf90819322811021272060c000948314882a191082810c40c2124018031a280106810206904361240ac217b814960519c2e1110a2f081008261bc09642e12672e217107112082b58801c88e186d7cf9e641b0f1802601672c1009445131248e5edac0f7659da4a5c242aee6e197a32098b93d9d62e5512b8492acc501f1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_0 : Between 11 [4480,4192,2368,2208,1296,1036] 8192 296 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1036],[0xcb9a876543210,0xcb9a785643210,0xbac9821076534],8192,296,29,249,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_1 : Between 11 [4480,4192,2368,2208,1296,1036] 296 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2208,1296,1036],[0xcb9a876543210,0xcb9a785643210,0xbac9821076534],296,0,47,249,b24D⟩ rfl (by decide +kernel)

def k24 : List (List Nat) := [[4480,4192,2368,2208,1296,1036]]

def b24 : ∀ P ∈ k24, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b24_0.join b24_1) (by decide)

def p25 : List Part := kids [4480,4192,2368,2208,1296] [(776,[0xcb9a876534210],151,0x2bff23f011dbc69cef8de0815073ceba0b8598fab140805828c0ac028ccc42ab721041b9ce1400187c7b04887e83a8a661480919153c0c20521ae131b8547394e68735d24536ab3003c0d07300508d250cab91567f78a3f2e35e3c84654d921c01a000284098a2800020020000954180089945c41fd000280a9241ba8ea20986501808861408882d48100c1c05591c63156745a8a0fc5861c000a00f035002082841508330d4420484043872f291a1d901f34f27694a399c420a7061c04f715e5b51d2056208c63cd79a707fb5924a9692b5998a0cb70960bdf018de06a4b498a8a088d39993ea4b61e9728064446eb23882629bd5a1650150c08d05e527030806254861b6bf9521dae2a4cc52665a613e5f78a04d25febeacaf5b31320ae1498ff19be646cf8a57caab4bd3a91bae64beb3611bfd86dfe93dd9b2ff57ada70a52909000001080150d0102040a300504020000088e04955956f6d0418800650a0bc043b9a98a65192954411dc2008298d4490124aa4d613b9e40513afc1a33df4602f447020641808960e5288613001c2921108032850c08c40d080122003950407f06253d00ae02c5c6ae12a5471032d4816120de024003817a30200a8885889822705c10ee9e40870348eeee9af421d76e73e9527d0b8a1808d522ccaa1802a4818111f804c084000501c9c440304409c550804008440aa00e320174202027190651ce427b59c68a00b682e619420fc92bb801db0ca43d2993f23cc09e00b0c6b691b),(656,[0xcb9a785643210],148,0x33239950726e1a5082739d02323185ad7d0320050401140440492089340220205c04024dc77dad0eaa9b192a6dd4643e9c04d01592582306db14531962fb9d055d2df415d0fdc93fe3e22e0908d42da99a2130cce315238c432d6040a04011011026a0a002011106004142804069028a10e4ca0c81b15f09ee85097ac140da8168573a4aa00b18064215206a28433238603404a4f025481aa990604080880cab0080665b0e4060b482304522291a96d625314656789047195061ed97cfdcb6c8e8a41a81f9c38f8fb8e750dddcc05f15c0d578aec806eb5909a5114730ee389be01f255a0540ca6b1e038d4c2e236b2060477fecc63564a2f135980a03c4610058848872602ea5a218d2deb385cdbe0f79dcb1fc66d039e3d88df33fc4f546e7b3f38e2e76d6e0146d9dcb243133be1a078def048cb6984184e200018210120031006044210620800100020040abe288449af8cb79492d4b04f6f5cc7901d103005820e4b3c241171b9c60526d208934e40acca3c0f68ef0007062050e9984924d0047a9a420a912f32448163210203980d20a18020a0004a14490c50b700410910065124800624949101614010c0030098901ce042004450395313b00e9a6654e0dcc75e4207bd8852f7a9193c3a8114c4e028200091494c1400800a3880002092a0b120005d436400002e2ec0a64442a0c08422b7f2efbe0314c6790f949008be5e41806589d2a2a05c03d32050050a15f9470661ba3505),(648,[0xcb9a785634210],155,0x5a754db82406638169e75349e1f93a49f0365d9801701949aef2b2040591a821291a3ba2d2001c26817800c201a9092f0480884a9ca802841be004af85998b5053560a9f6a1991b5a0698ac11c8b02ee68ded4e5d813e5b5cc1b6cda22b89cdc5800004200800004a108000080218c00084002145a6f16a301f9ec0a10f36d6c634a7c38775b8807b4786320d19ce8618b5ac106380030441826240be01e13350b10024b30000210989b4833516302029031914800fe0011b277256064003814538e2422bbe7638e4fdb79d3c13bdd2e714f8ea8b921b4f4d1241d281c8c76f68d5c0080c0e492184c54ee4c2b8c3aea0e5e006541e958240b7dc072214620520583d595100262d80d28706679120446bde11486256746c4c5fdab5246fbfacf08f87a34181a51cf0aadee7bbb402734954380f6a838003262b3bff652bb9c27d697f2a7bdb1d0bc84c00041500500000000002010072000245040000952424134126ace548a7b44f119a1d171c30b2c033c10ac20a60bed047a3c3aa30ad52a16c34d00939301f841753ff4d58f674065cd81c594b6e210c000a0013884003cc04802a4408b2481100408e434c3eec0e725c040443d8161c2880e097d5418345d67fb14a92700ce4a55440000606917256a0eca918403f7fa64aa77a22bbc498f567132b6e1040634800415048040361d848d004c760a400284281145304919051651040a4011b47138b21b190a22cd8bf247803b00b9eaa414a61a8c08101218900694ac950df399a4900e8007b9e654f2),(560,[0xbc9a576842310],162,0x358056f1cdb7e3497871e8740bfea6c320a82d6bdc01211041291801cc5b04b0d254818a55d2000410c582998a9018750ce91a908a62d390688901d0f8c0d1bea641162ec5f937bc28c37050b618922e72565f8bcc423e6d9f4871186a34176c557e86ae1500d8085048d60480060394e780d402a4248080470009750981ca04c77e5818441542e3025483d9420d327c0801120b166318023084f03f95091325288d6c90103101c040183560b31052b402595080e830444049800a0eeee9420380394202f4408b1b40d2c4a88b6d95816a1d22721c5996290584ecec5e74a16784a478d9b38f20990020a884d8f2d16ccd003d07aa543e2465306b6e1d590f29abe47020d4f1e0779147006006520d04797020249260103680e4e8a725eb2f177a1f78ca39573f3b9facc2318a475991cc954455a62fbe4db14ef4385da8fd2425e406b2f162f6e8a02f85b066032b80b50bb6e95952875520000080108000006010010a404404008100000000c316447215f67da5b1df892bec8226c0ba8eb99136b591967733cb21625449006bad337781318f3b6a98c17c3defc1282eb800c2160cc4c0e2ad54b0a048000403000208c00040280020000c4000050a01e1dc98b42b1a38409604c098f1108c8af30c201b20709519847a14325131945a0001850afa8e08438b0169b86120dbafa53163a7d08358337587c0380000143c24689407c0f4805124a0b401501000a480f43a009664c8180d42832814151049a2d209941302a04ce09e77444259e1ec410abd518e1dc12bec83e70140721a0a84588e4451c454a58ac02ad82dc),(552,[0xbc9a576824310],156,0x2a42624be4ebf3faa1ac8e8c464fe7789fe696c8dc083a82351600681cd0f462f10a338000c051722b1817802291a93032409150af00c256a1386ad94a9bebaef454328680edec33a600060a23bc8bac8a7d1881603f62b10ce3518a31ae15d5aa5028a02810188085208040280b88081942001420b46530385835f685e128d10e020a7c015e24b95a954cd149625930944c8093a07427601153c146e2b0645400019810c00175e0109a8452c015a80044188a8ff8622cc2b908a0fe961032c086a44302be7487f2bb83bdd0597aed095b137f5752e3338a4691e7a68ddcd01f2810b00794aaf19ae067535b5287718013f3c22a92a23e040448c839fc0afb5bc9803e48c329144667c436a08c5d6c33804ae3446aad5a3716d581475d444c0f3e611df8ee64295882b84c5657b56e13dd2faa246a1fe69fed36a96cdb0b42ae5e2a9722e274abcf791f29e00000020300261802082000000344000000800094ced486438d0233dc79d82a7a03be808e079b7886c165bc3a4881e1d40bd5b6ac116360a4058b4cf353d206f490324f65a671dec92d7841c1b1d047645901aa0101884510810010020007010a102908820744542ea44206816e74ac196081800e82b081207011128821004044d8e410f13870146a2ffa137853a4027edd0995480175326759347c72690800800631069302e9920142a00e48200a10800b2e00431803044400224b08515712309f1c61804039504d1fdf7223d39cc30cb04c6a7ba4e0a9cbef406f2a0410ce012088ac21361901817d0),(536,[],142,0x106b706bdef29ca9acd6246f39be697d202f07240d64a079ad0088d550d831f939d81486226b8048100002014ca0800d1813008f08ecf6a8655335d2a8d01a7096cbf9cd4e8ae3b603cf713dbfdf759b2cc3dd91f69406b209041401000200412004141002498001540005060c62ff0718e352648b08d6908b92a1a485000aa9034359000c228e1893058540821228c22811098a152bc4038190a600d060a1a00c7510b9d183a81089f0608d06ac947518218e913af5381edbe813281e501a3a3b61b7b1d66e910ef40c303015d595e3e240d46368202003fb4c2641ac34202e9225b24830fbe2a604b64c4589a98a4134a2a26054350c412a5b50619a038f7c7060b1404effa6d453c7f4e89c78aac2f1b26dbeccc7e33b00c21765a91039f57a7e27d1cd3a1375de617288379010011a0840088400200180100005008000008f5a1546504940c64910d79b7d88c40063f2670c44793b2613749267d453c80787315a410aa900c7d888faa4da8c133ea03887b0f30065102008c2827014419a03800121258411f86a3a0b94043006a85916d127c0416807281920cc3c0391502830601f46376841068e2f72e238154c99787e75e129214195273766220ae4b20100244082408540601ba802024262c42505c9602009a0fde2c47c9050e6e2622fd004a991162030a98a552502db7056762351d0f6190ad0ca0a69d227eb30130d054c),(524,[],130,0xd10e8585ec431a1dd15addc92614c6ac9c29c5105b0582818000c0541924280108040423403e804504e984a221a0400821222b450b533ccfd2c2dc4827d38f7d9fdf10c4954b7ff210b2a402fa0f64f6cd150040000804d0052044042230a0001068948e12e498c0829542742222162eb92624339e9d2cb0b30d59a290d4559616200116d3140044081e001c5481c0800042dba0092a846e0c780fc068c98156770e599323557f3f8755219d737337cd4fe3b7a88a88ad4a8dfa24c1aa6f1782d3430e706953dec59bb91ed94acd287d9c532427d4707c27c900e13ac40c3e0448029c640c6fcbb963cbca8970faa0178371e52f3c1e3cdcc27b3e03ead5fc7b7dbb294fc3f14a839b3ece688f4424e4195f66d908d028410200000000000015040840200843b585070c088687e0510018e5a8d77d604d098f907a1c190323700623791daa50974ca29478b14e0101e7890810367a0a0090e2980c1016108290220059000129124a0148943018520910b44c699ac20c0ce280d0513a0c82304088dee86eb3232122c27372e0cbda7042fd7c1389c0930100022849ab51c8b38130402200d800123c702521810808d01503c3046800fa20c4ba5a81ad86217209ddb5267daa3193eba35e5b951257e97c7014f81020ac45),(296,[],98,0x22240ac96b75fc82dddfb2c1196458710a09260ecf009a2110a2a8008c7c160040104971bb14afc6e400b0d1bb78dc5d093f0648ecd2d777642f08790cb85244089c0000d298a0220201e30c40986014831905006d081211b2021c061000441086ded063a60680604204cc8008e05b6710384a67cf668cdda5c5e0205a162cb97d6024c72b7336b11a4322603392e0ad71285c75ccd03d3277166118009cace42c835cc3864c67702c1414797b73c27d9d9bab80d36c2be6058df223a3e4c5bdacbcd66d36e2fff7156b6e91e43a246b1000000850100010420090000054c44dca305952e33f5a7183205e0c409260fe401960a6ea76834f143024bd94a0c58bc20015088000100216011048210b802c06b562c2205db2e4a5b0282f638574091088a80054413b7b2316168a40da7f68a2b5b880f10402c06148700244038093839c0700a504e275427100003366e6a171158b642e9466b13c2ec3834af2102f10d6946),(268,[],77,0x98960d2ced7413e726a0440f1236ba904c054011918342022b6c19813f05161a5fcd5f9e492319e44c9fb725eceb87bd240950300000232048a4d4a40e152e0ca01d0230a401e0df11f111c5160089902202080a06921caba232036a1b2c426565ee899c2d7c1baff38b8628d118d843ca154accbd0274321e81ee3aa78e71c84ce16a0d32834f127961f75fced8aef62c45d1781aca9726bf419cbfbb8a202a114b7c00301d000080004020002851035d09e571e2021280d82b49926a6312105f03818f067c601c3604108a2802b021000000a5788e802a42b4f032f8d888048450d69f82c046f706932168421e0b23e903c8588801825040441521a81aae230828ad056810af085cd502a6ca305521cfb40c94cf8ca1),(208,[],39,0x474a5b2290493180a42545980e33a1700a72843ec47caf9b71811805028c440c70da58f0144881f51a41165015881d931e5d43475542120902e3832d43ce2cc42179052430160dc2a184c86e76b0ddfa794920008001140058bf85d2f7415caa24068383411c500c92000293425acb1009881597910964eeb104080002458340e68264894a025321d761fab4324),(200,[],39,0x72ede089fe484cdb00c10d44480e53f304211c13ba86b530a0000884010fe5eaa3d0d67e4deb405308b48062400e9429391640e521281f805a8992c52f2ccc99a5c0a070567e806e28f7cb298316a7e01d6ea100841640011013832324a0ee24e9fde9930492208030182112f319008cd94916154107bf0d43aea2201802b030a44f9a034e49510cb1043f270ee),(152,[],24,0x2eddbaf8408102a15c88691f8ac5d200008830e8169c1065ab60a010874a0a7bd69480344d2e4c028a18bf56c237458759277300020404d5822a41783bdc134010003c2f1d084706bc7843a01d0244a2592504918d39a9),(140,[0xbca9867543210],9,0x1d35451ea0de0a520540f900dcd4c4c74222a0200e39a49eb4211050d41137ec34),o 56,o 44,o 28,o 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : ∀ P ∈ p25.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p25 (by decide +kernel)

def p26 : List Part := kids [4480,4192,2368,2208,1048] [(1030,[0xcb9a876543210],137,0x6f49509c3c697a1074c64ee4c99afdbee440185a082da219291f00c02c0adcc0fbf249a0d2db8006124b000f82c0980099020012a44160c2130a68144923a06208722b021f9eb82c785ce8f94ad1a122c4436388938260081188000e130c1c010000100b0000048b63b2206940e661202c3468f00014cc702624331093c4080cd847b5f0431c0690bc28210009112460c0504c20025050928202e84810b2464d0911941944ac90970294248a1aa4b96da3b50e3a5cef27d77f07027a06b80655780e67c65888d25c50b5e01312a000b8eb05b3d7b8ca7a822c9d070f278ab4f3c2e895ec74054a995100611a6810181248bfb20db1995956e9918c8c81583f530a20931042971f6ef81793a46984cbdffd24557b0cbb0cc8bcfff34f641797b37a10fe24000018560000080808020000000800002c692ae244866360b2a3d2e6709f28d940d438e7e04a276da465c53c0b1aa944ecf9493ff6e0253b1bb84ab8118da06f7c5616510000002a04e58c040080a100820444062734755eead489001c82170b42ac215908ed8efe3e0078c484bc0185510c0e0c843c179c88d49fbf05b9eeda07c973dfba7743b48220c94400044028a0e05051c8e00203301282025971884262208dc3000a0824900499415828d5edacb1b6b4e958984a5ec912ff8152cc29f3375ea683b0f3b043f9bf19a),(532,[0xcb9a876541320],122,0x2b92ce32fc314b8af37d15217f89b1300639bdf80d210013389a08a810c5525c019001981729701199349503cc2915cef8c637af43d6707fba3e23eb473f156f511458bd060d0d71a422c7e26800000001040114150024d091400280f9a5f1b804e922400392c00205915a56db51746629ae168a5d22d0ea244670800c4848c886411510513b4281528284306c09000029201109a0211ba20b9f73849bdf3aaf53f79cfa3a78973e64aedf3606834e8121c28f20147ed50634ed07e8536038507352150f04e33e4196a88721e0156660521ce030101428322e9754b7482000fc41130314765d2c586e0a0cd3c0d974178b505e0e86c126d7f95e8f8a614105dada4c8fe1000410124200010800012000000481a4ec810809517d04f58926efb20a872e5c30a48a1e1a494bc26d337de427dac023a686f2c76bc10eab330056ace38800000102000800202980a20851430519092b0f5e8102f0b51b912d2a0b8640dcc4440c3e17394902208e62c976e55227816d6b9ea294481c9daf23501480009090b00000e58022a020008668ce104013520c2800969202822a48cc7b6972f04aa30838e22894a39e4443eca9eaf1fc2827e04364322844d7e),(518,[],112,0x5353aa6210db5d46f416262e8cfe890ca6145e164681608c0320547a005100c30080980014516c478181467abc8d7fad0384bd542ae0e79311ff55cb5ddff379648d2eb5493f1809642348100080420001004130c2c400d813c7510c98d0146e260b85f498d024c66119057c2e701a866e5080680e0049414901d1014c0591a034132164223880d80062b380ec810cddb498697b47896bf93c4bb28122522e02810408a0a822cd387c709faea2a84b979c8d4e75a4028ef3157d99975ac11553c453693699329dc11122b807b458f40515de3724a127bcdfa28444c5ebb45e5a3dcd436e62f690eeca1f02fc2e5c80220403084520211000000258044c4d800030a21f946024bca480907cc872c0622a49cc287820e480ca59cdf0e8e28a5fc804be87a50022100813005008c082050044240148471104950014025878c72b0132a023934c6e8d030f61809e39c0dab6a90cc6915c029330358c5eae5f5800b04e4021a0a203fa04223c304a220200bcdc0f5030040bcd824c81fc6028db9a365d60c9d3d816f3b4df40561622527dc41288512bcc40),(304,[],86,0x3f4885db779f2a63c6299f002065624246f804102024710c2a14d664098d06796175c31f2783f930d3a4ba3e8c1c67bf094d7fd5923b041142100102a050520203050aa30588b52eb884a11180c8181bc440f0a00edc011c56c6582509440c8965c18620c08d4b528984102b665cb051ca74182642e6a9c05e0262ea2da991aa819c1ec1dfd1000eb256487442bc1158008b811083966e5aa07a90117771351ecbd49926b2ca7331277e075e1be2de835ada41e9afa63f01081020112204080000832b10037a103669918f7d2d4212c912ac00230340375818c266d386548916910a30081008025840808930652b14a94e300485154b3248850a450b004b9334444024a95d16854f36f3a3f9624b0220018000704c910012d00111b063c818c83a0487c4a212518c0347a34230e1402011383582e582251c),(292,[0xcba9785643210],63,0x57659968cf90ba32301325465821110d061111710f8101022d156a06df8cb1c54edc7109fa529a8230000800020005029ff727e3790640c03611c59f74974110620ec0052446009c39e27d9500020ad848150bc9ad98a33440508bbcad93e227006a0654c75b3395a3ab314a58e04b762daf700f857305a0e38b2c948f609135298af7f13b6400d0044100050020dc18a14c290528980c1502d1014a102af93209a4f2948ea000153a0e02800003ab050b22b81da0346ea81100b15fc74878d0d9a110f40f05667461504002514512072d5d66a8528c11183c8d39022282d947c2ede5114),(276,[0xcba9785643210],41,0x1bf9a42461f224489b9040ec1820145f0a50b0f8645db6f20e7d021014a21c3a86a504a18f182002004a0605d1082a04ad036b62c38bd3b43789860c022f380a60eae026ccab3e8c5dc709a05f10f9019d9386b8300e36f0000a400000cc1a093828fe6c6a36187f00821d7f20281880004fa39102a0f5a4e0d564233a576eacc565a08540050101305a6488f806a58ad148e8aefd),(262,[0xcba9785643210,0xbca9758643210,0xbca9576843210],0,0x0),o 22,o 7] ++ (
  kids [4480,4192,2368,2208,304] [(268,[],52,0x2a7e5a6749706d9f801a2e21442401721c0dc28750a7c4351e6e977aec2d4c83c60080000002048ec60f0c3f5b08b4024ac2d8399a080c4500204053762a25e9692cd7cc8734adb24ecf012ca3787ba4d8f7048028008226cd68b37f4941330c9c4f96f8aefbfea29d91ce09ddce30000871000040bf4d18e11402b039f40809010078631807caf890000288612820148587006d483871891796168f4590200e2e824001812808802c84e4017d24c909c353639a9bc44668057d01110),(208,[0xcba9785642310,0xbca9758642310,0xbca9576842310],0,0x0),(200,[0xbca9576842310,0xcba9785624310,0xbca9758624310],0,0x0),(152,[0xbca9576842310],4,0x629880a352db008c001b30c0e8036),(140,[0xbca9576842130,0xbca9867543210],2,0x16c9082a881613a),o 28,o 14] ++ (
  kids [4480,4192,2368,2208,280] [(262,[0xcba9785643210],26,0x383611784212052d7b2246d26346684af4543290caa0439a1852e90005003df80bc4eed0210771105fbb10a081baf34fed8ccf41f310aff00820902db502fd7cb2fcc130a000040750821a1229b53fdcd5595240400b6a8476dfce626cd4b),(148,[0xcba9785641320],5,0x15645765502e84e261391330729c040c93365),(134,[0xbca9867543210,0xbca9685721430],0,0x0),o 52,o 38,o 22,o 7] ++ (
  kids [4480,4192,2368,2208,28] [o 19])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : ∀ P ∈ p26.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p26 (by decide +kernel)

def b27D : Nat := 0xbde8cbd518ef0d2216953ebe769879acb6cfea98a928492cdcfb1359c6325832ed5d49d76f880900080808021f914480044301c2100320981d2b021f4328912063052855f1d496e002abf403e00cb2b37695802a917beb80d628cfe84e670214c1209c4702d080f816a00e20610b205403cc72a878281254c64cb1fa75b75877f097d59d00b6dec3816dc3200601308c01a28458f59192311e013cb06652586147d1e49d051d9c9886ffdd01125ff6e1f828391dba0dd1949a4322b4b08d1901a08b2482c0048c8000014800007452800003c8001418005610100102922208020408009140120f04114134a32103eb6eb27b9983a9312b4c1328c2632500caa95aa06d5962acfad65e0e26b2447081701423120cd086976e9d000108752036da2803d108cfe238886949d55c71d44a2e87902ed2e0318a8568d890790802219e0120a180260144084f825008004d246700061c029375186bd021078a244a11252584a6f84c4178935c579188004230488fc3e610938800e8209528029491535ef29489e5d3b4da4a115b942524bb4f3e0df8679255d54c93e471acc36f6dcfca4596ec81115c13a3278bdaa0fa8579de411351c91818690827c450084683d0e3d290e3b1510b446ee39a4d09c827a6c0514a447a025a54bdc2bfaad2e57cc408dc04107c74c7787e180d4170a1d6121a9a25cb84184aa8ae00e3b00413400466f6620073807e89f486d3af10a8e50e00084d5b314159c35b0bc641775e34db0204e7f566bbab9f9a8524b817c91c01f611b04eb37140d6ea007b8335198e8c00d17ceb5744a9bfb3dbc41b1329a5644d672b47f5e445254bb1d6d0d5df75fe0a85ff7556a9baefbffe6510d32fe457c2f17e36fd13697c0f5b4a204b3b67998d038a7a82d6ad005049001800432200040908200008124180220840400000542100a03004020084320004100802af94f04061908d4428341283d9a4ec9e23d9408c1f3bed21d8190f0c5b44421305fefb09751caea21441e4200dec1904665280d121b26a848292b378bb0184361006cb94ae014c995362c35c870476c2450890f3394042c1ceb709b4000596829254212818610442b0585b61406d430612400240200020040008d000220010231040ac02000804850840402d4caaa05840200000600040af4c92066fde9bc8720852dc8f8f086180002147779b52b7133d8003555605a71669871091891bd58146154a0b1a5020265826880846af52e9038182405619b910805115a22552737e8d963057599526ce49f69c649907d6d07cd7ee27a40ac772dc6c882825e83fbaa5d8a6e34f9e65dd38447000c4a222b84000114001641263a10c01884224c08046be005e204430e1a801a210120008800c442b1cc046147a86912288ec901441485581c21c6a30402a0054a84616120204422508f410e0c244aa8015bc8c1c524131137c05b941f90396f683dcb51a1b407ab09a230b09b7d328952b8cf03a58b2486267888ee0d62c0c6625de4540c0006aa343a6e42906003c1b3eeac4682074

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_0 : Between 11 [4480,4192,2368,2192,1312,1160] 8192 560 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1160],[0xbac9863745210],8192,560,16,304,b27D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_1 : Between 11 [4480,4192,2368,2192,1312,1160] 560 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1160],[0xbac9863745210],560,0,63,304,b27D⟩ rfl (by decide +kernel)

def k27 : List (List Nat) := [[4480,4192,2368,2192,1312,1160]]

def b27 : ∀ P ∈ k27, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b27_0.join b27_1) (by decide)

def b28D : Nat := 0x27cd367f428bd3cce42836e7300f7344b014b3c0f0dc3b318fc38cfc84a81c336ff2df40842da5245d2200e02e0140a157a626500826e104c10483d00141450c6a04988b8209018c00aa88f0c4c1ba020b530c00024a4468004506275e24400c1868d08ab2b04348004981d114d2100b5554082488c90508349743fa3faca954fe6500240c4e77570669ae451044ca99867e4c4251a36cd0a444db7696280669bf437d61f8c1124eba312e0030040a772d518077b05e1a6588fc365206c7ba515e685c2aae77a20820490070481a9a06528441006182500001030001a3050029810c204a000800022012838010000843140ba8240d0494e6906c9a667094a0fd7be3fbf03108ba48298e30465c1d6be31b90f15bb240cf150161a86910025c10d123e1c9e58a5a684c086d25c90d3400411910420f0a5b49b41043c492b42e01049385643084a50954a06758c014308101c986490980989818036e04240a8c02a003056880424738a131486a3d2960d0a80e620c2aa5352b789880ca58b98c899ec202e66c900b206ff2c240b835141a68321474e306171087655cf0ee40183a110c15c20e2bff355447a1cb8612d2046004dcd26c50d375a50e01b477c6f6509f6005b18ac0224889a6695a3fc89e908e0cbff49523ac67ae9cdc4a0cb2613f2907f8c8e9e6249c837d6b0917865230c90218d0163a1facc761484d822d427c01042803d15430a14b8684505045c6a7e95fc740d2054c42ed821cb2a15683c2777450cffa88310350196f731baf4c2e2e088553e847348b14cb42941b4a5afb9995d7c451297a7458182d1fd26bb8a4176554a804f7ac890338ab536dbe333f9ee37795e53549efc9ed165a9a804b37f58b67eab190ffe454c43bf187f0825898e4ad909ddb6ee9430925fd85bbf68533e21f27a167824c94bfb3da365d82d6fde37d900212000002108408800024202900048020100400a91082800020422914100002428080010000c8100136e453649dcb586def4f1b1b786810683fe3641235b055d31c1112248718b4f0f9bdfabd20c5980a55c498967409146ee11dc94f94212c2cbca705206051f885b0942ca0abc01bd10465e05a12140b137a91dd5a80649ba0d461208fc654b0100886c080d705a836c3042af38f7f485c16b42d410cab9d00000140101142102812004408130319c001190032a10810004221021409500240a4090000441000edb540b4a188d5154181c48d13a24310053b8001146a5885d2d64381a2901520e04c53a3c46a240a960428e0ba4146b414c28088144408005d04487000044410ea14445691221548408c00251804e1e2874ce7c4493acc5c76cf13c2c2f8c61a626735485c66bee5549574deb24d33dc673a5404a5ef290228312207806814102541082005890598b00124000822464001924402a012202e0a20620301110361581a12611002a50062728d3180ca089026184198dc00844e589405444b107800465007e3a82788320528a0aa436cc86cfc63010461e0da7c2e562022aa034d62a214dfbb8ad2b0d42a9928cb06115231c98a2c0f011c0c340e69cab87cac975e69303b6df2086180f30afe47ec91c0c4575636e47a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28_0 : Between 11 [4480,4192,2368,2192,1312,1104] 8192 578 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1104],[0xbac9826753410],8192,578,14,318,b28D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28_1 : Between 11 [4480,4192,2368,2192,1312,1104] 578 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1104],[0xbac9826753410],578,0,66,318,b28D⟩ rfl (by decide +kernel)

def k28 : List (List Nat) := [[4480,4192,2368,2192,1312,1104]]

def b28 : ∀ P ∈ k28, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b28_0.join b28_1) (by decide)

def b29D : Nat := 0x2e27575c7b79f70cdd3f04eae8a4892682d6f93fc4dea6023edeaa34678bc007e7336758b4d034216000252bf87499410240464e01437b99d94280a990501088c6870a16ee0d1021080a184294a797c21401c2d802000a280c7b840009812b46958ac84b8048000028003888873ce900e4050cd3329580dc11c230284ae5c0e6cbcc443291a9951f8853fe7ea8c922a8fac8932eb281e497caac9454962b45df6db6ca7d7e2723faaae3f4623243f36e88dce2fea28aa291e2cef008c20a2004300800602100004c4020421009e50200820164000000c9303004064001ac10873dc931453493a8d2e56288c66c0c81ac3871062208992c26e1414a4910302efe04ee90f15aa6020a109cbcf71621d50510180a49c0d641010e0803d2e9a83d93120c84051a99e5c4262401a0419310085c21250006908aa04a0d799142d019c38ac862049400000a60c44040141c4039952b133b492852242af851414681782013a940a1081141e53492e3d634234ec5032a10e4f14e0dad41eb76b53f7eab4b13937822691b19ef78c1199eb8b0c916539cd1f5c5c894c200b9aac6f0234cca1fe8536d251d20d409418006267200708b3af8f627964f5c31755cbfa0d8310c9e813d71750417611c56e7b21bbd8cd34401a174c799e2293498121c361eb01854ab1e134499cf21a3916ad349412f2e0f28af140b97199b2f66ad884472dd2540c24c49b9bc54e8702bd7872dc12fb33843f0d17af597914b5394a59877dac1a778f1a61387b9bf92377e7fb457c1e431e429d8627f293f48080873efed920862ff907c3e0a6cb2d8767742edaf10e604a6fdec33b0a14722cf4b0361d6c336508d93566b8e1a796d66feae36208793896637f6e49763e100a8000c000000800482020000140004045440201140042104022208004000843a40025a000900c788cbcd169afe0e441be20ad44e8a22e74659acaee6b64b722480e90f001126f90106d42973e91090aa846c948fc414d4a91794883a4d448af81088845dd40d18b5862c01e60050ae021980883235010a0583e0a5f1ac56a18c0e8605005e8511238772434a1ad808006b860394c99298060010d28a40182408040140101020021110000450a0a01c01c1824a49488020008a400301aa0cd1c8190050c6f532b605b860e48b0892869ca382c208cc05074028801890999160c4c00e1a2ec0020ad074bc28ad230ce80915d48c081b200521c63200048308082481433211b54941a7c230191b7d292afb8b43287f3d90aa544842506bfa79a835db69dd4b2b89d5c2b2a1b024bc40013401b00090a03100004203549b83804160054a8c0610120065021b204a04506031a2c04a5ba08100b1c1949021e2420700c91c11e1a1e0840cc872207e80a660224000c92601015795f5cbd2556441026231090da73ad28e020b0a18d5cb0a1e1c26a6e27112ba817bac47fb4a025585245018d492724b542e33e3e6d5adb7c71f28ddac09a825280337a05598c012971

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_0 : Between 11 [4480,4192,2368,2192,1312,1096] 8192 560 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1096],[0xbac9826735410],8192,560,16,298,b29D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_1 : Between 11 [4480,4192,2368,2192,1312,1096] 560 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1096],[0xbac9826735410],560,0,63,298,b29D⟩ rfl (by decide +kernel)

def k29 : List (List Nat) := [[4480,4192,2368,2192,1312,1096]]

def b29 : ∀ P ∈ k29, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b29_0.join b29_1) (by decide)

def b30D : Nat := 0x16232907ab70ccec0653ba435bb280b39c1289e1257aceeb6826510758503850c1ec859805058628645d2429a8011c8a9d004000606160b00b50583660fe1a8085ca124e0123255c34238d4061c0236b710a20725f278a8308063a5000a40400a01a05086250e632aa7945859df9f2ae8c1cb44e8088e13a894c8838a8424b302f9c05d4204521dd314a44bd02ada6179b830060676c2d8de91424796e636ff0cd465841f8ab469909248030028188040010681c09e084924018036010800084088488d224a06682080050100805ac0b014116324391b809a4b6d6b0a40623338400d9b58b8648258034733214d5b9e1935e8c56a90100489d065cd32218e725825280d8f4c615017257805b580a6179ac60517020c6088497441a925a0066006890060291981008220b8b802ca10826e4e01adc8606280ce28c340cb0b20005c4668a1274d4970367898e9a201c88ad4864080a62941dba8bbf68e58303e646338e8a419c0de03353742910fcd2a2cb7005f0b00a72ae20723342ecd886ec04d8490e69b98bf0e040269dd489c8424a85020eaa90044e51b8b40632528025b4152d63942aa4c1b6cf0873c284170565dee177765c625da414e647c2b143df58a57201074b64b24c1cac8be90ece0544f88dbcec5ccbcd51cac695c7c98a8c7f9381c3d6d996ab8652f926980a23a2b152fc796a4781ffd380e0dfc7bec297108f326e7dad422fe05077f14ec5139bde9170b9f89e8c0a0902561192dd78b82719e0d3b41f74b27771c6e04bf9b6de55bc74277e78e1e394f5474813a95885b3caa6342719008040100001040084058000688c40100020808008000409000081120080080090014fb1058277375144056432e08b1147f5d4ee1faea01f01fb16619562a09faa8026940fc041422fb880b5500c07b6049049513dc20dd6fdf07068ba670a300d0de13b5b3e454994b4b111840dc7264ac1b26e470d9c5981a9f8e8d6164f0a82551a42600b247c2404128c009012d82258004a8909320020c4400000c024042090010000020001a006ac18a090b72382804c521c8210104427448dc1fb710864284727281eb0d23b6928e830c82814a60be20042286a8518a4812e5302c89ca2441684020366a9a6a6131102f00c2dff5fd01cb25bc32bda035461b2bcdb944aea775c9d3f923be800647f5580b3d2dcc522806440890848a1108118c110506913080842582870100ab101542932016448219d4023858da00a092052b4501a6594c1062abb02420bc3613aa0161421049a049a60a528298b1944d6b00ac18c4065e1975c83cce234f734dc72b869003b4a975b904eb98f28083124fc9802301eac154454e0f250830686201ae0a312eacdb0526c4d408ea1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_0 : Between 11 [4480,4192,2368,2192,1312,1048] 8192 546 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1048],[0xbac9821765340],8192,546,20,273,b30D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_1 : Between 11 [4480,4192,2368,2192,1312,1048] 546 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1048],[0xbac9821765340],546,0,58,273,b30D⟩ rfl (by decide +kernel)

def k30 : List (List Nat) := [[4480,4192,2368,2192,1312,1048]]

def b30 : ∀ P ∈ k30, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b30_0.join b30_1) (by decide)

def b31D : Nat := 0x3de7f04aaa45aded788ce6c88753c10e75f121f8be68769248e6cf9b315403605e40a44044004240018e8880f9e50450102473902710451609448580d012002542c08bee66d321c5183018004e180e282130023c2b8488442162a02db3625cd9b1cad031e0f887f9aada2f72c726f7aade3ab30168ba2c28ee33d28172dbecea81ffdd4404b5e48d9f0df4b9580e34d61c9e3087c815888241ee140000031c00988061080b820740340909210801008800840b285120d007274d53e20445191858899116221404920a29dc9bdc54f1830e862082e116012f354026e63088657e479e88a48900052f46a9433b601476046823acc0110012f610041c310847020644d1840c00690329293c85c407484541085d30401403a48e8209d8e2b6e280002fc6b250f3484a048001d21ff4417967f90407189543dc3c0da1b7d2a6864270651605557d4bd7d0edc3170d001098a04478004f1c90311440068289242b62390445377109c4898d35c3f143013a3806a2db176a2ba2e24874c0ef32210f3c6682c0a1309803aacf1c547abfa754808eb668b911f3c5d1096573b102938044da18a436ff183c238b949433ecac8ef422f3e51b7c07658dad388e26d73a2ae1109417ef0dfe571c4d400d246adc3905e8c1d2ea214b6d8a5fcf1768856246b0ca1c725d5b6767193e0df83b9ee9cee575a285ea40884bfc8a23730140000005008000200080010029002044040000480810003649022200006212a8a26a61ff8f5bf4fbba4e18e24ee2a3a5d8d68c122702012301a26c691c3981291412dc0ae5fa04410e34221618c25325426c840928c45763390e0a2470b25c6ca4011eb880602f91088202b285853a1180252950478d2001644100140a241810200504002090402000528680024242141050880364c0021b90235444942a2689815b1890a2085010a50ba4424223802c5dd5f540b14b860a5c02407c8624817892aba180921797e18200080040843c4e23a0a5f11213cd34fdb04229f528b8ccf3e77e4a9607d5dd2ff9eb37c810fca1003288a0c4d0c1143003c40982d19061236864608f2e2852c6248a14016b8f010008c404a2ac21e0a0406438343b5008040440050ab0022dda9800e95fd67c25751048b704c6832033153611b474b442488550015470d48a963a132e99caa8abab936be4f93c52a347a9282768ace15994d8808d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_0 : Between 11 [4480,4192,2368,2192,1312,1036] 8192 515 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1036],[0xbac9821706534],8192,515,30,238,b31D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_1 : Between 11 [4480,4192,2368,2192,1312,1036] 515 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1312,1036],[0xbac9821706534],515,0,47,238,b31D⟩ rfl (by decide +kernel)

def k31 : List (List Nat) := [[4480,4192,2368,2192,1312,1036]]

def b31 : ∀ P ∈ k31, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b31_0.join b31_1) (by decide)

def p32 : List Part := kids [4480,4192,2368,2192,1312] [(784,[0xbc9a867453210],139,0x730f4d4baf142fa0ed234a024ab0e26a477041a50e4c8d5e668e400c4c21805830870cc6424a2062002328124a00118460d00a1a17e07dd21512b846eb758b2782e483e63751574320d2a8407f424e27e00e352ecdc4ef00448c03cd544649002005002807c8210604c44a4a84001006985aa255e219026357366625c8004002c20bb33ac1e256009e73c784e08480b886c00106b0286940a001d8818a43836d806c043b5809ba3213c2afc0ac8a8715d7f2e25b09cb78dbedf11846b1e32e6161b02c236cb0c1c1003134124490a9029be42155f227c1558ed921d03212b4184d5d1202600db044a596ca648e6e26a0081d405c4937f230634cba66d4987012f82b6ca8856519a84dc0b3186d67126eb3225a2d1057bcfdf6c9d92633dfec4fbcdb60da327a1bf010a810c020228008420820008069301009188a4583bb2381fc61b603e66e92c8ad1484294804fb5055a154060040ade8002301882122920ec3cca61198302279b40a24317302010000550a101122922102080425080f1c00cf71e04c21cc1008821a127640120e194379c03a20c01923602340a5494d4813c2060188127417914eeb2d4ba1652aba081bc44608cc6a8840a984e024c0746808c428184438e4402070820160886430128ea3380ca0c6c30326d0f0b08500b273469d460fd523abbf835023800a315a0c114563aaad46e2),(776,[],222,0x133a6f3e8bfd1ef81b72050d9e5447d5a467235055104ed9137d30bb831ca86204c10c202a980a70c005cd3204e4b251ca9aeaafc62492d060090842ec91037f50835218a8c8ca0644252480009004406749b42bcbfcc6f5eeaab75d502b9ed990232fe677f6beedf432980a94f6864bda4d38ab4592dc603ba90cf0623515af00acb48a08849870f910af01000211a0002c00341850441a8860800205412080545510284c21408a7b27b861b00f620894082981d86c2b4468a2604e2ca23840cc58090c66c060ce1931480072298e1240b5c55688c0806a1a80054a050221130212454886958f2053f000252b04144ca62e0188867790160680339341106a8185a98038203eee6a114e0c090744690dc000b0a724400a6ddbd58c8a7c70f2ee700c23789f210fe874f0fee1eb5cd1e47d063088039422ee0ca66e005219622060e82dc3d54a844b5845ec39bca6fd46b123645006e431d5b01a59f31887b9ac27e810c054ffe1722adc6e21646b54b504100b52a61bcdd1e518198dcb0017c0b181504332f3503494e3faab070822cef9efdc08521f51113d6132edc40b1060cce3a8c69bc6438113123c594c25291e28c76149c0649ccec87d2c7528e9b776fe38cdec9d4cfd0cd3b6ee93a97a59fece6f8e997f6c94e50a214c011040200081000314000410400080010070400810098c40918270824ab66c54a4e0c5b209e8ad2c407831a00a26658cb649cc1d180043188e6a30402246398e9b0992a9d0224c6068014a227e650344291780e99123b24499ac4f0028e8718096591083c14279dbdc18c2530a204020000295c9403b088012244070a00820051084c00b00815c018760901e7e9580507713c53233429e0d4d0610a298c0ac82a02a876b15a18c2466148109bc4c108a8c03a025c150990484211800640224be0d40ab5727efb65b8deb8232bc640442bbe3498e73f969c591cde4225c1204841004302240070a0003410349c0062200ac5a02594084be560421202190480450a8a15113c04122d0a78523e00805069808040b3460012db87943d6bd054d03833b0db364310aa310f53883bc72dfb1661b57539c6eb0734794a2baba224a37e13d901288e10371a50e91),(704,[0xca9b568743210,0xca9b568734210,0xac9b586374210,0xca9b568732410,0xac9b586372410,0xca9b568732140,0xac9b586372140,0xca9b568732104,0xac9b586372104],185,0x1bb78dc1ebf4056d98e776b47ff61f266800790e53280de850812888394449c5ee384c1812a229101532002c0d084bd7aa69304108510400e108d1b628c036d54458e089235833edc86dc6cebf96313d5d707700b996e34f869b4702dca3019d5ad553978ed208ffdc7d64968d6dc41b088bb53f080254540310202402800304971e8418810060000088045bdad584425745450018160004601993991986927db885fc366aa0d709a436d5090b1a422848c8432fc47e2048c8bc480b001190c0ca810ebc5250287e870c4400404046140158b067b20512981040a0120182409c080c9e074848e187737aff9d67f6acdb4b5e61b5694e994fdb4ed63d8795fa89b50d8480dec63694ea4b50712894ce155d7183c556d3abc223170660c87baff6c202977b005af30710e3540486629efae0cbc1ce401241fb21d411c8d2e2e0920f5364e742923198aab9c674c61d22f332ec7d1b48c55ce11ca1b5c0a8ce1c8a9df1615caaa30b38350f088a26a69f6494c9fc87a24ff58858247f5e7cd308990e4f554c4122976442a082020002101043012000001290000002440681010000078ad2c7266575021f43dc7b36a205c4fa459096526d3edc4b4550cd3119092631c5046308c887ae0c02062609ba85260c9b2625b8150598e6695189ca04e8a6010bddd993610600080014241042a080609122000e842100a440000000082240c5016861c02a88c8b4424bf834001c8d58683a9aca4805b028b083c0445000131451801cc6300084b76d026e98b05436e8bb2c78deef8378cca1b37f69b84a1b1abad179515d9e118468218418102000311c0060d400123be00142010010940ccaa2352281c912e31148c790a8c040090ca23e519c144362423f54056c38e616172f2a01b1865ac8be604754a59078a5a31064c1026c00a5932bc3b998d33c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ p32.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p32 (by decide +kernel)

def p33 : List Part := kids [4480,4192,2368,2192,1312] [(672,[],231,0x61e8f561d6260daa392c402d2d3530d034309f3fd3e866dbec7491e030308630024c15079a41902d350142ad0182988005152d2b0bca2b51132a8eb019f004d04040689f25046100818868063415c00580c8018818908972f821615852bf77a432cdc9f970925283c6f982b7c49b7e7231e747fc91431c0dd9d482a2731533057f1003812b276df000716675f818e4c3582080810060001042844010410c1900190122648081c2c080008005380db6484d2715d2470041480449e389c54de03924e0fc5834fffe65b18717756143b43e6e2a9420fa94230911e8083a42004538207c3e69e5e814940604a0864e5ae4009604b018ed910417810010f27430e9a0ead04c4082c0f68063634231dc8152160824c1b0d049bfc4101586088c2a5f031ad971d4d903249d011d5889635fb0f74e59d8a9fbf2e19a9e96bdc888504d519976c05ab05a956d6a47afa97f26b1520f7c7b4508d4c21a08c29d09106715740cd4625d3e237ff3dd0d7b193ec5a1e9c712920692d32a432ac22a24e0450da78bc160015906e064bbb4068212e0944f971084324241ab069a415eeaa41c97d74939dbe83b9aef16f332dab774d0f03b8cd19dc2ae39f556255e6d24e53d390ff1aea8ee4049fd6bae38d3ab647f3589a91cca247613aac2aea93612aa54cb8032c301cf85dcb65ff4cc5f480000000004220c18900000002400010300002800001888a00a41a0016510727d58f2a2e24414b7bf44356671b82928837354862a9eca44321094880cb45b8d440e900ab57ca00f1b992234cb16414a19014104f92c3808e2ca495d56ef0d2a15cd66a80bbba64559802d468e2b2ab089c2cdd22b01454108084802420101008010908040043332100049e3411000009228391441860321d258bdb55a438014b03f73010a1d330030644e0a4cd41320204083801632e0b00b08da0834046720001600be5040b02621e50b2ba1017107522478c4e2493fd947ea031b98d9a6930bdb080afe84402202f002a06003009169a47b402024710200208a4a0008104ce500acc8a1b810989235c016812c14082194040d03aa04a101df82830601102645ba11c28387a1241989ab58a74053c214905ae063dc870ee559ab832ea44ca40df808a850d7100242311284a477225a9000a43cf221c43682310),(648,[],208,0x914e21355ecf1dcecffe0c878895c8f0014a287cf54c44cefbcf0f020f84cf0601644f440002d4018026a04101100b10d1030027c06d807b10499201801b382103c853504b1c820900a32eacd80038586df18140b8eef47c179d50f41091dccf85b53a071163e81a8132f65325d553240292cc3459131224741ffb286c85fb22ff4a290180282185221001708e8820018401002150a075a042000000d0fc2543145245631e803154d7cc588e5e8ca4420a4a88a03eae948c7290d20ac0082083115009ba383c1d4a2b038a108c592c25800a47e250db2924d05411d0a403b824160003901f6604a1408a15650014090094d021a884091064010a00d98c244001e24698156a87b4de12070784e0b848719c68af42e5e89f1ee78d7b93ab08ea03a42ba46510001fb4d4a28c948e4e420809e2680911c0baf48128c9c15e9e4d7e76297b51522f04f46d62908107c2257a401b042d009852b0b9d2e01e2dc212e9032123183f170dc7f22a858ebfdc3c9d8790b61d906cd507480e4d734db9b7683ecc04055bf05479f1763d3a84c36f7d6f523c9680df2d47996fddb397bc895a6c6cbce6c81b82bb3f45ec69594cc3937c6a22bfdb3b691bbd0c0000054012000040000940400000020001000085812000383010ec9fa80d0102fe2443c6aaa7a7b454399af12c084a0444c5c28769c608bca8d3b28c47d2908fe41c18861c555100289191c04a436dcc801429d1f39097969d264e48d484d2b8912a06c08104c0c28248209208000580009138500a094421002810603520408808893d955365a04db220570ac32d2002918a5c40e7164810ae67555459268368508858472c6486a8d024008620814492c2832063d3002cd35dbe8c5dada1a6e817bc84008c73698785f73bccd3153cd9041092400244a03dc08000001004280041084460204432f20e21abc82490eca10d8022179e0602e352dd3094a302d63349080044fc0a0a41cbb4fda8371f102fb260c848223cc5658a4543ebe391216331a0ad114444f4ba9236c89146f3e584381569896510096e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : ∀ P ∈ p33.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p33 (by decide +kernel)

def p34 : List Part := kids [4480,4192,2368,2192,1312] [(592,[],193,0x1c3bcc55b2a5af23a9cdfcdbb0b663c9dc0f1f9daaf0f6bee420f00805980a814045750d02fc702025356b95d46a1807c869832849100090061940697001c04f89440235008a22d8099137e174da530956c4186c263f15df57c9cc7306ef7a22a33cd8a2defd6c85a4d1ad38f8792a5a07574f18ad8af305a43000200490540080412040711000800200040d2010080800c7adc4349384e9aa156f06466776a4640bb0782da0e849da03c85302806038452a0067419205ca6102b21cb1510df51557a10e4218121458810503a008400040fac29884142cc22ba40328d2a1d2f5c090684a29135b2b598216b19141a19882275d989ceff23f0da01a4c3c028888b9ac38a38bb88affab6979cc1619df014476c057868d151275570d1f865c521b2017401c45eb59bc72d2b6644add511495e29be0e9b3cb1389582511423bda314e626a431c5cf282c10a18bf81602934145a6e728b8bd02a2a1d7c899176fbb6da4cca01d1b461c2b125286dd03d9ca259d7ced55f6c46eed5620673b5c4dea0552b0997a80195205ad5c5307d17c62b0ddda86b0d3625d2458b80010040400040182800008020060410000400000280000002ec7f0914e7d343a1ae58988988c4976f008c8e4e2e729bcf71290440864491f581acc9c28a2013dd4c86bc6e1b4b8410250955f2b2260c225cf0a7ea020e29871567ac5b2028572208ccc0608002e108e0021860802f2000059e100001266020f9988340328404430078f0c900884694990080943e68cee9008c40e051114205821008a798c425161e08305044802186cf1baca038fc5d21b42479b8b474a30419bbca7f5cb064e6b1002085002840c200704200c80000210001806041a02079042f6ea46702450c488046058150c0080010148946020bc203110851045fc4ac6ad72880b19c57baa6c20233a58000141f6329b22e4afaa06815c990018eb21268676b958d5bded446),(584,[],186,0x16b7d7648ed2997725eb098d3cdd0996f406de5a32bfd1b912630c9a90911e60d4f525f008c08810001a0072030a818b4420414b5ab86502809680184a1102221001a04d30407be7c8e7d64d9a4a5ffd504c8ad46d34c5e38dc51c55c1037c51eb10f997363b35f88032f50b95da8214ae6eaa3871040c0210160c0199091c0c404111302d2803e1080042022cc8a2684830a9180820d46a63bab3d02517048cc326104890004c609e3204622410309384e868040b81474b4292d05a104d0c8344a29074e88280648a48f0b361008a105623883b20b09d24551b22c0c04ac0504c0313000d515340261a3144ee52743382089681493ea9116419f79993252df37dcdf60a24aa4c15743125f1b6aba5fd5c21e9ee5405a54250205c1414bcbc42f6069596c4abbbb9332cf20c8142462a90dbf67d93226914039a3e47c1212b054162408f0ee5836374f8b1cde06d6e09027314b09d1d03cee5915d589072f2f48a3ee8da6eb7a99163b947180de5ec9bc72a27d2c0540f6bcaf1ddaeea2e02c434da48e052fedea8208e97c00001cc006000504416010000020400800021d4a22000035dba0cebc48d6200481637114226014d6954005605e1a8cda58034d8cd0001a816e858c50722862c6d62b0140d2056ae60cd4a70b6082b04a2c0d1412211424b488c547e63d88630200800900951010001484278040221ea2060100430c060512d794314a9bb8c69210a00485a318143245324834288214f2cc0a020a501b6401190071000a0499850e29c9e1f31bba2b7b0ee562bab55d2fa904c7ffb8e9d15165800222218180708524500811225700320b10a8088b9060449125201310e1920423d0fa024820f309118481c101068617b4e430106657022942cff676c0b84069582802e58a30d490f3b84a9e737563ae9c9026e02dbe74894d74c7123be4),(560,[],172,0x1e67a815bb5c55dcb81cc3261e72f79025841aaf92f801b11482114a81713940141220106048080418952010c42c85cae8466044685e281132b15131079264297047e6dcf6f185e8f24f4b58217160f8bb7763ec7bc513e40be804104e1b356fa8a3666dc6f637f0d883f4f2011cac4220000200942284a00884c01450422028401684141b95dad08f74bd96b49c00303a125a919850181a42122946be18206b10694f674826c903818541b20060001b75588804840101240903a122ef0304304227d0dfae082a0628363da9e9232341a4c1038f98b1c153348be178647729aab94e96be5eb2dd48dc38378a49ffac42083220e09827a491627101211810151de87ee1c6e35ec581dd0248cc3272c1b125d1f5d75125723521100d60ad213d2a03663cca46465ec500a0a2290c6faa896b491771fdd8751c8382b6d281d6ad47b1d0974560d709902fb778d92a637398616bac089349e076766f383333f134d93ae5fd4b91b52c3241cd8ec03ef0000000094084a80000900006000104000000024209cffb256a60d4a11cb3c0e91411376d99b3a963c3cb00ebc54f76b92b5783600ca0a0adf84963405a4815c4eef0de21412191023210523d85a12c034695cf09940048252051382a0260c1007201400400985020024000f91c8d82087d47c1928300816882a0701aa54081275f1502508000518411081d8144b108bc44074d1593b897f9ca449326bd722e903db814f0d1cfcda7e060987024001100014200261b408881804700800008800418fc0e208eb0615eb08c034265a2210176782901e5223161187190099aa75bb2e26055e4c05085086bf5d01d959086aa7765d6604083e471a65a0c43bec66738d07),(552,[],162,0x263c14ecd749a9cc9bb3fb32d5909a219513ad2f45cd602e873284f182e18604c03c8032b85cc8010a0c2460580344c30d461822871099e110c005f6340cbf8e8e3db8f60d31a12b9debf69aa93a2a0aa2d376fb731d4a0ea2374d49eecf35211ef2610eab3202a0144000140091108040c820088020040041ce25125a2c14ea395318d9a0c091c09791eefb630055d58e3812922354a232b85170e70384d498e0421f214480061880ee501c10c4a0031b5832884c082810089a4a79d58469c0a204159e2908e219c815a652736404790896bca9b89dbed5fdcb27d1b1d8d8011af0b50984a8e8938ab86c02d110a450e6c141a3bdc44bad2ac494b0adde93109383d3830542f1f1348ec02b400470f396c0503501f1488d411383067be8972d9c3ac0944a321edc34898c3f1915aa75cac0671ebe7ce33d091ee493db1a3be568044cd6e805fbc656e596f195e71c6c05ff65d98942e3d5180780110400c088029342880460100010502800c05e014002ec45949112201540022a5b500924e4cd7a04b0261f82c441c6c2100e39482776c24577004a01379a8a7479c06020e4032e16219ab8914198d140000030200025206220c00082110000863010850ec83fa3f54474866034040352430e338a4322d6a3b828f0b441a8a8818450071602c83001000ea63183626a7de7434a6bfaf185e0fcacceaf5cc0318002202810202110480d0025c8e7850002508432090f02f462073333cd9804420c420086df434670015cf1478b0b3705c646b0b9928e5bbf0922ba5de4fcd0db413d2a531aad42ce48186873efb21403221)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34 : ∀ P ∈ p34.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p34 (by decide +kernel)

def p35 : List Part := kids [4480,4192,2368,2192,1312] [(536,[],137,0x4b02b1a4f34c43947e0dd74fe83659a96c42019412de3e43087460a15289d3ee29a2928e11e210401452414a2350a20408cb0aa64faadb66bf69aadfd94a675ed3311141cb43e3be3e85291eea3d2107912c3f08c52410882084404a102350c6400190340d80c4531a6d90830a17ea11108c9b2464010e8e798cb28e8ae50a1129c64bb308f2a005415402248096c456a018778692a20d0c0c751166c49e2084d42e518410a22e7038888115dbc99aa03fafbafcd80822fb1b01d77019ee0b2d48366392e0b300611c341a1de4cb0cfcf606e3468701cb59161d41f749cd5334299448c2011508820337a0a6a14b0c80e99c42aa1109308aa50598a249e03b25b189ebbf684ce2e82de76a40201bd31e736e10b443169b3e6800f9b82a853d5222b2b280102800200002800000008022001000809281c9454dd3340a448be2158895968090181ba12eb54ce50c1803a44a212a8011d5c56c625a33e7c92ef68f23e40905ddf5c340104c622004914201de14049042380801018689080ed403123400447992ce81caed342904621640922e00801098130b51342db3a76f705a619a19b3268ed35951793c65d80608550128000808035a649c02b42500611440112300510ac912004ca1ee214144462a83bd93e33090ec0813d7d8062a05f27493b04131482657a347e2a233d9a22042041),(524,[],123,0x67fecf36c5b634d50db0a80df10a17dc0c4200dce500204948074c2201ba62567196e42154432016fa04532ec0a2ab74a4e990ee02254c6172eff06133001687a8410d1c22570fd05c0c7696452040c14510178c1f002504884000028aa383500df404600a905d40f084a8266e08a08a338148006642e51c8057d18186112126639943cf90d313823081294b299b90028c00020c8489830868cbfe6c6353b69595d9a9d4cf85b9df50832b28ab37442674dc6486c22272db038b2cc0e23fe8b09de8d78598e94c1c23c10a932a6f84e00c48aa9eb0d4c13d6704d1f8519645ba0d47423cf2eb8fc599e53c59a505de336b2f1bcacfb4404ecae594f9889495663f4018bf1ab0800a40080124020040820110229301431ca25ae6892e9bf62c358c41280b0c8ed42012c3009706eca01a9424930db1809159fe69927dd028b11184860614201528000045000100424a0402110d3b840a14cad41f71547000ad710587ad2da24287848157c2424645c016a21ea9182275608976fe9aff77d0a77a603025a4031840000c8480c0010504281821402c9c7481760427252c961438df97bc1cc8cd76d7636020a7b281b55482c56d76c64ce3888432338efc7d82),(280,[],79,0x6beeff682ccbde9ce49054105126087420c00345079441026c00ae461933b6e7fea32afa58fac21ee10c0f87153c32b0e972194d5101004c439000d0004518a82e40009096320a8208f86802a1b9e804097d0a62c02ca2083d746800c3023924208985e6f1550a0296fedaa7f08d04844c28fc50ef400ef0d7b134a829677580d0c31dcf0121801d44bc40349d1f678370f1ec3105efdee7285727903f471f52795da9dc2531727c20840404210250000090b0f26295012256a04c041164e7472a40b16db8829042dc4616a928b44111802a02102c8058900004d5096940060a444b6ca1c005b60e00280485b01cd911f10b6e83e0c55290a0041e0442008100600e2e8002a569e071531df7b68430d02e8134c2957840009349a407147aa),(268,[],71,0x4c47b6f2da25891173c0e4905400c08ad20038228504fc3680037a3d9354e51fad0606d3910d507e57692546f028008002980502209aae4ebf0a08757a249517c9fa748de1415cbb08a06092460054158968890cc903af55450ffdb52e3dd0fba9b42830e450a302d16950cf551b3992a083e5231e616a2991e6725eac18c087a2ea4f64e5ec0ccf718c51a6e16cec55ecac687747c47a2848c4000802400200060e4537e2da1ce9a5081cae51559040925088215a890a882185804000018eb3088ba0120b7dc422000e40285c9928084030d1806c6463e498f8593ffa58d3201000061203448801b7cca520086052457172cce3edc6d10ea83fb357394a1b69a02),(200,[],40,0xe80a465b6c1064000112601b30762c74cb54495200a038182c05260c22207ac9d358131298b0d80b212202881a8210bd6625f36423f68f0e8d6869f414691c13573ad4a7028b5c9d728dd40deb95a4bfc6ec1d13190124c08400728319428abcd22d52e17640047ab100b00784227543a07b598c00005884a4c9f58b62045033000089ac848007a52ca6758e4901042122),(168,[],29,0x1747db1102e16021c8e47a524073c3a42114408210833ba569420a1aca02363502cc44072dd9bbb3c67802e08d06dc606108573f290af34bc3912a1fb0c90401040e46a10f38820a59b41025630100816221db55110cd722c7e9410c02719300cc40045a879fbb50551),(140,[],19,0x1882e20303828c1ecf084951101015e409ae80358501444c039aa05536a2f863a977c539f9616108522200b88f3460220eb6000404ca24518bd9bd6111228cd3067956544b),(88,[],3,0x1f28962ee41740014de10),(76,[],2,0x2621a6e79152d64),o 56,o 44,o 28,o 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : ∀ P ∈ p35.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p35 (by decide +kernel)

def b36D : Nat := 0xd1d943f9d39ac4fd1e53c0331c703166e94a45da9655b8b6cb7a417b494abd2f431516fc8ce0d0103ce75012db218431044d0474e80081e81139e519ca0400e0050f29894217502567a0018d48078904229ea012110409628b080412253841120043004746d406498140cac720a948407c294a0a046015e64f4fe7381580acd4cd0d4cffe97788f0a6026ea404617d9cae3575e42f31153d3265536805ab755c03414519121e235d1c07728413e3182dc3282ecc9a8dccb9458ffba5cfc01ac13318044510000b4608510260000391803200086102108266204001240e130408b00050001201880388eaa8af86d0644c8b2650e691385610dc1c32a000e66044861b05c42106582fb633559759535c1909aa338c0b1962e9c025b5c02084800e48c9cc9541917141093a08c59840b8da8af8126756800908a52d093d5831202e8848a480a0c9a675a609600a2c49e0290ad12c1187090a60c1402361bbc9d12809090a1f304844469920593cc9460027920f034c48571bc40a089061480244904a301a5f9007b6cc25753895de849fb8fa59f38579bcde362771473f7ff2ff777326373497c6c8896b417a0317c2d480857229d0321765a1342f6116093e4b6b30346cc9aa515aa5c18abe994e47e928b20a8081d9e0696834043730d2ee52f349f2268a92e7678f010a7a459a20c8bbae0cb186e316edfd8f3c73c8fef7a40243aafc94833c19d8949b292109294dc10670b84438be815247023841e8024754518d618cdb07c5ceebdb707ebc01110721cf56df0f9952fcda44305402a095d422b6bc4495aafda5408d745b3f5dceb96c50090896d4c80e8b051ec1b89f6892f30bac1ba8bb96becaf1401874fb117f3a00454e64527c4c698ed8881923399250ceaf8a2e230f7797137fa8fc689260cf32020214280a00c0208c0002000000188810240000a904100420082004008821026000080429420180c72c0ac5b48f78c88b842e69f710d42f005b9159248d0c4f491aa258db21b0111fc84012a310ce0280135400bd641ef6d850eff6710e301a5c2440bc9804475d5006956c490828d5449d205ad43048b071378096d498c968e97bc01860f46d24010e38ec14b9956296c510aa41a5b52ec40050213410403281000880824012003108b280880218c0410000040008182081a00c0029c0f0280023500494f135f1ee597416ea33d6309010611cd014c2124ccda914c38954994bc830505c2e415d01201c500851e7e001d18106562c0d5001674c1460224fa3880c53487894e403364c0060c0168de86b9e74fa2ad6140b54824ee6ae07fc701fef13ecbb510643aa3dd1a2523ad3541ab978227ff380213c800196c2a8314145080d2048092462c0300401ca10a10300268002e484b64088e0a010005f1009d04804114e3a98a842cb48490922548011c36042811a934001b7502544009008040025266ba689edf9a7799d673c104df45de1f5c0279913401a0109acf95b2b8df5842854d222b612930eb11481b58b685c496b8324208bcc74a4304682f8f4019ac71b127013c965c7ce232ef5f2dd5b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_0 : Between 11 [4480,4192,2368,2192,1288,1216] 8192 518 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1216],[0xc9ba786534210,0xcb9a876543210,0x9cba768354210],8192,518,22,310,b36D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_1 : Between 11 [4480,4192,2368,2192,1288,1216] 518 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1216],[0xc9ba786534210,0xcb9a876543210,0x9cba768354210],518,0,52,310,b36D⟩ rfl (by decide +kernel)

def k36 : List (List Nat) := [[4480,4192,2368,2192,1288,1216]]

def b36 : ∀ P ∈ k36, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b36_0.join b36_1) (by decide)

def b37D : Nat := 0x7f2c55fce72d74879a2b8074b8377d28c619e22945ac42eaf87cb19083cb01bba24090e626f9040aa95e0483c1a010023829600019a107215e197a64843c024088604cff48a31028554bc0873622c026260600a99620600133c0c003008424109100182aa04e21102014cb90787444019118c75274f58ca1a06538084f45625a74013480a336411e53d9bbb0805b9b7046e604038caaea40c6219bb5d400113e5d6289238c90d1b7dc824996d15887d3a2bbf1017297f7dc03f2cb1bc948001a008c08dc5c528084011c624821006c21080600c0230808d1150481a105048180088052ec3827087ac414348aed5a8040163140206218123aa6601e3ec0514625c38815480ee90080485a938cc0c08286b06d891282449e6a4005421c81b8c361c8c413aa68f84a42c1a00885191450ad2408ae060ae210142016100052060d8a72044001f0cd060e400054a232a7a00ca140dc71405a7ae027140388690211156035a62c42a03860f241a4580e118fb44231a1030e0211570ca9185cc58e665bcad0248ca0b8f27dd7d9db1019410a2ca73b9e4fe50773c143eaa66beec9102880112e099330810b102d10719a454a810c378d10cda084d6d7980498562614598bd099df4f97b3b94f39cdb354d45d58fb64e25487cc8a4c21660fef0236581d6065b799b5a805408835484f91078913146532634e24016311ae4ba991610a291cae8d117a56412c23e48ac53e7b670491d592bf18652c86030748154b1aa8b50c9ea195e087c1d071d71188af0fb2452a93ba911f74f71b26aa3754b5b59db69886bc82cce836fb7445837484bf332faff2036c3c9a3936d0c7223e09204342b616f7c0b27b204db94bc6404bf6ec20a8b3cf56220bb2f0a1fa26b00040002108800400b441c010008200880008401110104050000000000300841c2200004001b58737201ecbe046e85484852ce0a308d20a5660093c074185d5a372a31509401a9aa197153226870b2855d7496520d0e9832130c1426e5c2da31d3024922470c7a9225c880602295a597a52cd1d8621344d9ea5ca0b260caac280218302f27490821792dc6bb2086195f046e4481a3001900c310a000082c0206444502010080f080e60844000200824c000a00090448435000061158d8a28560b19a904e9207015aba458e416720160341091224124cb200ee9d62f50029973d56099811904da2cd08f6002a28833295e40000209aed2b85a5648f104763d00e5e208218648e0aed55fa16ee649376a66fb799f772d1ca7784f4b68eb574348fd385c95c3e73b4e7c754ec5419c0800c18654224c71e450032c92081606b01120a0380348011c8100000082880600021111082a080144014812410220d70040a0640b21e152e3c8810022086f0a820d82801d074c80a14853235e04a04809014984e9247a293c14bc04121ec834b7b1cc406804b9830a008811d146082520febf16a136cb12cc67bb382cf289ac440b40278a7719f706d02cca06020fe4038fa6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37_0 : Between 11 [4480,4192,2368,2192,1288,1184] 8192 529 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1184],[0xc9ba785634210,0xcb9a876543210],8192,529,20,299,b37D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37_1 : Between 11 [4480,4192,2368,2192,1288,1184] 529 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1184],[0xc9ba785634210,0xcb9a876543210],529,0,56,299,b37D⟩ rfl (by decide +kernel)

def k37 : List (List Nat) := [[4480,4192,2368,2192,1288,1184]]

def b37 : ∀ P ∈ k37, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b37_0.join b37_1) (by decide)

def b38D : Nat := 0x1a77a6dcf3d37deb7cb675bcbcce76ef5406bc36ae3789b2d7f6f1cacc4b9871467cb7451448b2f6044a2203c80011859388022f0828a5308986800134135a01e0055244c65141f8010868425cacefe011d5625021bf4603000a823102035d74100527b0155544094430b00127a507052e8298c4b902106e2c910422a015762e0860a7d5a49081ad480fae2948ea30295a0405193b4b42d52750bb8793d0283b04a32171e2840fd8e6778f3628f974de5c731400011004140c4044420008105002310e049482816002825082c00900c1240002a820001c2c923d1c5911b999a33839743aa81107490008f416a2a073c877b701e04eaf889847fa1d713b9218fc050ae225d52181d00220388a4b54258a19408543e8018b0242645480fbe4059181114f0868c70c42476111110c26d20324f04c08b808309934a9da02acc4424045c39341d57180bc01000c28c4b3547798c84884087c8e022f98320008210b22185dcd0c96887102f03a51ce572fe2ab9a4a826b1c36a55479ebf9343da17bdba7cc9c3812c5ca69c51810f9b191a8f0e302030014ac2da48948400a0c7a284df1bf54381997491002ed186e8d2f58604484484d9712a2f032549ee3190378c2ad851191647abf2f15a32ee7e40754323c3f4126d009c804306790c629918e1e1d8df4de0020a0f35828d1600a4e291154adf0211b9a4ba77ae02852c046cbf621266387bad85564d906a83ec87e971604b179f2796bfe0604157fc2df15abecee003e5e046595c9f7b38e10df952c910a93c612803e3ce05ad1701d874bffacdac11ee1cf29552a4369f36b0a1e72a6ccab4c8a76a635155068ef1dcda128000000003820800008000000a200020020810208a2000080000100894108100010410603f3c1aa0c32525f0f1812f2d226dc2e2298512432abbd291ef7411294111a06124d23644358c0c2c1104786749a94ec1777644f5553176d950efcc208af91c1a48c435a58c43d0f66d672818232431ea2c0699832a1587e8a1cb8640ac54212784c440160499a96113df2001826021200000040120502012041300000b0a0181005001021080a010804110c144063d726018d409ca610f468516fa431445fcee01a070d5a91516423040eb28e43460d002d67504407510c8242c0f342a627930922ca0852425099aa85c32629f138280829a012c54560bd2f00fc1908fd3d464028afa8636c8805851ad0c61b35267a3108668d1eb98466a697103868028100204640000100280198522a2238442005104910380ba0018090807c0009020e10124ad72e31c4bb40506021f20c0a0c2c11129d111db61804222001e812541046b3488db488a0639a45f37a401a84e66d814888bfc9405cc0e43270901109f821b97df750d4a1147468ad85b9101e6d573c6760c118b19a00d5807571c9b9bb19c11438b61a17754

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_0 : Between 11 [4480,4192,2368,2192,1288,1156] 8192 532 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1156],[0xbac9863247510,0xcb9a876543210],8192,532,20,285,b38D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_1 : Between 11 [4480,4192,2368,2192,1288,1156] 532 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1156],[0xbac9863247510,0xcb9a876543210],532,0,57,285,b38D⟩ rfl (by decide +kernel)

def k38 : List (List Nat) := [[4480,4192,2368,2192,1288,1156]]

def b38 : ∀ P ∈ k38, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b38_0.join b38_1) (by decide)

def b39D : Nat := 0x1efaf15c1cd6ae203699937880a93c7289bda712ecdc518bd62a9c41bff37b78532c080303858c114040898c1c79010815394a09001603854800c0648316082c940659c70025c1c09d447131b39c0416009516150196360ea1d592c0e041c1053800078420694410c65848167ed62b7d5d82127e97eb956d4e53a8ac6dc58c243e3c84519537243dc85b5a8a8b0ee79ba8589c015e59ba7c05094b0061a5e8854332a856b50029cca04002241281140480000001100044802d005000628a80200440004000100a20b0c008156c0d60d01c0219c03ae53e701372043961bc600a26919d0d5d10530806ea59e422d5707a50889698df4305a3c6cc1cf4a2e1bde1044d509cac7926d732b16793ccefc52544b0701ed84f200000004201b80813072f0548a0213413b8808829235400710044541210130820841c916e6948703f3c02c28585ba54624d220b0996a4a4573407c7a4eb741671c62320342fc7adf246870966fe9aad1d22d80dc8ea4a636b65889ce3dc71e4ed93b66770fa0892c74c5d7e22e97040c440c07ad05b38ecc4a5d254e2c8aad0e188c80715407a573a51a38a0b2d8b2d34f1e741188b2ca0d81b503e3570a15b802845511bc27026a8316f2a45c602624090027eef8cca82bb61f223ea090639ccba2bd795b9adf45ae195f250b1c028bc11f4b72fd5f893261b9f2c4fdb56e83d1730f9ede12e95170023c2fb2ee5d16c2980a5c65d5209d8119de4bc529064a50142f8af9ac608d0c89a260881ec08484e277341147a6d91a3ad3f2a6dcd321a649e170d2800111000002200000040008440400a001300028000028000000001049000a08000336c363225baaecabcfc2c0b04b0860cec4681492afa08c18dcc02d1886772e19dd21459195ebbe34b8212826c00a2600c01d12da54a120059a0145c97269220d60c08f0145114cbe39a95b3541c36b22f16cb4688b970a605bac4509a6a21b64de280122f1a00d8208020020000048a0429040220010e0ac201001200490100031406810400008c192c22d25bceb918c120563311ce51f4078923c33f608982f595a651c9640266900f01b11405d80607d4d814401c71661b1830003f2ae822040daf6602e044003053045d5f1d933ac09d596edf2e5c1b7c51483c39afaf5cacfc555453a44525838efa120a4200a24890082942225450210084001000000420004230408e50c2209740ac20080c0cb22000378c04e80d053c8152d01229db29d2e66446689a804906d34040848a0a40dd9ba1145d966384967b6d913190857ac1531dcf926a991f7c23842f3851913ae1dbdd38908b098da9a11f058e12b28c10a56a71296136812f255868f45553d1352

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_0 : Between 11 [4480,4192,2368,2192,1288,1072] 8192 524 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1072],[0xbac9621875340,0xcb9a876543210],8192,524,23,269,b39D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_1 : Between 11 [4480,4192,2368,2192,1288,1072] 524 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1072],[0xbac9621875340,0xcb9a876543210],524,0,54,269,b39D⟩ rfl (by decide +kernel)

def k39 : List (List Nat) := [[4480,4192,2368,2192,1288,1072]]

def b39 : ∀ P ∈ k39, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b39_0.join b39_1) (by decide)

def b40D : Nat := 0x92a1f772764e4b73e1a4d7cdb4c7f86915ee6830cca27ea5b9d7c721ffb3ac147008500020514c54854c049100452a861429f487ca07a09426ce5dd0084441840e8583af980a330170b2402c1eaa91788a96035014c81f0808302000f2b30052b82350c00cc24b1d9328382d60ada65630b4104685db420aacc706a19cee34010b15303ec9c55e35c08dc8c7f70467c89d85fb9160e1a759f41e0af8ed2d31884020000a41820200010026200128140609914a4089200000030609100240001a9eceace03c64ecb03086191b7ac400491222942a5209ddef886072866411ede426c78ec028143c0c3ebac8c1185440a9e668049a301ca107f0b042c9fc2a5ae11228c0f8748c0ce10b90890503139815ce941c8d3610e1c844cd70001ac0000ac4842a068811a214640c20b0604802a8304a434208a6181691228ce204248690064be5806cbd2586d15570b749038e9de7b89fad1d7caf7012fe7e455478bb1a45e9241595a5680446c100989b380cea8857ca86c54d5d67555740f67c24f90db2d2c97b0810a89aa370abc30208b40a67b8157c5206dae23a510c08856b8506643a052470fd50332490a45df050b1f169ee0c690058021946aedd2069594892373a7113df28c8d3dbccd94ce592878ef5e0639c67067e094165849c37043a4bbcb6b81bb520c9486bbc4563e16cbc83283937394240eca994282d5151c20d194f06ba427769b87a8b90cb4bec8eb006a2b64ef499e5147093ac74021db3593600d850000001000001201008d48000a8010201880001100604001000a0c20010c9272f3ca454926d5e50814200360b47466dc656aba424e092f48d55010080e5a6252bca8d421825120f25c6286bcd44a2e88c15a5584ca14b518bec1c217f259325a91717f633b0d85967e6086250452259bc439b6809e039242eb7073581c5040a5040081881d62400024008002b004010a020036c268000680a08243480098161a5b136675c0090a3f114d064842920e41840149191186a14f1d2d10b4fb4b964808702003200c8b7942800f584f4b2031d44380091005005a417890369a0ad08a652cb54c9da18c72f6180c32ac317183947230bec94c17b1225f70c20d9000360844431100626f814c2001c4b09490010001c08c09640805b70003108a1acc8987b190c2519d90520395ce3b03694342f5043460360225600017f048640fc642705dfcc787c7df7d040155aabe27c80b7b296cf9c8184b5cd0a1f9850c1320d0cb3b2b4c9511a02201a3806c0753716cba2ca3434359f07942b48a18b78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_0 : Between 11 [4480,4192,2368,2192,1288,1060] 8192 517 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1060],[0xbac9821637540,0xcb9a876543210],8192,517,27,256,b40D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_1 : Between 11 [4480,4192,2368,2192,1288,1060] 517 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2192,1288,1060],[0xbac9821637540,0xcb9a876543210],517,0,49,256,b40D⟩ rfl (by decide +kernel)

def k40 : List (List Nat) := [[4480,4192,2368,2192,1288,1060]]

def b40 : ∀ P ∈ k40, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b40_0.join b40_1) (by decide)

def p41 : List Part := kids [4480,4192,2368,2192,1288] [(1030,[0xcb9a876543210],221,0x1186109735000b56fe97e5279917d65f58899c7d274e36deeeda5224c0c133588439200620222cb38a06e705dddf0100803522931f381621d17240294e16f5c4ee6c9263a44084111104f581e41020020024049d222a3f86880074429983c86438a983273692255e4e704a4fa92a1aeef4d332e1a46cd88212938dc920f0fff3678deb24533e09b8aea0210a04108008131902800080009108840004204991600040d000060032098b1210a7451121a87bf82a119a50761ab0a1247b9191287587480804284a21b2098654e19dd05214007a5684a81887d6eeca563814dd5a47440080347009464188304d14885350523205a2549779c852930104c491b3ee1443b405632830871ab14159026f92c0030420086821bf95f229a3035152c949938af112867001d125d897953932127e39c2cdbcd5294886d2e3492a65d981414d3c148cdc9d07185a96fc308641f2396447bee58127944d99245c741107448207c3e788aa0523c81518245899a0dc91310fb072340c234891cc0769804238d23ec0129c7b6d4e7bee8c40999bd5ba787e72d80f30696e504029731b76a34de8dbc0c01620d6d941a362db2b2d2756e54044c5b3f93b01ee74c527dd3c9a944be136c3c6d5158f08d1ba257ab0a6eb4edb9148944011eb0108620040820000002000080208000108800200020400042080040123282da011ad3044da648019800dcd03019181f3cc1b2f04f8f3d13ea9c162a2585c6cae6618c8ab799ee8ac4285404e167abe0109568aac620a1c445a4854d1aaeb6323818fb16481c86a8a956b8382b1c6c06480005c00580224018010002020190e09390940010801109620204812ad8519793784d551b5201ee00b058aa23080d6858e353802cab7c480a4a0a4c9a470fe1ce39c250168001181b88722a913a3902696ef3cfa54b5e4b098ae40947515aab81b543e5fc1abed042435431db21824824307240201341021120400a1e63c4c50050d00421042eb462b00c30923821e2d220044320607e0e04819053d9391d80b05c8a54081e65c4933e1b7e433e012f3469c9428d884882e44a5a079084066555b9a9d3aa1033996e096f1d366c76c29b186d1a96a55f31d52200b0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ p41.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p41 (by decide +kernel)

def p42 : List Part := kids [4480,4192,2368,2192,1288] [(772,[0xcb9a876542310],131,0x1cc1c07e061881b59c8b377e5884a572d0e35198ec25c0600ee08811214cbbc932821084621006f14c20663d50d26084983b9711b7709f276ae0ce01ec0b68d3551b34d597a4ac8946f91b4c6ccda546f0eb20410512f0080744968a5062000000080034094c210a3e04210880523c8b02f25b6c03628437cb620021d696701e9d8b52e30204a662c40056438200ac01752760d1991c4201022b74058e2b226b105013645085829990559db9ef0e630c6feed1ef87749404409080c1482d18219258d8f34b382c53ff7d309fb2e809189834437120f01cdbceb5191cfa153312b0be199c3828300a324c9772773871ebe72c67503382af87cf2c5b5e49f830cc70e0fd3230d25ea713e3fbf9e13ca842bd4c43cc4a13f04181202200511824600688440200020027ca10420271002061f326343baba30dea192b0c5588908e4c3260d0ed33a8725743204202fed260c1c4708a857e549c1d1040600540508000900018025041008a41a5c07413e1ad268d472cf68171462e3332025ac2529130252231199412219042ccabbd9ee0ec3e94dc8b3ce7eb288d45a049005002001e0724404d0010105306a40098f10b21702a0071345668542586023c8bc02333961a4c0161e572a0074510eb8d5c49aa451cea299f1a1cca02d77cc3),(704,[0xca9b568743210,0xca9b568734210,0xac9b586374210,0xca9b568732410,0xac9b586372410,0xca9b568732140,0xac9b586372140,0xca9b568732104,0xac9b586372104],181,0x12f66a742356dfac1164810afae8696b4d4ead985028e5b70c6569005a2ee8497e4ed2570050829582430c9010c04710d412b90a800d3000084c43855368500c03187f103dab75795ecfdcf2e31edbfd8e473f44942ce98a40e26857ec5bba4c2a63e2f2ae3f80a483d9f88433e2aeb086718040800220001408001008008210c200308473322428a095b86806dc6343241a3db2a84141e44e58542408963180ac1148242c40217890454cc00b0704934482036060895394791e03874910260c082423a312408058b1451a8e114108040e4281835a0b00be4ac0e02593951a0000028c717786e6947eca5eaeec0a953a71c56f1b9b0388627ade5ad97aa76424e548c5d5b02a108ef1b40f3280c4124ba81992e0c99503e11c5e52acba7871f459066cc1287d08e642202b130082040a8a591119e8610e86e200787d18b0eaaed1ba937d419062e08eb13624a69c0194b96bd4fc5cb38e219203c1163b16f97b49c5c723083131f516b59252a1d15a7231519bd67ccdd54474054811c68fbbc45f00400084001240a80801c1020c04020810c20b40408045000c80063e018817ad0075221b4dc8bb402221c828213681d28c9c322204c48c0ba00042b509604e6121ca11ca6c32fa2424101008046018c922d0430d4018e14128946a001c0005340a360e00800980200c0004420260000808005c08405011a60b8e1bb6a08a1385cc81660cfdad302d58e8611080e912105509001cd19ce5f6a32041dd9498a0a7e11bab6be65ca243ae6350e0bcee3773e4b3e8a06100011218004500002000085c942c208012420042a04445e4150021441269d252d400024e06e9a1682f8820685847560823d45a60af0f14c2b0e07a8420cb5991d264f360fe67e260414c137e3e11676ef9aa9e4b1a39b40a04602),(672,[],219,0x29bb94d34691cdeeddbcb2e1edc01af6f47f48089a9c39a7eb0b30e001d40732a880061a04a2fb00036783419343ed78584a6282028026ad04451828426d001d6aa01164000193881400107432a2a1a5ad43097abaa3241d4d05a49bc6f070518eb0f4d944a78fe9380d8a4dd824a4b3874a6432a82300ce600ef7c55e9965cf78d534a346f4b67075020504000804620a0810041824844c8802c818cc0a0838a40208164f24106bde2b60a0aaf17438604a526ce80450e2501e880a121a7404368349464aa8640459892716692c0c471400804c175c004742d700826431a4a52c81145053104a0483cd0a51902520108401058f90804cb059cb025a6e09051185b0926f064e81046b53642d3e43400ce0d26933bfa056c3c4adf4a817153e472b8f7e704aa01617dfa570804d08b74a1c2a2c60590d206734098f0128d7016436701e7932877800cc68048941f06084e6d1a13db666960deb0d56402629edbb500c834422a4040047bd6288486d5b626225551e369f0ec92b0252011c0c30a7002b1edd7141029936c240e1056ac1d7a8feba80a01afda3867f6f67bd6ed5a4522a40813843c9c75c79408bfdc562780cad8b4406c2aac838ce19815f0ba2445b9c0182150b9ae72cd001be8b654219c8001b0400100840c01048102000010000012c018100a0000420014080689a23641e122451960cf98e691220a110530a53c2049152c69389b813ab5901c23c5daa409b228231b960ea0b396be0616a8214c8d907c04133d010ce0a914106e0f2f25536690050245a8c0c702dc30d9201002e088884108e0092100182086044424022084010a4011050820754c8288eae34880f0988760722616664919b12559dc8161915061f830e0048010214c158163da02480020602185108063c05aa023c0098313aa6e65d61eceb6ce79603b0129fa36b75e2a48f82297efad5a0c2c800541504f40110885050581320201920420ada408acccc0114a62020d45000414844c09094001403284c09b000209024000439813ba65c11bd5561a0353f979143abe4419f7853050461c221342fba761a390455a00505ef38921ad758501225d02f152e03891858f1e9e0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : ∀ P ∈ p42.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p42 (by decide +kernel)

def p43 : List Part := kids [4480,4192,2368,2192,1288] [(648,[0xbca9867453210],199,0x41da3df4365748b64cc7d89bd105b16374d7769fad67b03a6701c310902890402162aaa40404245a42b101644a86188e0626ac79080a82c5708808820085b601400a8484234a7348e071a3e0365dd10e24362b908ccdf3acff67b337283ab1f74ab1768ed58e82d368c4be441585d4e86f38c603559b650afae4d382d0038000600d0008aab249049052528401002016005806283c583077ae17e5d5240a126d665e1048e5b5d38bc22b460304842f11d4ec6a83c48141104b018224b14aa8175d240018034906a40120a32023e4713aa4010125092c460163216c081489c8db83813891b718200880b1fd2805ec2551d4391c26cd54c0284897bc1c4e4404ecb57428897df3f551172cca5c30e16436ba8ce523af030e20bec620380ccc84e86018c0068102da00d45606015020baefb0a656be0ee94f7d3c02656f623d7063931f30b43626eea3869b8485b20c8dc8ec0fe600755ea8e3bbd5e0201fe063adcd027bc67f3189499fdcc915f9e1f5037380f8a72b9eb9496ea5415d44e90298093d3a24d3703091f95b452335020d4a52f5472ae9b11985a1271261d607e62e7f1aa68756486400020002502120210002000d009080118400000583805000414d219a1b5980a92109b1e920349cdd88a1e8f2b4b0fa5ef713202755e0276b4920d845a182153d84000a601c2961c631103b4cc5d2c846242ad6332c6e14f062ae20d24234c0c11d406938400093293220020484da208821068a98c3c422080048c4300f11b4408889a27ac644032465a9c082065840096f3a2a0187862d1d13182613a7002c97395f1ae4510090012509c214c838709e5497a009f46264539c6aee9f2e235871e3874383a87417241022c191270125604c0080062104120aa140ac00c80000b013011250cd80ecb40d40188e0134d5c1001454a44043fc820ac704cba6301be6041654985717b818e462750bb0c72fa1c1d685a40091058d13a313dc45451ecc421fa280700de89270bc5),(644,[0xbca9867453210],191,0x3f7c5b0bb179bd6fee61b0e2edc4fab1a4ea8d8e65ef36b9205895020805bc2921c87322023d181021a29800530a0648b100c0c8cad4862c1c2210181981ce0688aa47cb09e10044ebd8fb60c4c8a00142f38acc38e1e28a11fc860daed449a3e44e11249a964f31d67d79623b6219dfbdb7866016403fd0031148608114000206000800000117c1e5011040095000013089051c71d43c22105e4efc75d0106820859315e908fb9042181c25ba06cdd0a345d8c24c8900c849322cc8920b0e20b1b901a60490000b648bb56a8248023e06d14186980303860481740052003e69304811225142aa00b21d44400c00292fb6b18fdb77e73394d0f048f4adf4f90eac7daa9a873910a504a204b40d0f74272080051f2624418f4102c5d93d9a36f2dcd2d41721ec25c03c9e3ac3a763b37dbbfc064d650ba9008b30bb2a2f60ba15455cc9b3f61ed8c410969bbb304cbdbc809325f877d7e4268885f214e1c8bc93e125119fd7b64fcfe67a4af7a1d4b90ca3affd24d4808a471c5d4c934aec479a776237639f0846d04af59e48656164df088e9ea66f0a00180020a02010000a4002100040060440090802040208817907d728801c9f4ec9128812a729b11663048c0b32826a80f4099c4431323d8094619020a217e4a68451002165c18086420e86ba8e854e37840f465929118d819d21b4a8954e99230e501820c042000013820d1483104002ab0e418400200a19414dcc9226483127108240d62052221820e23c256f2941a140a402782080e50b31c3880132920c400200c1c32a5a00e1f3485c06ed323c96ae92f1cacda8fdeeb8f7af112b72a406c220206511128060125102180038450020087280406841e069320314d548f4344a18300da18c3504b5c612a64c0e438122e104268df0652168109bade019929fee72d484020dc82d94e54f27b11001126df2882191e491a86384441a29a5f),(560,[],157,0x1385f05258b2aad1bd61cfe6ba07016b2114a9fa8410093a210b81027892285b0330810021108002862a042e7303c324086eb105e0190088976b4a75c4544e93d3dbbf65944cfd7ca974c6fc6801ed91ce5b869e5d1d02fcd68bcecd7fdb550bb3b851901000410802471e40a415c100400800010021715629f8a3b0adc208d8181107d00ab46c4682f298ea16a9a0166a2803863800216b49aa0c2496a191c6380c4281e121142c109b40304a8604ce7ab30088079589a090a55a1b39015a4c094c598020e9b256ef1dc88f527f49994b771acaec86184dac30c065430a7485758220c1a0611da420d123589106744bc06e6d8f643c4ae2c876e6dcd37991f57680b308414a8202c80f269e90b80bc4079510400ddc5f201e5175b39695107743821981a27c07a578a3e5904d8749b300ea917e49cb4699e51f78c3dbb91a6a88318cfcb6779e214b44e27583630080000000020400002000000001000008040807ab47c726ce6e91cf5c2187491a0724392c1218f98ad60b766b0c291cc1937af496ae07196ab4886a7e8a5791417713d6a5e32a87c8b6362997223000000204880620200141d010000045200000e242228ecd43240cbafaf5d121441d0dc20c5db82c133cca2a0dc045a29a2b00c3bc9bc42037f94442578d80ddbfbc04d2a6868ab8ae56beef89c6fe9d028000a12098021081a00208604441b0a8860a02a2a01884990249034274c4189094700232483db150b5c954beb800c8f5922bfb9e2cef2f02d094af7c0a011643f6adc4e0afe230509814228ad)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : ∀ P ∈ p43.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p43 (by decide +kernel)

def p44 : List Part := kids [4480,4192,2368,2192,1288] [(552,[],154,0xb004197496a76e5abc2860d7ee042363b1e6a09c284830c88400291b4945aa000405e0a94082d8f084008c9e3b64b8252e0117f07a0181885104696cc3837e6c878a37db8a848f407cf8e403e3c88530783c902447570a696ddafb328abec2ba0201090a000810808021260727240400010000175410192ffd98cac8d620202426ec04c5311aabc1230f53133405d1094c80008c063c2069f052111801006a104021961a8a03284118a99530231890561c2448ee201018445d3144a9c408826627197c40306f8bf06bf3af27963c3f4afb96a50430553a0540311c5a931321430587c21429c32b11c69051aa52ac890c2360529714ace5764d7bacb265c40e4c889a06302b280db7935634412d1939874970044f599bb7a5e1c712eef4e4efc8cf307eac7209f3a2e212ba465851d3dbab32555e12e5bcba15db8e837dd59ddc766cdd797513d8830000018001800000211008021014400000000537ceda94061aa2a4a713e459215221a2889112466ea823f287220b246c9271065e30106e09e0801eaa90e681e4800b12295343bfa4706fabcc4926008880080001a0000000010400921804102d0042c4c8bd0dec01f38af5beb4cada70f603f108072042b62988204a9044678c31f0d04e00f14352915ea3f8fd02351b86eccf73f56ff6c9900064045141a0010210454600ac0050a88811223462d8a0248628120120a40a448000d158721223b25c665fb24a98b110704eca804d08a6fb0e614229a422984c91c780c3e4c047682140890276),(548,[0xbca9867453210],141,0x599e0345d662ff1f3d64fa0c46eccadbdd709a9547e127a280203102a8a2161325814fe80144408280c328f801081225090692d50132ec95c08fd465f599ab06073e57097ccdd4714f1f8f3034af02e8da2c7c250b5baa74222081892b000c05209b6001a4081440a02202ebc136222c1e845020c80048261c507ea3425d04841e80a4135120661035fa8847c6ee2db010066a24023404b02385a62d402060841214020ca28e4015924aa08088010e50bf7f043bf0a70c4af81485f5afd6f2282f20253d2dcb1048e3e34d521e8314deac81619654388024646850cd5e8e23e8895ab0b5929ee61485c8d02707a4a998600009367e3160a5ec568e93625d7fbe9cd493eb7dc34fe66e1725843dc70e702326c4ab22e1af0bdf2a714b549748b0d9949ca13fdc24dc833462201200ac0a000000284004004994001240027844f00d87543d0015259a2d010d5c0122a7882f10b4512ec6c4449012a10a00f141a112197402698cd694853597ba08c5d502781849800420000010f8408802099540e406002822ae0a40542f3800689cac010008894c702d1aa215ef80a3812e080a601a2642d07635340a29e28a2cc1b80d530da6fa874eb94504d0600028128b408801141190034c01d4084810c8cc2869a55aa6324a432fc188910300b8abc302476fb4a5b15887fbec380213458e02084ecf5ce922f90cb9c8a8a04ad4704d),(524,[],124,0xc8f6ef2c01ce958261a78f90e13e0d48450058108a02041054446202703c435203925e400300128a1b30d4d0ec194f0d4bda6a8f9b9552babae4557584ae7a668ea1d577c81e48ee1a30351cc8c00c11104a58040421083010182020e2350ac693424c0d912834bc3c4c719086712848950159d998c78c6687549d0d0cc6088b90a828810a800510381020a403881546e1146341544d089c2c94b1dd3a46dc3daa6ba29d7b06931ed47760231ef22000006f40e16e1c4a06442bf9f08ec81c68646075b48f7c65b28d589cd21e6d276820862a94e2141d2fb01e10ef6c4ac2d115c0a95b5613524ad70956b1642865809b43830b2b8c701cab97713a2faae261f251bece1cc20740220102180021260c0a48000402020e510fe5c06471e10b2311493aa00ddd0051a6d905a158d05075328aa24cd02109ce2a8a2ba5e9850c5128830c939b16030880c3040040001f079180410000898f5713429ed9e6c80504462824ae994863260c30e4b93760a80819aac99771192832eac6ce434b09ee4aa0792eb300006c905001010306045a09084014c6725010908f23ea8c108a520b5ae02da3012963c4613339380404ef506e4c4d43804e801c480a23983f9c6d915d9),(518,[],121,0xdf59af3f17ee1e30353da1fdb869cc22308f400a92285005516e1e4cc0220841800c4a24a880584700c0499a06f90bea2c184230c00d05a17636016416b210f29bad6f272e2803832267fa24303a00000402427620001c02285a248720f3e4cdd21e04cd8cd15ea352e0c3710fdae0990400236aa05530884403c034283490e260d41d9241a00222520780a08512028f8461008301ecaac9c24b89f3840cf7c36f77db742dd8810d00b253357454172b4c252908420743aba4eb426493ed160c6c41324641dcae9ce11087068b7400bd2181e02ae1a30e186ce923809c16d2b92caf30aabca321d1cfc11862e52931c193559c5a3859da3818b24790d17138015b348000001105040020000000091440451fdc8541344140ca94cb808a6083a28d41ac8b282e9636118632f08aab180c2622904e1b5049bc017800dc728090c2414028000302422c0040040087061c4b1a8b9eaa448ee96d567c2e35d200218a819ada1143405bc53a7b8e7e62a6daa924461118aceef899b91e29408000368d1007c684382d14401448470144242130bc00b1c2812013b058066ace2e3b6b3ff6496af9e3d67c680ce96bc14213df03871ae20c33e0f),(304,[],86,0x2fcdefa9585672829a556a800a05c0e1e1c530228c00a583281c48686333744535253e2b557b30e6d1322a504a927e1dd2532dbc02aa4b00000404540086100100411376a7c6a9ec86acaa804e94ceb400bce588018a741af1344090a0045011b022940002e4841f6a23b02538470c216219cea8af4192a2f10504810f588b80907c848c7f0fcc63bdbfd9f5d485cd22f523786602b4522ddce5da65de39b0c1e2e073fca056a618ef985233bce9b017d1fee66a046a4b1000240021010010c3400dabec4ec76350feace211c296c492a943a844a3494922aa100cd38c85e88104f42300902148002004509003607ca220883d3ba23d157c4652212843901080d6043e782e18d9618e611fe6bb8210601331844080019204940e0a3010c8ad20119104230e0c598515962328b0686384ff1359aa10ed0112),(292,[],80,0x6d105492f6ff834b52197284aa50240c287b0a030d7a05a2da82c78064443f2909c812b2bbd98b9a2037273be060dca2b4d10011501002c8464820002d6c246ff12720141bf4cc2603c6e8050005528d3226a273942f0509aa44c54058846940b234503b119c6d5809db6821b149a0a5f3cc3ac0b79a6bc0863ae404a63544fc8a2e2252166341141142151a8d1b1bb83518952a815466c6b68bc39f016b5599808f123e7cbbd4cde98a4030000004100000141891c0d1ccca4667f740031100cd0a3282dd804302be091dfa68491d8f0105010490000a40083090019a1021883119254b2e24082366f04511e60540fc861e03da9e0559e526f002024cc690843a00940674580229614941a80ab80795a43bbba6b7e7b20decc44a28256a48296592),(262,[],72,0xea703ca3e598c3659b82029261329ae114020c386c9289640ee9fda5db9cd43506322579f1f49c0335a7094ae0381300000100004c14c28caaeabc6291b3ab07080738a4565f9182e4826472610023540010251a818a65880a89cd638e97ca71b3c97993268990d984948f696cf0302976aa618d928f48a2f58a034e60857b70decf36039873d3aa086b37480fe3b09038770da8dedb63d89b01c0020022800000088e03289dd0413aabd17c0d1c8218403059a2803650b1510f92dc014183e084a40150a2222e0c1e4a021a874d1d2044084353a88f001ce412a12586493b5b9eb040a40404946082000e820099a2001a618880992d52156f0c486c2786da76291b21bc70),(200,[],39,0x690b51425a9136540e0add83030188955f1ad62df46840bf88480c10420602879971de58000e71a4a3a2d14a82a0aa5861157aed23a087b9d9495023b8425249408fd0dbd87242e39b15fb92452ce27b9e9c7f0100410000b88e4d8b47a2340a4bc14315530a10a002c00212993252d8e831b0c541158f33715600040041087dd48a486c10b7c38247ef4fad180),(196,[],42,0x3d2313f7921a4823c124614d230c3485d20ba8faace864195af2ca00008808245d9f055df258433363400c844d000c3cdac885a0623ffdd1e2a1991213c0e001f75f9d0262e640d3d1bfd13c0d63a8973e3efe1976ebab7db052014400000551aaa5655a8d888a02f1b422028e18624210004840004928ccc34bc0d01219666f090725233020241c042310c460ee9968745242bb122140c20),(168,[],25,0xc50624a9f2b7a2040005ec5c4ee4df888000839882adc14cd0a38d8088081fabfe13c44a14521a22f43bcaa0dede55a16e3138d53148000058330e61550cc025ddba40040897a4300a9ac15066c782c988260a03644f026dd6769),(164,[0xbca9867453210],25,0xdda9f3320031266ec3777647ec19ee60304183868c0cd12a9082ad68b42149a8bdfa9283617b616552076b41e2032237c9f14c62ec4320005a697405330474826920004c1564c96718a4faf15e2702000140349c050cb69b7f52e),(140,[0xbca9867453210],9,0x16687083ad15400be3b66042d5816307f08d9fd001bf67933843c0481444880de2),(134,[0xbca9867453210],0,0x0),o 56,o 52,o 44,o 38,o 14,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44 : ∀ P ∈ p44.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p44 (by decide +kernel)

def p45 : List Part := kids [4480,4192,2368,2192,1216] [(1036,[0xcb9a876543210,0xbac9287106534],249,0xcc1d7c1a2002da820cb5d369d3dddae61d7bd13e45fb2a2ad55c80b097a27c2008a3495180349834ac950522bc080810051181c907ec101018c3c850c31604b026414415e09341a195616400922144f9651f124809c222120a088404144982fa21c742078f85b757313bab1e2e761c4cb480c1dd37042ad4a2c5c2dc0ce8be15d4ca89f2b5173184fad1e73d9c4bfcf88ce72a6832c47ff65b92cf6422003ce4480360040520860200804100104081922024028104910000026065a410a008cae44e716c60b432b1a5c552638bba026c4de48f55b560c4ee478ef43f3086801c23309ab5c214390245251a81df1807443c41028088f87941c609f104cb175446200c1081f41401a48080201e810058a834011800d1040115e80141186440146ac9672204143129beb3ef803e21418b81b1402b143154041261a862b555aa680c1503ba59235a1d266668967ebf91c7773bb7dd5a7a6a9605b7158c38f4e2ec8b6014c0947cd9d48b841900458196dbf0913f1c5448bdadae709a9e20df86234c213093d3f91a0f37c046557a88d54911cee055b9a34a20a99ea0af153c7c4d7d40f04682586462e79980d0ab5909c130bc2868714da83cdc1e1c2ababe635d397aa2fa6b712288bb147951fa10934a711569cca61fc33cac1507246fad2d184abd0971e12490c6b935e1c6507a77f0389207e358e5948188e2588150441195822820e02f6cc34c0a72cdf93fb96fd9270d0000180400020010004c004001080000012004300908038149010106900000200bd251b3d452e65451c11e8f48e72dc60b4c81627a320e1a2a1f10a05f822e4950000a5d62e99ce443a73aa8053a89a226334d04be05040a178441be5ccfff44e576a51c8d58d44bb40948c4351ec39e1156cedf080056561328a93b690310e11500640302502822a0210802420010701800ae001624008200440a02247580452189125281e3028f8800084afc844562d58033d44cfb162841d049893b4688a726103b0311c654e40cb540024242617784323a36718845461014730bfd37b46ded505bbb6e17fc500383cdc02063aac6a8a9a0bc00e6ad2888031021540148a203490a380021210e51426ca04210869ab52420fa02c810a0ca41a2454152a050094840306544380000c0045c07802280058680a693132a20bfa35a12096d8359562923301f2d9bb2a1b820d83871311443b9941ff2d12c38280606b52016848caa5caf58aa31e238690d85806dc33117609086502e2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b45 : ∀ P ∈ p45.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p45 (by decide +kernel)

def p46 : List Part := kids [4480,4192,2368,2192,1216] [(672,[],246,0x1e05038052e952207fce7256d746a84cb51f2f63be13ecd74f4801443bb26e04eae04028035056082381949b100e88088a084923a42c9b4223100e045fb0c8046a3514c28e22c870002d92b641460d4100da00690082a22035804880218cd49d425aade94207db6886100dc0443d4adf03d5b7949a381daa7344d0d9fedf2fc072fd8770853ea7c803761834996b506f1223136dd2b4ba074c24100020600809231029400020c48018436109800600420000600444000019048291382f941372345a34404c8134164218997ec16436406e3bc2e036b38a68e405f103494400d809a121c183064808e1040015285916f142009af0646a100408426814a211843b432382ef1b1009b2746c805d1e8688284b100530109f090a14192014b9c9008020344092bd41202e091c028400c004d03928072bbb373ea8cef48b4fbe359d9fd9b9544963e99235c49f642e15282531a184d488869479e39ec2af6a83033eb537305e42e9add6a911c18774b733bfba2cff148067987100101648512e8244f6f837c55faa687f7bd3800f127f118176066ae089e91fb01f015b06c4564cacc528634020d308f052b5d40ec7318717be1c2c47b3e4187b92f0ac1eaf55d88537fac5187a40139c045ae7fea7744af6704fcca24c0ceeeaffa85bed7f81b90ee9ee2d7231b3b2d28e74778af460ab40972319b2299f697eb8daf96012673a6dd27ca19e29e026da3d42728d00014000401100200480800401021000400000028824002204800080440c02b312ce6416b0ce3385143d85f3139918d2673511d623c504a8c41c3a0305862ba14942184ec919256760b885d888511ca44841448189c593a8a71b3f220d0f2e50609a9b215684d5229b3040c8ec32bd9604702a253ad49748e85cf100838002090850120000290a61204602086300c850364b80802024c0420a44e12000104b4c2a8025eb1312290aa3400252e00e920201d5064e28a8c18088e6c080856662888021150a4024a1814c4086b250149345022040305309518569bb0394537b864aec4c37bd08d0e0a0ded7b0da79a85e25016210d191d108986e201022a5613ce048409202082838424a35864f0012561c102800c032888400633040223a0834903422e0814a005652210480ceb202882553c8d90e348cd013540b62f21928a98817a0010b9104ccf1629f230b6711b737a49628ada45f211ed23435dcf8360a8b3a0ca15f046c88400f604818db37dca0c7),(648,[0xbca9867453210],235,0x4a08e33fcbc0a3417d0e4a54adfd628770adde41ab9b1a1aa82edbe152c6408e00064010590105e2315925060aaa40488800834004100068140aa01664373b22a50483cd43b9941b531c02b5f684bb86041a48e580d15e2184f81b48830ae5ff999a619302ebbd48178a1a8a0e3ef18b9fd04d37d104f5baddd29431bd39ca6c93ad19da94ade05ce832cb28b88ebe8040905224002008c300284090484090505300884c400461000c028000020149081a03aa22e1867840adf03721055090e8b4329b4019de1701e52597c09c460a3237c4a2500c310edca08612003c1cc8e10861e002a181d4445a021e2690923bc09ae49f104bb5464b06c22983610fee802916544015310b5a610dc9a087e0a14801060901201c071280030c00295ac42464bd49488000021ff8aca9d83502abec2c865c24a0030b83f465e4f05e7f352c21789565d2412342b908a919d5ab624bc10f40215130a2795c5f6354f1519868c2c0c0448959dae05b8e329abca718172b5c15170052823810449c64d242e600813c9041f8888ea0d274b3ed42dd3031000a2d26b0f46d58b01e0a83141554fddb98d8829fced1f4cd99d5a2a42419c48497008cc70dd667658145d8cd9afbef1ec5a8c72a600cdb83a7f572140987eae0e4acb83446422e0ffcbde4db33582fbec7cd2e33342826ba0b1005e753e49d05869a500810002424118000010a000900000120280c3100000440800004000a11b44d9afa724108d402021612440168d2086e390b79e525a0445c347214d556bc0c204a30280d23432290a00c5b24544c00a54fe85d13fa4a8147b41a55212945441dc9f762c5ba222517658a19413d259d0021ac3dd572a310002040010440108020e4528e210443485401080a04880400844220b45503026286d5342d21e06221281b8b3706c435c4b4076ce232e05438a000bf33080cb2a2353097482c000602e8528c20180bd5a01dc3c90010212a0ee7521188ea228178b526848a0b59f365394693aec3c7156c91bb4c4c700008980384f8a020054104570101811629080cd200408aa0030c090ad83b6008478e600b406c0516341a198c152a50722406862088a096205a24e2b0684dee2d09862f3d463b84d4290dc8fea0bc0cf83321d918862d77c61c92449816564e11c918308d7b36ba202911a9dae984202f26ce2a6110),(560,[],174,0x15d01f85ff02f34e8a9e1c18a0f9b049b1efd145019215a0c00a84000905a70d58255078b5e040048c13a711a11463d58579194903c805089c050052a0e8490140123764708b82b3d12d5417922d3f07de3d5cb327dda00f369c62197296b3cd3749061eae2631cd9eba9fce71304306008981300100040c0400404601010200040c2608e1e58d09bb1589d9ec45a614eee0a07ba46c43ca082b0504e1076031a19ab12804db808ac301067a3c15017814cb800a0639b00bdd4b8114916058c14201f430fa1a0441cd0620083c5082c1428d1810084843e828087c456cf5ece93042816b2deddb1531528cc63a69c568d0b302fbd280101b898057335083f37a7a6a505c0bae08af350551088680d96b9b8698f54400942ff09f9855404998c09a092d79e2c1812ddb0a46703258f5830111072ada6aa4b787eca3296bc923bb48193f60ca83411c60632cae7c72db0be5605829b2f7d6bd023a52f0471a07679772932b6cfc58c1936c88ccd47ad4d06a2680200802001000000850000080020046008080800011cb73c7257530aaca162dcf8086e01621e819641b9b36b8b138d45a504dcc20901ab03204e215d217f521fe0fd6c1bb0fd218a1b468f21d9b506cec0282ccd427c35025830300004800038102c02c04a02874a400040c549d21c0c0309c5dc7213ab46b0e401142282033a78ea0110245ceda0a7bac064211fc00901068251197870a3ecbdee5a540427e4c2de8fecbd35a2e9e8b7f9643538a50c8816148c0a42002800160c00809c92184b002b81020dd320a8c452c2e04adb070b09a10d110ad07540a89c00cd8e9ccbb0c496424495ce0884afcaa9603795cfa5507310d4c1793a534d998c389c7401592a4ce02)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46 : ∀ P ∈ p46.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p46 (by decide +kernel)

def p47 : List Part := kids [4480,4192,2368,2192,1216] [(552,[],164,0x8536ad3aed1dd2e101884d55d23b63dc648c8d274792514044830458105620105178c19836286122390450eb7a8481a0004094843ac022224485286c1c4a1bd76d8416aeb0f3b15eac74b1f9931009470e5f550287a2c90871cb31848b8265c561d148e5f9de61a124100016800002825a0852080101102604001c058d9ad7e286ca2690d21e6a54154ba6c894838c3a1611cc020865d925540404ac2158420281bb2a434021fd0f20202227b05968d480a9a00410181cb1996d400a00b03cc0805820728154641138f44e24c6c4738d017c4118e4652e00d443eaa62a49124e5c04c14f0906049509060b5a7abe41ffa4e06a97706031fa0360898bab289164914838000fb5d57c838961dac79a8ca52e02f060178d049eba0208186a84e7626a3476a3e9ab1104f4545bce54cd36b303861d83f5ccb7df31da0f5309df0aca6ba539b19aade0c6cda13d387a0e78fbfa0ec964cf58184afa42c09900400000000180011c00080222a000480400200000ab493c4518a7a12805000d88c00e290a10e928719a335a1e2b0665466092855c0d5190b7c3b344650982053f28c1266f8a0c641f8951d2082a9301ab34020c4a8000641540008820560101240e48084d608343125071691288c854480084cfecb319000921010932a008dd0342be5f26df01329e82909096121a3827c624e1162d1a4c6db1ecf73904cea1ca65c0628488002f24882470c29a1020118a85402a02949400327d700db500b081920a5040a00402c51fd6341101d34ca4c548ac4424b77035a68fa48a71ca608e2573fdf99da510914170c0816e651212f48c9d61301),(524,[],135,0x6763d3b230517abdff7f916b012c409e10853008746208098a4429afa013025d4334148c0c011b0ac4ca1384a0bc00db050086a15d760745c814476dca51d299072adb996b811e40550e7be6b0a1f1825afe0266f40a0204d102001c102a8880005430822006ead0d0412a22444222ec2dea171cb2a80457d184bb329b013904d8622a23008308c00a58080350920641126f914c49a0a7be2fe20ca4584cd0127c51001d25441e2082e06edb4ec47eb6b9b488afafb704a2d1de120531551299302661415128408d2f531bd141c64c7cdc08ec16385a1833655b48a96e8758038704322118b60803a126431cb8c48a3301512dfafb111bd2c001c19cd30788dd7f972494b8aee4a87f2055ab1dccfb7a64ef4733139b40e872fcc0f1520bc301002200040804410403000121808201009c9eb337138b2165967100fc086479cc2f6a780161e05b241040f201a301082242ea5420af548b09d9f1c7c2dcd6805a65761a448000413154200b20170300100300080012f9de44014604c19d80014346a06320426c672a9902861ec142a3930e8982ead6cc5d3b6563bf2db3da6e7e2acaa00af38728c20c4114200c90035204820ae01414488a5ba66150184058c84980b0022b04d067436091244e53a1a4b85850a914f9a86b207819d4b20be6a8d38a2a88c220f682580),(304,[],80,0xdce70ba2d4c77000dc45885a021060021000820a4200608d13950ce24ce0f6f8a511f9996c5a94522ea6c4b88e5ab5d6c5f7202a40409020008a4001de84a232445c4760a87c42d1a1950c42c57112c02bc407c014d18904f184103a902e8a2070e104598b7887869f580485cb4c27d3402de7e70b1a0903f0fc3440828961d19804de0bd80b00283e2796806ecb0a8b0b25e66fabd68955003dcc532999146319862d707cf230611a21004900010100000200881890eef6d892db6164721734b514bee450150b74da2020be12b080515a232840000137008000a018901a051c800a14141c0292288002002904be488529270670353bd22cd9e34284120844443c911741a9106d54b18b00202008466c4a39814748f53892019af4e0d629d400afea),(296,[],76,0x42ec040c0f6fd458fe4a3c04601404c430fc001404117a9f019c3021c2277f7c11d4d0858ec24afb0a67934922c8e019af81188e091224684840048c03180cd5b07a325028250140680194032d688802082b4759084c08265f0e4d0b0a2d01bef1e86068347a362931e83d1040c645c6c88aed708e78012382d1712732d29a585d7e2092ac7a0ae768877455dc6df252f28476d7e98daac59205d97ece88fc38c990800ac0482004020000653f51d27dbbb812a59a10040701cadb6cd500105c02b15154b04bf3f096000000251408e100d201eb0395241b116522488441b0c081b21a2b924aa022264b42e6f2645100a3da004082c441986d400011406211abc957032160225bb196752229f56a0e004611b26),(268,[],53,0xdc4459555f9b8813e340456a120900810884aa0891f03863d19408f5e2a8b85d9e0800a22c51802316826490508c200213302a85f41a00380b33e60a2a9422a2200f32866aa71a36687b20db812de60eb23d08a53f0e683e8caf70801f572b0d858837a6c360d64566d41c13fe6874a53118a0300400005600963451a7600143715210900842ab01d18edf20236809200006aca409b0e1a155c42455834aff953836338d6738220060f10888344828286023178361a705ce50e4194b1550a6bc),(168,[],13,0x13e72ace898cffbb682d2401c0a4339c22c7043112cb487eac44d56a08030d74d9208c20064ce40ec808991118a1925),(140,[0xbca9867453210],5,0xe7c01f45c5026d03c4ac406d8d26a68200e1),o 56,o 44,o 14] ++ (
  kids [4480,4192,2368,2192,1184] [(1104,[0xc9ba567843210,0xcb9a876543210,0x9cba576483210],240,0x518e85eeeaa9cb61815d8f1a062ed2230577d64ac6c94a44e82c816cbf57088311342868ce0b0c012b40041244d46ccee0ea804701404f121007a0b6c22ca8c0c19001743232d008c1041b22112017045eb81617b0e12f2857407103ca05336dc6b5f521ff96c42c5742176fc53edfafc67c1bc4736d059aa495b3074826cabffba6b55cedbb1d9f3dd3084b0048f6a44a2f6f37ef2ec0c111008008a00401880022a404533500584480a046102144860a0000792c264c481a554b90141395984b6120086d23025c5c19a2c691702494b7820b1a427c21a258020423c6845ab28040c5a7220b468847c2b9188466108629b4c4b2d91141b00420db0a026ce09473422163a82829ca8c30a0282e03c64b1008200c0449790700e50091172388380a1415049015134111078178f8f4b4f3528b79f862426eb300af8ee629c7e3a11fd6aae62339054917f4822502371a1215dd231d4b5f18b0601d838b9b2be43286cee0f38d1eb9291cedae0c61ca3a2e9d668a48bbd304ec0470351091d7ed70d71b8790305ea9caa1596fa02f5346c3c532a62de4206c27e2b030a172072ae84acdc16154169e3c458e9bf8580325fa050fb89a94322d45180b65169d5ca5c85e2d4e379d5de838ec48974cfea3ed228c2689b20af9674a43e2b51117ffe762aa742002e99d770df69d75156763bf53938eac6b5cd2a52f4834e873f7200012c44907c0000280108000700000000608000843281018000080008e003348223620173f8471031e2d83a185229062d087ac8147037b980f0931651fa50810d8165c484c8145d4808dfd30093692b33403eb46b99436b710466e8c1b84d82db91d758501ac0f884c852051069294078dc6344f019e60ae22194cb00312200028000643924222800002200781134010086080025480146632059888dc2dc5f8b038610ccd511f09088046881704d20a60340a048804b20088ad488900f801a409204c6801701ac848641008d110156daa79ea524431c91b3d007a4c2f2ab37ea0984272b88894b70ad82159919bebbf0c0a20060402820e02940014a2198b0c14d90004088a2a004201450a8b44d0000b70a2bd05910c42a0885462000300240880257491c80d6c00a57032f42d0d4e39a4dc8463b574b23202ef062f65c136edb5653ad5b0111848d4a10469090aa73bca090a82ee9d7300a19aa2ccc0864c4344198b22140283)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b47 : ∀ P ∈ p47.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p47 (by decide +kernel)

def p48 : List Part := kids [4480,4192,2368,2192,1184] [(1096,[0xc9ba567834210,0xcb9a876543210],254,0x31c19b80f87c730597861598a6ce7e4b4245e3767a144c5d16c921f0483b50a38040918418c1bf10300268384797b4f0dda816e4005184820b9041503a016231e86d810a903002842522191ca1a10824885d844f26b801e08012f80302b014195dd9126d82c74761400a18bc438614ec5441ec90b08102248d0f05f2284b6188afab01d92822013a93e2200512af12851e0852393d14c41d91dd2c3560db7100208004106796000c2b0884081840840086a44100008240c200201008c004001444c8a7b6418508c94255ca9d127da20d2160d02570b608a430240b1032c6be18b5013aa1029b51184601193e3995a8930403801014ca731e106cb0618da025304bc7062e026284b4a8e480770d51a8e001005890805ca05c02129547a5282812d0806347c624a1040c69ae224a10107faa988489c685260be51422010803616e62a342972ac2992f2f183f4d337a8ebecd3880e9ac1e88321e7f2150cbed1e44bbd51646026d83820341f0f31855c5806082c807043543e40eeda24b4528854b68eba6413030802202471fd3f8b2c5511f648f926c2226a4da3035c47848e8441ca07f2fbf17710801a0e0cc2f36a3f3a1ae8eab3e8f24df170961aca435be9b3986c859c547d7178199902489366100b77430a9b56ddf2ae3bd3768801472639a3d1d25a136833e306b0f58c0f809d977a422f9df128ddd01d0d995dbc12bb896f73a046cd52823e0f5fd0ea4e7e9c18a3bf19b48896ef5f4c2271b4000800000840000004402a010180049800010c018012080810000320420100623b8ae46292339624caa3117a195aad8e01f08b30dd365d40112ae008872ba68e6920752e31d01d8a93704ae52163166cc58012201c4378482c1f84d84bc0a0ad75bca48c8e30d80609f06bae166e087821101608b041b1a233b41208733c600804b02420c36c08140068028008a0c890320000a06499c0180832405000583582cd314f74c201062ad20ba1c19d18518005a15852499069181510763d068a484980a92862080d149ae91e440615a1000c094421d1002006750c505241da0c380155b1481aef98f9974a13809a3e0246b6ab0ee2d97cfe0f792e574a63674712072c05d100000d064440c1094c450105082124003330148b6203008401120194c109e8838b1041224084fb1042614221dd2840350316008011a109e9b383167234289c520433d4a13659d06dd7f811a6c0b4c6be2d8a4c92b27c82abb0e98520254c00a4339ca314e25915e84cb1898ca9a64bc4112815a05107f7afad5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b48 : ∀ P ∈ p48.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p48 (by decide +kernel)

def p49 : List Part := kids [4480,4192,2368,2192,1184] [(1048,[0xcb9a876543210,0xbac9281765340],247,0x576b860e97df1c7d2543efed91a2e7022d2b4c3bee0ada1a6c5634340257ab449b2400d25401a4c4515442a694e2100572d09542202804331a008c589a23400123fe1901a4262508050a2240381100100c8100a68943108b146402cb380ac27a60af8fb5cdabbdca19eb15802597ca62a33a2af87c22241364521fb30db5d3a6dee11c62b3249daf8c14eafa461fff8d6c970bbb25e333aa9089eb00016220c0103541e00020200c40cf0008a52a30803006304713804d802080c21d39966dc1847c32482918840e40f80e00ab94e70fd29530083300e8ac0109022470cf2a288842b63d0e023002a904625311ac3fa22a80b0064018091c4104479deb641290f0a584c8c80862752b06b393a80c2629920115b2bd01c3011560402033da0016141220094200118910805806038128404dc0088121add8ebffaa5dd4598aba2c37f671451b0fa1aac05e8bd62174fef653feb7b11009c318d9b5f0783106153d8b1b024e55780c40bd02c92083b9580cb509408794499c3294bd5e9cc34903ae5d0a22514166aea5e0cc5278c94044f5ebe8abc7dacc8864a30201574041235407277466ea3a3a54014046377bf9297aaf05ec314f300c48b3af6a653144c25193daf7ad47ada0210b90ab803d8ca8919a6e94d9e1a1a0382beda85dd906e148b2382eba62f4f31a0e238e66abef12c3a3ea88872a205baf311fbcb3eed99ef30a3f230c93dc77f0b9839c034d00010200011880002050040800000044100010044140440820004000200002652d2097584ef1bd814f352638bf17708cb81242206b5002afb22bd7915601d94341b33b0935297608044a910ba20103503ca262226211049206241835433c67812f7433d3feac12cf9b5f724413446a439080b45eb8d1dc4e38968604c101150080023110840c0592060650110201402204000b004a1813020029026501d4a6cf42895a34a78491d1f11d0509705339d22460224b0658e885252049e2a35121253a984042e8a10000861a760874212614d002c00b2181565b1afb0ff87b0a1ced564007fef5cf979c49bae2aebe28fcc9e86c9af4e055fb2d64b054891510014104509801b034220040488c990c200080006100403044801288148d908a0869000a8fb49303800a0500048040a69cd36910731d103600d6b211ac9a4a0566ef4021a700c00eb437c4e116f081321127a643129c0d2850595334081eb5a04430a9c02842475a886ab4719a123050c4f544f62d7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b49 : ∀ P ∈ p49.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p49 (by decide +kernel)

def p50 : List Part := kids [4480,4192,2368,2192,1184] [(1036,[0xcb9a876543210,0xbac9281706534],223,0x7376f04a9e410fd3d168caa2e26c2c27f2000669bd876ef9ae6c6841c860e491920208c42b6232841249b48200c4d8068020c9561f88879c04100040c2e3443200130230d90484e8062044b0f3302103c0ccb0834233269e90858765ec850761a06408eed2fbe255dc509e7926480368b453dd34825e1f3a426d7de2da8a955a9adca66b5b21b88872ac1d6000209105070051809428808b051040200100012328043208014a0012449615a0213044a6d6a4022114445216197fe5a906b493cc2141b27a4e3d18c2e08438f50e4138418a34d37f4a6e120114ec2181aac4600019590684b18a6684ca03028a3e10604114f610042862b3aa100082b7c94c42d6986902c6625012a980c62778521204e1a71210a1d81441dd05ad1e4ed09166dbf082d1ccfbb19b84d029b5facee1e42735b3c5a992a8018930cfd4d959e09d2a0ec920b83510ef0a090c812d0ba449251e38f7114d504ba60fbc57f3749dbd14f51845801800381503401d89200a8959219c2038b0089815841054c41a013613011132d330524f7a256ab9b84f3de46c8d0c5ca35907e9653c04d6e0e22daef2067997dd3c8dfac25b7ff926d0eaadaccb10c25f19958e4e3aab7eefb42058bd763db2ce085fb2bb64140fe9f729435694b0b7463afeba366c040800012904080201000100200000080820800828a0004000400000898b234d8c17e4db7d8d2018b414278fc1b002e1ae1f1822e3709d8c450fa2100bce0a52e330099813902c07ce15588701709682a03cd17c5dab8856b6d02401b122d5ace9662d051428e61492040545a42b284120810c65c0482f00410450c01100000c382a0834883000340240c1305ec18024042b013d04750a7990c4e9430d820c924a824997ab744509381b06602e9f008823ae342111e14e8f011503085f2ba12234b86b20ac4f454e845b3d1285469be23986a66541337666f29ad9a7b77308d8151064c15e0093006031e012008502941008b10048c9080780d088004081004d400601a00a003fc8fa3450009a8481832c20eec0e64240d128c4e15bac9400dcae274c8bbb8c4e19c00a4d19f396991bfc214f593c5a246c0da0d8cae5a0618dca562b5838911511b1b1ea0a7a830d3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b50 : ∀ P ∈ p50.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p50 (by decide +kernel)

def p51 : List Part := kids [4480,4192,2368,2192,1184] [(648,[0xbc9a867453210],213,0x1585212c501f3b941a9351631fe8879a4f02c687b2bacca96edb8550408d86140044816e962453b487063021250ba8430c10860f08052ce093c51a118860094299020b43487834c6a0b0e6884ac283ab1377d74ac69d95fb6d925f37007c6c52e8b1fcd5e335e74969dcfef58cc0279614e851e0c161ca0dda72ee8a0a528e4f6c53b1a8cc5a3105080074010d614022a50c4e000098618ca82104a9800200620467d6064002c28410866802888df270209190aad482a1a4c96c2c20089925625224200f411430e867dd014510d0d52294000875a228b8d6d04088b444c43f8221420620a19c113445501888e08111c8a228014518b009500c000ae1ee4230010616401037010871303192757a2b0bc0fdb65b83403f935cff26fe2aff2bc0a205756b102ced05366e337638c4830b10611c044faa14722752b19ccce4d642e0c04a642475576f5776a5690dcc952ef99f2bc320041259d57766b0df9a865b572189874d502330f5ea0d2bc5574c794fcd73d66c449ae78bf1652625c089ea47815f951f1028fc0bac00eca3b1840dacf62fdcc243fc76ef8eb4bfa1ff56556f4edeb97ec5e1282256a48e4171f8fec7c9181575069025145e09631dc47370f8a9a3e42087000002880100334004600800082000800000001448000005400a0741e46b2ea4d401fd0c0d0301040ac8d42be52800af0a00416124e9a808516001a202002378d4714200ca9289b6722802805488c4750cc118af1d050126631f4832cc11d0697286edd466dd8bb000e984001222800309606009600c2182020000c000048248002080a0489b4024631ce4904cb6942414c2860122906489c841b8da6bb22998cbbb324bc0040145008104c698550842c3a8b4482db1a7c20284858d261c43f23fe92817996e9723a09d78e032f66b39e8e4e9aa8e46482c40b80509a48e5031221200412601506262420821120e0090493099aa01000280045214414048b4863014ac646fb403490ea029a97e12f4ce4071cd4248d9c5c65256b7520d1aaa8a9dfe459f133248270cc6240426859cb88b19573d3a382d37290a6a1d1030058),(592,[0xbc9a867453210],160,0x66343f7f673bb7e8951ba6686c01666c8e3eed1ed72254f1011091d00238b3e092641550a62b51942090a90e7a23642a6dc14417408b0a23181488094a35106370b6720330c4fd869c5cbd6f79d5d30e72784775b9789052f7c4ae0af8c91f4b1312a754c40100180e0004071102002010180cac032884c01a30e2c040c16b8826b85550af87725264d1111311469103e000909882205a9aac04904158003932384800a2210a4c0860a37420605532175041d12903946e5818f52107935c0adc1da8454883ac20107e7f2aae14d4bebcec0fe4ed7bfd7d46e92ddb317c3dcc4479d02b80a6c4e78fa60229e048247a9029d88820aa750335f399c10051f5e04d72e5f46382a6553ac4210c97456e2626e3aa4a3823030862894c3da487be89cfa5d54ffa41866129f0632f1ac6f0a9aaf496ffa1cc9d0202213ef6602a49bb60eda94fa8fc7c73dfab15f2417bdfdbc00e43feef1000090008408000011210040000113192022208a95742b943301533708826bb6330c24e000c51842e3024a83323535acc09ad60cec382020d2d1526496b768ff3075266dccd49220b08c440059000f402800408292030002022208149280024100034003828190302c6861308858d26944209c22701021405000921c4804c1e1080c840204515406f8841a783a455e60a103f44bd3e49b719d81d641818fcb0060010501042ab205209c8110104405081044607094822268618105ca93030403c32a2820e82292884521c6143e3dd0642ce897e606491b8e8565b14c9a18422d61904e988140366167341e329db8d12),(584,[],198,0x1266c93eec8b75d16844fe842634c3a4d24c19c6a523af42d74080689089320042048254285860a1601a05a83340161e01002cb65d8049326c17e0d6240a8c31204303084022a385837b94a15d3643143b435f6cb231df3074809c76e1d0b06de36b06cb7fe5afa4345f153ff7f85820d8d391ed95f2a8e3a7b9d973001000050002014040080a062240d000110b00be01000000121ba16281d443c002539400c2422812e9899019018317780004cac43804cfc86339d723579101322aa2e64f400044560f72378a811d58c480682110378c0005b2b4981b2aa00a1550c20c2150ca0a10655a563095018a728904010000010716a010a1029beac94538dfe0926aba9ab9988b03cc7bd3ede005ac8cc36eea86a29ea2fc00892001e12d082de1eb0d20c6b2aec020ab1c68ac950d0a63a8829155cdd2b10110ab9a62d32e3417064e8e40d450c516063d2171a9e481068a380a0604b243158d61023c65e13f698cf3a2b2dcf6b4c4e90e95dfdbf5f5bda63067cc46dca5cbb3ca6ed14ec15c0173bc80468f6046602908cc59660673649cf723980fad737715d832f1acac3d005e74481325000108820100000002070002081600001000240884200009412c384424c3c7ae3e66e15655c20055cd068b2cc40c1499c8da87a91311a9e120a7810422894200359a5e7da6651dcf1960fc058dca4cb70bc7f22a12bc59e803f448aab6fc90554b192e0500800889004201083014000131140e0303000820001410026295b5151892f1a8471a20bcf1222b82126142d75c8804177f06d3721001815a8d584c04888064b20b87402d08153ab449c101f139bf48da95cee29c59257b06c324d08617d57ccc3166b30c2362022024f01088718048c004001881010054a819a08100022261c07b4807181831ae14b266529913c01c010f890d2585d6e4d20a978910b3b7275a9fc16a85583991c00952bd4b2074c2663407b398b660822ef10696f1e31b9c1398c3f50f88),(560,[],171,0x6a3c7d828bed2505dbc81286da19a5fe9bd23b690cc12130209089841065902a1842c1bb61aca0a214550700c9b10da40678d0055a20f4214000882b60a0240111829700e764445fdda3f2834bc91629fb5cf1645e5f7bd679178c52c6cd3c82d6486c8641adcf88ad8c95091480e85000001a020406000002b240a2051880104e152f0030aaea80b0301b35d0d7810129220ca84920880138529ac99d000708004d2e21328c142a8486bc93081220c242949a1a0505295000103acf10287014d912050bc732a120b8b54210c515e598800d1030a861e0bafc0fa9f34d29dae8d7bf78e7346a399f384f0df60380249377a1700362689087d8ccc28dfa13c14a7c8815393c32f706bd3000c3fdb6aa2e125777c837836a29bcc9a8a1751a93fb1889a10cf2505906a648d4848f08417857572fc8c841658f45c9f1549f798965abf7232f36a88d3f764dedf35f78505242610d938a13ac6a3ad7982a5ca2560b925c48b3e0b2e76bfe5eb490200400400800231000001104000000000000000800a18c77a7fcf0bb04fc84551c5d82458b0cea01fc5e2d0dc192ce99c4031874db2289743ef086778a5c41ae4a6983d2b026e8774c9d40448612431ef9936a7b5e010845410028208159408021700011000284210a60078884070a0a10880404e8f351c7780292831944913aa2004229245625a81208556228160348d0cf0a166b2586b29da816969ee1f2ca3d5d19c1b4df2494c7f8cc269482402789a080410c464010014101019000020013242ba591060140b25044212df1c6c00e8940a532b017cf36850a926a2088416002549bff24083a08e44885028463d2bc9c1c70ee5c9de436805c0018c4b849)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b51 : ∀ P ∈ p51.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p51 (by decide +kernel)

def p52 : List Part := kids [4480,4192,2368,2192,1184] [(552,[],174,0x12099e203b945a7a595914b5fc3d46778aa6e2eae28460889570f104020b3bbf693382447e8001dc7924251e3cc8220c2b4a250211001100f6e00552f80e00276882c66602e7d5a4d699821b9cebc7c0d89f976fa732ab816689a689d0edb0213da0dfb62181ff2b99225cceec30020800888b2241802824a0024c81d1308210000442090603a9d5004098d340205f8484089801b136dc22487c49722104049863b004a0d0c1018244619068d4b1c46dc32be6c86aae80254c248216013819414a0c38a80e48b24060865405e3080548c3a76300908253880456b487ce12d8f5c2ad1172236c1b630fefbd9f14848cb9b4431cd0035d014c94a3885f2402315a0a4e1e61d84303c5aca341a46752ee84d40e207749950a3e4a6df3c1d928191723670ab04403488083ccc84d8600d02a7276f83773b8b0a2d540648fa906fc86c7df41f5a3885932d5fedfcf4c3e3fd2f7e6fdbaf223fbc1609a451919543cb267085fcaad7604ba70aa37bcbcdad03947620090840000c0301000230c06402028ac000000100009ac006885c89416b1b931cf6049431143d78907b2178d4627848ab3e08435b507311099e8501674e904a9e143d818a10188a123463104d864e18194127112baa63880001f0104526007022002083088580808880024e8001734816a2c1662c3832f86c1398a1347cd5292045d40c5e80dcc08891085c103cf2410300027317ccc307d0a655f8ea33e18f456666e675c9b8d9680b4b682faf35c19152c001a84206558521002261000020121024012879b2b0ef391c548400297ba7567b020a112331420a27e161200d82815668491600280698148a18972037e567fa493860e1b544008f026a6e418cc8c101fa8543b),(536,[],141,0x1d08cf5e9176b9c7b3265e0a4e4f3d094cd6bc25c2710180102913108d052238521189921c508411113e1e96227082d20810406192540e21f86ba52de89037ac9e31426c4c2e77a72e786d81a3484391aa775ca6a1e84b3b269120141a489c280021280100840a00118881100951258316969cc290b063170f27711a41b248d00598210195a4733c04a54340011244233b024260a44113472b000e2073485609dc642260ec6ad1d104c621a58050258d0919e98ed4179c7732977e7969d64a622f3f504106487aac0012408b442c30cb9e6a0e4578533da11878cd7cf90c6eb0be3f0e324a2449262f214cbadb1ff08234e2c9180f45e8f3c59780aa0b79ed24a56605fee8949ad1f0a9846619e8f832f0e8d4fc2730525b53f9e7b2334451cc833c4313b6516c8137341a4700000084008048c020104220e02a008210067bae48d55a64b1c698012ce8060a026103fd9d6444c28d01ce66d2a960c0a0531658338311def7dcf7606fb00f1aac13a9127186c0da0204006ca28000264408900a34100812c90fecd7581868c082011933040e03082068c01b541c24961211240208d96030022159158efc2dbce5e20dbbf248bee8f2c6247234ce0742080000105110844805278080d146000dc04801c41000447210a90042b241410284e896c202080020477181b8ec56ba44083d412a7b21245eacb55e95e39c3d1ec18e09f),(524,[],131,0x45dd6ccf8c73de9b943989535039427944401c66d04c94b8452145c8cdd0829c1551e42325346908b61946402001c108242c4d1e1a9c42d967bb594d84d94e758caff63a9d4ef0d60405470f07a290863a0720002400861040848630700512202400089a2a3e230ca1ea2b08b0e21c824906c57b2b4b786698cc082238088200532e57a361138c8110154008c27ad8358448c13b939800200de9453c849024084534620160e837e651fdd95a581dca0f5e9982d7f54c8030d102846ba620c140c43c5e35c110a24ac3df1ac953338426c049ba23951ea788a021f9c2542239f8502a0c252448a5c06dcc405b83596fb6c2edc521b7cae610645afa6e10aefe1ec055173e4f3f4ab2181b855f4d32ed5796e763e4c854d0020203800000340014a10004d0c00412bd93358d0d2140234460856761c4c91c10438771c9249a061a0948492c000242153ab4922da9aa618a71002d701096d15448121104156610000100004106c050c436603d4e5941111dc0180186c025a1473a9fa0028d0007155c590044f9c4140c8f0d7b435187e1e43067f94ed058424abfe0188840082d10f011836888248022520af0064604da00215cc502c8a04353051c01b804fc0702cf4b98401df0947a50359a523570a7fc21112c82259800b5b481ce),(304,[],81,0xa8dc291ab8bced9b1cb2411e29450e470b03c070c3006a043894382e06c595329c9ff603c9e1acf8309e87a4430a830bced24485242284429403f84001a1096ea4da05b6035d64c800421c2418840123048009e002000540f752a42e020b3083095d80428c172770ba7d805ec45c4d1226416d816b3cd8c5f9402acf481b8633028e46f490ca3645b462945691057ae6e16bf551eee65edac766d53ea5c9889e167d0495e9e50b0596cd58840000000110400000000073043d61630943c83dc2c868c6962847c61165667398452ec193e34c0ccfb8900a052204010824000085c01c42e0bd49440a1c0088402540d82196106b6a9557c2cc6a31dc94881ac408418102000826048088409110301008cc9886bb33e8fc58d188c17d680146d00e101d55e82e2),(296,[],79,0x14c2515c00c3d7401192514b3012286fd2c060a1402914d0210002723c91a8d5de0ac3edd283e0d557be9db1c56ec1932d50004a0a1401000a2048314521e346a0eda32802b6440296845965401e8f109c0e8000278140e403dc0362d39990593a34c04ed4bb859b789990eec5b38440716b329758a7f10dd55e449083ea0c80245138b130d08d0188a11c8eb7df1d9b27a1b73d19497ac69cdd7d04bf150a3faf6d32194471f5d68809000100082005000087ed8c81c8c7045038049b913159f784672034008a2227473d04e49295a1b03201008080060200089891d80cce13f13b023118360181855d445138600ae0add49a10d44238c280101086014019020262c515de40213180e1d99e1849a61b200342a10d2b7f52b28fdf006c708),(280,[],63,0xc323eeaff94adf2bd202a0049c0aa3680910b562436ab811c8e44b7874ac8a033e9121582aa75b03821008400a22007869156371ca8b24609283dc58d674c1000066607046c444392b133215326549c85dd0af2fea70c5bb38e94c43250f146f26260259900d0a1129f909f7d2455ff6934cfb7635436e27318780bdc49674c7e6508ff760c90800040820820044ad18e5ab8a184c58990ee88d04d790b436254b2a6acd4842281180908104110108107212b4e116104c99188c48a898e0783b8667f94e210049040484011121e86c07b427788c91024ce41894845b1cec4718d1906517),(268,[],51,0x13d4e10a44be41a5b9e900e99a42484057404c94f1c97634b1586282dcc448b1858120024220470fd896233941295854108222020d80d00f0821b4002418104828f99f609f69403a049280d2074a052a68786d7010b4908016937dfd4187cbaa184c44d2e3d6f8d8cc7316ce00100300001a28581a1db3288ac59623a6f9065200f27f43c0e130050101c44041c64887c720263a210850a8288c888c88b1f6ca580416840a38047d3c281e385d09216985969a562656488a89),(200,[],16,0xbe253508c8b656611d790030410df10fb34240b0261d281df0fa8a478563971a81f9208013108a28856894406b0e000856670070058868a74491),(140,[],13,0x12a32324462c7026e04d7c1148142210cd39a9e4e09095c8ffe910e80005a5c131c550233e0422216302658845264b1),(88,[],4,0x6e0f30702d1b0a705026c0b9a0e71),(76,[],2,0x39d2c201f813f25),o 56,o 44,o 28,o 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b52 : ∀ P ∈ p52.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p52 (by decide +kernel)

def p53 : List Part := kids [4480,4192,2368,2192,1160] [(1092,[0xcb9a876543210,0xbac9286347510,0xbc9a867453210],272,0xd7041f85160b4a18689508b034834015e63cf27ada183db9f38ac7816e6b35d0d3f3060ba9168007b8808526001465970000141480cf191224418022886c41805414034081b402e15cf04040109846a30868940da8894510c2cd980a158856000a68ab03189e3c1e8dc3665dba5eb1f58a60178294858cf98fc2121136e09861e11688010ed0e209861872dcbe8cd96cfb7a3ffebd2607f2363f6a9738fe08458701e98fd315774a540780080000600a68f4158081001210120200400012608000808000ad33082204420c0023634f0884f11701aa455c212d6b6c057e8e5d290950587265d71204c744f904e1ee642443f39581010b624a081b800c01f08c9c010c8146c21609e50084808c800840c99d8b49119100c504f8078d02456a8e0419341458004416246289402920d0c1790182604496686e47120b04783279928510a8208a8982738900c015441c061c2600027a3971070bf0c84a6ff581854510ca9dfa2d2a0f584f400abebacedd2f654b73c74d216f190f49eeaece545d16c0a2452e17ea54cc9919bc2a22792029bf1be43730235515d01373d21035808ea1402ec8a80418df6c00690250561ae0a3a29555f250a7ac92c0a8ae78be795b26c8ae625875968bed01197954a3a059a4018a5f60ac06c34d4e224e34f723ae2fdbb4124200e671d04412e094eda426a672a7d167087f3001fcf5e0751854ff3d347460ed53b0009af248eb9f0b7b07c7374812cadf8260c4091dac36d287ba52cdb3e0decd2a85b50ad4a00a895e066a8e63570234689573d6b7d4bae01472b693ce0404680834000010c0020020020440d0000006588482001114004008008100804000e15806b44a91870a1d8d0a1535dba00b0a4638a0400db42449e73453c8528807a2278a719027c30860202214ebc889c1bb2e252491067160cbc06a3303e1414632443dd459480323c349eaa12731a58f8942aa2f742fa125683879ae031f04020e3eaa19964a68004000480b4204080348010408040084060000e0030025a4400408010a081440f114cf2a839290b02b12b000e420008beb0910637817c450d252926b37e0a011619f0683e1154b00a001e813f00118a0236966338808640410b8c803a5103204c425c1bc0e56828673ab1814e55b9e55f80dd32ce1ea90115777bd1b9de3ec25f039e5719d1a9904a88000004000e080434080094105324001c4419348304014a00010098033010008f2124c4f30266e00200c931b84161004079213080897c73ecb59cb2ca4030c00f9d51e878db1dba1d0629b37c837df511010b33b608f77653d1b0c9cef89d2c5b870a40320197c2bf0350a191e4c3181b000f18cc382adf6209c81e33b684940667f8d273f5f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b53 : ∀ P ∈ p53.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p53 (by decide +kernel)

def p54 : List Part := kids [4480,4192,2368,2192,1160] [(1072,[0xcb9a876543210,0xbac9261875340,0xbc9a867453210],240,0x2b147a3dbcf133eb2c980107bbe773212d9e3015c9836a730d5b5dc1840d0d9a86100c20328cc232a801d5c0c5c01a30c08688a6c6c043f081a4492ef20530e9035ac03238c54268201f0a2ec04c016846002923800b125b84919208a08568371dfba3015825e737bd01e1946dffd891f82811cea1962611007beebd0801eabc68fc6cb5ce94f08f4c731dfc9207f9ec06e24428940400000402002010226080056820000e60016001102144424284050a000149d58a7165908aa9cd0f5b68104920c198f699f4291619ac353102a55c60020a74b89498c62240861cf280447360132c0ec8464e108039209030f2a6143a07002810169003512911402a82129018aa01015050609a12da0a0222540190845288880dc824908219811c0523014434ba030f9265612544200dabd7f056cdcddc3011998ee619cc4c22ffc64c106749cec7954aed1310dbe914d992372e6f41511725a88e4c52e24682957dad4b3245a0742644b14b280a8b328935110d3ac859945887a71712fc48884d9cf42814d1f8ab1c4b6ba41640ec43f0accce62e4b77533849243cd0b4e027881e6d2583270120c256343bb1cfce12569ea7f3d292b1686ae44d73c353636e567438bff6116945a897491ea90277e7275ba4f0a55e90edbe391797be420520c7ed07fb0c333dc14f04e5e747a8325df7342d7c8d73c412de8dd1d1a50c9d9b572f8c5002020000ca000001001000084081001001000040000400355804042040815439fbe13042d2982f8a08431538caea1ef27d04cb130bc0a66bd08a200ce151a62504ea06f2d266229509260e43a23e21294899c840055289c30283fd70630d3476f53ef789c3118362230f10fa8301bfdb5802a651b8979d50462080d40a2221003010b340424900430021800a81001d5020060100228620d5622a60d9c6cb0e6d4c9e84142f3473da28a47670a20cd14194f78907b08d7108a48494c14028400b3490f004adda0ac1723782a91db1ec56450e334f40776dbee491121b4b8e56399fae7f2106aab8ba4f502f74378fbd0e4000ccb050298400008080002000641a010448014000104bf0004e04a8309ada0302870410a6a83d513448809880deea87e0b81144900e7930e205b556e0f56aca558028a48491356989246ddf830a31eb4814d5cd31a8dc9c119942329e152c62af953114b0841c5a0680cc07b224ff2cba3c7a822027)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54 : ∀ P ∈ p54.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p54 (by decide +kernel)

def p55 : List Part := kids [4480,4192,2368,2192,1160] [(1060,[0xcb9a876543210,0xbac9281637540,0xbc9a867453210],231,0x430496b62026b3000468739f36ca101c47ccc8eeebc17b50ea522b59073306c80080880a2000044b229410512234a51c44015be208d20015052c0950260cace9cb31c160208a13dc042a10814047454810ca513d54e0a71d3860a6b1e0942ac95a4889950d2856f9731c90d9141eee8bced88ac3649b13d1dc6c8c189e042917cfbb70bbe77b1aed88554d1be28ae1edc6000400000520010000102808401400089001000102200200c1f20800117f92356a44ad59ac52df0d684f85378615680f61c99af25c1c19e5a6c52f81532a4810aa85c13303dcfd21ba55849ab271a41603a0c03114c20d009500e0d401041201c60980024a17021162c2b44081081de140052b253c14a8040309b541d431e08be06b911800182290205d65840800e421fa1ad25ae66058a4e7e0a9ed763dce7d837eae7f1327baaa2e76bfef812003c01a61d4f691b8509ac8ce41a8fa610c92266207fc420282f4e02137b14640954113580367e20e606ea93508205533a2e486716a9e115a08d699999ae868b50cd0b41f1918c9ed06495c644815c4ea155bb3ad5460b67a27ee8a87b59724630f62735de232b4900788b6528385bdbf2ef3643d1c206bbdac441cd48679f47c172be2b2a48dac6b8ebbe15e02319aab594034fb1f7310c6f17c73ac68522c45503117bc84e1d289ceb2982d10004f808000520228931300020060000c80422280010880080024000101006068d0e612780288c81d78842e65c4891b180120c4fb4334a537cf13460150dbce13551580a096c4f4463d4178611471e294319c1640a25449ac0260701806282324014481908e2b8170a009a5c409058b0ecc1fa5240858820015410010d52c00c022001011808201002012008240008804a1a748701910185a9605272a31a31608984679f1822f0ba2707856e3ea00cc89d3b42043a180024dbc8010208ab885a209ec0992e1023d1106a2b5dda43f6ed31f81c0a8477c59cb6d26d995f38b83a9b5e84079540d00a62ac0110862215412670092607bc820025a80464018041020c5b400a423a20d886e08951082311cc000080ba708028b523c8c31952c2081719810940b25c0186a139069b611594ca79904d9304de4b5c242f21d54a5b1c8b1c9120f0054904389f859b8428aec6d22ace487a34a569816543)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b55 : ∀ P ∈ p55.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p55 (by decide +kernel)

def p56 : List Part := kids [4480,4192,2368,2192,1160] [(1044,[0xcb9a876543210,0xbc9a867453210,0xbac9281067534],224,0x5db373565e5d84ee89879636562770a075a5a1b4fbf46d49066af6cb92118480102ca51a8750002009a1408c80301c085440c468a22c521c0164621d23d35a011828f7dd2010085164c70233083b2a8241102181a5b9be022d7dfa0cc6a82c410d830e390745c20340f40d122e0649a052f66908da71e83724ec5a39d2662253e067efa29ae3edaf2d69793440080010004a0808c58085840005120600110121a0060870002002089247dd4eed0594760a1e087b17e8cdc01e8ef85e4af15201095e50f4a3c21202413065c1183000025cb040c9c58266d21d8912054b0d6452d204d440020482c509420608ec0a8f8e234122524868341c56ab0004252823a2d8f00018702ca9a4028140001c2889a9978783e00150e7a9c8e9bf911bc17e061eefb5ae71452a95971df2049371e24ebc507f0451813735d0d4374e9a0400324b016bbef00d520532286173f89a6911dd52a5875da48ac908b2205100650b6072c3815825007cda5e2e40c006aa00a8865ab910b2f380ccfd9eb4130a869780404c9f8026158b4eaafa479a9758511c31867ba03222c80384288aa50a79cde911b2439a8507e9487fc6f71a70a5abf7af85d0fd01cbf318a3a5c6b8ce09ea910dfa75010fd02e5c11e082461227e77c0ceb9ea12539542ace3e182b00080010008014200a0400028008000c420000004200800004c40410aa40dd63f922caddd45ab14475819cf200810d71b5f32f39721bcae40d70424aee53408341c3b69470d6e1139d072dd7907212a02820f92bc8f66ce9eb21a2d3c1d9dfcd00a58dd3b82891fb95803843f8297a6200d4028918000000080801010380a08240401c01cb004000108410109f027900c1712aa72052b8b48c451941bf1f2212106f0ac22f0904e3a2084460613c8224050342b438240a68bc2003a024f00f60832827cd75501ff81b0416a12b19d95bd6963ce8379e7135abb468ba8cee5eb10111081b804911802000081220744b61013072142426000e82846000f82220203086445115f066200a833098428288030151a421753a8142c10b023487104db7734011b8130c3461ff0f8811383036e8c57285416c9eee6e36b998728fb6f3261b735a189826938f190c72872323aacd)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b56 : ∀ P ∈ p56.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p56 (by decide +kernel)

def p57 : List Part := kids [4480,4192,2368,2192,1160] [(1030,[0xcb9a876543210,0xbc9a867453210],210,0x340e1b615b6646ca5f28a27dfc68fba36ea0cbaa80aae9a6d1f3600c2041481ae3c90d108118325725031a041140040236a20c4402209164091845001410dd3880023200182268840a4372425ce255e5b3edb80b30ec4a8d73e76001ac3784a28e82c1af468bfc84aab9ce89ec4bc2a4c6c20f2238a7b66b77a81b945d26a710a656a38e40308a30301a0000000000a014702080010200200019000080004ed31070d2d173d93bfba244e8a192912c1a5a217e20b0e0130d1b804054bc184419737b8161f488d4920562009c43a041c087540223faa00800022014083f11404a02ea6780548a84752320c1104e6701059c02e904ea91d021266c1240620f2a1516201027c939814b3ab095378876a08b55ac3b603e9220378eada3a4b93d41d7560e8215e0aaab020300493738085952c80b6d898dc1403a9022c114e730cf13542e1c25cc00f14c528a4de4a0e0a05a93e2020a631984e7c9c36448a652616c48767b2d71a306c6148a9ab130790247136e71048342173735084038bc9c4269d2b07448d7c2f8d1527b9b3d2c07225ab6e464c50fe96b9d179a95f03274aa0a84379f738a12e961c212413ed7f40e400f63a4a5c72cff8c71ec6f874ae1a00100000008000040010460c42400000200001004040000a1000023ab4ec000fb768fc72ca10034463e464696c80c42f5d907a4f836c4c12b41270b8975c591622c9a02bac84cfe47a21423a462e2fc514878560142123390ee28046286a890479092a5c16aa132572810030210800a020620200112200c8043604701e03441009400810aba22238534631c6664b41117004ac727402902700aa0586f197e0cc95c50585d0109454a8ec49c12cbc91201c1f83b88b2ac553cefd4f0546f08d7190bc977b82be2edefb7e5fef37d54a476eb301213e3a024238c14321044404361d10828501f22c081400018c659710202a0600c88126986e024040819d40230044b5a2a77f10848e248ed5c1d6d0024567f92f20e471cc4e6d1cd5aee4872414593c4bd14598e207d36152231ccf20e39c9d44c8d80b1a46e00969),(644,[0xcb9a876542310],147,0x79ff39b450ef9a4f5ab7c3a42089a5bc872485010c01134370741924c40a069d12850492235d0401008291f068d30562a4245585110c23a7d7300709984faa2f835c30841ebf56098fb7b11e52f61f6f44a50d161eaf79b61cb7bdda8840a106084827000422300003c12202004182568a052286021f803929dc5b810a0483914800bc5a46420c2106806103d6403a3314b020a82351ca020001020b62a4949458091b54324000158623b0bc950690284041642290804804d466ee50731aa6a786805a73c4d7fa4b10666b8a6956e3a4cdd48d8e56843007581c58cc9ca1a3d0680ea8269ab2e3a33155d2fc31617a6802499085285020a805a7785ea2bf7c5b5c856350c911e5d94c9f6055e2f61b123b00116685a2d08680252d276abef70646dbfff9d5015cbe2635d6c7e2db35436e3bd0cd2e7d1b2a20004488902020088000000204932000080800c88200e0195194419cac441a2c19b986888ed69e205cab6540d93ceb4861e8a2562cddd27264508801e96c60a0921a3601a4686999c123400142100014086480c081a49d889204004091e11114079c60f14e2322034442c9af52f22c1e2a22150d0cda08cc449928010820290c898d1b361e581bd8da837dd0ce08a9d1e155a0c8c0c108520425960c24b28260a08020ac5850c7079034322045221b09842062c6a3c244e5532f955ca52a2c033e6c7a8513cdfdfa27886f9994571c3fb21e990d70b453a72c0538d137),(584,[0xbc9a867453210],153,0x1c6c7b64f6f0acdb4c63bf9d9f685bc1aaeb4ad5b130046400a402d070ca8f0f126a536911040001447dc9d98dee9347803878228046411579b402edb24532dc2a8fb78ca8a43d0552438ff54de0c5a187b47c2e29ba3ee66f05036da460c36cc00586110812450001260404050080552219c01e4d3ca440c240595d68559c2c16b25560a010875c140b21186e2c13301aa4f0a11c08912904473a4186d45004a62409c09e4129a202ca2a096002122c14465ca0c0100c30034b2ece9062890bd3ce5e31f1fc827fec8c99b72fda8fbb69925d12c0028247220214b0cb8e567369f6a00a6d2536bbe8068024d1a39501ef43b7ea06f9faa8d15d0923c3e6d9a878c0f21c5e0429f481b98180e14c0096303c9dae4ac9edc1003077954a032d6046367b0b0c11aa10bcc38e611bf4a3542060231673f5e9d2c9d7d0bcd9fad986ce50421c72800052005000000000001100c280008004002016ae0049850bf0a4c7c0600f041dab29b9be04f314234d8070365fb2c70008441a1f52c4b5929365653580265a7a73f8c1818328e50940121b9564002004318400101c2411404418000440010d49ad671124307c27c045c00c9122232196f538241d567ab19ce8e838669a8c26114c4826ac000130a2210f4191282655807c77c08e89b92b22901400004e044462600280c00482a1981a54037731523108fd988084c403896432251080c084478281ad06fdd0769fa1af72d013728d8c26b3a809419e9e8d66342092a1a15f8e07ccf5fcf9ab),(580,[0xbc9a867452310],151,0x3c761731eff2c7a93c3b9c7e799fcff7c4194127d045058ce18e2015c1231c24018aa04989b9b01270c04030c3360424a9c304bca8256c08867e708b9643526fad269c4ca2d77e1ee7a5ae108827bcd972dc3666b170e626f9fe10cd566ce00434002432215000004a1c20003888d002001d1281421010a10494104844b6598e6a4abb467c430cc205002033df50848a48c400582c05af046148125c580c86406062c00014956a1db88654140ad94742a683221a10438d465128c408014cd095d04fa329efb273f68b98b21b1f37a2c440934011902909864e2ea04230317ff676118beb8c24047740e487a2ba344fa88d2ac81b794c7de34e08bf432da467cd71068a63a00ce53c162a328913116827199c699e091e43e85610d7eb03a3f1f3e8836e826468607ab92061432c2fb28535aba4e814cc2c813cda7026418e47e028910000518004504000041020200240600008080c31a54460b34f4d39b419148ae24c0488e6a8011c26b09ac298c07040055a7d20fc27a5950964d0dd0337804913aed078a29a859001810b3030028044109406011400a54a3a26908000080796286a034a90800dd3e2016a00029631406c1a097064e2118ca1e983c12a500504b4e85500f85a3038ee5811c70853617afad4318f15aad8c0038f891148c22141289408124041840380804488204c582413295caa1480905824d650e060e3673848533620c3e66931813258be5c5cd2d27cc206f534b0d67ce59657052ee821de00835)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b57 : ∀ P ∈ p57.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p57 (by decide +kernel)

def p58 : List Part := kids [4480,4192,2368,2192,1160] [(560,[],157,0x1dcc46ed109478fed98c07131d447e8b06a3a097ea052943832110493ade29c8556242120ab8bc00024224c166f53c2209008090000d6d2fa82016427d5ed40fd0e4d99ff0af877831ba803610b3433ad2ea8b3ece031caac01158494478e454a99e5182401280000042102300032802800008012209320935296ab21d013201e6262bc09fc03526e7941b23c94181efc63244149e1185163228ad00600182048248817018918a769e46184ce2c92846816147502c910048324208000106050889100cc8d6a936446b3b5a38591a9976d9922d43c6a5f228402e77fea58000f1f4c4b2c931884d3d53096862ac1a6a4a1715a0c9fd8a2b12b1f0d46d1ed58cf9e328a47484ec8812c83528e1e1992c8b08d30c584c0f99606d8022d502bb064d0b8a51d0da09d49496eeae48c05754961f55e1cd453210181a8edc2fe37c6f419ed32fbaa6ae20332ba11f50300a08400000c14000100044008000000044114a30a305dda4f8c43f446f3d81ba1a6872a95b552c12b5008c4f4cac7310c76c39852e1ad366b9052092ad4d03d8201a72cfd12310a437601c51046380b00000f08040000000200803240004444000024106b2500b3935e5f9b865a1e0188404ccea8d0c228e154081e060a352b0c49332115e4002d47667128f06e8ebc5ec43bce53022677370b7881b201574000082a90a31aa02000189884012a3536819240ea18a4212802005c961033020702a20002802958a2996284d9fb2048fc42ab740ace5ab581ec74124a33485338440680b686a4c5ad0cb200f8df),(552,[],159,0x1c0b08c5b5e43708c97d01248f74b321fbbcd2bd02cc44b0e1ea26000d110374200201032192d244f046749a102b8210a5c18804a623c0a11c9a0a31c1b7a0c32937f890e1d316cb3d45944585905f661d2c6bb5b4ff7ba493307c4067b7d2644e5b07b28124810014ac2002080002090030400000032288f114d4674207954248e6b8e8ca1701bc5a993a247020e15f08470e7195bb13825c1e38b4bd4310e0305a3058300e95806875c9e4a073a854d8891830034a87030fc084cc011448148a102816006583472ef3b16181aabcb28ff099ce137fc578a372a982f48dfb869ccb83d4d050dc5ad0360210b271538b3d82298e12f5f4ab605dc7668198398cda392929a1e189a206d1620c00c43212b347ac646690390b08273403a121343219208497a262d180d0017a4e4830a55f9e3180008d4f914ba21584a62b881b13250703ed061c1014fa3d842fa60a5dc347970400c021d1020000010100308033100104028000421e339815c1647499056e9c60900cdc64d090c14facd328ba45616db0f2951d94010cca025154a4cae948e0066b01d90557702370040a3685a388350200d86024468056ec3804400682021100910514aa7a462097323d50020a822c122ac14dfcc5a5c9e1e01e2544206804080ae824c486f2984d99c2aa206c03f4b6313bd5644a9a9b0dd29bae82eaaf800c2024540981040c4404a404ed0027000ba8945c22070052ace03603424016c2053801a248a082312b443305e7c2ad59b90bf4d16e15af9291304bd4b2f915e4304198594ae01f892642c3aef7202),(548,[],149,0xc361b67437dddde0e050cc1534d521433be5b121695841c0498722b850663dcc0560e00481d2f40528c0813206421d74080103c0e015596121ef0b53874b2517bfe24c8626f946c7fe08f4b93f1008613bda5d7ab800658ba023ab3bfa08042080888843940085500924024320620c8103c4493820348242b9455eb0954d82008210d9a4d143d9094a122b9c0b64168e2707a560865061ed11869243000133070242b06683a823c03cb010138368c10b86468741204088c0824105609eee6901b4c6effa73a47066ddd83ed830ac72013240c111b18f7820ba12076538b9395be0247cedbc1572d42066b7552e609e82172194ea3d01781dae0a54cd5f84236eaaa03aa0ec9cf3ec7efca81d4a02716447441c3650e221d8a29c29ebd521af36ab7b3e9689b95ec7a8a0e4456db7cc6c2c9a344003456d77f04aab8c4880801000000804c4420050090488000024009b43a823343818d949ed702d17d23412801dc0c44522130f5408088a296068221502829084ce42d49a7cf34f865551420d24906fc10e921204a120216400380621484900010044023000225a4218f08de21d0855a902f2f738522439a2460534320259b08e252044356234201f23640017a3d545a87e4424ceb555626002dc0d9d1ed80046149240a2100480403414286042a6020088894441082282440b6d181f460000c04344797a0999c282fc25925c9408024a1512b83439beb7f130c3a8b81eb8d161bf8322605a0dc650),(536,[],137,0x161482dad4e58b948ca0823eeca915ae91e9462400c508028942720768980688870e300c4d328c6af62906c0e401327489b440c11188456fc03dd60acd53b584352c85006de15b47425ae863fe0a3e9e24ff9d28cfba04800080810143500010400340008200001da03b8bad575a5754e59eac07d580589a960abb83d903800910282b932f7a9f19fca4f8ba242f3042610709604a400400000c15010020c0269acf7c610cc093907158a052623b5933b21240937f5674fb2355f7da1751c24c1b43d0400706286d8f5880679a415443f4dac64072c8fc9563f107170234302cc74c09820e0ccdbed0ea91753c40fde565478d30b540664886145c4c45d6766a0aa59e2d1521260be481ad5c41026d29000be84b9eaf034130ec7356af54233e505df71009484000680e43c800040220c0000003021040492e03c01a118328888280f6965a312928664964884108d2942f44088291b31456562786207e3002dff55d2b678bfc8e092800111102a8322c4801404400082810066aac45614e22c6c95a7c56546a932b15ac0068aaba12144174495e028ae91d84c32c4c4a744d0733f369b76fa00f7b8e64a97fb780187840000c20072004a11028003230043de042ced9086e00014508344987062167696c94132f384f53d8c1a5c4106350ce474c6135b70eda12150292290d0b94e1388d),(532,[],137,0x118d0eef34393b11b7498ba6ab249e80b44912c86198904661183492e9219c105a10f1540187101248c540403201473067123403f11c4b8cc68a102a5cdc3cc5fa8104dd7bdf9fd7c77161a7e327a6d7f428a0d993fd430040200000da09a5c80481b0606104455e46d906557a9081041849ae20cb4d20190108a1119b49402916804848936463024c83044415008a1233442a8a206352098114046d85b1651054c6088aba608e428b1135ddb48ebc8bc056df764dc3e674fce24cebd92c161b8088966ec5b41f065365f2420a284ce342de13885e4c757e9055953827f3b29cc86a968993348d0440041e17c08e3620f05917c9835532926300ef3e09506b0c400a7bf80d2b2990cc3406898b4691b24978d1b1da0431884c179a69f3fbb1469d047be00403480051100100000000060010049005b03e48f247719a5d48a646bc3340a1a49264630ca108bade88a0d15b567999aad9be5418965a8118b0d5b618a8151a49db60c5120e41e808483008114381c001382400006438d8024b4004d8114e260d5f020d8f474b286201ec09d0cc330b0d87a121a45d80206b6b7d72e1ee93dbd0c8650b60fbfda232046d10812830454440450c1202283004e6e44850994a4414481d4c0190028266e10244d8ebd227e7e630989bbb4c409c93c536a300475ba418080530b26e5c4b1967ea27),(524,[],131,0x54a6d6327db9d534658e88d1d56ba0200440ccc7928801014209e00101200a3c5151c22208846394519482298bcb940810cf74cb8293c604793685f4983feac5b05997c3ac74dc5d187d58b6e8a8232ac16e530019000004c60812178800000280a4118e404d7c26201041a904508e202c607ab3af99d78a80a15e0220c70159c5d8401c6703900448040b355923208528a1d4d461050408765e7018508983c44a4204015c8e990c6d08a2945e12e4567c14f79a8e32950735059cf68642c48084aa1cb525bac5cdb57878a8055a1288141849224ccea361c318b0c02176c947f81d27d01a0a455abc88d1bdbacade08a6b79153e2067666a37fab07419e9ab1689e09363c1db26ce87f4e45ba2903d34e929f084686f011000082010200412000c8280000080174d981661944376059c5247042053c7e1430ab5db7d1b544eb474c145908921b1ff12c452a1e1c21cc2d7110c3cbc1c0ea10000034074004802d20222c3111000019d0e2910b052c44000269087841c1c9a639d9012d402b80374104770011901bbc2d38adfde0a6d5af0cc60e6d92760c5b814204210251a000000c820481002805300409611ba50a5a11022e04074798b341c9aa3cc2949bce22f6c24904cac19f403350bdca39952bcbe63e8a27e0fca89050),(518,[],120,0x284522cd579a7f0d65b7a0add1c56b2c6600851399112c6520c0988789c410803808cc420ac098ca1c47784639b8f0013d0985750aa90be6e52f6f41918a83b8ea5be54628b9ed75ae3531b095020040382250108028200042040540b57a18c7082e8765134a39a5034a6238c41b0008ab484591d43e8cb21009042032c0c29350840c85350a25a7a63b8ac12219042152e212cab0907d2b4c59458b2677f06f55a9c74ef1107ac180d58209780024925802910424588c26647362137f805850ac5b4f67a07944abac3a6f3648c405b5a0c256112180079dbc805904db62c644281f6761647d2407a7ad313abe5f2044fcaf543efc209f03f852a9799d002026a044404000040850000040400100901dbab51fa1e040ab5ef394227a83c040b881b08138548bac33a73fec8d1001201ca051b186866c02082f9c930000000005044881ec50430800848072d190a080811504132b1ce1174856ed17619cf251130011070465c31274f6f73f5b13dca50893d685f943debb005c44182aa202090400008088e0803b81a8e01540504082c81f0b4104469b36eae5d5dd9e4e0eb6037244dbee4c081882447605f43ab5e106760b6a),(304,[],79,0x112cc5eb6dce6a8b04ab4e06004990800630a820427352604619c0940693cc229e5bae975bae424d80c1fdb2012c7b9d43000000208202210100020f777a082b4a014c63e08d30180511036aa2799214633022a48086009c4392288c3a2292e254042022dfe78e4cef5a5aa41c29041a9903628361572280d1040b91aa303574ac9d55c4a052e2251a377caa26d7121d077dfae9201cae10730179c26817a62324af585b1a61beb103000604018002042000b8989285e49838261fd142ed46e6c051c18e0f3143f3c2d511ca430c02c0221421485108100009021156bd6154c4c2110d6645a878c0b29e8ab3c0c177fb20c6db04f9bdf5020090240870021d08051228d0004d19834120938321007825220460a334ecbc214b3d2770132f4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b58 : ∀ P ∈ p58.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p58 (by decide +kernel)

def p59 : List Part := kids [4480,4192,2368,2192,1160] [(296,[],75,0x1bc730769913b735a8b90002148804c3cbe014c102344cf1438201195e1e1b7c1b53e312a37012197a8f2d3c98100b2c28832004002c02992a788782b16f725188804900d111a8740135826a08b045aa4231ca2b1234c9d308a228802889841f21b6173d1744df88a641a921a92187c017b5076c8673cec4e1814120534b415b4881ac5274f94a7420032c2c6bdf150079d157aab6bd7387327322dcd996b4a401c005020000c000006c05e5021055a2f5252e48e5cb4009a05123bccf14244280f8880b5f0018829040825608006e5849259125950cd9b1e18165a0ed7422835464421f2d726fd9ff0a64482206101602020110700882343d082201c41d2fb0e8d41b0e8ac301c8454cd72846a8216c),(292,[],71,0x2db6390bef7890aad5f297040089504030000a819106cd5675866149ffc2d81626d74ea83b111617c7ebf7c8063880101602000500130c358811996c753ec4000288a02165012818030145181611d600c1a060404292c8539ead4a00b56c1f3fd6f85028a7c885165a40ae218ea62e752bd79a433b2bb3d440201268579ecaa7a2a84b0fb1c01fa7af525d6358744a3347b8d5fbefe123000010040000000015155a8ca1bc7dd20d44038d2cedd7da87e18689693ddb3ffc173906410444a040a34400013c6606052031658784c3802c549412022dda3db4ed1fa93fc26b1a3072000080202208089f0ae4ee1ba7b3e74dc4b307042d19613b085a3f0b971f80d7a),(280,[],59,0x6906e00da38465a4890b8b31efc0e9201c8a10400060d1b9dfe2dd1eada179478efe7f4da44100148408002837df2c296854788a31910541890812814200881881140c91946efc66dc02c22fc4984a74247c15f6094334f492ac0e3a02244d930e362c05fa2064d44517916c0797fc302057e9a3d02a0254019fbf9673400a2030081000436aa1b1324d3ea27f934924c238ac19d249a69975f6100002ac00140621c151aa61f4563bd2034407e404443abe3b12c0fbe434088302420302405a658520ab0b9015534323802474c4ecbb22df9f26d4a),(276,[],62,0x1224f8ad0a8e22f6422620020b0c20a6132131e3d2c7712f44901f5703669c3a8b692bbc943b8d0194821480150003902992a9772312192010c2363aa442d2123511801800e422802131ca1d104239cd10d41e8fced00b31b83050aad2352a84102a160901a65d2a596a4308d55cc505fc3cab42b8bcec4ee3664c95a903fb8adb5301154090008090440000a532c98480087840347b45667bba4feaca80cb1a864473000d000d2501010317893d0b429bf029b3272628886984349dae695d2ec88d788c08b808c27106010b081cc8203281109194032b6450707c6107ea184c84),(268,[],56,0x65361264c97f0c25601014a72207d80dc0c0105408077e9368446963b45f68fa2c92218040010408640456b876d2e5017a1c0698a1b108ba02341012030321e50043a174141e71abc1e5081f4a6991836e5c8806634f751083952b920aa443bf4a95c57e62add088d261b8c0b3313be3d65e82998304ea12800004d41002e861811b09ac2cac3caf5b01e4340c46d81108c581c1822008400000164cd953b587c838218ef6885bafe55e8931e3688d500d009c00821e8e525a427621c1ee2078e062dbca90c02736d63954),(262,[],51,0x373c21e2c012b24c0082121665a46624a014031f627c4e0804e5eba943f5bbeec08901b00a4067e00381f43310304941274410101c801c5898216865fc344812298e68f2504662b45ca9110e0322644986c657b6b4b9ca1b178b126dbf41075b813023c2fe0ef44a0d4b5b510a8000002800002973140a86aa503e913454de6038ee96a8059e4811814800881478c306e6042acf814019b85158933d36cc5a1028589aa7406828848c080060779cc5b725ee9f89f563a942c6),(196,[],15,0x1392508c544137c5a542484820640845152544502102021cdad53adca5a3083b20122a8946864b031481925008afe920150f07d3022d1),(164,[],16,0x63ff932a0851a58958d59d04029302a94100a42b16711434c839a580e13615cd161434008ac90a5c492c0d0830e1f227bb290240a13e6f1ac8f0),(134,[],15,0x71a40464b616ed4faaf0025e481d14ec8006839850358d7f200010301647544e40052774860125102245980860941f0c10834ee6ffbf3),(88,[],3,0x2638147043d0481215c331),(84,[],5,0x42c9601329820a0cc6e7c135044446622743),(76,[],2,0x18548126d06260b),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,1072] [(1036,[0xcb9a876543210,0xbac9210876534],158,0x2dfdedf8452f90876dc1758bd76f1d2fd6cd6515081818005a8d249aa04140093841a12c8b2a21078810863e85ca2d9172b0289a1810310012061b0a37d1c11bafcf9339558652304cfb22398f02c096ea13145c252b6b7716f647f458e3b784b228721c9910a8040011601424480100018021088000148c99214c0cbf100a0540119ab280ed08087266a02028615b1964c14a9133774acf60650e2215801084144024cb7c013000800400011008004ebf401062a8572cd204280cc9fd67fa12ae4d34c1026bd7a1c237c58171f15b7ec74bf9babf72e7ab0cfc4842e4fd80800909f95782942a33225e261a608ca6dce548412ccbf8954908b1e2110a9a6794799a2a509a8b2a592171aa88cebc182ac29cfb0347c28b943ed3e6682d320c85e5ed4067edf6915077effe2b2d5263f98028e68e5bf0bb31aceda1379c57b5f40c061ee6d48a86c529fe6d5a533b85f84020800000400d8020800400001000000280b020d261ddb550cc49b908ad29b9932af4a5c4a11c192107635f8287212503690c2b4a76955e55a018a5a3d7a43867009fb69888e7b16bdd03a61092b50e9108100110101240100202812a8000b030420281880a0503a888b2fe918480185137c53108806814202e608816b4d3aa4e42d3200363c44c20cf8a4c8171e81e7b073cc4c0192f9d28191c199687c23911495eaa8844405a8e257e08107c150040006702084800005ec83a95474203c19c0d884ea043087964dc663420b996ca91d140c6532b1a2dec5edca961ac536cc47fe5d172aa7dcc31383de0ce),(552,[],151,0x6b31914b01adcf558696e57f28708842553553048f100204a083c048130da809f01a5d402a1b502012a3762ab0102181608d0c0201016e888a7cbc2613ca3ffb2ab1a7dedf7f85a59cfe6e039a51443988a650ace989178f6e5e573a90a9b4021610015b806000040d00402c400001006200428152284882259b9160af0d83356338523a8d30a49850803066a08d832efb080a08a34011ac190c53014005810314094011016840225600854120196545c0f17951213108c12a773300223696113d12b37122b26a63043c2fb0b7d1ca4c2885b154f90545aa133c416750d2a464334d6ba76844006e412f09906fe269c10920a2fb5013f18367613168c1f1650c59420419dc741b8a087908818ac26c48dd5ae1e12d2bbd61a13c1fde9eedd79ba8d77b385d4d4314ad26e37362b468926850769b4b28248a615d55b4b3e83fad490000000010000080000404088000e000300200da769e7b97abf643930007802310346c9ce174f13c31d78ee35c2a836d0fc58420619d0f36b3bb2007034af9b298bd1507a91be0fe4a77a6310100124100020101002e51b84810000020402890d642616bc810e5ca82180369ca1a210352882bb080e3c1d0c1806600200c088a352d7229141f983c8f8a91d8edd5c23cab9ca826486a3ec8b546020610841405c0990000800628070a00601450a313462282044ac587b28e620910a820c09b8d7d71c7128a0f984506b29df2e69b6940a4c92284956a87b570be1031634b5a29c424d),(524,[],117,0x19e98edd1eca7f4bf25b94797d3871c82834038281a58e02a24c1c691538240a0c2048c28303aa2d88103310164b83d7a24d8e3011c6b1fc1576b156657c02ce08034bddb41442c1e617a8c08901884284861021780080a142899a16c0accb5a081c3009a9404610c70401800b461a42d181c658c0a042078160240c0008c200511090620d2fc2707cc0055ba04cb0226168820d4a0d196958da30ccd2e1fd7778112332ca620050bd242135a40adbd212d4051656de8a00e8b7a820a308cb0a4cc80d04c3b75e0c623c97a70390a1bc8366157dd991026b9ce5bfb956da46406df8c456a90788c81472345508b2ea33d4eef71361b4e0bbd108004220000c200000000000000006805962e4a40aea7e1871b751739fcc9124334724653b5b0ab37d854e1b63ec7a1d1582211bbc3334199f9cd8042820001204a80020820088244819c2a6820c40c830ae81600ab284110244d42ae01ad41ea4823e1d14adaf08d8678baa2ed0b0d486d9134f2e2401c0a0084a021a080820060001449ce1022e0085c90d0e16028f38d014ef568610a0b5353ac961a0214e37925c00c3b4e194c5ea27e985f7985),(296,[],83,0x525c004e2a8b7f0af60f63370435e81801008e04e099117802d4365d840c609d7fe66e0c2e177cda20ca4d5dc7616d49d3e899ce640860c10221284820108028e2a7c6311a32d8e02c27882ca07321501e630c6850a90c1818888550100040e0c854bcc6a204b41676217312c0652ab944ac0d45ce34c39981be436b1e288e482db4026996c9d650ce82d66808fb4090432cd7f8afc5bae39ea5d09435ad9bf463b035608f9fe2fb9ade09baec50e1d73440240000080000504000017a65b7969ac9e065ea0a850296a211cd168cd411d9002ab29810929197498200d00011090020508942ba21e791988eca0102810110150a02822a1215983121c3af6a20a43b083d85014241060026d408c0051683941120b9010c613704887d8042044df50127b05b8c1147555c84be5cbc)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b59 : ∀ P ∈ p59.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p59 (by decide +kernel)

def p60 : List Part := kids [4480,4192,2368,2192,1072] [(268,[],53,0x7e14b7e0437c0a5118099924a5a1372ea3121ab97d5aeaf6dac9ebccfebcc34f220000040206400da0b8812805b12187accf684540898086990059fa13434b11cd26f803e4aa6ae2940cb205c6dda05b5c03012d6194b5d960ea54c453d40568ba89c34b6a16c960331e89ff3137a093080000040000013fb3cac16bdd9983aa903818888af5334051d4900c0284130700288102554202089ce818e93a2c41894f710a1582886005c94a80033c6251340950a14548920995746baab80798047),(200,[],22,0x1dbc588073c10e30e6fca238f8fa849050a1982280124e10804714ba612a64b3e1ba9802011bb7eddeb0d1f023d44d0000819985b386a5780a9f64404262e66190e0c9571744a8a660010f4a21c007da),(168,[],13,0x113556e4008b649fb2286e0740a40413d36b9c8ab520d87eaaca3e5b4511d6028a60840452cade2cde80213435e8969),(140,[0xbca9867453210],6,0x391482f98d8438126d8e262b1909810495049a231564),o 44,o 14] ++ (
  kids [4480,4192,2368,2192,1064] [(1044,[0xcb9a876543210,0xbac9210867534],166,0x100722e72a5e64aa83c16267949ba6a23b05c495bd82006960093a98e80aad676201d9a90ed3169e344967845a58c804044a5008401280105840b1a40524c56748096e8105f45e303948460c5a93c5400a72532dd0958a82c113ee0d0620eb5c4a81df7604c35c360000202922240bc0cc000000d20040080412a11a17c664184b516980040ccc175c3172775b87857b14a07430ed65192a01d13f12daf0484b844e2400ee429bf4542cf082dc061702d41811902b2367a881046880082d48206089e481d0228708191262001551e8524493ee541207036a294f44abdf7ff2d6b884106995041a859861b09216a18840ac44530f2ed0c932da0d47d15884d99d7387f0f4510a472516d1a9f20c61860077baf900fa1815231017a983a22081e1211c7a7eb88332f206554530404a72c8f064a48155552fc056a68afd5e279a3755ecdc9813b3bdf3408c6d8e77ffd7291d2c421cbd362587a34b12c07fdeb17dcb004c00281418002000948600001001004000120401aacc2c172a9e0e50e529e15f0b9de9c6dd8b074a830b398c088a134822a0a51410c4908020e13604bb0904f660e831b0137a00cc361bba7522817a736e9411009020c0208308000140a0192000022040188012084493549f1c51da7012204b8a75485216b804e8bce540f5a1506603471040b00048e184854a401196d0436065f52d8680404d43cd6485d72e50db3fa3876102008200440c005ba2b208201045c080040034046ae264c1ea8245d01101261a76948080df047301679382f990104062b177ce540505d8818336c7144087b37f53637686219a05c3100d5001071720feb61f),(1030,[0xcb9a876543210],146,0x21635540fbaf5f5083cf8d35b95aabefd6c1b6130880841084140e00a0a703bd14503b3884192012ca60d8722c3d841638003823d0004aa0e5841231444e41585450f2722da02e403fb0a92bf1102e30b0c7ce647b38aafbe14976b003200090045108800d40620302a012420320573336d0ac881d4b0485e2141506806d063269011b642282a8034220408fc4810c41950d80e082102200035a8527503a0028429498202287d42b67634e28548020411051aa0891a1715f65a241c4337f1e81cebc560c2b6f4773a0a5b19848a5108556d58703917207e423433916a5130fdd38648d43a22c21e07844ad6c18010093253d3a612407016ed5e0ce4720634d68389d4045d734c0b3d45f0da534345943cbdc932bba4b9bd04bea4ba9f4cb7eda522d8308d58cf4b72e35f4694c597956a21980715c3500001000000808200400000802000000081011287a2241a0752422bd8890fc7f1932210b6086acee2d011f1517bea09b681daf64096c4aa45498436a574961c822044753c4505c1a9f918122000004c0000001060100001961841020190468f31c04ca980d20023030a801042885e0e41354f5212e77af6c800c9c5e68453c18bef0ce641de77bd735a535de419dc223d849d1089401004a1182c0c20581cb008408c340401088518820310a0b8952828033de00842ac58f5a3804142e9e534f51c7309e778dfd871338c9b4a23cf5e9cd8476ac3ac971678088448),(548,[0xcb9a876542310],128,0x25e9283fdfc60e422eda6d20c560516618222d2453784e414243220010007cc7e74580898080a03689b0cd2e2aea00289e35699d7ec4b2bb7bec88b6f6ff08e9091b70310c0cd4bc95ccb79a219ddf2c2240000048820024c088024240c20504d5a16bc4212893c0132385081600dacb15360231b305944b02052c2db51cc063a8c1b3a4822a8530681110822412b8c1511e4841514128c3970c4364c989400e0cc5e8113a3af9fb54d6ebce6ab5506f09883d139295d4481c8a27219c7d5ceb353397e22c3ead5a9ac598b566a46218c420eaa5bc686b21855a06d49b50a456a0a19afbbdca45824c0e280c8f644aa8614c3efabd467cb2ea7fff938fe2edb4c3d38418c60c332914100a4413c7ccd218800028000100020001400080702400c6307402aa961c14514c95c33c0d0add2411cdc7774840f8aa0083c95207915ae527cd0750506d8c4f16884f448d905a0006c850400033812641140004002033ca481207288e48368920034b811f1a401320252682008c3459280bae69548e8856653ec8858503252c410d48345d848a681794014f418a38088c318940404110040800ac90923002a5508c04b72f1289652aae1d603000450950120a272b2a989a740190b2fdaa11b73c6fb4ef8e4e8c),(536,[0xbc9a867453120],119,0x4fed8d3ab2cad20e91acfc9437f8ef3081502940122400281b4fa82079199ce100254ed1a119a0c040a6210580c15bb747183eed581e06124131ead809403b728e7b9f98619fb88eede760979902008084a060a8000a81c2400010c0ea5e66a425080c600224311135019062ac7c0c302d5834c5a86448cc66596122e00c10a1048ba200414445030928980d2548003608a109757288d26e73472a67c9660c3fcef9c11d2ba21805045272a927566824802829b090c270bda8644aa09d2b42a6523e9e053c1542a70349aac1ed52f80509d209952e06c038a0d10d69f95e54edbef3afa4ad9545033a6834057bbc380358ef7e75b6c226b9c75b8f6b50000400000008008090004201800000e351b5e879837c8c58bd4a6c3cda2209600149b04d1040968a2400c070a00bd2e697753a83806d28e04097ba6f000005044810b02000084120000100a36811b442801c8ac98164a87a05c35ee3c04441b0074ba64cc10da899f166e93ab9e766c94e8abe2b4638bb28c001040025504c02420140661411ac0f71b44da50a242a48c47f0114954e2344540b962577f9a78423ac9704b2d550cb80906815899a811446dfd),(532,[0xbc9a867451320],115,0x3c40d8758895094f7f4b2fed75bd6168630a8801c440126b48a887ad085061902633c1450d32960a06085ccec78a283ab7760e3e651a09394f2cb49a33c2eef6ea121ae54fa891861104000494c82c90291c0000042010cb612e444468246ad03565c560480a20a36988434401490f83fb0f53cd86284fb5162010022013366012d04d1006091032ccf6887c1013c8a01239903d6fb007fa2e05b5e7dbe65e549041cffe085b1a8046af82171f57bb816b402a98f10371a45a68ae132812c81134b61146f922204182a92f10f9f00e8342261d7810ad4324afa0d0b7632ca62c5067551490945a71c3e0c71c202888cc6805c6153420000600000a5000000000c00080494cef1e8088059e012ddbc2ab692f7cc845119780b592f7c364a8342c4d282c8ea77a54bd7683db1ef1a13419202147db004445a040940101212083d883048081340a868431cb1b2a18060280809ca82100c0a420fa375b79b5b464c38cbcdf453b51f09908006800185ae310122185018c204238b0f018c420940d03c11b86522206eccf958b0b1c77f9908b5c6e68578cc75045428611c283993f719b),(524,[],116,0xe7b652b2d5798f11e5b62e3bdcb4fa1e545585210503344010611e2d04421a320201ef20ccb00cc06414262bd2cd83ef3aad1028c7463412c2d5f2ae9ec1b9b4c14117c5100d33311604d004486306001030404012000098b2261a1083042cc441c902487a304025e82004019027ca11b525118ca01004a8905418b88150b92540ec5558951002eaba7074c0904d886010edad6c3409915272b54198a2bddf7109503162fc3afeb74f554407e32afce00e6272f9440606032a079c8b5694485694c183ac07a12366ee0ac0ea5a486e247682d32ecdf8398567ae69380cc531688b9a8d09995b678986122de80bd831aa8c394c68336570621a01019050000301480002000269d456480202b9998c2b5792968b1101e1f2c22784e0cc200530c121a0d1900785c40848604e036f43de9858040908440608280402000800020806866d028a0038792f12b23f54d42598d264187962d458e48d5367e92024b62fb2af1d23ce4717d7bcce5a85d00180016c0004cdac128884800b02028340c01a52902102070792270240c00db6e0611e4c7fa224f7131ab9b252e3987e8f1b002f0ad099794),(518,[],110,0x30c29ea4ab08dbe88ec131833c6d2d904208346c0c418ec8c3601867493e870a2804c031c00410151c2d004e28650a5410e97e6dced52ba9e2f5b5e1ba7d626d2e244b993c205480220051502044a85420a9122eac9c5370221a06a8442e40528830a305128002cc0815209da4407e203c1822860418c874e0b844830673079434850804d8004c0e64f266c7f063bca220059fe31fd32cf4897457e0122428006a18b272a3908034bf65808f77ce53c56332073234b981d241c663e5d25a8bc4c28a5ad664a4ca4ea93c5a6375450e2137122bf261094ca9acaa5c788304f109c4ccc9b7d859f501e1bf0224004000020040820000205003a44d3071578544ade5c39512264ecc18114a5a4bab2306db00bace3f22d20bfbb930260306e6f0c14d60c002090080440220009102000a1c4dc508a8922ad43bc00145d50872afca0f90420d51f4524e88720c375f9bc6724d884ab94f3dd89600601100e6104f4060001041acc6a4128100671e423a00c28461002d3e7fde1d0ef8a9ff19f57587746b27eb1a4b499d37c20279e4644a)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b60 : ∀ P ∈ p60.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p60 (by decide +kernel)

def p61 : List Part := kids [4480,4192,2368,2192,1064] [(304,[],83,0x7e97bafe329a38d71facf0780dde054eb9353aec11405a040f4008990820746b93b3808bc59e75b6d88111b4fbd9fcd619d2d7f00400d04000807cc0401800046171d9429060846ceba674845d449c0c1c481618410100b684202041828cb1ce9461251ac3e7cca7450d07c0e91591329cd6427de643a01dfddfcb012eabc26996e210fccf1183ee02a21c351440c206260aee1437708b4a5e0332b6d12529e1c5b6e34a2271a3a497db625572ca01975489010000c020110800016cdc51c68528ac4876324d9b420210983490559d15294d31600448240a326a8080b00a0080000030c00b66496414a9d01d500204a5e40805d106fd4230ae194ad0856cc5c95ca015bf1ce059016c0a070005661c20500a10022a06114010c8b30d63905905d7552de681c547885c3b36101e),(292,[],85,0x108b279ba42d1728139e9292920414f00312c25400882369995004a029ad46d98aebee5dcdd8f9c4222a22d710e5ec372ea7aa7fecf102012918000b00091010338ff6950d75a4bfb0514891018039b7812d1189732301287059f401164c220e63d43c5c3004830888698a06420e6342b0f293e5d5402bac37643d6b0a679b68b32f14daea570b4e5b85141412882e286030800326e3fba834fdf87870153f47ad84c81ce1bfa28d4a3c4ca5b1a4d4563f906602bf0012011125810000881002410d8324023098c8a353d4e32d38909c91984050eaafd289cc34c0c594af5af4080000a10c404400060403a199c2701941d48c8996cc2a70c600a5a8fa4a20656f188389dac6d66a1e8fa59828020016210228108a502e018dcd0a76ae8e4aacb3be090e4c9996156544aa0aa0d7c70b254316d4f),(280,[],61,0xca6e1726e277c8e13884b810e44b0b4002822c08910021e9ce630843a7f9c5cd5213852373eb11003152c0204104601031603264f7a083338042860428a0180586c0000502790c1281c02f12faefefce9659970a6fc06647c55aa1ac90ee89510b4fea2d33eac0282813b5e69919183777b0f1df1a88d3e8dc4714361b5ea149395040009000000480649eb950ab9088540b2311180e0e466c1f8a5788718414c09e001d100222817a0a1b011306e04c8851081b58060127b98f241cabc5d0210a000890001802d7a1661048613c921a84054fc02a75e5c199631a9b84),(276,[],57,0x139557a303fb8f10e16685c011803506002916472b209085efcbe0f6ee3a39d5ac0d2d490c90284214688059a5a150248b859819d02c388118a37309519d01818804135311120c04e097caea40a866b004d04c362a4013a8a371821e05b370a5a1ccf53983da4e39acab98f4f735d032b1e6d8f374fb547a0ef04080000020120c5337e417252639c2c6f60f147b3d70acba35db6c18028400089011123c98d0c2822456131e7a9d8180294d06e5cb536deb40432021e008820e9e2007099a1cd8338a0a02aaca133131a2c2d8385c),(268,[],53,0x1673bea2537e93512040043d2a61208ce95814249042ef7455539a854511fec5ece8400190408801110e1348292b95000d1209c92a0a8265088488ec2024063bd1100c66cfb9ad1b350f26584f214e235407099051044435cc1a71fb3d5a36e8ef568ae447acd8c99169df9eef91ab6c5f09402180023001a480300f2025892b018ee172774d798c14d20b6400040008050001f948409b80c23be0de14849e332448673f515802405851002820488008369608cf8408d965034422ca81318584f),(262,[],45,0x145b40ee13ab4201888808616ae121b49cf17b034e28016c468822ab4a15200007100940e83bc05030101e7e396701070d21b1826247147046b04af20ccf5762500388870c487f9b00079423161796822a0bdad89b881c8d50181c154ef4d485000080080045cd91103ae03417090408089f70a32c1d002a4300080046292019809d2442117c61c2605fdfa37920140b00411a550b006884022e39db26d1159d9975680),(200,[],23,0xf17437506660002230d033ff2a6d0001017fa9eb0682590005c422f034126fc600c3e3511b65fcc139f22d5673d62986d4004000755506b89b9894a686150092d03c478a18003a28082044221d05f5b5362ac5),(196,[],22,0x8b396a5899c218083681a5a8c4500914375b03886cb8c420046b71ec123438ca7d1ed3e0b66822d8ab1300b444200104002362e067baa230fb650a0801049d845446e75830005439848dc71b0445094),(164,[],17,0x1dbe7840004c655f44060400a02000d881c3a0642d403cccc47f9461d3ea6cb3ee7ac7cc5801117c304098b5cd50c0141701cf0e2431100822d361608810),(140,[],9,0x1936d095f81f50160a40d081bcc85bcef7345a000aa301c6352450b9bb400c6243),(134,[],7,0x1661219480b5c0ac9681c41dc0a5f00b2748821894323217c4),o 88,(84,[],2,0x6b026b532084c9),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,1036] [(1027,[0xcb9a876543210],109,0x1ad600616c9ed2fb7de9e7a6623f44cb40b18201c002c928dc1031c49005ba4281704668b690001c305e4d8013785d9e8c03d055e89065c52054d09b118c5258f23f63b130a0240409188506000821448122a87e5e97a739d08b76289501226101d06a049984306edca1264d245200028d441e4228020046380b786f3d4210c50d6a97a50dc423a0002616d6933575665197e550a8260c5cb61470aaeb0e62103e0302241e3ace5e62e84626b84c0ec34a80aa4b0e045d4192ef1094b7ecebb4346b1871c4ab41c0356ddc86bfca208b39d35b64cedb1d832e6c1782a22aab94ac4c27be878c5c0110800000000400300880000000241bbad975e9d0f821b81e08f9fcb8cda97f747a28d0304abec09cf39cfd45a136d55b0526db0bcf92a0a0200680841022090010006402da344a022a1b0228a3f6678419a8c542861dc6fa917d16116940735085ea57b9e7df321f8ea72f394b0024010c49202008004003020400de9c00808276a69944ba4504d9209038bcae6588df487943b402eb351b03d62ca419450a7942e3fba),(522,[0xcb9a876543021],110,0x3c792c56d5b2910d0bf6cfd20e448048793361842ab6284404093551b2501a12298601251ae6aa820aba2011b1fcd84058e3ebe9d43504c43cfc9fe5e1f0d94a00c0f1f69b0300000104a300002e221048200641b1623b203164890165064655848df11723304e270015041a60d12525d22b410f46748d23208025944a20231003800421404370e740851093dbf3bf403f8d9a2639b44a2aba037512b84042538d10b494fccbc2480bab0ac611b18107981f3f506c8d2607f1da7a3e78510c32036985eff567eaeb9a0607494a408123e70cad2c854370e7f54d283135a719798df6056acc2ba0fd35180020000042000008405000000803c218dce0904ac5041cb3452dce8e8da951908699d231225a6bb1787253ae402f1b0bc5c1027063104f000c00015002803004000080c054bc4192a0804595146f5b3c60faa8f52f67caba82a41726972223aa07fc41007299d5b6a54390d6c2fd100600a808042000020908834c01bc402403ce8c0e38b750107001a4b093ef58312994d5e6515ac09aa9ed16d76d37c03aaf1800514d0b),(515,[],98,0x29f4eaf9bc79a4548e04600692001c1664a222070435000c034ec0a0621163163cc2ae48c11549da0c880de10174ed99c865ba0f632b053900d602621f0000000000b22440808008888879a71e4700264a4e55c5c411bc6e9a3f70993361913661332b294013120a9c614821008275040ed1301100272524b7804046bed3cad6b3e3b7adc4d0fdffd2b88bb5c93a4ba38c0a516049b12b8881207d011c6631b7a451174052ecdade413a392a27a49532eb07cf82cff3479c070c08f0a597425ca5751949c2589fbad41dafe713094ebf70000000800012000080780400ea70dec03f9837471880d279772f2ba60a948a20a29014b3931d2ff977a0352ef8da04e5500800002200000206198001019cbd79e609da23246115519d442377804acb994b980234a742fc727f85687da523b83ec2320002008004860640c0482a011e5d734f3298546149e56538fc665d4dc547ae1bb8a17155214304ccb58a3129e9e93cc5f),(304,[],68,0xa20d067a05aee3b2616212a42e10028ad44182c0911415c4529838ac625db5be9209733db2ec39c4cfeb8801240800504302680120347342928fc9668803c4fb0d242d120d0400083648100037013ba0749a1c2ae4fb04c15a8cfd81803163db13e322c67035ef4065de994ddc08ee979d0818f02b0e80bbff6460f22dcd2dfc7ca98906583584409b2fa2c3d2d95e41810c0840228020010064083955c5b5e96a2c820422186302b21ec02209415615f28840029803600c0e9068df1042011f3200111808408c0ea241698093e70766e4d256bea28460788280900814838000515632cf18130199283cf065546294e30530b3b2b8f1f),(296,[],72,0x6263cce0e7f3ade197e2008841024490748f10f61398c58b6f8110cc7fe342fd3be0cdaeeed918010d1f914d3000d8010049006401906605bc97b6499ac208c107e2f202cb00400b2a011c0100202fe90d55fea15e6b1e0000429b62d88a1376897da3c8eb66545a03c21032da86afa79da4b44bac2640c968238248988775cba7ac9687412f4b861219518082a8279b6af4ce3006b5cb85d200108440c0834000007dcf698424349d9e485101019236548eab96d58f719a2e64080d1f002120200008644288b45ad2d4b724101132c79e95567533893d64633bedcdfa285cce004c480933000000a00090a526c8ad0e820028d5386241ec255b22158961b53ea6259b8b15),(290,[0xbca9867453210],53,0xcd2e797da6b85b7f98c045843880003879015e393e362af21ae9311e6645c8a8450010000806e018694662a748c80471339c2043c983fa0026013160e02ffcc1645497fe3d519c3d74197105c133a0abe2915a183a9bd100822993261596309624333e4946cfc58850b3ebc396b81587f140220010502031e842210d62a80a343b9122f0a0433ac1c314806011004a110348602001a84081a03aab2910020c169a10a67808a4143e00470bc31a4006588500219080cd8818af145c4aaa02205b),(266,[],53,0x1b391fd216076c1181853040504b42c382658c24a8baf120e20be90597a948419bfb22000d104006222853815d3dcd017ad8194d941b3481b00182422410d011a32526ff00ea48e8f2d03d684140e0ea4e6cf80db0788b2cb1e7303e8ac0cf74f47905083905eb08eb4fda1efdae6a62f304004100000023dc4582f186e446c2ac04258a3150bd59ab842c900001000001107426255258d7100a071bf8b689c5d51134fde9b881a224504401124244d00c8f05086340ce58730bdca89007343ed),(259,[],38,0x30db0d65c56007203f243e6001006458351539ddea50bd8f380f001b000c824003900103a40044083fb130e34101203c3bb80c66c81f009650af85bb13944f6bf5ba600d2a19fbbd807da6cc3f1177f47580000000014922c64d41cced8e550858612bda020020200b969c0a3c5a5ffcf5e67b6b67ddd805940000b5802c92e92e15bd14f01a92727a0d),(200,[],22,0x216a840c980085066223831218200c0221cc96722984420206d2743551d8100575175a5c891a3358d0b73df4e943a0004004bebe77db9d030eb004a0202113c231eb899f00c32448210c35281303683),(194,[],19,0x4abc014425801139955bbc3310c018655618bbeb1242192184530c07e83662a9614dbf822098a467e00402ba36922ad72442609011c5da10953be69d201a105407b6c22536),(168,[],14,0x1f8d0250942f0b5d4f2023725c20ab2a0200b00249b6511fbec14da635ba20235e481030610104d0e307336f40401cf371e5bd),(162,[0xbca9867453210],6,0x931397102e8424465d1a2b770042b883200df409ae0),(138,[0xbca9867453210],3,0x32ae128df20de1040f00cf),(131,[0xbca9867453210],0,0x0),o 56,o 50,o 42,o 35,o 11] ++ (
  kids [4480,4192,2368,2192,304] [(268,[],46,0x33588fbc9d64464a84faa13e440440050b035bd8f855fa3fbd3b3ce7521000c40ac046025cc944f2e8788397438a91163484887281a409ac9e13b063fe5ed8ed20ba205059cc0b14e658696bb460fc7222ac3fb992194a72552e5b2e1c3c2d37c3940c022880000ace55598d6095265930642214644419f238002604d04051a163ac2802b7e01402c85046b58d1938f910000401860215472f0803904d1280ca19f785b92743d1)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b61 : ∀ P ∈ p61.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p61 (by decide +kernel)

def p62 : List Part := kids [4480,4192,2368,2192,304] [(200,[],25,0x1dc4433bc88dc2123012217a70213b0a0a8004ba9c2d214d1881ec568109c0855ee9e66159066319eba1e83678a9aee1c0c9dc56d40000a025f426ce8a07962160ab80800a011390931e891b13fd9300100c4e1412e004aa9fb50c),(168,[],15,0x1c660a9e2882e9539f9205499024084529440d058d2924e184539c14e7491c3000010708651fc9b2b418046403b191208182385927465),(140,[0xbca9867453210],6,0x97205c191a4c1c8146da2c59701631bc01084066f14),o 44,o 14] ++ (
  kids [4480,4192,2368,2192,296] [(276,[],48,0xb165038c60dec268a2ae8aa41c800941215b3d0840b59b2fe504ffd5a740c372a2a12c401889010a433b380845564222013150510428e004af8cc21023b0159e0f3a1ac611ac2525d406ebfdca93cc212610cbf6cfcb9ce9d4ac38ca4ff5d1870d5c723b9777004c06202290188221569103e083d05c882b5f32e99615460600000030c0a0aca841491d41e41d04cc109bf8e628caf130086002081081339f2d956b2d7e4d46504580051b2cc114),(262,[],45,0x18cef8f7ef18d80850c820301399289c5852458fe624d5f1cfb16eb3643044602038521c004c7a2c63e0a2d2c10444642c016c4994089ec01a39d5755e9001280a092d678c0e8c0810e994d0e99fa09332cd889ac0e7c49aa9af9c713ac73cb90000c001908cf6e1745170056e86c4920426062934d2e80a0c0010173fa31bba4d05e05cd090203143750e9c1e041a4d9810815a09910d135bb7f4ee5143f1c1304c355),(200,[],23,0x424012034545b954565d951d5349b0212a063428a40044b26c78180201e79dbdee3c3a650cd826af184589cdd76d2bdbd8000000de9ad1cab649ea69a470008716a8e63c14064fec010383e8280a99041be7e0a),(196,[],24,0x335a0660cc3103124ac6111b434ef68242505cad2321b589c045143ea0e22515b53b4fddc829179196c23dcca164d2f886e92f42423800b8021c88831c38438000081d0774242b44f942a00509816a9226609e869f0128),(164,[],18,0x2df2f70582280eaa944d21210803b81e082e1b90b918c3824a80205a1a8075e37f23dec920446002175958110e020022104128ee14c9d663101043826b868a28a50),(140,[],9,0xe69505091e75043c3044c006007ccdeacbeaf9003710d9801162b1ec51016101c),(134,[],5,0x81d2f04b20860e3a27060624381d5440042),o 88,(84,[],2,0x31c3c80df2c130b),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,268] [(259,[],39,0x7995f3d33486184c98b6908d22489ba19916eafb13a6bc6948050542cb2bd190300a1301eac041352044000d103333c049b87ffefdad4168504402012543f46a38d6327c22dbd21ef024fa4af2963e5c72cc50500028020357268efaa833355366d85dc63c860410180821b51c4d0715a4811b5b5f08cb9876e0a80380160a27e0f9904415413687e86f5ed187),(200,[],24,0x526f86c7583608a149d76d4e3667958206c069c10209d83c90109d0eca607843b058b1b85f0a4723a34747ecf0de94eaec70ac008840f7070c4b5434395087200300d1a4f2031436622dde04010069ea8b2212070bb15c),(194,[],20,0xc24c2440d41252c48e2a6c3208687578204004055f08220c309e63d01fc0a405150aa5976e7278ccd48d00005ad852c7832b397a4206019b05001083a69884620198d256c34682ca),(168,[],18,0x2024289a2c09246af15d5661008f1118c5513c240096fbd2ee51a3ca8b08f96caf141f4baa03d104863412ce8030a145528800482245011e6b204024e5a8ab86d83),(162,[0xbca9867453210],9,0x15b019012b506cc9a006046b128f3d204d453370a68514a1401642db641507cc31),(138,[0xbca9867453210],3,0x7a20c4a0b8db75208180aa),(131,[0xbca9867453210],0,0x0),o 56,o 50,o 42,o 35,o 11] ++ (
  kids [4480,4192,2368,2192,200] [(164,[],6,0xf802ee881d6c42b5044320ff100e43908d51b810545),(134,[0xbca9867453210],0,0x0),o 56,o 52,o 44,o 38,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,168] [(134,[],5,0xa6018222a2aa32200bf9806c4103236447f0),o 88,(84,[0xbca9867451320],0,0x0),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,140] [(131,[0xbca9867453210],0,0x0),o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,2192,56] [o 38,o 14,o 7] ++ (
  kids [4480,4192,2368,2192,44] [o 35,o 26,o 19,o 11])))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b62 : ∀ P ∈ p62.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p62 (by decide +kernel)

def b63D : Nat := 0xc91e4ec3185ca65ac7e6fb89c68983a54436530d9bb48ad1addc4bd35e7ba013850615e221a06401016402f6b86a210920010418c5252d125584028a8090620a0974b104200648974e44f08420c84e01648b289294690972800d92a21a03c8fa5f0d398ae29c3f7210c6e0834b9f100da4398e79ca27cc6f94f509c1ca8a234c5f94f5122c4f2337b3ec92d43540c76b549771b151e780d4d319a92c10bca17292248021101000608080441140a8818402010831902002808000087412014e0084cd8c42762362c9271d154019a3922928a621600501360d2a391184c28010c68002cc039ab82e401d9044590e858f92000c29121366f35104c338807a730c1110780132c904008a44a90002840000080202c120004204a0c1134310a01835a0040291640064cda8cca10472a525a86b4aaa0742221c24a590420c240123c50c233b425a0f9f4e7579e8aa212fc4314fe0c8923b0a0206bc60817c1381eb276a826882a3e7ef269909c4e5606d0a7230ac044b0e051cc8efd3d2cba92357e229ded58ee1b4194110781093dd2973d2b1d00d9b5c3fb3b5c8940ee8331601ce2a8030f64705e27b6b1781c695663e2300c4c30e5d60a005c93ec2405425b810bc9677e192edfeee5552c28a4964db87618e97523bed82b05ac7cfe9b09f56772b92b38a3efc6c4f9664a87c18a1b5452552b98602e929b7dcce68276aa4d92a281364ba3bbedcef3a003b0f6b2dec695906fa73979dbb63610b334aeb3f37125219d0400024010004c00002000008c4a0040008000020000140010112184902000045088900354bdc0675408ccd400c0ae4e348c7080b8c291052280022124065b183430530c1acfa4c970a7081e44ac0501fbdfaf200ea6406dcae8a69a1394c59a231698a1906b241f97f0c8174c6230f396c73b94342c0c4785081140640bf1f60010004080820930600040112428072820242062c10001020114020020c608805ab0ab8fb18272454ba614e0482a8c29e7a82e428c0d3a5eaa448a0fe3086b800030f6448143051046f6030322205a1495420500023e990904928662934c0005e8ac96d3d18ff6f2462a347511472ce35f9657c51df08479ffc851db4722c100650a16614600ca88181125604920020112140844084029008b0ea430100401806c80b086545698a3a3a409005965d23f5481481470dd48213020a8637031f534090302ec2bd24ce5a3c02f0faadf5926f0e5758900c7060263f7c0c79b51f37424be8f91b91a1fa0409fb16a8c98588b8190537f2ad7c4c0060029f5b8913689734

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b63_0 : Between 11 [4480,4192,2368,2072,1312,1044] 8192 522 :=
  part_spec 1 11 ⟨[4480,4192,2368,2072,1312,1044],[0xbac9821763540],8192,522,26,257,b63D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b63_1 : Between 11 [4480,4192,2368,2072,1312,1044] 522 0 :=
  part_spec 1 11 ⟨[4480,4192,2368,2072,1312,1044],[0xbac9821763540],522,0,51,257,b63D⟩ rfl (by decide +kernel)

def k63 : List (List Nat) := [[4480,4192,2368,2072,1312,1044]]

def b63 : ∀ P ∈ k63, Done 11 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b63_0.join b63_1) (by decide)

def p64 : List Part := kids [4480,4192,2368,2072,1312] [(1030,[],219,0x24a48ae78ea1c37a727296bfef0126c7ec4a562786d41b772d922f022805aac22266544410db8970c80a840409363d40e59290a5113a88100f0aa3b21214614884000100da8a6e06101005c20ca5c81858224900644b3fb8c82e4a814872096117aab5ce8cab8ab97b8641d200c0879ea1ca45cc7ae3bcb438b10c3041cf9241e16606b35c5906687f4038100940184040835489a20c4022080840081a090406208924002418fd70c3b886f1ee94064818346018a23380bc8656651182821742250705824d12dc9d32a4815104c1259fc6cd0a0013adc425410335610022880040a200082200030e080447c9824a22369102412410a8031778007472a282702936210c386d6402c590288904c080491988ba28ba696fd8635d11659cb543f143669b024a6af7486103a0c389d0cacb17ee0fa5e16880f0728164a8791508459286bc672f479748c1052cb8a8e6ab08f58c731992dc788243849a922060798e11832024a21490a02689ea11179c9e44660c3f13240c459e50dea2480908af1863275ab08870a309e4cfbdf18d958617cb3ab30ec95de35479572b37c78f3e168322548300a8cc9383672223dd8778e493bdd409160f463ae6606c1be845b515aa9c35f21a798edf17cdcddd983132e594d9d020080000112000800200c102200018288040800820080000000009b2049bd0195839295396c54f1a8b2490cd60c028daa003139f8b08473915fe4d2b6fa0e006d8f1660c791514a08d231e1d84f5295b47890189943170240722bcb20350e650a22088ca3e28414a7b89174fba44400030802240080191004a4448022000620001028000120482401233ba40e10012663501d864806034a239002c56d5a1ecc13847a348661b67052f44f155e9b27e928cd056107617e0b1d01b12966850a91e724d5e68ba7be5d2ee9a1f354ff19702f65e924d97f50c87d5ca910022e00826a2810a3247505cc0090b661e021d8089002244753243128aa38ce222019aa98601944438141334271841e28fe8225059b7ab1e1c5127c363af581603ba6cd458a6a69b4218d545e06f4628b2975d8e80a127969c5c6b874f40d0100b42782b11801f503e1ecf0657)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b64 : ∀ P ∈ p64.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p64 (by decide +kernel)

def p65 : List Part := kids [4480,4192,2368,2072,1312] [(784,[0xac9b847365210,0xca9b785643210],181,0x1bdb3a9ef95458b96f61d8790f6d1aa76b077f6015365a0c1478212400650090ba528021448c9b68494044a054f11b04106486ac4683002c4a80f5cb09008014e10a70102def1492222916e4de8003ea290638ffb9f12dba67965852098944760752da18675689ea45fcbac4f39d726b115804104500004019128fc00301000302a140432c6e909486837c82b0a0b5044280e58166e486c82431608003590028928c822de749b90800900c85d33d46256b24400398911848a618081c3201a00ea2202042900282a54d8a55e02035004e22270a00124f00220c71ca2603088503ac1053342c01791146024ce20da968252839523fdd8b34dafe548a4dbb29c084b5cc1583f1c6614abdfbefc96005466248e7321cde120ba95b0345ab166fb2132821786dd8cda41844cb058553021dca33920f0d832801305188a406e4e9977f777c4967029c7f6ec8d343c87dfdd4898c34b8f7425c54284673c45ffc11967945fe28864cbb5ebf6cdefea2e2b4a79c861168e28322d72b7676828d222cee45de8080860008000001008808200001384028880100004203ab23c2feacf5176340bc0207272031bab0263663206e9e5c185ee00858fe31017460fd12306ea1194d85e361485c1af07542ae03350006ad00dae50525a02ed1155c4b4061008902a00000242012002421100500c300101088422c10daa3c8e2e6165efc002c1af24ad1c0252471303c48c08e99ac515460803189470493a100120c1483a200631b0fb536c1aba940cf911f91992c0988c0e7440443422804240ac114a0040c01bc51468fc14cc002c00506c00a07828408410048168ea018208a81610970295480815b0995cd49d260d3aa1301509608e8f346d8a4eb83c216244f5526e104b158174250e71ea0e04d635cb298c01f64448),(772,[0xca9b786532410,0xca9b785632410,0xac9b738265410,0xac9b738256410],196,0x9afaa365988173638c708b2ea2b627d94b1157d1b07f00b2a45202c15c2c607c90152821208180804753257d8801c2404eb04a52e02008b0344a20412d3242d3f3880d8024500088681ccbb30510e12695ffa65f52f4dc255b440a8d80107ad7a2d950b23c024d050d17c9637e5bd3cdecb1e54180a01d5dbaeb40012088000f048d902830400820011004016371e000a410058ec9c26bbe0f2106b078c3015c1e44f89b600081ea20007cae849e109d20fa4002074b18c59c1264f89e10841246400b700600010088e040900856162aa038948a219a9468a0401459db804acad2019b82760810044500608314a2502024918aa0221722fb88b8a672b6695dd23ba03cce0c0736356a20d8a493b443ee022f58c3b70640d235091362348b4952314f028613aaba801ada0a1450c55b60d3150aac193b2b2ec4512c4a95206cf93ddc99b20c7bca7664c40ca9a962302d347c94c57a09c958e3bfe941c5444f16dc276d933afbdf36bc3055f4fd1440d00337cbb7c732dfd0ab351f4c8eec1e7e7f49c9a82edd446c1a4428b9b7ce878ff426d77f38b5d7cfc20bc5f5f0fe1f6b70012100815010a44042228000105165020400024014018508d9ac06e38070e402d1d04056ce486804842adf18122fc1231cd8daa878042643330c142cc3c32608f8a90df01bab064826d0c122444062148ba848c57848ea21a84816bc8864ba458a44071d77013948108000a2041010248008a0804c5401ac248239042009602a428192d48412d460803061d542183a85153189e8e080980207296e0000bac2cf5b7ea052401029a803500c071b3ffafa83ca83276f8a5c0454402a87201908da291ac680176d86c6a6900002090c248431642c0cd02424c810c12431948105030014a8fa03450db1b809a504126529a15830e014625481390c9c4461aa7c14c91e1e16da507681b07045061af0ba196886a42aeca50d580be41e139876620639b98a2c7cf4f),(704,[0xcb9a658743210],129,0x4a8be714daad9230604e5f5208416a0c520a380430c12e9c079308a408038710129283b0019068215c142aad91c2305336ac6e8abccf25b59c6ccc640f29f08420c61f548aac8821f612802b28af4e2c88000416c00466b110002084001f0040226dad401921c0044430a301c31067c2213540180c3a84128a68e3908280206d03318820450b19342954004800084c2108651025cd2243014915175a0038c9e27b9ac929507148d78f6d7394212c9b205e2a953e9089d0503215c6bcc0e684c825093150832b4264cfba7ab714dbce37cb4a24d380bcd30f0b408c648ad20aa19a76303447216fcd3c61c01774446307119eeacf0b62f6dcdb9a7538c3253d8f2ec5251d945a6de86a88dd53e129bd8c80030222000008008000001122010002100010628548f91616eb0b600e8b2808809003706a414d8c807abb029426818041343a929f9ddcde6563ada4401294971dc771508014000200004000800141086c0a80142e84eb9499c183cd00065069811a12a954920004312ce74e9a318cac000c5a22f230d9926a2d4103dc83d29633237fd820969c1000046164ca0a402a8c810112e724b0119c69c84c8082d4a201aa634ff38d25ff82be9dfb05893e43270b0b1cb900643d0e0023511531361e802db44),(672,[0xca9b567843210],169,0x31602f672622ce5e5a40a673f5cd3d391626687113c421000054254b0c440081600050e82e15b6cd99010c0b4312d0c91a481d7f1c44cf828aa8b4049801441b85d3616c1d1aeec9a19211e399e31775c1ab217c6c99b442e86a440d0d40c5d9f121eeaacc406a62988820002c00401220124080cd005487a310404041c0810cf2a18683a06814dc9b106601880a325e94d1188853c644d00e1b42510b930834c2ca0012cc63220c1628a08f5102e0c004803c3200e48037115088601c14cb21881072060f95bda166ec8ca9e05301038aa124a892afd5af6024978514ba3db47dc0cb966ba1d65515a1667409a6902612f1c4041a941001b8c79f0ade1cef188497badff224992fb002e7b3477301ad1220a20b330b64909bc05f510c93c802379a4111317b263249ffd55791af3dd8504dd1d33c232e256e9faeef2346a47f68362892f392f9557cc9d0b4942bd42c4adc292ca6849313b87916c3227fc931733fa9377e101c8001004015088100080000000880c4b814010000002cb514d81140a63be378e0d3822f852010b507da4102201508e8a819951da99dea6104c251000d06d030092252846c42a71686d05f0582e4a140c0401d644ee2232120782034a08902002485022000064800088004624805804f8005800ae488b04a66f4d00342812674253200802322c384307250048c14a11e0053d048bbb234e5a702309837325fd1b97a04e70d9b4abf3c640c54b424d2bc8810183111090428406101d9a847000085a1cd86800824820401625800ce4a18112900665750226bc6bc1120a9a104815f0adfd3c202ae6234de34c152398098db78c680e246023271d3e24ad1f2b)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b65 : ∀ P ∈ p65.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p65 (by decide +kernel)

def p66 : List Part := kids [4480,4192,2368,2072,1312] [(656,[0xac9b546378210],184,0x40925b039e2bcf86699444c79e0b37b659e20d67cb7922c29050b0238640d31c32028d044ce52e988510c362e4f13145034a9428a028a200dc706a10124064520f0818030a681a56f9e9d99d1b9d17139af715cc87c2d0e8fe822283de74dacf9305a3fe8c32b46cbe78c3e4cbf8e74522e2d6008140802400a1830a808000428106446000802002002068023a7f88710c6441162b16802669b9802d3ccc8d5fd4e55e017d18a45610914f2684155e080905ef06c838010ba1c442210cb402a2c2a2808642425418aa1900481b03024a3b8496320b8c0d29152579092c226554c404b62094e533da9ead9d035ac370b88fe32d0b715f8433adbc532f31882234f8a3a294990e8f85cd609e03292438483957bad20b784b9d584dfab1f6221363044568bea3c7957fc81729a64d8a6437cd2c68306c62b8bec17bc7490513468144092d91ce576cb3bd4345c18b8cd62940d4a0c15bf205a97978d4742b40e2f6c1cf9175848a36a826470484f79036a223d1725317269798c897cb36a6e8942ff3b726cc9149fb02200000400010002011c0204000000400600000000031d98679c69e84cbe09c283dc8a5fc96283d0c1dd0ff21c0140f35c009126bb591c00a008b1c082a739c8ba03fb10c81926e57b42c4d775462285b9ffd09986d8535943f4d8c02008020030109000002004000300908120012000004107c3b2b01ac9a32724045dbb8f08950252dfc41c91060006cc63a48980062502e45333c164a54546106498a9f83038a9e0a9283be7f4e7a10e7e63f8e8528f38c738e1e5eb21015000bac92c4402020f1001004109000103060b1204d85ea8f04434031a810cc08b2c0208a0b27a8050f4ac0307508088936cda418420bb7197d25ca960a884b2a7180fc2c43c984d97418825e250eae2cd117615276ee4fc07090),(644,[],161,0x755435836498754b0687018665cfb3b2c5e2ab74972408c4e8082c5aee2003a928002cc5412c6381b064fa8c036b41c280caa40b62dee8084a49c02305b46c9ba9bbc439f91b3c273981b769304315f5a98ce768089976f2126a75cb98f38ba2c3116a4514090800200108cc94020049915100010500004a05e85a0c63e57b9011e02cdb131249b1113a50d2c6c1198a668e0144080c250c9009b58c8410330820481428a41814f719145110114ac3114b9c95120140d4482d00f10440741116100896040810b0268e4a155b0fada94de60b416c34c3709e93377daf2bd5411916cd5a49d818b0705bc0c95be2e14208071641e2f039c2037f7c040e0a9a09574ee52022324ea415be85215180e13af3ea1925a54e4a08463249f5429f01a30307ab89538cad071efc47b265b8758ca401f93b1d73217c2a21a90641b628391959a432a6f78aacbf5b563acf86f400fa55a78da711f960101001000200200012400040a0008000a080044c0210ca76963a4893960020ca0ed9ab9c8131290661b95eb20d15226a0003e409c0f750bf02c5b672c870ef1e0c81c0172c80c9a68b73ce0c414956102520418161188960030238088000020a0944062465080c294f5208447a4e8290982506ba68010c2054a6088224308486400b6074c5641820212298041c0e4d735e51dfb85da904b53a244dae78374c89a322243205406832832041c33a31334480042000286a44a4c9524026b86d031a00c6060420586ac0ca264f017398823303f2976861a0f03bb46c77edb064b14a5d778e05660193824a24034326c9de7ea),(592,[0xac9b536487210],163,0x5e2542c262b183591b0304f58da9b4248d20fc70e20a080088331a889818c12a905a84166210db141e043c7fe4b910a8cc2cc04281542218233444884009842f6f83c71693f343dc00bef4d9e54cb02718633629c6312dadb3ee672d8ff5c8c3c9bb06bd556a2060000001082026080653848110294002800051cbe01a71dcd2e3281cac21810955b0011b089f94c60a643b2d80931a649d60a1edc9a808ce64a1789098040100bc00a68494c00c8365d23b424207223014cc2417e83fc1210d65da2482040882342701b13959665cc366b727f88d83e4ce8ab1fb2c17852b858c967d1341d858000088e209214c449a2266416002962405740aa6a9117a11b8a09c2f1594116322dfaca22d91e2828a4905803b824836689500b36116d912bddfa365b772ce4724f91505408163d80035139b769cb7117e73c05946667844c39e6e4e9063b1ffb6a8f24b327a0fd4dff2a4a8b8c90ea44adff0101000080000004800400000000040002004c000237c43486c15e100029404f4e38853e15a6b46971aaf80d40d9a5f7e00b01542a625e8eaa87ac47cdc40f64439958b1c93355989f6e548ce30203c86454406000400413803c2f085801020002404120428002b33de25d148500520614c4808b5b862601462e3d843704b64891aa0743d80853310cf4540302b097540021335ae31a55f3e67e4a30244d88e4f261a48500091000449923644808c0a191441010a182a28af56a98dab344199130d0822004136049c247080e23802e8e8814c2eb6234008900a78911706aa85324f19969ecbc52668010ce9296c04e136560a4bda04)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b66 : ∀ P ∈ p66.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p66 (by decide +kernel)

def p67 : List Part := kids [4480,4192,2368,2072,1312] [(580,[],164,0x44c3b688727634a34a89ab9aaf162639d31906f2c488d6208a410c2540045048a040566400ed90a1340732913001e6218a10082875c88281b9000261002941a2eed38d7a697eee871a93f30eb51a173098ae076ee8b255de41f5760fd54adeb198b39f5564c97008408620828208220032025800405000000000875459750c8555ce70989c83580b43726d3cc7d3328021b8608f084d82cc74ccdd073227248a15016b4040c6003981a1860225b00814d404c14a2186482043d0108c030506911820432e021212a850e58b5ce833f1df513f73bb314d75a5e367a62aab4016e02ae58cd1780a944d245a8ce8182064ced4f523e4622ce42333b6621945fa39f00aed4ae25340a0683a5742afee02445e50aac43237b2a3cbaa0803154a8909cec21cf575737eda70eeff85cbdba8537800fe5a289387942c484148f7772869c5710e47bb6e59dfee4c0b75d884a138ecf309967ebe081c9aaf93adbae004800000000110000040908010004001000008005c15195d27b4a87d3370246642d580d224770d1d04583c9b35598a2d5b190345204610ac08ec787484a99739e59113a289a8ba72124861c18704ceb374c0500a0401810000022a882011000a02420002002030485a88216611a9015508a446b60b13c2b71795e10aa4882e0422c19894030604988144b8a108801b0192ae400507ab25933858eee041722adfc29060301ac500180d44a38880063443201440004328a01664008f427f0b904701cb90b2c42098851a003448952903500bb0e672998f2d28f2441dae825892d50f3e48c793393a890052452083dc0c3656323326b19),(560,[],162,0x3af0438aa73558fb9fdb9f03c60e50c076cb649e02b21c42866ec0021b58208036050180184a4301171070e246400d5b112073d550202a0211892b383026aad1aba6d86fa8da5e8d26084f88635258768487a880bdc5ce997a9dc360f8c7f8ee35dde001c2e0024908c428100860c00910600030864030256cc1f94424023150e1c148f9a184ce42442d819420c15fc32431981e7020330e4c3884341282b4582913e80690c800a946740190506203080029a7040914344e41405dc42e02428ba36613142df0842c0c3a62b18a90e06d56154c1dec9fa86c3b58d07c620ede8212b4e32d10a661e096c240c6df131b2738909717b7f1a4380b80a0fea62d509e088e22b8130f7b565c17845d354e1ca07645e3c081d82804d84a908d3ad6c433a44dcf06c5f6075a3d6c96c02ff62c85007feaea9e12ca6faad4a0591df340d96038d718657bcca26ce7d8e9f1752d1ff0e96e3ae88daf72a000002ac0010180060084000013001100880007025729a40ab83b98c857807a59c1088197d4270201ce4608420c844188013308331e4f5a60c036d9867cbc7f1043b3094087acc4f90fa1e0825812bc821060201080021ca000002a08404185802100500000e236a91d4030c27ef6106845e0149502bc200f45981c8c03308825cb00c14d41880405c8e8d889814e4d98f32129f1c8f48824054133d26215601755f1b4848006a920400222177892081b1100248300540082423c40274097510a018811a03810f0de0600908ad318aa9c2a9efb696bc41e8df1ef247a7573600042c5241a6188e244a01a74500135f9e1f1338),(548,[],150,0x2c83f6abe70f750f4640a5a75d53fba9e40ffd9e6913345f60c1a4b6c1154a064980d143c004000b80008258806120f92885001188806028a20e6d0e2c0205e6c50433254cfe400291d51562b0dff0e846cffd9e48815adc722313ac9c6a80002154412000848443060800020044105001277160a4d171a8e90a02e0d4487444e7220d43fd6528220db266013ac89b2680cd230c8a04e211244140a014935051822545a00204956d00371a44f8014fa11092880002c11b430822416bbd959b45ea4fa1764fe3edeb1124c8cdf92a91cd11bb67e14f8e63437966872287275c3161f142100762c8b6847a67882541f7c76a0cb20209a25f6355342509980129b8bd85e980211db120d527ab255a8ce2a59500eedfb2907a2aabd3453f66731f7b79f42886a6fed2606d166f6a7968231f7d983735538b19cc0bc12c3044fe0020800a1000084001280084002000020080040314008386b38a1138106563472729b14cec0b7d03531af3b601532d69b3362481fb9c726e3da7906878840c029ba0ae40c1049c9e48c388f59426c240c046080401442000000c051c683839282014e07e42960c726964c636806000431012950008e03a992da8e20dc494b4192a104c04264c365fdb73b1bf079cb0546e3ae9ed3332eab7cb500434c0800884847c028e50118104000c00922287048827c8e5e60245403f190a63b7c7492036c1807e444193228f04a20a6075c369005e42c6da6e0f5cf409254e514c5d0d04726b),(532,[],134,0x1b6001a988a4abde3cd3d5e7039d1062573a61db22cd132f354800168802380c3182160083500a30012a555c00063607c830d1c81db1afda3d4fc928dc90ab45128f07e1ff91e8e735e43dde0e1dd72c3ec3e0df08081a10542030000201541000b058165146091014272038d4115a0c2509080ea4367d724cd215785f04d6488a34c0e80e9a070186363082220418cf029009a84d0880c33002271132350f0c42708f48080a903a2dc9834b3473fb6751568bfd302477c2720447803c5a154e992b7a86e3c204da239126548610c68808d080024cb834b6a2cdf72facb002509dca84941558041d842cc42d710dbc5c4986e1324cd69a9b60c5e12c6c821f667d1f1f5cf83ae5c56ad9771020933924b02ff189cadc0afd287226d709100900010c04100201018280002400801006007938c90126e1e34815d02905d134026f6073ef23a4e019a5e4963ffc0823ec7b54b74b945ad9432996124d67f043cc5bd0805080008002042004000004800040a0a0ce95b32068a6024867ddfee070e01510508a2092d7d4d0a50a1bd1ec12f0b1400d82655fc0365db21e333dcfc96ac8a8360821002088200f0080284d98b3391a1048541a000cc57d82d9fa50c0081009118e0aff0586507766ccb48cb8d19c89de9a9a49242e925812e859350450a0cca82cc035),(518,[],112,0xe80773ca21bd0d761d6986ee8ae50900a525020928148287c0c8301892b2104abc84848a7d70112585458a8b5f0678636630a580263fd74f09f3ef84264f50316cf4ab13a18040a3853020608180455042080097235c32054f096028120fac84f100ad48588598062e6c1281ac07ff20151a040b44a6561ce40520004d20e0612bf42808a8620a0a16c282c6cc61d827931908e82244be2a4aa7a2186b3527541f213e00e4b57579271c75c808a780152bf88810b40001650cc453828210c4726d0a8296866a1f2c53b13d381fd4721148f5ff44e57b4298ff29ad64b51dfcec44f4af39959de445ae52205efe600308180002000204808000000002bc6123d5ec01cd912c27d13201c4a84607bc000190a80d35074bf114eca0a61d8caa0023232b2636a808002080030d8020014000008e0008cf1b198092391c142dde8d10f85019101964e02adf6c34eef2100c60ef69a1df9dbb4f064bd138adde70090880002120310028d122843240603449a894d88e88060e9c204ca4e38b0d717d9c8eca5dfa5e6852f7547605de9e376d9ba10c79efe9bd),(276,[],78,0x2145bd5a9a02c5b5bc51400080a014042e225a084f10bc50888d0266024222eb4970682416d711b40c9a41b6a87eafdc060080440404619400010aacb6ac84ac48ac911902168286af012606ea697601509880800003118021ba8999001a8ab2902f6ccde3a439e0c211181f7a0802ced62cc4631f4217f9073057068bc16954847b6212acb721be024e1da3bca3aa494ec36d23caa5158c39a9a35e336f8ab83b7bd83283810000008200608002041b00d164726c315e06ac18030d07d909416a5c9e331ec9513725ccf352200881094040201a2090151caa1866162c8678a8aa21cc0202f1b61c240a28b647ed64cfd4b5de57c0c12288088000130008842215115d399880ce93aa31f915a0e15b14082c021641edb5786a92e4),(262,[],66,0x3eab097acd9c5e9e802345446036077352550628a7d03e200a79b3b9992b20e4501eefcbed6615e03125204082410000010236841c44b6947e91097870d3644d8fa1d440100440b2110422e4aaac8711730ee5dda60f4193b6110285c231b9884e9b48184542a12d985145f9441842b0427301217ae63d409d2dbdedc9080ad5df61403aefd2b17cca0e6e5754a00084002142000281ee12a88082411b14994299a442c05cc5185880e428f5c2c0000014800a0402225cc3781e441cc0608b2cba92ea4909802b491f9744f9d55d3023c9609191c00160450c03c0890f050172e8a9f4e66efad88b441592e9788c0b6),(208,[],40,0xa712bdd186580d846284a26048081bc5853a6dd490e7275e790000e0000156f40bc442e360099b08910838012c6a71069ac17a547ab9e9085cadc9e202a34351da736efa8020b263a28c550532e5cc4cfcb3500844700202c8108d154005cc870c8c10ef06f065300480900002004c61690922756250954390b747341b0491614600390c04b043f6650006ece322b4b8dd),(196,[],34,0x39e91d956310a4099d0ac6f808be570ecb358580932e00401394784ffa02123a02468401153e24f29220345771a87e6055384108e4b017254ad2c1227e6edba8ea0adad223b75685d000101000861b98b283c0548f49681fb1c807a101202402af0625840d04b91f32de29884aa0600d8844052e90021f1c8087424),(176,[],25,0xe5aadc05a1e17c24083cfe6aa36f1b9028948161318265001642710188c24611827f24c2980895c97cc0584af3767a049d12e7758c0010007050c67082422e091c422080e4042e0d3600037d5eec00042a3a19887099075dc344a),(164,[],19,0x5aa0210c415661ea741aba789a00a43fe9857d402006aad1850a2d6800ca94a228dd12087b95ef53a000809c6133edfaf21f0010b53803f4b4216a5110a28c4b8b88323c54),(148,[],16,0x5b435e0b21a0b528eb29250082e8985a260cd9c34a45e504794c9e7310f8a0b3555100206753a0d59ecb4b42140110a9c9120c4173aea3c56abe),(134,[],5,0x906cdca2909b2c56a2463452300c9d6e8143),o 84,o 70,o 52,o 38,o 22,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b67 : ∀ P ∈ p67.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p67 (by decide +kernel)

def p68 : List Part := kids [4480,4192,2368,2072,1296] [(1156,[0x9cba847265310,0xcb9a876543210,0xcb9a658743210,0x9cba645287310,0xb9ca864372510,0xb9ca684352710],230,0x3ba151a3b5f4a5dc215fa13d672d3263ee923c30a8f333fddb6c9f25659911f200946190180a5130dd80391e2e10ce47e500085e1588900720948a0027780850398190b90c816e1280470846402281d8002181b1c3600bc0f1d2c4131a451fdc0944e03f3e43e2f07194141577f25b7817a8533d05fa7e9cc491b4522b613da0dbf8813bee7b7b2b9c1d3d2c3eb05081350000011801245460510008e0008100604000845003005000028a210a0b5d88db169b248866931c9c533872ec1a1c496a1a5290a93344036004a487ab4673cd200158ec2b301434491803fef182120302afe1930ceb0a0100a4ec134c84d045046c00e1103053d028840977481311e4683130d798840c4a8280a4a6ca004ee02b0836300501eb000204b3a06e5b290fce1d1358111eadc81f490edf7d4d8f4e50237d59df2520ab630f7016d06420c2894e192a427662095da0c1e6730048f0080ee9d0286f4f607cc853dde248ca064422480ece095301fe5b02192a3e9c081fa779aa1800f21469c6f659e5620adc0fe0ca53210a9a17b8915b8404440b1844fe2804bbb7bb985067d560e276b41cd2c5bacbc4036263756a0a0c75f3ae73bf0444da294bcfaa23a50f608a5b6a2ccb146bbaa2b6b5788998b1c1c42c53027b643ff5289ad69e1401ca0a5abc453f6ae9fc335e4759d8a41000042080820010500081200400110000000100002400118000000801a182ee209cd2fa3c8a20d9264bc28305f3e822e3212e5a394f4674161695bc94d656070c6204a540162a428942ed514890882daee339f2782b10624a31dd4b145a09d950a1b6349b820cbe7f1adf6214f91f62527883900521002000012c492201010044401020080026410804188010100098284b206c045c724e0926985ad6645d0a2c953d62028702900cb2804106c908682c60a92c21681527c9710bc67582218980244188502a2e7e644b831972d98485bd1c6749d845757ea37c5b3d63fcddebed736cae0ff6000d066029200013c9250447110032402e91409188d249040a4804002227c0e25a112dc080502a44819bf010cb041845b9c0b2080a8011a1745c0ff065891f9eb9cd11991163a8c306ac2ec9bab86a0f4956ba83004bc8fc1428c11025c18600286e5b96d36051454590989aeb3ec021bdfd92)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b68 : ∀ P ∈ p68.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p68 (by decide +kernel)

def p69 : List Part := kids [4480,4192,2368,2072,1296] [(1060,[0x9cba827465310,0xcb9a876543210,0xcb9a658743210,0x9cba625487310],246,0x39630fe6a203ccb43ad916eaf07496664f1ea47f5bc2a0fb640382ab3f0c35f4539a1a14584024e00022ba9a621612023541a6c23084046a2384b812258400110116868ab62c47fa44041641239240282964a029ada604314c1427416ff74a4135d782b31cb327000c970e8b48a88616c969781118e8102c32552842d22a007d80180ae25e47384816d951b2792596f004f221d5f45077f24c94d84024845080616161126161010484080200809102000000002110200020889a1b046c8140720a23b0385ab30123dee06c2c9920b34d739e033c3c0a300061f8a2a8c4590049a41928cc2d803c3e0801f640cf15677c7560680561a331f20609c0910a6204966042dec11d2400009240949421981a4643c600102c101344484d095065608670c404798b4e1a0880450901591d006600a329a144f519409c6ae68985dd2587000950d8433669a302d56117cb31571b3cc979bd01f51202a09b1036ca3c604b589cdfa708cac1654cbf92e0527510d904e0af2c0d05bcb94a5cec805474be11305d41d6d46792e945c20e90a37e102aac6946605158a404c0859c02170f44148c93b36ae92a00c457fdb1d0e34845a3e01fc46175c6606da0d5923cca5702ced3e0dbca503dcba8462e15dee21194dc3a434fc588da9f1317fdd321f0c969337ff7b94c79fd70a77f34c0b8c651008ff9dbaed3d22c961f1f47039628f274efde08b726fcbebbee91adc0e600803900041810000004480e8400089000010004040830000080400008040285c5182fea0a12855762ca85e98c89924313034624dc33b2ed0cd2d94f65e124944c76062e549580a208068c0476e8e7449090b818923b304a7a8133a967da911b98386816706c09485c1f648b1dddb4688cf9a1a6ce42e2258d421e800023000001c3b40032100010809008b444008cc4484308180c001274174576354127e660110ff51228e5283986410e838cc4a2dcd24e03cd81b228a2a4b869429e01e2c0054048818494301a3421848010326a8640441c16d8020132a0d08113603ced698f075127c616d6c81d5d08f81a711297e2e81f87c7dc422108c284003cc40411022002025090880e70322802518020208990961042d1731c914d8e0ce9c22a670976b495a550002d2213a2008a3a5540a481ae58058b204efa8dc920205560941283b175f08ea700708c519050e0b5453c3960caf68c1edd4000c2b50e2fded1c388f809c622b14226bfeb26d58b7059ec)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b69 : ∀ P ∈ p69.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p69 (by decide +kernel)

def p70 : List Part := kids [4480,4192,2368,2072,1296] [(1030,[0xcb9a876543210,0xcb9a658743210,0x9cba827165430,0x9cba625187430],215,0x4b39d6635eedcc97d98e663e871f3db927f0100c9134e46013d150b58a03080b2a56451cc82408d03927421a0ebc551088505c40622404e899af898b1064026103ca5b09900b4b8006008e4b02001213bed4c76d0040a91287824cdceb1352d85700c0e2429c79657081027d5dc11f74cde06fc2ca96bcb08c06438279aa29007d522935e34829040122108a58400ca1202b1803011000310400a20a100828115b2c326db89e82044ee69cbca1c9c1f589aa99d0e4a248018f8e5442136ed31211d48a96c91b09110e42c1044e1b8b207652234c1f08805041800b540000008984b9aa902030d1c20d10b03a40100a0673db0360bf2841d4f28248d484280b139e087865cc838b39876ab11857b6ccf26c3182aec640daeb96d22029d4304abb46c8e13db3a3acfeb1a94a89de2e029a9b0c88fe201098689660c412cc834e88a095427687f61a84d6e61e69bc2d20267c024c62a40584a6904a53dbe04e0a60c2123043264597818d3ca79e6f6982f651467374af852087070b779350f851c0372c8b525da48bb59f5a20ea46612536ac046a8a1add9ee061d20908d27fe236c74aa162b4ca13ef9ea3b347d3cc0937ac00e4210822334d4b591ada8a77a491138bcf71d293ef65580018a0100004200000040100000002000250500010800180060009bd8091881b13b3e88d24987059e16a68235f5f95c8aa0066c046c0ab113e35c32f0e63448779b53683f71b40b0afacb1c299d7a2a8354c38af4f74cab02aab9d26a820f0a549e54c24b601b850330acb10a2000013189044082440044003440861801520828008282002070cb13e5a894a9200af826d777eb060e62c2e0514b8cbaea13aa1731022175510198accc264266a90f2ac8230a9a32911939e4e4445a7096851ba79bc15b5cfcefd2b2aa0a2ef32f5eeb7f9a42996a3bf26c2e280c50400c0a0494652014c1091144c04c5820d280d631463a0721ac20441b004a32113520d069e0d11620024c90401c520120804e192fcf0cd9edc08e8167738cb5ffb0bd92421236b4a9a46d6404880bac3d787e05d623190709803396c8d469b4c893ceb84631c5b),(776,[0xac9b847356210,0x9cab847256310,0x9cab827456310,0x9cab847256130,0x9cab827456130,0x9cab827156430,0x9cab847256103,0x9cab827456103,0x9cab827156403,0x9cab827156043],134,0x73e6841c8e22e63faa4c1fdc43231c2c71860156f8012013c040a0ab65d061146081021aa0075855301c051402208071ac35ada5f986f6d352d50a114cc26be2338680362c9df903fa8b18fedc2d61c4125013f42040480c148100802200204e0b2804c1257ce092c6a47ab1f4458060838345c4ebbd3820083835e8c5f9ded1321c0d2582a489910a09202203000a0229c31a39029828c088d7491a34d206d27450a0070105031f41d97fb23eebfcb4a46938e557c71ad6122a1b599960109f05c12725daa2f489b09df0c63718366d0822834d73bc3d0b641b992241412680584210b2c722559b31262b6b11e09ed65c3a7e1c8d2482676e9421e18881ac31341320bb02f057157089d4d5b9a80ffbc523fa9d74d66354bd2176dc80000800008020018000400002000100003fa29141590d56009486e4a360b9020b42c2b36b3a35944ba57730866a46c5ad18f631104470d4c11008b2a7cdbb289d99d4d0011055a8005244919142d2404a00000305faac2150008440b9aac4a41a441a5a53240aea2532224b846060500a90509ac902c3aaac7813fbe02f77742c88070af2b2b28618c090240a312420c10822000210a0b4660cc5b94551212424410e204c85350d764ba709eb1f0887963ca6660a6940385478e94adb7779f42115c4d242fd6a91c0e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b70 : ∀ P ∈ p70.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p70 (by decide +kernel)

def p71 : List Part := kids [4480,4192,2368,2072,1296] [(772,[0xca9b786532410,0xca9b785632410,0xac9b738265410,0xac9b738256410,0xb9ac864352710,0xba9c864325710,0xba9c864312750,0xba9c864312705],182,0x105049b82a60ac5c89212a7f6d9d550503b13cba5890014381b4874202a04015480758661e80004b1a100868e03491582da036d4720580d1e09046017afac2951d0e0c400dc04657c88e241ac9bedbc2885af76b7b052bf3bb49a6024bdefffdbab0abd0fafc3625daa326306957c78331d802221a40010321001488038302006af48452c043310015205284bcc263481409445141a57a540184b4e06202e0ad805258086a0102180708068750705027a0c289c8a200b010912801f4310a2a1a4080aea6a422851220449b099002b53a00082f3187510420b505646e65a89570e81201a9ee897a8d2942c475d69d5e5a95750a49f59eef4cae9d2e6ca10472a6614045d988dd45400782021c998200f20155ce7cc46a219df94e9446beddec9a4761e1f8c7d12220b117eaf297208ba16047d20a88741491662e273de961135ae391637c028d001223eebcb7389c8c35f098540bb6d5b75bf9e16ccef852c8998a5dd2f03a613397f2cc84d2bf46f9c3cdcfd1ed7b19857dd1fc23e1869e8fdb8fdb06804004042080140210800000120000042400400080010506900ae06dcc8b351c60e39833e88ec125d0d08180e9474b2b840936582c4010bb08241a226e3d37b31410d00b8140faa2155ae84a33c031d4f326cfd4903fe03edb260e01044002808b00200044010884488028886200208084266a08ee61b9c1c26c9ce352014655344880301868e4ed25cfb286030548fc78b126eb55b1008101201c51a65508264b762830ede40ca6dbd37b334ca76a3eb69e37c152c106621301804b19191681418c04110204ccc6502415024166609149e2c299132588c94400925240cc862a6b211629d1600507f7980deb8c900424aaa031951a0224d5ac1822bf4b963a45ad68d34a81685944f33a0dc36de4b3bdb3),(672,[0xca9b567843210],165,0x943e5cd5a4a8a21dbb916025055f8770f4f0e0ad81a9600146c42420824222a0a0429d52942a0402a2b034cd95c01290c960c2624815ca106b1e83ddca204d10ff5496e5e654b0be0ec99345a205c09dc26a155d64651ea9f937b300f327563ee2d185655b2c174120b400f880008222242041401ac8100810234551b2925498004f5882ce120c00f821877d262220c146844212419d02520032e2e2ab6140706873e02420058091e944246c148910720054140c220b088a3953c1797081ce448e1a014808cc4d5e82c2a53ba6141652425402a4a3ff5571d8244322ff1d7fe78e3f24855c0ea8c6b6539045d21c18056f423fe0002008ad8b4b07cbb44069d8215f8243493291801b4af332cd8d9ad4ca0d0a22e89771bc0fb02732012f9397c812f867a873ff94908ab6c0529e8503ce315b88a822a61e9c68a64d16a9ccf0544901f39275591e5cfb46305e14d980a0e04e6327e3324dd0cb1b7a3ca5a0010026410000400206028001010200002008008030c30e4dd390297ae94d0330b6e02fffd64d2e02aa76395400a9924c42542518c9143f7498b4746c81d011caa20d632f7492630019a8c5530ec53c6120cb4404380424c88010406408094814000011880042009a0c05d8d8086a2838dc2f15951478f22226d420e002c0c64044040842a0f130a4c29bea23142bac2f733c4d0045807efdbbff5220b4fd5367b930ac3bc532026c01a014051ea003301009812020200444434241c498420e0f000005e4010392b252aebec5c0e33a28330640954a6ac923a21a32f95230e5afe15e6610f90398dc92a12aa823f257689d6ccc4d927278),(656,[0xac9b546378210],196,0xfb3a3a0cab1ce2a84ab0c0852c0beebd549838546cb68ccd3220811210b78538f1d00510382c44001bc2061810160880d0dc5064823005084040388cb80401956e42149e6cec9e66700820b30b6109a3a647a1d7f0d19de84b963831d5cb7ff01e1aa0ca407148679057b378838495c14fa10187491b6021de44d0840108085020705190021040020914e80e10991162201688e4180f3e200de8ea44e5c4135e5d2c201a0a500208512e9473315211d5259f86000d498c0da8102106516a22ca1c104162070b2040d40ab3468802909c4123e0130e90070322121c5cb48a4cea729d44c1025596f03b0101ee45068f8704ce0e3a30e3d8a86699d5e5e6a0734ffb3b1542c57860fe5849ccbeb6d86221390898318ec4095424f1d866a928b306500c0859198d91b6932e5429a5f9523540350f467276767f90f3650d6a16044488c6b8dba8d009c48817ab278800ca4808fad01f8d48f9e69db8a97cd80d3e880f80b0c4a3c89c8ddc681ea04195c795ba902be5deb963afab04221ab4d596b716ff0190755384856b17e86d3c2bfa7a2bffc164134eb840698d8e1117b0aaf280140093000000800008004110010004048002808041140800669ff005d126201bcd047bea3189173da67492f17aae217dbcc11e6cbaac0651f466898ee64a6ce2ca6088753324c153c9563d90c43535b591b10cdb64464b48ac061447c2a3e83b32d894000483200202006829100020a002800035092404060010248cdb0441179c0c280c02bcec90f6c41174000431291d8c8221846a504dddd13587100b1e0b557d54164894410968b44517228f0917cce0093223515a0e7486ad438ff1b26c02b7dbe0021c1104a2842216204040e2680010124121021202000280894e00ec911139d6803b2340d94da0e6504086c881dca480885c1f971451045d26c14d4c52a0b84ea23a21e47283d38b1f300404a79ca21abe8af8d048dc9506305f5842944040e651e)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b71 : ∀ P ∈ p71.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p71 (by decide +kernel)

def p72 : List Part := kids [4480,4192,2368,2072,1296] [(648,[0xac9b546387210],176,0xfeebe41bed98fbb8bcf67244bc03c8b875a1e836f2e1326017c061fb2141c78144b9242cc8f3a420916010420d0c602c0a001eac105081029a43170c43d7060be9acd63cb1b245da42f101e2f4b6580228591b3dca3047ce86689e0c464f9fb780928fb57db895e82cfd05fd830f2602221181c4201180208728001834004018c0020010594dc1e04c3a48aa124e3040cc450a9b8a8533e03c0e51b40cea401952a2584458c21181cacea8c03df51e01184227204810e1e14d5803c50d05a804d246735124488414c81137cd020aa0a7ec2a00ba03a804988428c292bf4ac17875e226ac4029ed678fd764d389f3789bc80e0089c989933207c826327c1904c7ae63330210c443918d1602ce019c9e513764da66c41693309e2520628028feba3154bc6c203a500303cdaac95d19c1c5901710e908cd26c34e0751355e11695421a92fb076f48bcff52ff85a1f8682f90a0d2d894a396170c00f9f77eae856dfa279f647c627ec25a79dd2351f290229a03fcb24db1800020008006000008060004030020010100100080040f535b0004c0271c63c9c1e94c9c8e245cd42f9b13890f5d57e179f847d6f1a97b902ced91aada88ac067400783743690fc82c2793f0e203fc7047b63c2b621e09fa802390000002200081c041200a0082048800b073048813c042d313745b546233be8d40f625f100210c8858270f9c018c10a49cde0a192892a1a62ca3336a060ca00500d51feb9538dab1fb914d48bac5bf54b5408008371a32061240801201a22c17100000e2a4000920500000841150c8ba1c44061092e0030a2309028d92528014562a4d637218202980a48a3b1a5f61ea01b00f7951088d4a17300d90ece95702a44c8c58e4140bbe649ea39d6f2f0),(644,[0xcb9a658734210,0x9cab546287310],155,0x32c2c1e03277f29b9037f0dfa174fe22584ba5408acc3100721152900040b40b0828c24414348ee28220d3b13410054ff3211684782014711004348dd54ab8520539bd95c5c48b424a55fa5862a4bca050f809d5d409b2e7a93a0901116ac92c544092000c04504282800b88da91001066c0083803a184b86a21120b8ec0880484dea1f125563026eda4bb8420b271144311181138efb220b10108480445803c30000010580c13122b224001422f367960095818acf44990a220941200042dc6381024c356164cf7ee2b6fc70642ce9c1170791b6a13b4969c0121dc52147cc040046a883739378145a3a91d5da15105000862d7351886ab42410adad127649a4a690f4694c69df548301132a8348000255b0bf213ea2af9431f9b93b09809b9bf79928e08c39f5a52458bb8a2ce8b971d3fd3479a75e1516cb26031fc38bdd00bcde39a366b08dc86d0000a400c00604000100010108900002c009401bbca855e7bb1a234ac8d08d18c08687258ed67664b003bcdae40ae4bae44b995997a4d078c074538b206f0d88d5d8903e0d7f4336b38097f91f40820080a002424410602024501004492da880002ca0e40177903114539908359004341240afde04322d9413025266ba353e202c8488030101883c7f470e34db353af05fd19f30885b35bcb1ce3f2c4516ea0200501c46e801843481120802801448734000ba9f04c07300f6cd2828040e6f8e24034a91a6b18000b1339c51c14239468046d850408c9c8aa07b212350c8a49b3938615af564bda5c),(592,[0x9cab526487310,0x9cab526487130,0x9cab526187430,0x9cab526487103,0x9cab526187403,0x9cab526187043],152,0x33813e40e0741dd560a897c882bbb9cb2f84f64029250028aa9292832a58034451a9f40630911956c0bd1145246d20d1001099a04008f94464bb01b0358609b4426535490095519c779b1b3ddc1cf565b8f8a326f74e41acbe38c13d5f15c6402600002820840448900001042200344000019cd97738475d61db372cebb8d89c5e40197f281e000820050920002747010e92515c01007144a8960b38281195c82088006260032414c0205517017407d5c020014f74a20c0454d1090a1a80834531f9e188d6786ca088662c0224c9d5ebb2d7611c98ea20c36fe2d3558714050d8320006926890e04b7427532f80ca01c80ee2a17af358f197aa110485c34d012a20e438fa3f2280ca556f978345215777a10f22e39f9c33db4b01f9ec69f601e0afc9f282c4c560d2ad99e896a139cacccb06a2a27f3688e53f667ecf5b87ce3b9f64304002002000006000010000100438010080000032718f1b716c84b13a0e3c4d41802655334ae106c825504f531a872020a74779c3f83752ad6e0e853b1b7fe402d16e232706c28544804a56f008840c0084002030021109170d0024a040410f0522830d7020478e4c86a660c0bf8115183a9b8208112c5b5e06859404d0a82280485bb904d6ad3d25e8e3cf20be134bd875f02138f7b42b024c892241082112105a05000c2000d90804200923409c0e04d6c9050432a302dc8006a2e09ba164e32a813162972640ef8f78941d4f023c85dfba029cccfc8f80a7947ab9e1dcbf8452c93c0),(584,[0xcb9a658734210],147,0x9425da940d57102a36e0c4902d0f5b2cb544c882be804bceb0e0baa9b040c0110e8420788643082e94862062a8080062a6001c2919c009651ae96b9aa5a69886a693e5f553e5fddee66c3d03bbdaad260087b823172683345033081414520745004080001811250d0462a880010724710e041505e8d1ecb15a0e5370820a34190728b680694a89485408002102600049a90082182618604ae880d1d90618a0a44c67800a29807320c040208cc1c08c0820c9666109f032ca7a50eb453989644fa53c7cca15feb72164b97b9902ca8f2e5a97ac00cf080872a80dcfc44900cf0aa488270c293d803c75a204289eb60402982e99c02c093bc299f9431e3520c088f41faa3ddfc8c1589f413f8f9a841b8249e1ce8da3895c838fdb7a271bdd6e969b6c51d0ee37d3fda869714f0b4cd145e173442b8a74c8a6041000410010424000002086900000200000902887f38680d40150a52ae8055a04529e42420ea8ea5b651440d9826b2821b5b871621b30b4979cd4725794935b254e342657d7a63e4c91404a8a2122010065800005008004044010010016aaa8023585334183651e4b340766e5d5f808044300468922207c8e0170c047a0a501003aaaaff8bc898a3a35d8f29732c563b66ff10a428482a08284458060048a8880660a304c4635284d80a58d4606f33508a820322c89824288926e5fc1920b4504610a0421450aae941a6425b8a82cf1291c4b68b4a608ef1a106b7d7),(580,[0xba9c438652710,0xba9c438625710,0xba9c438612750,0xba9c438612705],160,0xb0541dc61adad448a2c5a0975964b1fe2d000dfa03d197780a4018400c865010800082c1c0821a0294240801e08e63116318aa40759e0826060100806899482fe6fb95300e98ef9dd9269b248274412cf88736a384e217e8a7672dcccaee7d782b5f5bac242d3804441000000048000088009304000a00425b8242f2b001ab60f227f77135c968205980aea1994044830a2b3d380427dce203d20cb070d0540415c0f0b0bc20a0a880908a3206cc15014020d0490a2c070e419a5351556e55c9e12168d00e9522307d59f5e89b4938b2c177dd9f8a210ecb4a3fdc8b20374a28867460875c18ad058cd8f254c4a40f82d1c2a434473c94ba2b842108c206a76024831800f69dcb1b108a883dd3424441499f15a3794b15c2822ac676a1d956ef8f50b9de0fad66319824213a4a2dbf62229b0a4128e6da41762cacf53fb285e0e45d31a57baaca612acd7b447237949dceb44f6480000b18004000000000004d08402042000020003431b4019d8f0b68a5cc24b0841b88a8984dce952a2a20c57108b3f7f15b5b9291971108c27d8d7a141a64a60385ec7c53c0e8b2d4adcb84fa9d4d5d950020000000a00804820110142080c0400018000ab45859f4a50c91b828ca61609a42209f8bc44b208410660a3b1d812140b4a441dd300f99efe3c347476c3c2832ee289e8241d8c0b6f0c9e0363f1180a66b0b004c044000a03214288080242042211067480070868183b86d4fc8c05247675b813d180012340ee6d98a188035b80bc6071a54de03be9e716643a4c51af787d78a5cb8c1f23f397abaa00a84)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b72 : ∀ P ∈ p72.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p72 (by decide +kernel)

def p73 : List Part := kids [4480,4192,2368,2072,1296] [(560,[0x9bac423786510,0x9bac423786150,0x9bac423786105],153,0x1b09ba4726f33e3ccbf81f423d5cdd676ec5f640e08194104b1400808821d915706108091608b4802a04174231e42b334103050080737b207aa646f406766a009cf37ba742227dc6ace84e1a9c98d3e9f56e78c0de0f359e538d6b1643ea4fb61082500030311110004864a024008010e00420c602800b844707036640840361a9b6c003c9e62181480f00831118d8c1240360515c5885aad6893008122029a9001124e8c1934100401a0040ca0301006d22081df3488806341825d4e0a70c1d4e3b58fc643e3e67f724a5806ed14a4425e35909b6d3222a9576d63040c04a2a08e5d67e820a522c822c028d16b528cc9f07aeceff04c538a9cd18a23e455a464171f8afa0747984653907c539e02d26aa29f227f14280cb30444178c5ee2a1b35bd2ff3113a19dc4fd393d6ce4db8c9fdb42018e67564ae27dcc71470ebe3209605bfdf9752000040a0882750020000000010080022002082fd6fd726bba80464965599ae75f9b00402ee843841a715499403f361c7466db998d1760d8609172522eb6c5305649e353f903568bd48140162c801000c120128084102c82020000040609208109f56d0f2f5606a412e1842c276b850848699c5260620123cb530429b4410414871eee40b3d53d907b34598c5ce69eb4fad047e43482ed746a36c01041a0900080588b8c81408818060002196408b11225b05b378030013613a86060423800763d05b0828cd733802361f05e0bfa6a6015976506c47053bc56879224c009930a6cdc26bdb09),(552,[],158,0x2d9759a454dfe3b348ee497310882f2bac27a0fe9a0180b01203d10c88089e318223c001422a900500013110075099cc9edd0328d330f53064159b00de1496838450f5eac4ca956c781f85e34c15d67a455395204eef200e0745e2f3afebc6e4cccf49408024000126c21074001000181a44820610020269482761f964f4280c22949d9b1681e7e5aa74a374c53c82010180200a88882c6c52224b0a409988086702610185004215bc341cd20454b8198a00108223e041118350a6810e020435c0840e0995d78ac51d4b4ff878f24b7ab0bbb8314941189e034ce4c406d92b90d187a6868c10e9ab202b02d9570c66aa7601110047de81e66a359d437a2f800299dc575ab1a930f2c20104601211e0b58b03b82e1976306cc703f4233e5a4d3a306509495b8a766186b54eb752c839039c74d42c901c4ba7355ce7065c45c334595588b062037265d8d261b9209934948090000940810809000008000000140000088000b8add948acbb08112bae8194d10084efe4d809d362e0ee0136ac46042dd971904e640e8aaf73240d90d7c82f80051010c91d45e17402e3a8d5de860000a40092006a0140a80616806082000081a202d0440ceda154435a1c4922a4a86403fd846011fb97549900014152c9f0510e0068770851c6c00496b6fec4db52191881037714cec99fedb59598ad00804209004834508030ca2268528015514008a19cd8364844da2881650853520ea00208aa9b903f2827254c020865ebdb23ec9d84b3118fe43c9a4eca067ca4eef6ab8da1fd4fad68203be96eb8c7),(548,[],142,0x2f6df19bba5e2dd8da30a90a2632f0dde76e14c871684834ba082940080901c488010a04a81e28020d20051b0023cd5918e899899405caf3bc2c02a436d8d01a98c3c689394322191ddd83913ac3e7116f3085c01a96be21bb16c2200008815220e8a1615660030918515020e004c385e285044d5830a05252d80a928c905c86c842e848e0400008910fc02830205a2aa90800d1d7308cac458928689807934490045b052820a108c00e205a48089d0022073351c860a49a6f645fd5d082650db913b89bd9e910d41797b3bc8c167041c8cb6040e8541f3b1a871f3949231c161fd968f13dbc47e1a249b7f1021c8c11139faba30119119550c07f51244d92dc00c1f9ce733508a5970e36266e88f95f9b780686778b077d6805b804395e6a0e1a31afdc998fbaf25e25b8fc452e2010008a0400002b48206101a0040010418a258801d200fdb11007421a91410e088638990c799510b05c6043118086618b08d0600744eaac1c34d19f3509b5042b95b8d872cc810200810040001340190446050d042000800a91cd2234b07ea0ee81ca0248812561053ec045a3c0a84c52481829888c202c24e0d1aa007af71a30e2b994f4631bde9bbbd3f878ef24d402d445970214a0488201028206a1cd256cabf4008103d0a8280c250bd0e1457009213014594c5582aa070c226f18032c84dcb707918f1aac9a3f3124ed6739123e6ef08896),(532,[],151,0x5e2b5579b0a7b8f0e49b4f8f8bc014daf1a53883312a4802a104900b410084ecc30550232850f9848b61a0a094c5c961c2222060755a09200727364e4782ccaa2734db0905bb1fc98c8f67636bdac80420e4f4569aa5ae9c40dc44cd533a702d27130000000000c2a02002a2231f0a5590912010492bfbc3892a2ab88d62b80801c2108a044a2323fa80127018556c01e01140008609380a0804502700b3002012098c961280b28248e8c3ac845730fc102a8ac1402082c2421ac1402340582926321a3e334ae8b2feddfe03ca4b356a0190bd31084789d906040601023c240d8f2920a0418418780226008635d3168d5460f6a74685ae1815cf55ea6065f197e639101b2c119201fb37664318e2aa448b0afc4b41e8a0032540d12b016bacf35df52f36f25d36063c18fb936663e20ee497e7c2269c6821386e8b60af76dfcc13200001c11428080800024a8202000000004021b90dfc3587816be4f4f16a13515562e5356e132331c0e30c0ed09d550440b1539e76cc287b22d1ca304540913ca1dec921c16d3b7edea148f20040008400260416028248420000040002001be92e58b4ae92b412727b413a359c0797e31061a8c67483d920a005342610812c62ac26e4752018742e98d0cc74f8519b3b5fb9662d89c19040339170625842802140100653646dcec04090110809081a06601d91734823593024224638834eb813f17d42e70f802ee487193441001013ad886a10346d78b9128f2c2a488ddab0950758e),(524,[],129,0x1e83006045ede327a078072d092c0753c84401e029056b8471810102ae1802290218370ae2114239021f1716a0614e6979ab3f6ed08ee05fa659569ed12bfc430b155d0d232c2d5d8d4e400813560aeb1920c200301008294002000d00028019062e12c163803a22000ee95067801d202c61c100213bfd8422a140d021811f018a41498084410009262c00d443400802028a400d1c5e4be30448a215961c626abe8e929f914cbc144586612ff5dc02778b050254606511aae10a4b4010038201868976d14ad4302721c94d11d225b3712e11d3b4747307196a9a2d6b622f0d68e62b8f4b081f3decc132fe14fb22aa550f79a733cefd29ef9deed05cd2e74fab301bcb49f39fac3306e0c28df469c2d898e1b00808400604000220c0500010000040228a484c70e08c7aad959040f699db05cea944a0540e0783670ac347da59ff2a039aba57e33c64cc32e33040b1f04d00831110400000c0c10e100e1444000280e021674cdf9a030638a790d18ca9d0a406e9298295a488c2b010d870e610cc0082e81adb08ad1f1d62399b5b759fd28e7ff8fb00240440845000c485000252800012021841d1529081e51d0d59cc84207696134be308bb0412a4449de556c2029b84920362341656e73c03be0e71b68a3d78),(518,[],118,0x287a898d5c769e3ad8af10842853481082048c48000400083c8699102011ac73c04e8f2a4236d204408bab003691050e7f900639e1012990f54f54f2c4104a29175bc6c2d50117c6c17a0025069026194202600081080880938f6921a72280a7a608c131c508bd98042410099c08df5966c6e54e23e0080684338810107c03260004881e0884c04f210931360701443488db8782d166d412f83d24ac0788d37480174f3a54c48726c8204a80f0004a06a4874395f5061ed2e75345170ad62daaca012b0c02110979e74278328958369066e67a574092cf7ab1a006b4ad14e57c428fc8d8812acb0adcca8754420d279a256b2cd7fb4f4767ef044a0120108003004500020808004038039869245bc3208adca60bccea5008ec0d8676df02d326f8c00445407c287eb651549a2d80a0205824e547902f005000002a80a14020543128804121e49a6a4840081010700a29156ab075121b1300150000fde228ac708988d8d2f05ed505e11ad95078f3d071081050809404b84920c2a8a00002109698904c8048084264f40971ead3888be7076f5a33c0696954dcbb2fc189c9eb5f4815b079d912cc5a795e5318),(296,[],87,0x728ad9b132b56741ae3cb2e0312b054bac900525042a3c9ca0c420a61ce5a044016b23267bb598be043c7d076fe27cf15efe49259c96f2d02043401a02080410902a0336216b0192ef25484b20a718225314c3d948b8864c4c089002044449c0fe012704e25781b342643403fd5dbc095f4b1fb29860463e36820020c0641e031c438a8049c6a6db14164094f26184d68a6c4278d378d41a10c6cda4fe73267719007d697650232b7ccb318600ce386a2d45646a341db0014f002004000210400b4904099f16c46718857ae9645281e9310d9a35248300d0cb5838fa183eed3d5824358c800240840c80042048041002b91687860f530b03f749815680c48449657011228d2fb6c2f324f84abc1c20e84421c8484a4b180b70080066b4254608284cc0014c22fcb96650f5e698af343c19c854957a01b08301d91b5),(292,[],76,0x497924601fc1abe4f9415480b8548b1212da0008a59420a4489a400d0d966142bd9be8af6ce396b23a4067e6b4753ac2401a8000600b0888a2c196538818800c1555dd860069a8131070141d07d0048530b8c93d0033800f97a8f022080760c86b1e8fbbd8dab7ae16d35037a600253a4a1bbed1483588f5bc189adc0600b01daf7e7713e647f5037e024d010232633675196debd3dd771ae4390a4046af19a463305140841420001041008823469008c0c21aafa9248131a8d8aa2f2c9292c022a2017ee6792dc0804800812d6104144010234cd7480843200ab012b3857c4000580011495a017542cbd2903cd0a0249400f0088a0044418c36193022125df9313b611c311356343fbe6d2c2425a4d21aba3c0),(268,[],76,0x5bdd723d61d5c56683a1f9a7da09448006a300a00180436a34a90542af212f91f8e6f7dcd04ac01d5955fbba17b68d9c0300400a48300082a223808bd61810f707c001000ba161b143af3144440205a1e1091c0061aa87c10001c62e13f82586507cdb31d0f35f665194802986e95267780c4aaa8555bfd29d5737082a27f6c9149eaa0ccfd990a771656f051af03b260c00e8452509e1f9aaaa60c812583f2ffd4020204208100220100099c1f800769f9990ba78d813adb48d715e048aa4a8f3d87454987e589010002044806420680a5af59090a1f898817c424f0016210e93ce8195972936273a2067a2c3b2508080002c0c4882818830b0a8381331105783200fc3c50b47681ce39fa6721943278309b1a),(262,[],69,0xce7733670e195a3ec2c03d02d26c46e45448b805494811c0c5498e4dcbd5f15ae1f4d46924fce885073e190ac104819a0481c12700078b922f9180d20d49bec10166040f842a8448409c2e52061889948060088d4d8a71a2b39432bd020f7102208f3c0f88c32236072229025483e5e33af0d810f816a7b782625a9a46babfd526ca396ce400cbb7c397508d73a55caaa5bf2000000800000080203cb2e3baad70eb06a2009b045d9bd9dd32bc21de60fdaa6638299401428010008000031df4eb0372319a2890228501d29e0a3876c97bb453dd2b3f905052061f84446560202c488d03911854062b5fd0b8267432add1ea1ad97eaa546cba62),(208,[],42,0x2a593501a9440c819020925c4183d79015617f30dbfa877ff500506208400401a604e890c5b11d43363a805c9020b20a28c9e2423331adfd21c556ed0864c72c80a6f49834c1277aa883f2c3f0a69983dfbdc06c52dec2afb7e00400048003c8c93a963f19bb1291243700a7acf560144c08000080481117a3620b00103f34e2f66e72521c2930100d386491c0d44e8ad15f3cc8d851bd0cc),(200,[],42,0x185c4bca5ce3192208211231846593a04dec15323b1037ecedf6800000234005e793e30c102f24a5833d81c10810c48c0319f1465efe8a614588544400ce983fb497e47758abc9b5c413cb19b98dcee4d3fb4ebb19dfa882ab70400081008d89340681006289c44c822024281a14c028150e460134a80442210918a30009181a52c1db800510200843e6209208e428100ad17083f15b65625)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b73 : ∀ P ∈ p73.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p73 (by decide +kernel)

def p74 : List Part := kids [4480,4192,2368,2072,1296] [(196,[],36,0x44f703152104b8884a89b4457914a449b2edd05f286b210c5819084f30040928b1a4a4b206e922a0039108c1c217e7c0962f222ad8b8d9d56570001ca10d746a5668bcf28f036f563bd64d5c48002420300234391c21e118db8c552528a8240000a008087935525138304315312384b99a10e406670cc0838105ea02a5e01e7fcb99f),(176,[],27,0x363a52326a0840b092a4be532b44578fb5c330110788955c002d28808036098058223149058a646257f089f5d7a082dfb3cb79097e4d4e8d1b6308030302ff11b018037078a20a040034df7b40036ba12c11c0cfd080bc80c800282c2705eac52006),(168,[],24,0x7c250932000004f10e7f449aabbebc08000062a379233990e400880a2536e4d77b02c10a2c33e985c8f338371e227eac2d9021840000417bf149339900c950010840cee4b22c608306f0a2121800800199415f2b7b6131),(164,[],16,0xe7d42112ce201586bac60354d488ec00a821401011c32b8dd060bc9dd7401f1474da10002efc01d2874c0c20d3d1b3dd6e2d894c7611a8cc4021),(148,[],14,0x3f7c4c4a04193278d101415846630a4016a50450c2999d31179d6f5ec61700834435a15d53000082d68fc12d000a559365de7c),(140,[],10,0x16566243579e2216004888d0499b5db7d80ef562974404f08c22c0026f57f1d0a31760da1),(134,[],4,0x8b484300a5c3c9cbb0e00418e52a4),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2072,1284] [(1090,[0x9bca826143750,0xcb9a658743210,0xcb9a876543210,0x9bca628143570],251,0x56f840c2ec010cc1c48f362a63ddda2bb7f1c42030706ed58ae0881987918e54bd5e1c48058b04224010292652847000a05990670018281b14108892208013201018364e008e03a7b0ba0a3028119ba32009310378bae80c04eccc100fbd0e14f905092da136ca40be5bc921072b10b27105cecc081c012a0b85633b55239ec3ec17871e83d6542681a33a541eaf3f94201ff07973caf95be5ab1579f7024170743000041a9014a0104000a048c00080060000088018a0803058208d17b791805817a1380ccd48e0f7008a1047fe04fb31cb82480083a3a9e0c8200236601c0e068baf15232166863e8012d85d8406402bb7d52b1410cf241528c050a950484ca600e9648ec2315030ba1b34821481700321004800452140088801c05556922b3200006427b150f1802001280543111c1a02f0128011019eeec5a03e2851473c6901893fbc9c5f5eb0c0125c929385340b591543dfd18898d8b86277e25948162ea32fee5524502d26e93220a0c69c5514ba5f01122126d6781930764b12e515380e92790867946928dba718411662c56032548e8998251bce392122988f6b10e501822b5a3140cc848b2cc4353f03a76393a026058d6000c825fe02165a40d718138a2c0c6897b1926917141ebcedfe29e115d1f9a6417faa1ea42ab6cf7ee5b0eae6753b357504eca7a2c58c8e234bf0485a524ce72934441dbdcd5bb4d9451634720de92369f0d79711fd5d127c843404348bbc4020000024440014083168012080550008001000104040102080210408100001b0706f3202196d4a680277592d315824ad048991b01785394f9b013a040d10492029fd4827032006201be92892020744580d192868b1894c8f42ea02b54d698e7a60c1c8ea503a064a192d9c442a38d9e1782396c716839bc86c5074290506a35091b813080800000540000486a01888020400410089010010128010021d03806d88a49248a45c3854d6326308a006c73f5920164e528934a4a1b1a9b8c0220d0808b114d0681eca7559048158801f518a805a98c02125bca1a9ade76ddd5b6434da0f3cbbc44dbb46845277ba28de187a92cfb177441f99245de178820500ce5cc10302a4b004820408800c024485060d0000e100b28040080da0ab9d0462306152898368462a0f2ea8a03eb5254b285ea3429a282ce216c003889e0229c65ea308951b096098e1eb4903d681f102e886cccce4076aecff29753ee64b92d12560d5458fe9883a9804ac010221eca8c2ed6e6edb9eb2681a9d)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b74 : ∀ P ∈ p74.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p74 (by decide +kernel)

def p75 : List Part := kids [4480,4192,2368,2072,1284] [(1072,[0xcb9a876543210,0xcb9a658743210,0xbac9621873540],242,0x12515e8ab630eb7c8ececef491985a896058a01f53f3abf495aae3350bbed02292841f16a83e4922698903a8fd230522d748240c3737d1c5c4ecb91902d5515a6800451004972501ab15400638024a05e644a212030406c0c0211a0a14f931c82da690814442a8d6963418e01699020a8c61849599f889c9bbc9400b98538475323c54f2fc633eee16da39878e0c76701c4cd18830cacc60a16030050884014408810204604002084688000a040411000085820204a1d68783348c5239285c598a7c068eee50cc18cfa538283a1063d6143f400094a0c8440d26110bb41002c511610e0a79030e9000339a6939c0274153b1e213012882022459c49804027a1a02b208403174038c322098200c62a41d041b2c84491e70c98c1994c421510d1328e660224d14327110d37c0114a09111ed999229ff191ecbaaa4bb115c09c0beb2329355d4653907db8462fcac6debd3947094985078a2617805dc1f0620ed3161be87518e6e2c580392502b04892a36c146cb429342c1c040081a77f0b3e28849031030240778322114380ba330a48c19b753bcc5b388072b5d13cc69bdd224bc42879a7e80ca7e6b07289c81f836042e90f3b67e3a9554cc61349133e8d232b46496f60458aace6699982998b04dff3b447b1190111d9bbb0b4f03df748e4c4758df6b1207d2e31cabcc20ceedaf33950bc0b4ff258d74fd3800453ce25b5c3d11ba00c04080000304200044001002c0540000402000000020080010100000006dc5aec226e93ab45c0c7b9aba0e60c3028385899ff18420cfb14893ca130fc2b8906263c72150eba0424913ca0610d9a02c4f75c0c903905e6c5e5c15c87c806a44020971d0e11990a4a2a77bea9821aa4da82c5fe12604f0656180058440021200048082820020004000288098c02a0022049a2812e8449085968006251030f8d7d25f3590608369601a41c7e05fe60058549a05260a244221a024c45c102705031008c0e2fae522926049152cd1325502400b14a77b0a4ac9bda9249296c90b9ec605dde90884556800d4b553dc7d9ea2bb5085d02878120011700940822404bb96070010820e20018d4800251a020011c80b6521c3338223280cd44256910a381cc9865c742708ac98a4a11e0e194124479ea2009d263a15e6cb2bc69f818a3202d6d859d5012e7781c8c2024516d21a0f14042a6910676d6fca00a8eedc7402c74498e11b5726160dd25)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b75 : ∀ P ∈ p75.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p75 (by decide +kernel)

def p76 : List Part := kids [4480,4192,2368,2072,1284] [(1058,[0xcb9a876543210,0xcb9a658743210,0xbac9821630754],219,0x49b1bd1f4f8a03bc4fb79a05f611372acd5ac80ea8f485e6a8f3890040024129014aa1828b0801c1549e13281649f98800669882939435c73a144a4f548b460e86d645914c18800004000295d128a38d8c41563438d5a3d0a4d127881828a23c62293c408fb3ce80125422810805518cabbaf123663c52c9f84a63978de60fd18ebb4164b0e8ca445f05c0b0005209079400818150005a01001a006064108a803000c10118006857640c4d0c0c2649553e448f924405524310480098e88248cb0824135c01cb018810702214528609ab940c5a082c15fc006cf349130d0b812208855e3c308c5100500550822018a904014008804b848c1e420049162c4438708e219e401011c601300a9725c0b20a56056ef5d593d798f9d3f6f126029141fa43f5afc16987a1c8358bab1ad931e40007151223b3d226d001e2355a8548c0f68c6e20f025df5c9532a8665598402d05ad91dedf94ae567a8ca3fbbb745f8c3d2e77c3553a1e6c8f3c1318426e2490e9401f04aad0f425ca45122820018e9632ecdbdb39a83397c28017df14d2038178f8e729050a5a1495eca539187d4ff9b7022c7fb7c5fc11e960dd518702010a852c95dcea844e8fcdd62ec5ee5e11736df7614d8be611057af6dd7d794716ea5db5600010000000100100804000020504000a60000000800840000c06002d415d9e0b51ac448565ff001102225ea28284166542f7c0cc52313624bdd0c66125d80d88f3f6340841ec14048b2f10009e9ee104028d7435d671de010f28bcca6244ad18fc124f6e91ad10da0f568950560180909052892300008050400118941000400001800440132090029e0fe5e5d40c439f2d8b601603802549fd962ed08a1a25911b2c20ad80c8b498b109625fa892825d088022096ac925c99e68a981242b81a00e8381ed6d2384d2a110afaad8ed43f47e0ca3e07b9ac6ef179b5842805912000800c1d5c020616600060408a0060001c00d0008060a2288f0053150904044439820511bff312ce27301e7c49e172eba2c83e51849a046017fb1d066a26013b2764d1ebf047e725690e78b412409fee2afa9b6e801419a2af318a8ac5c96a060c3249acc83da3cf3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b76 : ∀ P ∈ p76.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p76 (by decide +kernel)

def p77 : List Part := kids [4480,4192,2368,2072,1284] [(1042,[0xcb9a876543210,0xcb9a658743210,0xbac9821063754],228,0x7f83c9d9a356f1f1280ab38cd8d300fb9ba8e75957b9b9824587ea31a0908d3200514002b160c283c82889d04b1a4e098504408000058084599033200e98ea2614c8e08401557062d006481d248420d5567f8702826dd939590117c5a29f1a651109c26fd1d77c96b65080b28183924c7275d793045c1afa2db476e24a970b83eacc545929ff4011e9ecc7a94130ea4109064004510000802304098000000139001c1140a4388068420000438907894290c87ca0bdcd1c03790480084b20368a603c650938d4ed1580844836818635771084a0e2107298fc00988146bb0a823281094c9f22c0a42c0e46021e11d62102400521f6e051f20074260080290200a23982f43c19081b44160084808871092011382055600905909d6ec07484854d78b844e69902466531eadf36de8fcbe1f22e311003dd1a6c9edac1c9c990606bd2066e60dcd40be798e353fc412e142005d8afc4b2f030b2d6dedcd8e54b6d0ab440d492816810b819b50416450b090698c01bfaf606001e21a898875210ba02878f5a746aa6d097c9d42a630d7cd44cc02ab3e27e8c1bdf137af630d811cea8fcffa70335bfe73c892c6c39fb28ee73b42c56dd15bf8dac49fd99ddd664e13c421602054e33602b12d88a79b3a67c6cd0794b0226d3178772d92a99d34122c35dd2337c144000004044080000200083000000001003006c00008005200200400200c5cc389005757de42b72cf56ac5fbabb4899026976b92de1d1326f143e20e2270b66fcad5ce77ceb2f331cae805e12bb39269292bdbfa2ddc151d8820999476b45f7008e5a12dcbacf0f2014de753a01a4495990d322a00a5420041080101c1400c940080008084d8b204000820003000084457b48192c3655acfc283662627451233d1a250ca3bc3080f0cf07473455a08318804a5000a308d4068fe412452502000c98f1305c080edb2132dcedb0f17f78e404ff9e9edc327f4ad029fc91f6083b797065342cb4101140156230cc040020212261385604d80c111da6b601c140859303b8c64224a0c85115832de104d928629f12312ca200949922298384828782eb4a68870d0209a426d21ac2f48c918313ba1a099b8c3b0957648c8a6908886f53e5108250dda61ac436ab2744c0de0a76427b2c0e0ea52)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b77 : ∀ P ∈ p77.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p77 (by decide +kernel)

def p78 : List Part := kids [4480,4192,2368,2072,1284] [(1027,[0xcb9a876543210,0xcb9a658743210],191,0x22b9865b332cd3c271cfd26d52599cabd4e1d0bcdf5a622984ef48849f1a3ef6021252589502a4f0a40bc4b49533c01814002200004b82019382194691583208b3c0001691903e0a289529ed59ea95dca0a11f69bce7ef445f60ab998e60565baabe2c8d2fde1e58ecdd002dc7f81a5228b6b9a650b99b0000020224240000220a000000023000480c0943100281040021a1b334b09fe6b2cb42808a6300b76647257844f004b5eec6e4922564eb3630c02da540071c86594b90d03235216c580600065215618b9c1114902481d210148e09788004147008604a23439424000519149380cc5bc340c341026dd7871c4937b122772bb4569974bf4020a4225789609f351c7f9995114ffe684751c58501046a07116f0e07123e368925f8c693d4401209224e4cf2bd0960c3456531f12f8292a6b474baa8ca3e85ffb958a2e242ef7449fa04021514ac766b7316e23b47f836c9e2c07e754e667c1c8a9620bbc4dca8cce203107a156b1259c22da3af41bd6eea72776e13ff2c456e23f3dfc9a7a3e77b713ea40f7e25451fa2b497c873ef07a6133c4280000c120000020040020010040090004140021000000000b025a00a904e33fd31d2bcc1c6840f5b2125b10e278d0d84b84f8bb5e61bf03eb6b5f78eadf0b0bcc87b47aceab00e9a96b9872caf3c03e49be5955f909979b1e5f6664aeb1397d30400200a040024204203200040005400c140600402048818465ea36b65e1079a31b898702afd43940c6212c748e08790c66a0847233d425e51d0775ef3d085d4e80e3ce7e3a144800fefc6a64ebd8b9bc805a970c42454814de4f88c63d321ba00020122b44423042267140710445082102a420a3024868a7fe0f5ba03651986110193b142200632d78062830f80709f0cb256559a0f73ef362383d395b0b530b95495cf0069844f303d25e24f4d8077e1df351cc45b75041a4c59a879dc9),(770,[0xcb9a876543120],124,0xb693763a494ec0da4d4093926d52852504344211a4a13445e1c2989420d6a08e94b980e4100090a0a352728980147d01ae4e324525b1e11bb49cee5822227dd704df7816947b06aef8cab9a9d390044010800381040080021280400026609ad82755422892a728d6941a4e0c975b1a8b50d80ee8dc0179057a8188c9583201664184b140102a401914040008049f4109c0106b34f9135a68931981879e71a043abf1e85d51f421d138a2c09132648534de07e4e98f648ade824ce38b19fffe5107881bbf5c914e3ee1fe8009ab101be3052506508cf4297c0354ede3eb806325b38d2cd69fe373dece6e6c8e82b57d8ae89e889d28da4970bee626a0ee78f0aafe50e5ade50793c008091000a01020000200000400000005570acab0dc49fcb504f8efbd120b328114c47941aa9e5744d9141ac120c9354e4e46f4b0e15493ce29df2c5687d015a0289000111031895081203080004ca1d870a8ee0a086322004d5480b5298005c5040286838a642e2254006acb70f93c44e388eac8ef0cf13bbabde180208201056d4000280882101120012205819cafa122c1f9154398fa608f895e97a1242b00f0f91d8718420d469f7db833260f8bbbc41462ec474f87a260e),(672,[0xca9b567843210],153,0x429fc5f82402b7a4ef7360f4dab9b7870a20d6c17173229b6156916120040555083f64733a000a47040ca04b4096062dac7d414b2048c400c8c7cef2cd2e1ffd2999538057a99e5ec027bbccaea50a4abe5c6c4398f3aaa988f9af0a6acf65e000124208804062040216080d140800003048829e34d8831d120e90c060cb70753b49e5a2491e3248456c11a5861c56401d2c00c9d2462129440a6948194165c0b06ac44408594428c1762060d8420b6047451022c889141a8040210340ce459b7b7ce681259af17c065d90842c5ba9a021eae4e128037271536450c84042041090e01918056dde29a1d8d54e85078848884d193288089d11201160651016e32d66452155c1988b42118916634975365d20374b9e5122a9a9e0d8ffe4c9bdb94339451c3de0ed6fab5a865e65be2eb6fb588d70cd5ffdd1845e2c75535a599f2278df1a27130200e1100005094024042008a0001010600000b49a804542542a0e85690af0895783060100a2824b000a4f1039a0928ac50c818621404247249d256245544e1c07d1176bb6699aa098f028638d0e200009808000800480b80c8149920810201020cb69932e8e84a2bdb70388824b10eb1144841024ec3d0004a453044101289c04822db34613ce13c5d12d542832b73abe7ebe6514bf934993601030a100401abd14801341294b04ac40411480d3a3ae454070a025b71417485a74880b9461052b03942c3eed51d80a660c619861fd027398c5337d70d305c594019af533df504f683f867e6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b78 : ∀ P ∈ p78.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p78 (by decide +kernel)

def p79 : List Part := kids [4480,4192,2368,2072,1284] [(656,[0xcb9a658743210,0xcb9a658743120,0xcb9a658743102],164,0x22f06db8e6fde0e6dd166cd75dd54eaaa179761989e000104959060aa05a8c1a0834bb048201658060411ef0b320459c501815105f44000f354d890029c31aaef2bf20953b8d23f0aeb9212be9210649e9d9d44cad3e1037c2200818eb71b47175ae869f714974000400040040088800c20008042282482a0020023b1409fb914b5e117341907d3e21550204462c0892e3180ceaf9baf14072285755221839a20029cbad8030480001405134a120841500001440284000140010d34153090a0ca1c9572ead3cae23ad13bb9c3b3d3374004186c99c992e053b2f0489509258a0c560326414be0111932658b492f7f22522e043db05f49a0c6ca59cbc7e25b677e282a002185b34dc4b22ba4132a0a71a5600e0b2c254c9cb10ae07282657db2f302cb385e53afd44055d002117f440ff9d8156815384812438d01a35f96f6e14125bb1199e7fe2f9f566a27fa5bf90e3e39dba57c145a0044c17a423b0004900000800108000010240001080200000c082a25b27a1e73eb84084a9039360f044fc6e60a08714d23615c8c3f78b20ff802196e0e80d0e4d131a2465e14f0884691c11dc972090675a044ca08a7086d931283911000000004241502000e00c0c5040080040a8400ce1cef44890022294c930370910519412124442c06c22a2ce803802ad8cb508c1e0861655d5904dc22b9542076018f17dbe39cf4e0c8b6d20daa04610c002a00b78083080286445c8002308a2f126491ea3e940dd00177446d459390328b00204104d187cf2286e0c88d698ed505c9ac820db1462482800d3a4cd6fd5992a3a78ddd306dbb7a327b6f855f66),(644,[0xcb9a658743120,0xcb9a658743102],147,0x1e69dd4a72b9625e7936fb242fe58723594f57c140400904c363cd0ac10002c100897a03c1035670e4154390840606839d83054a5092834465f0c56402b4981dd1bd78ff055cf480a403d70ec99a4f4ed34894123f4eb983bb3c753c200004e010cd459d81c0100a19e80aa020913ae2d742744447484102f4861442d88911211871b4c01038406801a06ab44580081543001821520ebbd104160a808e00054300905401889a14200000d9612e06660fb44388a841594664911c71c0fa7d4ae8055ea2dccdf548061a156126ef404cd58a42154036c4089291bcee0b66c84afdfad283bd8d3a99b0b8e46540817c431a36225c202b04d26a3fe569bf775ea8d4e27644847c5bbc5780dc40d294c0fb132aef8a0caa83d9491c5e2979c9430f0558fcc5d183acc9156b49079f4d6f2aea3155be028134b3e061803000210000000a00000000000010800000c48121a843f1835e0c0723390a20296bc89328b221416aec8c1ac6071428a0ea84947245431ea52ca50163b910133914c29954338cc3f0411800900402141000b0a44500c480021020438c4589ec44b06cbca80b63098126e92c2916139954832957af01181048cb48c590300068fa63c9cf87e2affb62ea65b531b6758f76741c20901ac804881060d00041b0ac8884a0a8202bcd48829926251105da96016220a5004a70490340884460021e2e118b402943e82e6df406d1a3ee432a8e2a6e05ec92e9528aca9b2301),(642,[0xcb9a658743210,0xcb9a658743012],146,0x1215c6a465378aece0cdde172dda077060e702e1347e0b42808d402dc222b405402082a1524700c055210f882f440144404aae84835403f62a456686342d4efa60acde4a11265d6cc49e6415f19e5b863155f0e45355e631e72fab40000144001c0280a0254008010412062908433c752622582905c71421a483a83164301042d753000a3616c7144503e527092458052a79b09845046006f48014149c50a28d0008c40402992822415600c3a84048081300a0e50072960a8e3325e3f3a6c875a23a41b9287920e4d994507430e69354025cdfba77a384a0425cf0c0b128e65d62894290ce90e304a784cf2085ac18d9f81807c51993b44f962e052b637362f5e3f9bb0c638766911a90eabc1cead087a4446ed930ef1ed8a017480a997e4061cbd34129c5f0e218be8c49ab900efb32091ba9074edde8810000082020010000001000020000002001c93152ad32927835e1925253795f7915266544a5797c30354ee0c1b8087b929d6a21041bdddbcc859e29080263ab0319e4e31e63d004802040030222000f18200000a004100902c44a9206ed3e174c1c19e27ed2d56a2310204ae108f124ca5810b60c6864a650b1ae0128d120334d6cadd319d13a5d99c1a29e067b177006ce60221a03080110c900a440954500220022080772684801d2b80c2050888a84b23720f1391d1c92d8e9e68b5009269804be201db30959eed6bcc9f1058e95d9e7040a4a14ddd2e2101),(580,[0xcb9a658743210],136,0x33024070d4baf86a2231c956d6bb0da37b3f0a25084b400b1220b004e37982a641c34085daa52094c40c0f0e1318844411b2049a3e762623b4a9fde21f3d08f94df084210f3c749caaf5046e92fbe47c759f787d1520c68002032100600b024004004c56832848283e2ca0de621f50442302d02329089657086f74a0805a8b84a0977810b180044511f044100a229743ac4d82000833032830ac0eabc791006818003250d1064cb846cfbeba47b64cfe7d66940ba7b011b6305e7fdeca3321547062449254080819088c330841c4203e4aebb302700e43d7efb013ad6eb31d098b0911c45222814e3756944186a04d19b94264411f56d03c8ee38ad2cbfdc4ad40b66cb5a284d9e95bd42e4d28bdd9259c4d46485daa4e14f44df4ad8192edf33d100000802100200a00000a4410000000006aa8da3b0cae1cc05c5e6412a8400871f1c342040fca9e9a20c0227590a6432b628d4912885e4a259d21c08320a0063d00722a281112082c04032144ad108058005050588648415740c000daa8100378a1ae8107001722845151e808921310003f8529a7a287260bd3ec1762fc791945e229dbe58dddf988dc0d81e0d1404004250e15a083404769200030700e0e2e04fad2c1a25a30b8b89472c9e0a33b6453478b3b33823c4d76b8a0fa240b5a8209b9b1ae0239d7d5de336680),(578,[0xcb9a658743120],131,0x6568cf5ec0b56802580cbce09c3eb739910494f0a015d63968890050312849de08486941c0c50508d24e94252182e2c40b540380bcb08f89848be90f61d8ee6641131272a8d14eef57841decf99edbcbce2c504a0820021880044202101c8010944c41f61e1342a0aa7b0429008860180550428a049c25c2004a421134178da91028840103a84212342240007c0280602880e9084a02d68db1221140a0042cb1224f624cb04ac9e89da149edb5e8c88c9d4ddb2bb4dc6e611a72264a1159921c0168c92888cca081488d363420904f8e5a10418485e0cac07e8419561269f5132bf8524f5ed62ac94fec9e35a14b36ca8751eff518508f8e8e1a14b5a2f688da79eb504f9d3ab16ca24de89b120d5c09cdf05e0bc9eb24000000810001040004400000100c01100e025b691096870b0f45d5c46d8c2890070ed9e53a830360ea46554ec4a74ea348d6e2fb13114a608c5cc2dc0b91a0dd2010d400c060842028420c00120508010035212d4442077960e3a455991c0e57839d182ef86e3c0f740c3044f515a09e912459004fa7b0244b7766167a806837c0d0048890d304082a2447012715001090908168c9800b5ada2914168a181689cc69a9a16d8e4007325d4906a652ede4a894e2b360162169d876ea1a7109471ede68733),(560,[],150,0x31aaee3709de98b8736a9dd27a501805143fe142940201631c0c12398000401ab5347b600020b407a1b83084803310a206d10522081071971d918e295cb49af6777b99ba8e24ca8c1ad310fbb1071c3b559919c3d4bc4b5ff649a65fa06480101104215a20c02950010824028042040801471a18ad709050771ab04a8863f10a16641bf29c786aa8600170752a34e01da3d04a198b63d23048269ac92a0bc46801020a1fa285a6c8258120d961100902902454e9f18501446040db011c23b35c3a97f8f041db8d0e66c94650423e65a5e638d8231f6051a983c34a030612c8835aab8c8120c573c332f3292a843893539529229ea1a8492a0dd0aae4b17f968914d92a885f5c839a083b4b6b84ee56b201d5aba00018a21f4d62e1ee933ba2443b25bb9fdea40a43606b517fc62c2c4ac4b7d7a653221b56c0bcbd44c078d02201010000020001200000400200000040440047e89abac2d1d4694a30b04ff62a700604e96547ea23f926007d60814339dc0b506cc83a1393270d0ff54f64bca52db2279d4f810a0a28ba7719130080004131800000001401201840000e00990104b5aac209c818fafcac487206117ec08c0c09442129e0c7049ad0380e2c365a0e1806576e882fa55c6ea188eab417803bb200e88732c222810000401f00a80db10000434015003a10510039f8008903b0070823c344301b02971fe766464debcf3459af731b5515165666a4e4032e10b90db3ae6cb983c38305714f2c5bfa57)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b79 : ∀ P ∈ p79.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p79 (by decide +kernel)

def p80 : List Part := kids [4480,4192,2368,2072,1284] [(548,[],138,0x39a5fc2e165123212ca3ddca3c1748eb273b14bccb740d9903a100315924286a40082420808800a0089b07a2330904d0a50e591244d7bb0e68ae01c2d56ff72d48835f244e1daac2248bf4308c9bffa1b0378a56be0ab01834c8314413020050810003c06005818651d04c210479302d4007a9300246309698f46c8228a022c39460a165db0060c924a30400080106d0411698d190003804d60871dcef589b02482ca80048984d808a0a78818046e86a49df454775deab192903caec920319aa2841e114339c3d34b622358f2baaad345351c125be43e871a5c2bee98c659946846450a47708f2838a2e248dc9084105db12919c024868c56c18b4e231fd0c2088cb849cfef514118cac34962d7b45e13af8063720905b160125035f7f05ba44a13257624e30094840c40301501302000401a000000002a00cec06870381133f40063e0410827655574310339d844008020c26b0612585345626d8d80c0f22fa01b021d6e68046673f9be430a7100200c010400a1e820096000802023282295a7104e9ea05381559d253c4b10128b0088200428a918850039a041d0b0488c677fce4baf0d6eb80c4109c4b5d48460da2cb4101512c11021c1aa870602449c040850d2ca38890f92c28d9158386524d04c54c07e10824052004fe0e4378df90a400e9c6bad6d7649025cd4509512dfc18228ccec85),(546,[],135,0x2978c955e9f1077522e99bbd89e50593e700810c0d82762ec15098a9a8d01a59845f8ea44004ea03005048c080820ec248f4437c2823351aed2f26470f906a016072f869aede2444a4d53a56c2d3fbf79305433d880000201851048460010301028c0410050e087301c00c76340a15f0810a669456410d850c541c21240e303281d034488a13aa015138280831270a8c52942e188240b1517d000d80e69cb008270847210e0040804cd88551e0998840163e0c7405ed3c635241ac6214b38300c780d8d31ec16358c13b50aa10363b22d970dcb145ee53124bbc100f6e7f2790b1f521b4152307e0716c098eebcb0ddeb424c3072e799cef1c96517b39beb000d5ebbb12bc54eb69f42ce7028e890c06f6676bc3b79cec745727bc99b3ba8800008000100004000210002000a0820080ef7afea8489bd05c52c3a6a4b4a471b85602d5be6a0990681182208700d541c5b58e49fb3085334ad41b0605b4de02ab8849b05120499048800b8120140000910100728d4db3240d0247a0ec3c033550044d2708a0932249241808c18146a3fbf9a90bb8300ad8ef8120ac3af442120f13e08d9ce4ee0a04868111158229c02003004018db18016266d2f94c8032a01001c0f92f4841c7c9c3b7c7597a07c206f9d48410721a1594f6db18ba3161e2b3121c74c49c598be4cc6),(532,[],137,0x7fd1eb1a653d30ebba1c252ba83a76d2a24c28543404ac88404a41004813c454a2a11800c040c18902d70a1c4480d218850e2e31223b1d0f7402cd50cdde53eaf8c972e97856840ff5e279197cee5d7994e8d6e8e490001082040200020400010c930c2308022264d71c199ef990b0479f4032104873880bc3239506c03ebf3260ed00010061047c520080604018e91469150d1088114101420410a44d96f308318a1049160af1090f0a54452f2010c764c0fd54d41475ecd90c3560244f1088683c891a528adc5024505b4a58c18c4b010380136a90f7f2ac8a8183236605142ad89bc1b7e07d9c48227ab9142169d8437b5c6c4a9ee13cfc1b71daa181cf4efaf6f1b9563fe9c76c4c0898fbd47a6a8a36672b84791774a1c016fada7fab23d7c36000000000001009041040100003000000000a5b6cfa0300ba78920ce19d6245ec2e1c68ad161157c3808ed349d072900802b96ee2b843e79929aa8c6451b9af2c1fb2928a0240102200102000000a410300018144200613218e8591caf7d308c92409aa12488e270f79156c215044ef2164ba17a894a8600f95c06044378979f0e6de77b23ad2427a8129a821ca1448d020ac1840234c000045c562286010d45b142600f24ca859f9a25515159871f0ca882373861b37d10d7c4402af1d42ac87949f021652060047ea53a3f9682),(530,[0xcba9876534210],125,0xf98174d30fb03ddbd135693dde89434906dd02841a4e11540fa4ad9100f1a006080548c50987015182c0016068521eb97024c909d35936534704d8c7f4880ad0bbc9d02abcd6485722cf192760de025210584006a46c602e4008218080838100513943cac488ce08e22c32035b932a48c025b440c0a69061d53416c614ac498000211f615260a1807d2b2740228ca0f1ee7704e448700264168641fe9d364c239dfd295c93f0b500ba35f835096e3eb51c4d31c436e565440d35c4b2840803bdd0032b0f8000fd5b76415853128d80011e67a331d66aa1d8a30496c1b0e1bdb7e9181701b5ec407d326dafe116e6c45f2496e345a522b5389189e4af4b704aed0fee1fccca5509582a8000a0604861001000800060000046080d207cf898c02c0950a7fc7903a14c2772978360228ef1ced28e237db386551a5a1f2f6f2855d692758938403752a34002084c0000200242400800426c110c32ed841dc6a0b1a0a8601304ec8063864208a082e0c5904220e08266046834a04e3c1df1316945574caecc68812a0132624e14ad00098060a02c05400c202400c1071287d031c0e8e09bc1cf928b61021321b1bea216efe9c09f833460e502052464120b20d036362043848d3c),(518,[],117,0x11830d2750e5a4d505d136631398d603b0410c4248282a00494820140044a208e780a92a9628c8042ce0470c2b031ee86c3a15bad5d30b0ebf5664ee69fb12981c9b70daa8d7ce0418e2040043404044c28120ac204584522f8d4540a9acc162602a8870c1c0451cf3c124c42a481d2680e08408e30504894530a0a28545c1140350a000d41814c022b0821190b20a244817b5b826c8dc3b90412fc7deed128b3760573d0208bb96aab014d12c2306b2a76c8a2682032c326a2867fa650d67041a393fc5e41473d20c30a71cd3415de44d8a38a00d1512deb15add24c946edd165566a5c14852a9a158f4346016c8f587267dc52c9fb4295cd421040204408000000002400022001e950d4a514b82f7c836e96480c914441ac830aa9ec766a5480b1a7634e125d6db30249158b1cac80c5a3999104085430000400220a1040961028371a254839c34f9e0e0d5483450205aae04003e8a022651000601a32b5ca5bdba3dc54f8122e7fedccadabc601100212124215a0222a5588100005374c2d0f6ded40d2242d01150de1a5403728652d7797e321ea65769d5e809c7d8a8ca404cfb2f8489a17aff),(515,[],111,0x5ce64ce6f094f36a7e7c3130837a11604ba2b5c238110313e01a406b182e40a89403005d88080309700358ab69ca5d662152e4801a42926fed6af384928b0512c99ed6b7d9e61239004808000142082012c42812d201ec4aedd6d47140b6525626a43618440c428452565c03106b0a23c008422847040a2141000843429875030a862036aba57dfd8f3158318ac0d804ebfe7d28bce454a7b488b781622a594320c821a86145ec5524e838b9587d1463b4837180178903fb1cd210c1d3b435cb1c0d5ca5d9ca243e1fd762e9a456781948ab057af59a80d73c187f772a4828dad28b57061cb2617649a13b980020001060080804000000000281162eff58084b8e8774fdffee9a700e6af6987a4947eed7e7eebbe0a9a20aff6092231d888c081b83c1c804c401001000901000002000002c106665f904b0ce0bb6529e62ba18ac0d6a93ad6533a50ef139e88373d807f82dadb1726bb4fccc7e0c063981002a9a1404280028a82800200431d3a0cb8467289f20010fa42608f2aa538a07501dfc407f4400c728bd78238d2354f84189bdfef),(304,[],85,0x137794226c8236e9b6c166221a9008263225032d8c122b010aa2ca08d24403150f4d6cc5e35adbf0d6606c612d0cd8227502d3de8b500901040150300001b802619636c4e01e38ac823905bd0e9c4fa390dc6d811c225b950450884824b8028ac1035590110da29a1382a65a500011c7be9afc45026800c40f1724ed4b191c87f6e92e12275a14f04ab9809e98a71813e179441ab1714158fa21b81ce5da456977b9a9fd92112529ff179d69f5e9ee1eb4987844d7300010008111000100c02201680191a41650d1e10c412a1b2447180f5c964424846e1392e555af4c047400562020804000296800a0144ccefb1496ec041a52b882250318a362d48544c10b8c61b23d7f9da65db56610044e06868c521a16112261cd87c24315222e0e107965274160166522975c151c00c636566b8882965a3),(290,[],75,0x128ea196277d85d72ba304501b20090e74a1460e00ac981c061022c23e3d67ee1182f51f93f5fbf2f53e6d439f84b5a05041020a8100150909a5c01c22a945404cc56e1441a180e3bb095a881004993aca0a521a08d4296850041c8494a2698bf55ced10128c38a084aa381807ac0d138df8193a600d7baf5dcf75bd009481c04f11c3561e3c5455054635853b0ccf39cb890bd744e495e0645dd7dce3e934c01000491000001140318178c48c283ce492e0d8be92412a044d987b0c95955a721190665d658846201048849080806a41380da2c108c04f0054640380840408b45439913b0cae8a98410628a06881154428272050e32266055202cb13f0c86a8cbf6efff4513788e6a8616560a2598ac4),(274,[],79,0x4ecac77c3db8c6d49c471ace027c04542789282400403a06e40630690fb5276214e60ad0e6d986edf8c1c85715e4c67deab2686471606828001b880300121012088451480f720e201234534da591d382c025a203d0220083d49a478093b842b93620566d46f66bcf2e0f51d8130ab72903f18018a8230942682a6055a043100d38580ae1015def8c81c007095d608e5fe778f6879e23b6d62d58e153d8a45c4f9407e2f51af5a36e100000d60000051008085fd01c03dabb0087262c28efe4a5373cea94dac1503421016fd7d37eab9020a20214278010258107b480d09420351100101f1116478c019600290264e41038affb5884a3b00501968208c383524053245892318238b15b4f1a0d8e4cfd96cab0e2f018f60065882829dc04544),(259,[],71,0x6367b662c66783b97f022100318da1842c01108c720864acb7a291118296e7ecde6a9d4557894ca89ef7455984810c64011000e3c6168165132850a2285188804e46c2106c50e7f80d740174444000880da4133d063416a06b8d5bcc992f269c3b5e430032414e607436eb782491757397279a7251a8d42e58e026045477d33324d4cbb178f3da5288ae7741bd417d42335631f4e6261c000002000000800001d117ca81305e002976abb270dd32354acdc7b9500f010a92c345e10468800480204000a8640ecf7008b307000ae25155c93b68e5f87029aaaadfcafbfb5d000920101050a00100560c26171b542204d06620159a2e3138fa7423212c233cda157f1),(208,[],39,0x1b429224aa4983b7979368a08010425c6be06cc95aaba05ab0110a08045a9ceb03755410068ac492b0192984988c0d80f458e3fa9fec74740899e864396751262e85955de4176d4b562f59bcd1b795e274b713080880000188c6c9810ed045ac581e1d0a10c0420110000218445f08e261081cdc509764a4d8b714100ca00114d6c2233c986d0707e302144004e),(196,[],34,0x2cef94da224921204541b315ce736c2d71ddf433090001441082d50231048dc3b2d41528084f222071c41cda1451a500986c31ad95c413bd9817036f709eb1c1184bfc7ee45eab3f018004800c0438490846b6b37609ba2dc7502b800029c5038c10304300b07db570f46970000201a1dc71158a65bcdcc5750560),(194,[],35,0x7372e7ea51b540da85091324a440c5c96ed4a882e7f11818809014a04029381c940511502545f94083140046f9dc322dc46a29d2549d00b0806448a8f6c98b86e9caf169a1b69e38c8603080000001a259f30385712042e229aa5ead802244510981b4618c6b064a20911b64978201202911a759aa111aaf0858a6b662ae18),(176,[],25,0x12833a402e2527e04120ef93444b499a008004f2ae941040cac145402d495ee07b2d24003fc4fb68ac1b00a153d6089e73e2ab8c6dd0300003c621c6306f7218a8e0430402586468453c613125ccb9b11019064621e136b20d7920),(164,[],17,0x1d6c5055dfc41141c08caf8a6290449c061460a1498180d962304354e5655e190a6f308c200006a8dc0128d67598b001a258d0182f20150c201bea684b93),(162,[],18,0x36817a74694021daa83e84704000683e28cc220044050e5dad2b91c3a89051191cade2caabcd300004b952472538d8420c026c310e209f807710520bc10ff3370b1),(148,[],16,0x9f102915968613313678020269a3a5f70118386ed0dba537345cdb404865417fff78080036c027f6328040029a29997f96a80d07e0e6c5c0882),(146,[0xcba9876534210],14,0x25bf208e61cb4dbf40080a48165000032d30dd4b21524c33a456f7372dfd04c8ecdf3136c428811188205fe700c7c443c4a62f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b80 : ∀ P ∈ p80.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p80 (by decide +kernel)

def p81 : List Part := kids [4480,4192,2368,2072,1284] [(134,[],5,0x1a262330460174cb1a34730445e0a012810e3),(131,[],5,0x420c3601e5c172e0fc41f062ba03afc016e4),o 84,o 82,o 70,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b81 : ∀ P ∈ p81.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p81 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keys_eq : nextKeys data5 =
  p1.map Part.P ++ (
  k2 ++ (
  p3.map Part.P ++ (
  p4.map Part.P ++ (
  p5.map Part.P ++ (
  p6.map Part.P ++ (
  p7.map Part.P ++ (
  p8.map Part.P ++ (
  p9.map Part.P ++ (
  p10.map Part.P ++ (
  p11.map Part.P ++ (
  p12.map Part.P ++ (
  p13.map Part.P ++ (
  p14.map Part.P ++ (
  p15.map Part.P ++ (
  p16.map Part.P ++ (
  k17 ++ (
  k18 ++ (
  k19 ++ (
  p20.map Part.P ++ (
  p21.map Part.P ++ (
  k22 ++ (
  k23 ++ (
  k24 ++ (
  p25.map Part.P ++ (
  p26.map Part.P ++ (
  k27 ++ (
  k28 ++ (
  k29 ++ (
  k30 ++ (
  k31 ++ (
  p32.map Part.P ++ (
  p33.map Part.P ++ (
  p34.map Part.P ++ (
  p35.map Part.P ++ (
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
  p46.map Part.P ++ (
  p47.map Part.P ++ (
  p48.map Part.P ++ (
  p49.map Part.P ++ (
  p50.map Part.P ++ (
  p51.map Part.P ++ (
  p52.map Part.P ++ (
  p53.map Part.P ++ (
  p54.map Part.P ++ (
  p55.map Part.P ++ (
  p56.map Part.P ++ (
  p57.map Part.P ++ (
  p58.map Part.P ++ (
  p59.map Part.P ++ (
  p60.map Part.P ++ (
  p61.map Part.P ++ (
  p62.map Part.P ++ (
  k63 ++ (
  p64.map Part.P ++ (
  p65.map Part.P ++ (
  p66.map Part.P ++ (
  p67.map Part.P ++ (
  p68.map Part.P ++ (
  p69.map Part.P ++ (
  p70.map Part.P ++ (
  p71.map Part.P ++ (
  p72.map Part.P ++ (
  p73.map Part.P ++ (
  p74.map Part.P ++ (
  p75.map Part.P ++ (
  p76.map Part.P ++ (
  p77.map Part.P ++ (
  p78.map Part.P ++ (
  p79.map Part.P ++ (
  p80.map Part.P ++ (
  p81.map Part.P)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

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
  rcases List.mem_append.mp hP with hP | hP
  · exact b65 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b66 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b67 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b68 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b69 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b70 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b71 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b72 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b73 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b74 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b75 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b76 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b77 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b78 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b79 P hP
  rcases List.mem_append.mp hP with hP | hP
  · exact b80 P hP
  exact b81 P hP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_five : ∀ P ∈ nextKeys data4, P.length = 5 ∧ ((¬ [4480,4192,4120,2368,292] ≤ P) → ([4480,4192,2368,2072,1284] ≤ P) → P ∈ data5.map Prod.fst) := by
  decide +kernel

theorem finish_up {l : List Nat} (hS : Shape 11 l) (g0 : ¬ [4480,4192,4120,2368,292] ≤ l.take 5) (g1 : [4480,4192,2368,2072,1284] ≤ l.take 5) : Painted (quad :: l) := by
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
  rw [← e] at g0 g1
  obtain ⟨P, hP, h⟩ := level (by decide) hS data5 data5_ok ⟨P, hP g0 g1, h⟩
  exact all_done P hP l hS h

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H2 := by
  intro l h1 h2 h3 h4 h5 h6 g0 g1
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 11 l h1 h2 h3 h4 h5 h6) g0 g1)
