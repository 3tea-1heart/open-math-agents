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

def data5 : List (List Nat × List Nat × List Nat) := [([4480,4192,2368,2072,1184],[0xcba9658734102,0xcba9876534102,0xcba9876543120,0xcba9876543102,0xcb9a876543210],[1044,1030,656,644,532,518,304,292,276,262,148,134,22,7]),
  ([4480,4192,2368,2072,1168],[0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xcb9a658743210,0xcba9658743210],[1064,1060,1036,1030,648,644,560,552,548,532,524,518,304,296,292,276,268,262,200,196,168,164,140,134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,2072,1156],[0xcba9876534201,0xcb9a876543210,0xcba9876543201,0xcb9a658743210,0xcba9658743210],[1058,1042,1027,642,548,546,532,530,518,515,304,292,290,276,274,262,259,208,194,176,162,146,131,84,82,70,67,52,50,38,35,22,19,7]),
  ([4480,4192,2368,2072,1044],[0xcba9658743201,0xcb9a876543210,0xcba9876543201],[1034,1027,530,524,522,518,515,304,296,292,290,274,268,266,262,259,176,168,164,162,146,140,138,134,131,19,14,11,7]),
  ([4480,4192,2368,2072,1030],[0xcba9658734120,0xcb9a876543210,0xcba9876534120,0xcba9876543120],[517,304,292,289,276,273,261,176,164,161,148,145,133,21]),
  ([4480,4192,2368,2072,304],[0xcba9876543102,0xcba9876543120],[268,262,208,200,196,168,164,148,140,134,84,76,70,44,38,22,14,7]),
  ([4480,4192,2368,2072,292],[0xcba9876534201,0xcba9876543201,0xcba9658743210],[274,259,196,194,176,162,148,146,134,131,84,82,70,67,50,35,22,19,7]),
  ([4480,4192,2368,2072,276],[0xcba9876543201,0xcba9658743210],[266,259,176,168,164,162,146,140,138,134,131,82,76,74,70,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2368,2072,262],[0xcba9876534120,0xcba9658743210,0xcba9876543120],[176,164,161,148,145,133,69,52,49,37,21]),
  ([4480,4192,2368,2072,176],[0xcba9658743102,0xcba9876543102,0xcba9876543120],[140,134,22,14,7]),
  ([4480,4192,2368,2072,164],[0xcba9658734210,0xcba9876543201,0xcba9876534210],[146,131,22,19,7]),
  ([4480,4192,2368,2072,148],[0xcba9658743102,0xcba9876543201],[138,131,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2368,2072,134],[0xcba9658743210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,4192,2368,2072,22],[0xcba9876543120],[13]),
  ([4480,4192,2368,2072,7],[],[]),
  ([4480,4192,2368,1312,784],[0xcab9875641023,0xcba9876542130,0xcba9876542310,0xcba9876542103,0xca9b786543210,0xba9c863475210],[584,524,208,200,152,140,88,76,28,14]),
  ([4480,4192,2368,1312,704],[0xcb9a658732140,0xcba9876521304,0xcba9876534210,0xcba9876532410,0xcba9876532140,0xcba9876532104],[280,176,152,28]),
  ([4480,4192,2368,1312,656],[0xcab9875642103,0xcba9876542130,0xcba9876542310,0xcba9876542103],[584,524,280,268,200,140,88,76,28,14]),
  ([4480,4192,2368,1312,592],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xba9c348675210,0xcba9876542103],[524,280,268,200,176,168,152,140,76,56,44,28,14]),
  ([4480,4192,2368,1312,536],[0xcba9876534102,0xcab9875643102,0xcba9876543120,0xcba9876543102],[518,276,262,208,196,148,134,84,70,22,7]),
  ([4480,4192,2368,1312,280],[0xcab9875643102,0xcba9876534102,0xcba9876543120,0xcba9876543102],[208,196,148,134,84,70,22,7]),
  ([4480,4192,2368,1312,208],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[168,140,76,56,44,28,14]),
  ([4480,4192,2368,1312,152],[0xcab9875643102,0xcba9876534102,0xcba9876543120,0xcba9876543102],[134,84,70,22,7]),
  ([4480,4192,2368,1312,88],[0xcba9876543102,0xcba9876534210,0xcba9876543120],[70,52,38,22,7]),
  ([4480,4192,2368,1312,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,4192,2368,1296,1096],[0xabc9638457102,0xcba9876543102,0xcba9876543120,0xcba9658734210,0xabc9846375210,0xcb9a876543210],[772,672,656,648,644,518,296,292,262,176,164,148,140,134,7]),
  ([4480,4192,2368,1296,1064],[0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xcb9a658743210,0xbac9821675340],[776,772,672,656,648,644,592,584,580,560,548,536,532,524,518,292,268,262,208,200,196,176,164,152,148,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1296,1036],[0xcba9876542301,0xcba9876543201,0xcb9a876543210,0xcb9a658743210,0xbac9821076534],[776,770,672,656,648,642,592,584,578,560,552,546,536,530,522,515,296,290,266,259,208,200,194,176,168,162,152,146,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1296,776],[0xcb9a876534102,0xcba9876543120,0xcba9876543102],[208,196,176,164,152,148,134,88,84,70,56,52,38,28,22,7]),
  ([4480,4192,2368,1296,672],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xca9b567843210,0xcba9876542103],[296,268,208,200,152,140,88,76,56,44,28,14]),
  ([4480,4192,2368,1296,656],[0xcba9876541023,0xcba9876542310,0xcba9876542130,0xcb9a658734210,0xcba9876542103],[552,524,296,268,200,168,140,88,76,56,44,28,14]),
  ([4480,4192,2368,1296,648],[0xcba9876543102,0xcba9876543120,0xcb9a658743210,0xcb9a658723410],[560,548,532,518,296,292,268,262,208,196,176,164,148,134,88,84,76,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2368,1296,592],[0xcb9a658742103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[296,268,176,168,152,140,28,14]),
  ([4480,4192,2368,1296,584],[0xcb9a658734120,0xcba9876543102,0xcba9876543120],[296,292,268,262,176,164,152,148,140,134,28,22,7]),
  ([4480,4192,2368,1296,560],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[524,296,268,208,200,168,152,140,88,76,44,28,14]),
  ([4480,4192,2368,1296,552],[0xcba9876543102,0xcba9876543120],[532,518,292,268,262,208,200,196,176,164,152,148,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1296,536],[0xcba9876543102,0xcba9876543120],[518,296,292,268,262,208,200,196,176,168,164,148,140,134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,1296,524],[0xcba9876542301,0xcba9876543201],[515,296,290,266,259,208,200,194,176,168,162,152,146,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1296,296],[0xcba9876543102,0xcba9876543120],[208,200,196,176,164,152,148,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1296,268],[0xcba9876542301,0xcba9876543201],[208,200,194,176,168,162,152,146,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1296,208],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[168,140,76,56,44,28,14]),
  ([4480,4192,2368,1296,200],[0xcba9876543102,0xcba9876543120],[176,164,148,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2368,1296,176],[0xcba9876542103,0xcba9876542130,0xcba9876542310],[140,88,76,44,28,14]),
  ([4480,4192,2368,1296,168],[0xcba9876543102,0xcba9876543120],[148,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1296,152],[0xcba9876543102,0xcba9876543120],[134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,1296,140],[0xcba9876542301,0xcba9876543201],[131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1296,88],[0xcba9876543102,0xcba9876543120],[70,52,44,38,22,14,7]),
  ([4480,4192,2368,1296,76],[0xcba9876542301,0xcba9876543201],[67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1296,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,4192,2368,1296,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,4192,2368,1296,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2368,1296,14],[],[]),
  ([4480,4192,2368,1184,536],[0xcab9785643102,0xcba9876534102,0xcab9567843120,0xcba9876543120,0xcba9876543102],[518,304,292,276,262,22,7]),
  ([4480,4192,2368,1184,304],[0xcab9567842103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[268,208,200,152,140,28,14]),
  ([4480,4192,2368,1184,280],[0xcba9876534102,0xcba9876543120,0xcba9876543102,0xcab9785643210],[262,148,134,84,70,52,38,22,7]),
  ([4480,4192,2368,1184,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,4192,2368,1168,1064],[0xcba9658734102,0xcba9876543102,0xcba9876543120,0xcb9a876543210,0xa9cb483576210],[644,536,532,518,304,292,280,276,268,262,164,140,134,28,22,7]),
  ([4480,4192,2368,1168,1036],[0xcba9876542301,0xcb9a876543210,0xcba9876543201,0xcb9a658743210,0xa9cb483276510],[642,560,552,546,536,530,522,515,304,296,290,280,274,266,259,200,194,168,162,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1168,648],[0xcb9a876534102,0xcba9876543120,0xcba9876543102],[304,292,280,276,262,196,164,134,88,84,70,56,52,38,28,22,7]),
  ([4480,4192,2368,1168,560],[0xcb9a658742103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[296,280,268,168,140,28,14]),
  ([4480,4192,2368,1168,552],[0xcb9a658734120,0xcba9876543102,0xcba9876543120],[304,292,280,276,268,262,164,140,134,28,22,7]),
  ([4480,4192,2368,1168,536],[0xcba9876543102,0xcba9876543120],[518,304,296,292,276,268,262,200,196,168,164,140,134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,1168,524],[0xcba9876542301,0xcba9876543201],[515,304,296,290,280,274,266,259,200,194,168,162,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1168,304],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[268,200,168,140,88,76,44,28,14]),
  ([4480,4192,2368,1168,296],[0xcba9876543102,0xcba9876543120],[276,262,200,196,164,140,134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1168,280],[0xcba9876543102,0xcba9876543120],[262,200,196,168,164,140,134,84,76,70,52,44,38,22,14,7]),
  ([4480,4192,2368,1168,268],[0xcba9876542301,0xcba9876543201],[259,200,194,168,162,138,131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1168,200],[0xcba9876543102,0xcba9876543120],[164,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2368,1168,168],[0xcba9876543102,0xcba9876543120],[134,88,84,76,70,52,38,28,22,14,7]),
  ([4480,4192,2368,1168,140],[0xcba9876542301,0xcba9876543201],[131,88,82,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1168,88],[0xcba9876543102,0xcba9876543120],[70,52,44,38,22,14,7]),
  ([4480,4192,2368,1168,76],[0xcba9876542301,0xcba9876543201],[67,56,50,42,35,26,19,11]),
  ([4480,4192,2368,1168,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,4192,2368,1168,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,4192,2368,1168,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2368,1168,14],[],[]),
  ([4480,4192,2368,1048,1030],[0xcba9658734120,0xcba9876521340,0xcb9a876543210,0xcba9876534210],[532,529,304,289,276,273,176,161,148,145,21]),
  ([4480,4192,2368,1048,532],[0xcb9a658742301,0xcb9a876542301,0xcba9876543201],[304,296,290,274,268,266,259,176,168,162,146,140,138,131,19,14,11]),
  ([4480,4192,2368,1048,518],[0xcba9658734120,0xcb9a876521340,0xcba9876534210],[304,289,276,273,176,161,148,145,21]),
  ([4480,4192,2368,1048,304],[0xcba9876543102,0xcba9876543120],[268,262,208,200,196,168,164,148,140,134,84,76,70,44,38,22,14,7]),
  ([4480,4192,2368,1048,292],[0xcba9876534201,0xcba9876543201,0xcba9658743210],[274,259,196,194,176,162,148,146,134,131,84,82,70,67,50,35,22,19,7]),
  ([4480,4192,2368,1048,276],[0xcba9876543201,0xcba9658743210],[266,259,176,168,164,162,146,140,138,134,131,82,76,74,70,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2368,1048,262],[0xcba9876534120,0xcba9658743210,0xcba9876543120],[176,164,161,148,145,133,69,52,49,37,21]),
  ([4480,4192,2368,1048,176],[0xcba9658743102,0xcba9876543102,0xcba9876543120],[140,134,22,14,7]),
  ([4480,4192,2368,1048,164],[0xcba9658734210,0xcba9876543201,0xcba9876534210],[146,131,22,19,7]),
  ([4480,4192,2368,1048,148],[0xcba9658743102,0xcba9876543201],[138,131,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2368,1048,134],[0xcba9658743210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,4192,2368,1048,22],[0xcba9876543120],[13]),
  ([4480,4192,2368,1048,7],[],[]),
  ([4480,4192,2368,304,268],[0xcba9876542301,0xcba9876543201],[208,200,194,168,162,152,146,138,131,88,82,74,67,42,35,26,19,11]),
  ([4480,4192,2368,304,208],[0xcba9658742103,0xcba9876542130,0xcba9876542310,0xcba9876542103],[168,140,28,14]),
  ([4480,4192,2368,304,200],[0xcba9658734120,0xcba9876543102,0xcba9876543120],[164,148,134,28,22,7]),
  ([4480,4192,2368,304,168],[0xcba9876543102,0xcba9876543120],[148,134,88,84,76,70,38,28,22,14,7]),
  ([4480,4192,2368,304,152],[0xcba9876543102,0xcba9876543120],[134,84,76,70,44,38,22,14,7]),
  ([4480,4192,2368,304,140],[0xcba9876542301,0xcba9876543201],[131,88,82,74,67,42,35,26,19,11]),
  ([4480,4192,2368,304,88],[0xcba9876543102,0xcba9876543120],[70,44,38,22,14,7]),
  ([4480,4192,2368,304,76],[0xcba9876542310,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,4192,2368,304,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,4192,2368,304,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2368,304,14],[],[]),
  ([4480,4192,2368,280,262],[0xcba9876534120,0xcba9876521340,0xcba9658743210],[176,161,148,145,84,81,52,49,21]),
  ([4480,4192,2368,280,176],[0xcba9876543102,0xcba9876543120],[140,134,84,76,70,44,38,22,14,7]),
  ([4480,4192,2368,280,164],[0xcba9876534201,0xcba9876543201,0xcba9658732410,0xcba9658721430],[146,131,82,67,50,35,22,19,7]),
  ([4480,4192,2368,280,148],[0xcba9876543201],[138,131,82,76,74,70,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2368,280,134],[0xcba9876534120,0xcba9876543120],[84,81,69,52,49,37,21]),
  ([4480,4192,2368,280,84],[0xcba9658742301],[19,14,11]),
  ([4480,4192,2368,280,70],[0xcba9658712430,0xcba9876543120],[21]),
  ([4480,4192,2368,280,52],[0xcba9876543201],[42,35,19,14,11,7]),
  ([4480,4192,2368,280,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,4192,2368,280,22],[0xcba9876543120],[13]),
  ([4480,4192,2368,280,7],[],[]),
  ([4480,4192,2368,176,140],[0xcba9658734210,0xcba9876542310,0xcba9876543201],[131,42,35,26,19,11]),
  ([4480,4192,2368,176,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2368,176,14],[],[]),
  ([4480,4192,2368,152,134],[0xcba9876534120,0xcba9876521340,0xcba9658732410],[52,49,21]),
  ([4480,4192,2368,152,52],[0xcba9658742301],[19,14,11]),
  ([4480,4192,2368,152,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,4192,2368,152,22],[0xcba9876543120],[13]),
  ([4480,4192,2368,152,7],[],[]),
  ([4480,4192,2368,28,19],[],[]),
  ([4480,4192,2320,2120,1284],[0xbca9846375201,0xcba9876543201,0xcab9786543210,0xca9b876543210,0xca9b786543210,0xbac9684327510,0xbac9864321750],[1090,1064,1058,1027,770,656,648,644,642,580,578,552,548,546,518,515,322,296,290,259,208,196,194,176,168,164,162,148,146,140,138,134,131,70,67,44,42,38,35,7]),
  ([4480,4192,2320,2120,1168],[0xbca9846375102,0xcba9876543120,0xcba9876543102,0xcb9a876543210,0xcba9658734210,0xcb9a658734210],[1064,1060,1030,648,644,552,548,518,324,296,292,262,196,168,164,140,134,70,44,38,7]),
  ([4480,4192,2320,2120,1160],[0xbca9638457102,0xcba9876543102,0xcba9876543120,0xcb9a876543210],[1072,1060,1030,644,560,548,518,324,296,292,268,262,176,164,148,134,52,38,7]),
  ([4480,4192,2320,2120,1156],[0xcba9876543201,0xcb9a876543210,0xcb9a658734210,0xcba9658734210,0xacb9746385210,0xac9b746385210],[1058,1042,1034,1027,642,548,546,532,530,524,522,518,515,324,322,296,292,290,268,266,262,259,208,194,176,168,162,152,146,138,131,84,82,70,67,56,52,50,44,42,38,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,2120,1030],[0xcba9658734120,0xcb9a876543210,0xbca9846375120,0xcba9876543120],[517,324,321,296,292,289,261,176,164,161,148,145,140,137,133]),
  ([4480,4192,2320,2120,324],[0xcba9658734201,0xbca9846375201,0xcba9876543201],[296,290,259,176,164,162,148,146,140,138,134,131,7]),
  ([4480,4192,2320,2120,296],[0xbca9846375102,0xcba9876543102,0xcba9876543120],[262,208,196,176,164,148,140,134,70,38,7]),
  ([4480,4192,2320,2120,292],[0xcba9876543201,0xcba9658734210],[266,259,196,194,176,168,162,152,148,146,140,138,134,131,84,82,70,67,56,50,42,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,2120,262],[0xbca9846375120,0xcba9876543120,0xcba9658734210],[176,168,164,161,148,145,140,137,133,69,44,41,37]),
  ([4480,4192,2320,2120,176],[0xcba9876543102,0xcba9876543120,0xbca9638457210],[140,134,44,38,28,22,14,7]),
  ([4480,4192,2320,2120,164],[0xcba9658734201,0xcba9876543201,0xbca9846375210],[146,138,131,28,26,22,19,7]),
  ([4480,4192,2320,2120,148],[0xbca9846375201,0xbca9638457210,0xcba9876543201],[138,131,44,42,38,35,7]),
  ([4480,4192,2320,2120,140],[0xbca9638457201,0xcba9876543201],[131,52,50,38,35,7]),
  ([4480,4192,2320,2120,134],[0xcba9658734210,0xcba9876543120,0xbca9846375210],[37,21,13]),
  ([4480,4192,2320,2120,7],[],[]),
  ([4480,4192,2320,2060,1282],[0xbca9842376510,0xcba9875642310,0xcab9876523140,0xcba9876542310,0xca9b876543210,0xca9b786543210],[769,656,648,642,641,584,578,577,515,328,321,208,200,194,193,146,145,138,137,131,74,73,67]),
  ([4480,4192,2320,2060,1168],[0xbca9842376501,0xcba9876542301,0xcba9875643201,0xcb9a876543210,0xcab9786543210,0xcba9876543201],[1027,648,642,584,578,515,328,322,259,200,194,138,131,74,67]),
  ([4480,4192,2320,2060,1160],[0xcba9875643201,0xcba9876543201,0xcb9a876543210,0xacb9542168730,0xac9b743286510,0xcab9786534210],[1027,644,642,592,584,580,578,530,522,518,515,328,324,322,266,262,259,208,196,194,148,146,134,131,88,84,82,74,70,67,26,22,19,11,7])]

theorem data5_ok : data5.all node = true := by decide +kernel

/-- Children of `P`: next block, relabelings, number of labelings, labelings. -/
def kids (P : List Nat) (l : List (Nat × List Nat × Nat × Nat)) : List Part :=
  l.map fun x => ⟨P ++ [x.1], x.2.1, 8192, 0, 999, x.2.2.1, x.2.2.2⟩

/-- A child without completions. -/
def o (m : Nat) : Nat × List Nat × Nat × Nat := (m, [], 0, 0)

def p1 : List Part := kids [4480,4192,2368,2072,1184] [(1044,[0xc9ba785642310,0xcb9a876543210,0xcb9a658743210,0xc9ba567842310],145,0x18107531f485293b647f091c8b75365784f1b1d60820020e221502c44cc008614e6e33fa2900010cb4680cf0521d40069a4010c86200a28b06a300fdf104a4054083903064938f29c072c2a9db2e47d3c415a879f827189c1beedd0308000002010000080a00008004208008103021f6c31cfe4fc90028706a0f44452458e387392b04672806d025b447ad0a584115a56a304908100f04f4542b9245004183080c30af03d23061205984c5e836951f0b1a1129c3a878a6d29efcb84f7ceeb54e4c96db66396c93643464cd907921bd2c11fc21411b74ac422c9f81090a6b049c00be9145721d29e7a55420be5613ac51c0917680f554b5bae1240535abc87b3f5f4d8571bd3387d1a71f4a175137e40e4880a99071ac8d5ad35b65a206c540d0ee9d077d3e1bfc9f6771c1663ef61d93a72f364ec4008000040200000080c20100000000001004182e8740b479c336980c1a212530909610c0c91af80a7d04e92a58cc65103878ebf313f148c4e5f66500cd214c44be0b4e0d995f1548120a08120028c0190000400001220802010462c220107f2298e160b6d683694833104d5d102555c036c5c3b82b0529d4802075bf6e00afe8af723b4722703bcb8743ba8064c5b438f111918292420120294308e29a080440140a16243102005c9a03a8581200a0c17091f4e830b1a60f97c675e03210b4e2255bd8c4ca8e8291a519a1107bd27a418de3e93403083e723f),(1030,[0xcb9a876543210,0xcb9a658743210,0xc9ba785621430,0xc9ba567821430],125,0x9a51b0f3d7463ee2f8fa40fbca56b0990474f60406b843018a82120c25142023501802d98a0907e1a9404c9c871a7fc46966d33cf47d94cad143b00f5578b044c06bd4ce8769055bb2f19b454d6f6008000038808001a08004800880c0241f2f379008b9f520818301e73a205cc4cd548081821f161144048c504ccd9326721024a894e100d5020f1c01120006484f088a9950233112ca05001147caad74ccf1959359600148c3a3feca9fe500609e8d1753121c0d2a9582d8cd0d05eac84f1b81ca13d725db93d86f7d9ab06d384831a9a4315ef42af10100b6805c282a1308188163c54275fd37370f45a9679ee881b052b58daa7f04b84e9a09833b7c344af1e50534e44d5c7c66d001020014000200100100004800040024734ad218f8406d4eb3faa808cac183f1344500945431d33d2206811072c074f9b0f297ed59634740fda82bbf13c6010c804001a0141860810901060101070008117c3276483ca93281260e66a51c8086c0a483d2c8204d9c2d0651b507dc3ea6bbbfad9fd48e3f31c8e47171101fc2403652020060247439400908073201015c414f0a6012041a34dbb22741def139b94470cf3d821da1acef291759403e31a58dba37275410f88ac9b6e4),(656,[0xcb9a658743210],168,0xc74515a5e9f13a6c62439c5940a32520a25406380616ce206916d04020504e522048009e32c3ec6a0304c801d51081062188a681adc4a54500cd1c0394d4d0b5022a24e91125513cbbf8c601d5829af87c3090bca22c989818767838a0acee789f8687b6387167614a0409c0020080a080201040000c0ab012c10801c213989419c451531b305d4209cb1361020c36663628acf3303f94ff124123810d014261c10aec10a4682124c10e00200163a36049ab08014854a0648359a1900c0280fb4d0898141d2244c21c10030f105820406c123747eb3a11e01865427958984f20129f0979d6535e43ba0926f4f31408e7418bdc8733b591011bd7d1c48ac967d0b3c5e03211b0681759c10d560bc6bc68a9c50606cc081092a90c3a444b1eda826628ed42122ffc91878b54a09e664adaea47f426ad75c4b865869733c2fb433436586a9d6f1006a04e1e96cf1fa048b82f32490b2b66d0eece4e3d4e7d68b820e897bd957a2000000000a00000000005840000200100800008005f857ce3110a3c855c2f82581d0a8f3c972a01975348b8f576015385d3deb69a12b1ed0a18c21ec2a7271d2610c10b1f867851285a509be50c88e0046c824980418002058a41014a8010906200909000201014503594464948303ca281510641884e2c633bd5c4ab8604ae5545704480f22440840008380c0b268b212a2ca31d6553bf89cf4a630559fcfbb0e95c7e3f6adb4840302001040422c05872c403c00141a02a10a24840a90006881b201c222509389425708848840214a1804cb02563fc8573c1ab3467f3ed9970e4241b9b7b069e015bd2e0710810540fb0b422f88a0c0e0928b556),(644,[0xcba9658743210],150,0x3eb8e4cb39a80619e2f23a0a3ea3d5b6b5c78c9bc1082a04008ca00199d688a50110618a006100bbd80001fdc84f890825d0208a3019979e55d151b555f252cd2b22f406a4747d8944b7f7e7881821794418f1def682b636740ba9bb4a2910020000012208090033e00109961900124c4c331626d3e1314ac9cc206ca3812613e6a600089a82a076005f3922e4011c04009064061b1216b012e824502cd114008d85318c1c4c9063b0a12c004946210c11070108aa11808e8106112711df9bc1c68fdb4676829fd650c6e046d759b04929a18465210836459f141c2515d14ab61cd2c34721c1c4ab1b300a4fab1887fe1ffe44dc9acde43f488916630754cd761d0c85e016822b0bd523f7858045b4a887d215e1be24b9e026ec017c09acc079cc1f31188e849313ac245cb4bfb8e748967581863b16ffb1f8dd9370a43ea504824a90800000400080844408000020060000c4705085ce1414acf04024ac94c9c837808a0aa4da10963981e30c50e7028e76363c1192e41e1a6550586dc7c420850e0a3051d0f4e657e410000010408e00e40020081632000211005480289074b04cc39021f32808000266d4239200442d2a0020e71a903559273418859780eac225485f89c0abdbfcb192c6a3d9cec58a8635e34802003a00d00c802022407ea835060828a00047c4f31110b6844541640e05490b61030c5e7eae15d9166735037a094f56772c2c7c0820078644bd320c0b8be20668298452368e06966d39a6),(532,[],125,0x1e614107b4986808bec3b2f4155c06c688044800c6c080000d1d905484613419a54926d9c0b1a05a97135051c8824829f90ebaa00b6dccb3be3839ad607dfddffd5ffab6eb0b96a585d1c5006e2f083228001120420420a422811d80180b3844331626a8e6d0ba4ee99202230d0010044329a7ae1c70d4621e301e80d4214102a04094001006108855200601183400609c3b0d1e48087b29149685b71356d69ca453e24dc5a0aba9069409dd00e60d1bfe4bc197d522a1948a23254d13659281eca9a30bd2ca5b51421c7651c6e0c090d88d3921f6b2a871291ac5b785401a7431991456152ee888ec1acb246bb48b4a4396e85338cca8562d886680de81cfbccdb75bccd13fcbfa24b540100098080500100000900400040005841cd93411d715417f383a013e47a32989618050dcacab583fc2d022ce2d3336c0908a2e518e0df8eec7a201a61d60001405633884400000000010b01150a7d851c0202140352f238a135a64240942c84c8520120041d25395d80121a05563d9bc0fb51b890386860501e9c6739102c0941050568042000540f04409004240880f70610a2868b281f81d8597d0b1db9529d89ca7676a5280e3f04d5a87026410b35b02dc3ffdeb36f529a01),(518,[],107,0x2eed4d4bc973558b89f72bfc318a018406809b0066da18850cc8e42e8b460d8c10602488e74204e342af22a15b4f9574794f4a67352cf4ec1ee50cef1cf93fb168d5c701800040410448240701044cc014cb4e53c4cf46487e1d4f02602d0904dc0650600e40417808086c0205741211440a06080500d82342ab1121119630bb167343a0da829d35b2e91107917588f75706604482270194f04f2c11d015f42b0615da3e84e6a5626cce7eabd8fc69302833c03d1369aa25882862107368109711874455a6e923887b140e29ddf4ed101ff7ca7fe6990b62adba27fe0a9666f4a7524725000000000010301022004000005a7a89a308d18158611174265ac80e31f2abba0d2721425855469822607cc9c073400400c7dcc51d2242882d400000001420b8000001a7865013073cf1c079688e840d4264c240ee3940a38469012d9bba0b75bc953e76756ac96c921dd010008004961449548230084a40a87408d72d0c5214678878c212f97f756f04e37312fd4154fdfbd1e1e7ab91338411144bf391109d),(304,[],80,0xf2e191d8e7d468b3f16ba8000c61811034a61454506bb10044264210c10a055ca51b89deded4ac0c19c2ad707d4839106102109405100480401e0e096808c04b123abda131340429a24478528100519014f06608c70389c54034cb0f1085284c040aba01bdb19faf3d22a593af2c6f9a7c247c47024e24a1582c03df4aa95eef1744a2a60f8a039a8c2041182c4fb30d831e2f38b0bebd32518aa8e094bba4267418d9aa12b24449fbee8000002100040000440063d89b42a138bb5f3259726c63922c3914a2194a60c0d64223c9cca998323001804436001001900a054410a08160a65e2c5481062c0000a3210a41e0148e6de6c7637111362201213691090c86440000b284084014c2000226133c510c01d13a886dc1028b748accda6211a0f78c),(292,[0xcba9658743210],64,0x49d1d860192835ca59d3a30cd4634349022818020a909096efa62fa4fbbc44a23bf39b84cea0a1f140080308101802342ac77c37a6c03d08b59090c30764f84980450b7e42441c4a2012e4812488e191207668f636d9b50bbcf141821dab0ae55c3092a4059c24294182ba5c6a64621e23b1384c3321fda493275bcb36f3ad2cf099a55a7121eb6d00800008030400003539ee900841a855ba206ab04042da1b2b69faf2687ac94700221000042802829d49a20c7a9100205bd9c1038097300804089116429fa233880c84241a0a000212e35a1241443250c02b5efceeff8a017292d38974913d17)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : ∀ P ∈ p1.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p1 (by decide +kernel)

def p2 : List Part := kids [4480,4192,2368,2072,1184] [(276,[0xcba9658743210],39,0x7e7be334f9a440028534830dc8b1818e0615c1abbfc54747a08403800006c448bcb05cc031962d0640c30169511e69410c568b2b1e4a17a7c9ea2e965c5ca736f1641ec41cc5b44af791a40443103f760472970104000000e1d021ec0b52013c20ae2053346a70140230381f93731383e201201b0e9af9592a0b212220188180a989ce3e5b552ba1a001b0a42c4),(262,[0xcba9658743210],12,0xfbb008616df6057d000ba0a09d02029ec218100feff790be7da22010dd8a4c7110a6ca45a6211186e8c8384),(148,[0xcba9658734210],0,0x0),(134,[0xcba9658743210],0,0x0),o 22,o 7] ++ (
  kids [4480,4192,2368,2072,1168] [(1064,[0x9bca473586210,0xcb9a876543210,0xcb9a658743210,0x9bca453768210],161,0x15cd951e4b9c8e9f714741130e1eacf000e3c5de08a8218a49288b4a90d1166a494c8488308420d003a887121860021283813440034839ba24bce596b9abaee3602a1ac6e4eb038ee74c604e064dbd814500cca1fc0346a7697b27b86a69f79657c6d99bea2e820002a9208222144803130210000480c030c2402a9a3489478c2ee11bf4521c02522137906416641e30a85530d77342e9ad18102a424ec2c002402dc880ad029e6a08d820c20a5c980082583a79501103820976a0c2a892610c0a0182d6345040c246b27350c6e467b31bf665b890eeff61d50461d7aaab45a5bbc5061f24431ac0be431c48d22ca90110e9345117a11d1249862831f183c9119cb9a171c8432b40210b9056cece2143422909f0b3d163ab9b4658f9e00baa471c8aff9528a50132efd0c6f69aa9a190122b449bda93f3386e70289fd7dc20c05a199cd9c2dfba51e0e040e57d1f83a00f180189d3f4108040000002002021000860000202022040000014bac804296e95aa6a5b5241abcee68cc41a381313c82a7c190e29a12599ac25181a021c30e1eae7a387a3b2cc9e2ce9f3836cd3f903370c288310497828880008501d0c416000104060100402804236a06a9ad2a0872068450d3df045c494e5be919a80aee45d948d2b3088622413586101116e3c55613241ccd514af9a6ebf370d40313478aeaac02b384ff32569002042420814194180004086d2c2c682442984017449d61e012520181a528a20000a9486858922d77601812286c732c0a0af7734fd0eab0564c30192481bf70bb4dc5e8f4dc18342240b86766f8275),(1060,[0xcb9a876543210,0xcb9a658743210,0xbac9281673540],183,0x5b13e95261f5eb84da3cdb1d0a1afa2431d574ffc1363a980c09917306520495ba1004d68a81f0307452dcf8602c0104801008924132d48b998010e24805991242400332a0024c5ee5ea2c7805063180758d514af0a9cd1348e02c2600e10250e572811cb83cfafe4774da445e86c14f934b008002814080800022c02000b04610022140c404208088263048542c024d6f827207f615025c89845a360030482d3c4be10261c1590474c66a99084717c1189c438a09a95d024392de78040063e07914161048193b2054463a824104ea4018030d256a380f0082028c254d0810472180302d970eb4be55e2b0244e64d9d459d0e6622829cc7d7a0cc5b87a563c50b1c8145c81b233b28ec1203160c808604e5b67ae0a1c68142e16d48c76ad88864095b5da213f34230f2427068739603ac095fe16259e0668990e70615d352a8288e8193e8942d5ab2cac52b20a5be9845a2b01c76c93a83208833f80721a57e451be8444c215d40455648659d8978f212f8b5d77b4e50f85f530c30f91b89a081fd9420b6b0804000436100100600400000d00003040000000801003ee725ce1139670a61516447ca55cc1903d427f48e9c5281084ec85039d033663e7f7fa0164100811c954006eb8c7310d3ad6037fa2042e97f7ea821f06004de65430707ce0812011a006000080009010629e18504a00200001a8662a7d88103c91ab66499e048218418d182b90335e9c85308cb86d205c25cc0503802a2a30060210179652613800476348360ceeacf23c15c4564336b8541f71eb291f0f72d0020018601a1003b30a00800004008008b412040dec184501ae083188ca1099c9fe995520d08d0411980760050a6068255f7cbd3011236ea64348968c233ff8a2eb9173f05b40c901fea5397bd607681956c0dea01a5894a9418b341),(1036,[0x9bca473286510,0xcb9a876543210,0xcb9a658743210,0x9bca453268710],143,0x4a6c0db4631f64ef0cd7809f727c8dfb9ebe8b2729d302fe4800540e92950608680005c081b08800f003667340204885c048240b6037c96640d633ae1e80c4714c2ec859b39c42135d9340fe97f4dc4825840ec052dc774d5aa010040380080100012140a2080300211800104a3520b8aec5a4150146bbe80006b14a755ba22ab047da70b03a4a2c70c513bb130450d9b028044481a8087704992060f000a5d800448687e55000090b11d2c4be100c2c04007ece578da5df849b08b0c7f3dce7cd4040594b91172245c5d2a7b07a37e242204c1c1e0064c1b0a3a5cdfe7d079b5013e882242d9afe235e00860c002465fcd70d6a198fa28f42dce1652fcdc2422f72068661291779a89eb3e156b00a71043e052fe8c0d8a4b21178028a53d305d7d314096f78b302c97fb9b2898e07b700300c0103108000000501030c0214040081e9136575409221c82824cce1c053d180701b7935cc99312cdf51132a68e18a42aee521be28679493436901646886b4e404c91c142a5000000011504200800c218130087102003a451e020000553038eac624ec978f11b985096787951608aa82c9f90700113b9623b0fd16e3dd7613aa4b20e9123d01d67cb36441e5384323102c0210080200340a052ec24a3072d138304d0500572adbac93e3b1824860030055d1c7ca000266d573b5731792c0baf84c14a8da77621a6a126a6bc31ff59e086b0a120db)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : ∀ P ∈ p2.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p2 (by decide +kernel)

def p3 : List Part := kids [4480,4192,2368,2072,1168] [(1030,[0xcb9a876543210,0xcb9a658743210],164,0x602bd187e1a393a53011bbaf86b33bb0f78628ce6405e12182c48db800204f44d134051e340491262392a029a750b0243be1190b926c122a0c89108c00c44487e53205d9e48b1961506c630baa43fc207662500bbd260621bc91b07e822a4f564e903c06fd438009004080520058440548428002300a0010040800cb600813785ffa793ca35a1493042d5ef06c1e5ec83073880a253a04b8d0b3a52c5d8125484b0af4360a4e8314428020183f5150004c13202c0508a33b0d1202823196e00e1c0a802a11048d5c29ae70084e150673e783af68a7d91823b31a51062084359d3f9197eece26284148f7661078866104fe9d95d66623f5a3da5e504ec7002816fa4138ec8110b222e79416c4c0530b0b93a43cf45ecdf46be2a9b65729096255fabb8b4be0c92551202e9601f72419670c98e1b2b414e75ec4076bd5b4b5536d17458ec0893915b590a2c12c9e03485bd50c11712aec390581f3cc5b600100002001000000c0000040001260000002010018cceb451a823253f0c55752331c484a6c6c4828a610bda55abe5f46c92e8ca022f1e482db91a008ad88e62ad936c3393fd160630097aa9920b86405e2290291c083a884220006808209022800884408c11448460362c443a907070131d82b4d57301287604a143c4a251c024190be705d6cc2d4828f24ba3700027489e1beddb815f5ce50bf3d0ccee28f74325b1c5481124c15004444020d351130454080a1000405cb2002cb12844131014608a2a4d9a32734257fa4820ddd7dabd2534bbbbd50a6a7cb7464bec2d2dbf82ca2ca382262ba56befc308746c102b2d5faa939791),(648,[0xcb9a876534210],129,0x117d321248c235fc5432d9c4c9ba2977e381878d404d05ac8c280028830e818e1216341005d07920b8e322eb0a783218b459483107678980123de6bc9e840535363a26a4fd5ffc59f651ad159e7efb70ef3820001082208452084060001c087208a1ce4c939ac534c2d28f4d1b2178c6d3b05523424545186a204a073ef898c01402008df9966c12a3ca10c09a06a07a8876df090314c0e4821ab418a2f08ec21005e4abe54f936c554297a161f11984c2a05c12001ad30012c50d54248a231572130c1eecc650426891f5529980e311ad84581a06c41b8732a739c061bd1d77a25a02c5f85c044ef08a838e4016e904870c9cea3b1d08fbde9baf3710ff01cb6b383c73d754d7c5a6412c77f017b064c0461001101440000800401000002408404442ef71d0cf83d2ed53e42d3125f81909572a0008681141c8674a15f74245698ce6a849bd05a9b2ccc70435f1096846a375000a1e4220042050420080824002810857381084214160d10853b7aad7943763128c5841019e4549eb61c55001541c3948c85b49a9141884850cde330235f0b0de085ac2001400b02200e47a803ac004c0888092b6846c0426490082830009cd19320607a8a535808a098ed10a469028783618c68971796701723a14d0e4252366),(644,[0xcb9a658743210,0xcb9a658734210],152,0xb8bedf3202460f37e7e1bdfa428fae2c35846f5c479a006062c994a2d6baad210049e08611ba00b841819389242a452844420438820b510a40aa702f4424252f9797bbea147e90351d4fc82a0c73cde573979730e54f3776ffb0e9879a54d430208010808489002010d04a070003184200004202660e276a02facaeb270000f6a88234dfdb088a0ca1546b50c1876825b128048481b129a372942640580b412c02c248088a232532408b418049190184c02211190c85c06510900993542688fdfe10258b8678cd77612dea1fe4504f5873c11263042b6073e3f27a661672147600164030b70b4ef8aac7411e032578691acb89bce0857b16bc1548d52ab454fc999589ecf83073b76b4899d12b84d85746253249f0c143add691e751f7c95f723030c8047d3d2eaa25a530536994dc89f927f2c299db7e241baac67775b90570169b0102000000402011888004008a00000400000400ace23e1b09c240710129da358a6363bd2a93f62484bbf8a01e2c255399ae34f3e5b96441cb23707dc4c70e98ec132d221c256f6d3103cab33f4006102606a042c68819900016040000041208ae712c5831192409336060f1a85080a41808d4b308c110e901980800404127c0d06e5801a1d39684c9faf6917dd2a4ff9228d09ffbe258160d16208c5a89526a22c047402910200804c81712219a02017008915c342899d60fc991703008610f054484bd0caa02e9023b280d03a95c2b0f286180699f1473409419f8521445ed9230229068),(560,[0xcb9a658743120],131,0x139300bec4b40c821654e6b97f53f64ea133c4b829a99c28202684230019840085988500504a84025baa27608b1845508625a399e892269fb49cd907776a4d8fa27294e344f13fc152be020c5b7e27ae08212000000280b22201c0001000010040201893e914008130ba02433807f91ec2b02b2cb0e084852103b80416b821d31031700b1e0802c5641030000432f8156a0230008004b1a0034820cfc30880ed52003854ce71315bcfbd01204369d847f7df5792265b3c40ba684ae3c900800d2e486438e397b2660a9ab22e93da1c9684cf22f8c3e70a02950638783d8b8d04c04004638abac6de8ea74cab8fcfb7bd4c77f36a678e7001039ee4ca4342c8f36975b91a702b1e411dfd5495cf6eb91c5a3b9f00435c913000020000280201802408200000e00098e16984b6e2ff1b0cc87292ea1202ccd01b196340035da4082d40824a846c07bd64c0dca9702b9e950ee4826ff36e0cee009015400b018004224010000143224034eca055029ec6f07300f17074930233f8c12900d80058a1c77230a0ce3a00329c2fd5212f05208f7b73e098f7cff3a0c7900200000323654540c86043d550c8a090541e1eb0830015442281a385500402a122cb432c77c88e49a094c7087744a088fc781f3f5e4ca91406f9e7d8a04461aae3),(552,[0xcb9a658734120],124,0x152a29e830b70a8aed992492c10b8772800ae10c8a0d88ba802101310f6311930e00a1264700141750cf044008c0488fb3b95742b63d6a84e71a397ed6bc479a8bf86c507402d029e62a56f933b008c1384004360101680068800602083330245a72889724a1641862a0811b5d431407899389e81a8071154d01ed0716c80a5044184240585300a0d400c44a91384a08ac4843801803c4409b21a81499032327209daa8312b3007fff793e6a4875b772240062300c358bbe351c025a70bd42583b55d843111416bc062446798a6a8d1a5f30d6b3a6dc408c10928175258741b82f692c696365418adc041da2414e4fe6405285cff7a0876724f628aad0a4fc42809c6bf713240c8000000020000008000c827020000003b53b24b8ceb5e43a023248a05a2b2e4966754143049dc45283008a41383b44f10676dc0172502c1f07587467f166c9050071301048008091480440c4e042642d20e8c09046d0342b39b3c281524268f20a09c311913c64308219111aa438c9d7f0b9e0fc2cca8a2d77ee48dfa2084290016860010450015b000107804c4a8060c0589965982b820d090281dfe26ba2210e2840ae535b3a9d8b2607df4047b8cc39acef9a3fa41d590c1ac),(548,[],128,0x95ddc597db5f7718980e93122f6d2713521325a0e04c619005020810b35210722c24d0141311944c8abde08b0828c608a4d2d6bf7046746f48f3213734355f490193e6a1074b7c222df6ad1ccb25221b8260000440401070082a40122064041009025a9080a28a0884c0a50d4613b969498be9aa38bc430e8004ac418b0069c245135018e04db5606c631140080c0cab1080a4c61192080e820066b1f463e1408729ba7a0e16f0cbee5ffdf5dac6769c3eb7de5380748050c468e4840c156908408b3a2f54cf2327f970eb70b6a1487ee868a0b4128b2ae312981eae98dcb102f647e82ca3a04220d4010e0ce3aed9d5b8864de58f972e98f375861f1bda587aa0a94e2513b58719b69aa8a29a29b933800a000880000c0000000410401090003dc50d612eac216e0ca831e0086669ab1b30c58252dcd3620af34b0817490d3c5530dc7413f3d09e98ebfba4ae8504e100000018811401008010140001100000f7678ae54c435045400e88e20a27d78340f912041e01ccc15740c9abfa02f9cc28980f3822ec67e1a27c55103119b0024860c0000880a083a80201160005c050241829acb019515806d198a9f1400a8fc10dbfdaa41f117097f8362fef0e7b5d98ee12f19f47d3766cc362d078e03985),(532,[0x9bac423186750,0x9bac423186705],134,0x3cfa21236f1fa60d289729d6c66e399819405a10165b18005361c1986924ab973030449429a6018c38a270289e016851812900131bf55d07c7c33dcf3530e7ac7c97872bc2bf378deba8ea78606ea27e89b6e97d4002089000d0080040802c00002001004837c249868037cb0690320d608917d19252fe817084e29354f116e10e4cf517ed3a640046542808c0444400871401950004414f24608752cc64a486b80201b023dd8632ccf95683bd69df100609096ba0eb703830289a53399ec14d4aa41da09c80edfac40f52b23264c92d2e0641b550994dc5160faf906c8e645a696ca38c26e69920c05057c54090209c2fa2e96654c4f3c3cf384c6802e5f4aa0fbdc6f5138c47e255575fdb04ef0f0fad98e23bdfce548d053235ba6a0080080000000084000000800600041100d462c5526ee89d0c5d53b19c00420b31e3a05968c9c10dd0329f87c4699ebba8ea759f7dfcd2f161cc7c428911b4247ef10a0221508340042008a2e11040800012688184389190fbe14291205b8a2d73d6241dc4d82806c98d312b1041e2d8b230a21957a1d9e1c150b7370578b0ccf4b16e33aa7a6420a0054190450800d81065d0394204026c3527ea18aae39ccc032c68011a8427325385100390af09203388b10200b3a1b3a086893f75b80a657d08b9e2ccf93a24ce)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : ∀ P ∈ p3.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p3 (by decide +kernel)

def p4 : List Part := kids [4480,4192,2368,2072,1168] [(524,[],116,0xead6b6b0bac27723799153e0f1626ad042002a03500035526800840224021299c555882aaca84805032c5c06b5e6b797db136f93bf2cf989615bdf41fa834c6cf7db17a8ee9b9253a469009000100008821263200101408148e66e9e47f033c409494b2da1a904a224088b505201a000180440901514503a3a1a8240d202058302251886b02810425053404f8d0648550ece434d8c3aae5edb9e5a2d6edb09748e248b370c0985f35d2535840222eb3c7486e832329cc0638dc0b2118945434249d0aeba2930cdc819b7d728e41c16474dfd908c99698af336e40d696d10c11e7e0bc69f87237e6d2a9cff82234b6f30a40488180fb7e00040000020001010c00002a000019b118134c97e524c71fd2554b9044e172cca70895fedc72e04e109496a1d48dda539424882608bb785b32660020000e184400024440041422006fd8b1d3027ba932d2087210808401fe0ea3c18483c2bd299c132258ff1ebca9f2588977946ba4be50f91dea084406834805a2501110415d40c18f5b2405821d2110908ef94a0b62433069b32df2d8075343c460ad080b16f0b5c56906fe0291815b892ca8a2),(518,[],108,0xf7c3fd5620a35414bf2446dc2f584e050cca5f29cca7268114849b4b0f21321a0c212081012a91a6469c7367097dc146380fb5cdd7560b1b3480c20db0184ad2d8ca5380100040200830108200010858086a8ca8b9d6245e529ea306584530e2c41e00d3c48124112c240201e9da4478682e2110800ae884624120099818301186e65441532199d64565fb9927dfb84488997b3e472d5c8763bd5e22ea3803e02b420e9b349834e2a5121639d1c46b84546a024872f14e5f97865d0cfd268dec66fa7c433377518aa8007b69aa8cf45c2e281eb85d1849b7faa929f643f3ca074118b27fa4a202000002800000002011200051c207975f107c7d7690c889c5e2e05c054a883bcf49229c6ec15b0c531e7bfa01f675aeb9ee8c22d8494120a50a4012031880800108824b21c10b1b24cb00200341225656944400810a0838c03d072e80201e7fee7a46b0a72c69cc1060b2082361441111202050249020017834092234a049a04a9822600088577e32017cd97c2fe92b573828fb91004d9608ed7dbbbdaa317b486),(304,[],85,0x734083e91f05702eba3d4b9030078085aac0980030227a3fc3cb8001f32a5c1c963cbad9c2f84a27307bc5a36556e3b5f77d043bd10000128600012a98d80b006a0d22c44e1620301883b056420825880050c01522c424020f84f40952024921d452ed03c80e956464b0e34b1e28a17f86e748fc0136b77002b473091341c2d70ea54ebe0c02aca474fcc30023565c505d33168b0741ae8a5feabdb6443c2e892a09ce7ffd604c97b1cc88066bb4d619081ba5c36022060000000200040044fa46424335328ee59484483238286b834d5bdc858e5238b3b0d829ea4b153216c01800606010100a84c410253210c8902c430b081c0d113da146e298a54cc6286ea6c9f0b1842e159d31ca80108ea1227446042182abf11288326818490e10822b151802d105c6e176ee68ce5da34d7196b3831422),(296,[],77,0x7ccb80ef4215bc7ed496c340b0b020ef18e0560165c05052c88228cc0827f50393b832ac7ec275bd16910eb76b2248eb880090841002204c01102d39231f4aae9594b1596681d84a2f22e06d902401e9058000692880188b6000c3dc3c049a505faf5aebca212fc6c5b08ac80c078f76a4e491f0111f8bea0058c68bd9d81404eca1f4668e8a80d358a3e7df48453af6eda81860e4fa3469d373c8dc5f06cedfab3de1c480100008000200081218524907a22608f919629fa8a4793c6f5d8d1354868e29870e60a8e84b08404208060300800221a18da73ec841717ce2202aef7122243385e3764cf0be96f57bad060da641004c10c2a09000020021358a4842ab07d524716815956910de042100118f3310913d4f5809),(292,[],69,0x19a33c5ee1f3cf8ac4411685447068094b9cd401c10c3c1c352310e1ab083a74bddb2344677c74252ba9f6b4001a0388408008104afe01833d2a97bc1cd5c82301830d158b0094148c4270800200310f4001ec63e6ac4bb345c138dcf7c3dbdf32951002f8af080903dabface367045101415282f82444f1eed383e7b6100f7193d08712e9eedd118114a52764e8af27b685b640801800a400008040db931ff05082eb5042c3e1c5c07ecec3c670a6069e87b694b15440050840206a010041f141057060a721b84440a089e000471596e26d458d81cb2e3d32464471c1a3c070b66088d830d2c1dc3824b082f544562a93e24362df11f4b4ff3c7),(276,[],67,0x563423d08bd9f0e21c014e0c24149b1846504200335c0490060f6a1d884691f57705618f673c4f6782e701081a00041a81004790b88116782609561004830d6d0543689b1a8c4920085ecd049c0a4659521400121c479098422e6e12a308c50f234b416a7314e9bb379a429684dd4a43003092be12217b5cd7a3eeef19ec03366e014022083d87e2fbd2595773bd606064000000000901c27252b5cb40904d823a41451fc05902fd82883ffdb623716a08808090010430001c40ed089c1d70e3a14c818101a30d2b68cc961fc598dcd9fd61870234900480d9528e02282d324d804594c480a264606a036b3b5547851c5da942),(268,[],54,0xe24e9365b08ae174dac11445b57200006a24e02222616b942a138d1cba63054847b0004418641050667882800f188e57ca3a19ba12d00d20126322aa0b8337b64344507014a6aec61aae8010dc200c51796a360401cd2ef89d542215b0a4314f48b46bd4c20684a070bcabf8e89c56fa824970000400000004891b63532dafe9ce3db850ab7e81f4a88f9529b4d0880110000d2000d5602710082fd765a8610900f33a5a5a90dac323c2009400e10a60c4c18ca408846265f46a0c20fa4d05de69ca802),(262,[],45,0xed9fd2e5c7e1d284120a807041012b893e57e0d0476d91f3b35622d2083c6904030ca6149404650140a49a0021e3828024202082e90cc6364a818f08f8ea1fdaea334667ac44ba65548200d24bef7a724e3ac903ee2340a8ad98c929ccb92a7480048520004a5011024c428e3c148543665e84d583ff4183a11210406220c36855691a0001288dc0d76581b1c040040108004ce804611083a1afdc808e1c33c7a19961),(200,[],23,0x2b0c4f0014998f40453392ca6b48106024172c93c23741cae5d86a1002a02b5455d613646ece1383fa41048dafabdbdf3e4000010708ae009131a92c608041601b4d14f2c83a17da5e2040022e4c3aa0d9004ad),(196,[],20,0x2c9054ac6ca4093c0d58e3190410001e1db9498d41084b6a19cde9cef4dd7a6c0951127bcd7011174595000204808ba075e983992044497902070b3677687669020021c1c2aad3f65),(168,[],15,0x1af2499524c5fb6d4028484f410adaab6380289b30486e68a128593909e8d88e0101c8d12193302000185c8c30fd930b82c02839f184d),(164,[],12,0x1d704c28185f8d80c4c1a239e1d182ab32686d0420967f22fac000fabe0ee46408074192a1d118e22034482),(140,[],9,0x1890eb0ae339a80ac0b9e101a724cc8d28353870148783890094a65d55216c5089),(134,[],5,0x5a055e2ca00cb8896955a1121c00af370303),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2072,1156] [(1058,[0xcb9a876543210,0xcb9a658743210,0xbac9281630754],155,0x1cc713c334b882427bbe1e8ce333effce049904831581645484054063010f4808000a5d07bc18208d4cd0740d3c53a181d6069ed06c944e007c5a599356b4a6290c0312f8426172c172959875b6008d3154393aea7b2c8884d27b782966f283d0a0b4080066061008458000c88080108480888a21a876baa0071496960e146683c2d18a45880a83240edce244c41d4061883051c025b0449898963c1ca93808191c04242202241c80a680225083c1780ad09838000b402837b1544ba30d2035a9829e4c14b5a251d1e01834549bb7b56c728989156145a6daa41057052e04fec0d32e3811d48fc83b2c1f889b09b1bb4093871fc49a32250db2776192b04e34f6e081f2436b081d82d41c4c6ca056d59289df124d249c2285e1e12099b9a1e475e8143aaa05fc31a6fa51169c71764dbf4ab5d172566ccf3fe4f5bd2cf54bb387ff247515c5e3741f70040000004000290000004a2808088402608000037d593d00808089efde10aa2c68234e032c0611089cef06a5804900f14c07165a4c86164c01d25d33030b9a18a03c2cbe18488af894ce862650144428401121280401c000050200408280480012377ad4f09118502c456ae90a1fa2a9a4f4f07426660a92ab6252c9f0a1dd0140887084cc59fe225a85d36f2493db0b882bfb3332fe584edc7901400103834494044786220402429a5082586c0512dc440191212361030a3e30000cb54094b205544bfa00e930e82ac3792bc57ea91a1610794d9bb620ddc644c2365f283222760674a03920559d7)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : ∀ P ∈ p4.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p4 (by decide +kernel)

def p5 : List Part := kids [4480,4192,2368,2072,1156] [(1042,[0xcb9a876543210,0xcb9a658743210,0xbac9281063754],159,0x581a7a4e542d1537e4e0d6d281d1c0cf636dca1900025260ee0b80dc493901081024670c80e8dda327a9092620a0064761087d4b45133120880e442088b2093a4a3b533ffb479f863c770db2f4b6b96a5af85010deef23c6c41336195dc7a5ff1167c8404224018100002160414c186a980000014104001669b218a1fcc6a82d7004c32848ecef915cd5c9fe07090879f834324612c502418f2474f8390232003821364c413a6800b885808401063986513b8ae606a0114321880a888a005ce2186280e10400804414449a295690d132bee1c65160a096f2de59698205850d3c66aa0d1e1d85281581051285d22a41894f8a9786e36e41306afd45c1164ff204d999944ec18299644c575400884b428c0a6aae00f4160caafa399bd31966cc527b0478c008907589585a38e08007a440e226d2dd57578874f58a6b0ec51a532111838f9956075870a7d665e57e01fce903bc00200140080008082064200001000000100440012b92c071cd2b0d8e98209dc385f60c9058b04a36504eca4ad0ee1d5b7a422ac1531cfc21298828ee124b61edae313bae4c90b4ad813fa665290162248000001048013010028041050002927945480c52293c5e0c26d50406b8e249108fe281042521012c5d1d28960780060684306a2bd201240088c9c8cd1659c89c83c87fda037bde98774ccb41aa029331000110e0240000000ac0844aa0977750081aeb9c2de5903bb3c763e04a3c2100909000424648239cd7290008bd29d0d604fc293c0ea0b602c53a4026deee77f44c6b2447abb20984e3fe92efb5802),(1027,[0xcb9a876543210,0xcb9a658743210],136,0x9c808593014064185d8bbaa09f835cab3b1a004982229028c998c0048c03249206b644c1905cdc0a4006611a3072341821b9098ee3052c0dd1b379e3c368e246c5f903cac164d0afea8c9a747f70b31d257837616940231008008147000040000410000104403f10c3e6ab3010a9dc939c6aa3fcd85292bfdc8541492628c43324352900c3c2e0af2020385144518615008402780c0ec80440911e422431261908f063ad05803127c39a448ee068c2bc13b88b599b082b713139843b7906b2118bb06562ce040883687a80a624082393ae96e98c1d498e5e241de42b190d53c824cd600e0ba22739253b900d70969cc2744d56091b2b763f7bf8d82adaec9b7b50b10d455403d7e9df2804314755080afb73dc71ea9914e6191ec31b4cd20e47b5210000c000000000004004100000400000c829eb3c46f672cb953b2bccd43d847d45d4a62418d3ffb47e5bb4fb6df5272a62281af23716b0c1ff87f39d1227f442ad14be1905020428000014230040243808090028a06a0d40571ed889d4dbb58304a7c6f107a6789c21d23757218c772cca46a2a2d9c5692185cc54cb97dc443b3203916fc00a52a80830c40022344605100010000a54010252f307180351013818a48be78d1429f02dc32a85903cce7b01b30b3f8c1fb2a3420c2e0497773bd508c35efed7f8607d3f6bbf),(642,[0xcb9a876543120],116,0xaf9d22dd723a267a0d9dcfb89950a2800c4001041314838750b285010357a509932e1842a7408a94870ba18f57045afdd7a0575203a394b9e7d3f70bd4f26022ca7144e2a91ba762b0b2062118d000010010822450004130409960408a10c7ccf3d80ab343e1019110a72465b2714641112581089583594244612104108cc564003926020243c1b8e0438ec62128b3a8240040743676473bb0d7b766f7e689c72186425e0a8b2e38e400c258588ae10533023d4fdd367312edc0777000495026218e105887c746247e07341b76013a12b476ce31c064ee50728b7aa4ec8a77dffbe30ebc658d60fa6123161627cf4b4e50eb605947c0a6000200000014000845c9610000209d46d9bc90301c3978812186dc4ca11081c4e680aa2e2120221600d8579f8f58c1611ea016310028ea6904000a00520000080101008080908803dc53c0c75e2060aa81c501f4e02a0ca1de248990a40642f40311282618ad2c08a4a894b50a3da938034e1f9100a820e506499348800482064780eba035608b0860415768064f9886e00e0e995bba17404ea22ea969b853cc7946bbc68886e947c404af85699),(548,[0xcb9a658743210],115,0x50e51fcfcef970f564fde1c77b11df492801c4108c0108ea404d404c8002087685344e0b102280b056944e2e0bffe574049f290af7871c640fbcd0280de5cf9922c1ea1e03528406002008c001010011f044e4a005001ec810c1b15a142140576220c201381a0194d5d2ea532804606d180a871081bc8c08040c6244248e3868002c24484c52e4421183436a18a2529b51bd509119372b76298651f53c7006026494039d2d002149003309d5887d178a548e51433650e3e48f018217f24e3f2a02cf347201604884277c2b3690f7c21c9c5a98d95e316bef0db8f65a1b5924f72b3b3f0970c860fe47d551d594136dbaf7488774508082200a0110008090000030000189248002815ce845a16245095071cda94069510ba72191b0709e2e2bae852e2b826b51538b87ca9325ad6920009800031032988a2c018aa1020346c40a290cc90484aa37048a842025a00813b1232589544820402170699d041a31ff4134d868c6ce155b904824448189ca2003500880006200d4417363c084ab7f1572c3ed421dfdac4475cb88d6fcd4ae4f141cb935404f3468227ea63863fda12f00f0),(546,[0xcb9a658743120],108,0x82fcc88dfbe14d33a004ea10dff33c320a5242bb9174db26250155cc2c161019000040a20089aec8068009b59b73c76d5e4cbc72c798887ed192476b9c7cc673747a4b840021a061082880051818004800212dc4a1c6302688804a4afa5881d308068252931c5840e456004047220b90da01060a008034610ceb8c1402721026851f957499e5301a68dd9e454ac99d6150ef2b5bd5e15000839a50122bb10aa4800c08aa9ff58c54060c002a7a71a48f004c8502552f525a314440b0402f94d221e85742907b55f165cb67c33c2eed374aa9e72ae9885578778b41fa7595362e05f25076667080000004021200100089c0800485045d2d889c10163e510060011f0b4d0e033405956002060b24b85124e5aa27188f58c7c242305310c5500502822231152040009100e0a0630196dcd8e82c8389b449b1088af0a90d9dcaa0c8b7260c9517707de6ec65d90bc7c5835ac19807cc0ac283018440c0230020401e0010001141a0a1c3ec41b44a2230e666302a3491f7052c126910f372941d994150392d415cf443b),(532,[],122,0x2211a12df1e70d29663a5e1d719d89000880a40240391927c02d210315968558ce02182600898406d0a09c088a586b296b9c9afc2e2fa5046000a247155591fe8e83ab30fdef66495f01b04eda022200c034000000002042000048114565768d12dc6789a400a05f4e24fb5b84187038a079f89fa8b90b9692508a406384c150ae3880003e0703c112016162084e0a1440d9a190320e0cb9739bd079150496abc1673de325bb5bf4283000af8c0443172d8e4973d2af151d167de000878dad48102660e940069886fe607d9c080e00045e6683be92ef731e850a2c26c984c15fe87c10c9a63def15de2c77b39bb35864833506206e8510ab8d04646710d774b651773910000900104080000004c08100201640bcd82721c352dbd9a4c88d3ce168409a6140f878008e6c1b234400d02013a1c9098eb01983e0976cb9614c6f8432008000000132580001011000046001368b955077b101125028b0aca2c593578278c576c00a023c2c0254683023beaf7a05c081ce74c93d17ecc1804c50e330082002313ac08249c0018184950710a0907702a04245658dd281008a800dd680e2a81243870824663d67b15419860e75232931da85a455418f968),(530,[0xcba9876534210],115,0x786dccb1ed13de4d957bb0b6d8b445c254085026320944700c2b13982245b14c244828281031d87a9d8412be9b9474ec5660dc37968c9e080633fcf8ff79a1df1babe3d73693c14221c2001800104000a019940920001b47be60d22cb15fab308c2e4a84f348c4b484928a8bc5050902ca546bd08e8c8902c402c083251608111b00a6086e0f264d838618013431c419720f8eda5a83bf6180570d8e9f2882b5f882c19cc2301065d2ac61bb903986b004041a3256fc201950c8de68c01044cc505311ba7944016e40146cc521dbd318c3be04771b7eae036ccd1c092c474a3d3d61603437c312ef8010fca2ed47a5074fc3aec9a0080000000c210400407000805040faf9959cac6a080ac300f8051591020f544df94973e750ea2781ba38f083a0ee6ab9613cbb8644d33c1717400010014884004424020460200012cc097a14266b245a099953f245081ac402084502dc6d4364884f60b82ee108c799e9216a293e1c1bf1ea7418000c7000394f42182cb00081a16046d04097900410081a289228433db84f232a8b30cc2f379d6308b939299e32110b81867eab487037767c),(518,[],105,0x16853d1fb40ccfa965278681a53146042081105c422534860790201479c20761900e8c4524f814a881ac37096f59cbc140d1853198b71623da08b7d4c102207484d8000801680403320100583002441161374939ee045a4c9382fa882865efa100013131b0c0b3e60e84b9d50100940853000c0802a30c02004952811ad466198a46826986afedae646ff8f36dce19e10d1154269089200e8ca8d2329003305080818ed4602cab96c2939b47abf6d36507d94c3223a8d2126deac816e337e492c622d039f1feb0909a98580efa4fe396b4ca306d872dc4b7992d4d8248c449d9004000100005000000600014014acddb315c8917c01c0255c02496c40131b4f0887db5615480384ac0bd84405b5134b26040cc7e8a4404808046044c600102280082159187024030c1c3c432813a0d0424cd84066480e1149304bc1d27fd863c6eb49bb21a8c201632289404307822c02b2842405106e291454043aa9c48208406d432b7c2bbe4ce3f6d253ec66d54af0ec0bb78c0e32f781a1f770063),(515,[],93,0x19c5bd49bb59a12d669c776eac8688a36289e4c34810b0288101b0648130d12128107abe4fc893b7de8f20e81cc605421d021fbd74cbc34dce517000602106011004210100083118f4c24fb7370e0695ea80178560200c3a4a552e9739831c32e460066020c051984de00e20d8a40c2ea121421911ef409e6b9bf63e9f7b6c6c6606820d2c1a884aa14cc40257026dc61f053b663411c8816c23608606df60431204b245df8aaac87dfc07696bdc152d559e81b3748210b0d1d80c0875fd2a9c28f92628b63c0000080100000000000020002e519e4078003f061360bca077b1bf268e6f67a6f7c7cf3e0341a9728a7bffafdda7e04a1a0141082000160408067d28204407b8273600512ac860515683a1e775a254047467bf4978587ac4b750a71b73418240a0086401000495904590c43253244dd6698a015dbe1a05a0fb24dbe3cc439dc4294cbab8a7f0887de963c05)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : ∀ P ∈ p5.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p5 (by decide +kernel)

def p6 : List Part := kids [4480,4192,2368,2072,1156] [(304,[],70,0x7d74b2654e672d0bd16d08014e810230f65a0b1e3a0090500006f4dffcba5700da43a9a8ccb03a303efa1c161a000880080042212613c30033c8920113884e9b434510a3106484715a808400200039082080d8049a0bbe215f0d8f689720b14e06a6d164dea7cb7142f715fe7f6817c18ec6a5ba65101082e0efe4f14065080d0ee52c60082cebb74628038b2d1963607d5b62a784000c05404025010067aa06c842c700116610d1070332e0a3876a332ce0a506d02c8202030c04068b00108100a080cb40c15800a88404239090012ed44e9853bed5e2f8bb97d4141880c1525d64c0202d848060128828106d84fb2c2b89018bb84bd589c8b9c26e85d),(292,[],66,0x2d9330ebbb955b2e15840a042a41010046127d5a810e39b40c3be6b1b60c89b151437948b1c70e26b0a00c14502510044228886ae0b212da6f5518381234a49d3a8d6620841108c01c90966100f18142f080d26d6e3c969fe0e2301199b8a8a823005a201992bc42a03b345fce6c65b83eb1d0d2dc245e43e49484577bccefba5cec983fdf9eabd2ade0921970400310802000400382ba39c423a4e09ad3c8ca9685492b6c0ebde0213022debff01222000200580023435350d918c00c06fc1cce5049404d94f8333c522a1160441c00014010900ce120efaf2ab2113c841140f6f43e14e8fb016fdf70ab439e84043),(290,[],63,0x334b57d51acd8d5702160d1028100933d9d064870e9b090344b78f0ee1db581202566325c60636a0c945c0208a44a08c0930063eeb169c488a68db0594a94d081b2ea41020c2802c002014ca882aaba95d11da9468a219ef0e1c180c4b8728210ebf49af3ce10e82e687ff2fc37381e731fbe1002c78848b4b5d64bb2d52ca0a79511c370a9e0940200108354001044b0ee801953aa980da56884a202baca0f00bd09254f6d100a8130002d10108528f917d3810a0b08453a3430431234343567de6fdb8c611606290009200c5c114389764923e262be20a2b920389281886e100d329392),(276,[],60,0xce8fea830d97236208003a06090a581d6f181c084c0009f5bb7f3be1ff97e9a18be8c22bdba08000213040011057dfc8e8536fa4783dea8c0c08b0ae513528d08494481080040245b28a78c067f7a9ee0f6e7e428c8e2df0542c0f490371095e2919260a7802602eb8a4431542eb55aecd8f69a19535ec6650c8f47d41e3c5691008600201100128e919258d84b0a22b96817ca02738082511bcce08ec8044a912380092005084008027641d8a3240a4875520260b8b9be6d89246240684140844007c15031e054335e023bb6862624177e6140150fd39b5a81),(274,[0xcba9876534210],57,0x1707e0d40a7d2170c14f21ce0094478b502418ac854e02e39db511169f34d9e9a3d1b07f423101200402204a674a2a3c3c2fe9008501e4b455f08094a8402c60030e358a01418bc6a063ac2a011706842729766aa27c088dd6348bcaca9b350545540570ce6918d3580df9b8c83171ded2fcd53d1d2db518943c542000849500008048d39501420c8056ef408aad967558a6e16c0d8208101400b00440416100f583190049dbd8a14100ea7c06bc8047bb1ab314848102040e0e718da92cf8e83339b69b721f3cc3ba22308b476028),(262,[],46,0x39e6d3c5261b324485d1042b366588320c5623a6375521099c8d16cec10402622082014b861260d6bc8610c81183c702ab5b0b1063b51081c2047e4796dfa4e5d86b836f987d15d1e8690981118ad555b30939da802bf2f44b64a57db242b9d3c5ee002c0200100082485031045d68300e06ad6a04bd0419f0021301240942f211832c803a5ccfec0408e194016159fb009a0a030c025c9545930dcb65c751e49d2b3090600cf2),(259,[],39,0x15bd27b5664b00a45014405c155991344293b50a83b0327640432ec58571218270641a004400004140400340702e24787ecde4ebb57af416ccc804ceb06632c6220d915c6681ac38325015c6246619522e16f708000000204dfac2d98d1913dd8300acfe6fbcc010040030dc5e451d086db6012c3845ed13d5184040028101607de8e97f80bab453fdb5a068002),(208,[],21,0x18c07402f03a004a1f55f1f7b34420c2dea9e8948453368c620a8319eb005fcedea02d40c238010cf9d9240f9e0409081c2714cd84e2e9c080246862d48524cb9f52d7a08000ca01d39a91ab2),(194,[],19,0x6ca8308230e8319fb451e66b2ca80802b34d58a0497114c0ea6dc9a200a848c1027430194f97b11850200331571237f10d501304508c0733c853b7ba28c0b2a45d60c272ef),(176,[],15,0x4b0f3a2180b05b7d88740450d421c280293688ea3601a3b482331e4b530da48f00493762365e4d984941211c0aa9521241015c2db189a),(162,[],11,0x9ad2810b6a253021a2db28ca64af316a3b80501d62b7aa000bf6b8453002113df05ae281a42144c),(146,[],9,0x114e1057082800460c0a72847b4a83913b32184001ea628b410e6aa6c80a1863f6),(131,[],4,0xb25ee419d01ae5e0f057e01bc5ae9),o 84,o 82,o 70,o 67,o 52,o 50,o 38,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,2072,1044] [(1034,[0xcb9a876543210,0x9bca423186750],103,0x224cc4e6e056ef7c88bab51390480014290a2a8800026200c0b309c7d200e9a0cc3fd13318328b2538360cee18fd455887b394b09353cee1a5b62b39e836529580103100040482962000000108040895be043258030e8565588009102a2a6ec1a0036326cc084d0402d04c00024618160641801044c045070c6072c111304cd1110730e50315293ccbd46185ce7e519b7022c8a9471202c4822722a11002f3c22cc165a3660110f2345c5a4cde28c035104d62b4735fac69d08a36510503048d7e9cf44ff56d2dd4cd7963b39a50400d890eaa23a7d3230e22b4bc100c0d08000208044000000101ca64056a587baa6531adbf2810b181888af2534586ceeff27bfa191616915b832f50918e8463e1006084c0103c40010018004a1cb00072190a0417c00c894423fb2608c4ef2208de7ae71b5254fee802fb6f16f4a006a94f6d3410e810c1330031624ab1308025402a4c5d09a3093b4a151e1a2602d2affef2c24c74024aa515592a7cf8704a7d5274620e358f5),(1027,[0xcb9a876543210],121,0xc42939a4cd40d3213363bf7398ef9a1224848982f73d618695810d8008c8124488a33c80214b203112382683900a24f6ecb24b1282b5c914a5bcfd1e5780a6ea1b667f2f1f3b31c5c6c11f004590248840000800810185000804004406a59107d890f23366144b3adc3c8a93d6d029d99584dba09c8b0cc47c3102073c0084900280c820440950dba264f001d6a833f2b98bc7905b16126feaca26ac72f7c4132037597ae2f440c68b32a210066ba9d68078f4f3fc5318ba6b864413007b10db0641168e877fc4211b75b21cd4c143f9c796001388948e3439a70752874a7516d0a3cfca5d89d4847db252edaa5fc993a256344889be4613a2545ac33a524ef47e0040000000004a0840001a00000408500165d34ba1800a142522cc28e8a0f52c1498e1a8c874866be90c3852350d11ebdbcd24941c923a9c34cbcf323680883414000020006130070000001402212410f398cfff8407bc736e46861ed102a0e0faf025c5a0300a0869a8bc4a393193f56f2891ccff97dad838510112a8c042c2105100104136851b137336a20586129090392152648c204eb62a01b9f77852cdb2b661a0db29217dbd534287a539bcd99d5b901d5d7),(530,[0xcb9a876543021],125,0x2d6980d4c92d21b3e65f3e20da31bb93380013101da0121110155d008b06bee22520201700cc4f433a45012a21820b3630668062d096f5de851aa2f7cfa2fb6b80097e956765e2e4c4b1ba1b47bb080110203301200280000000006184051ad2661005823b03749b2b896ca014e1023382500f950a558e10b08f81825407202a6800081801288b211c16230013461eacb8c80a22749a84720908a43c7a9632ef5b926673f0ecd80e4c05551ee2d95b43396046374cc99223010f14250b2265c0c74658c581800eecf61611838a409dc864aa096667800c2f160394096d34b8adafc56445399631574cf6e8f2b2410386f67698fe8c2d5a04cbbaefe2cd34f60a1f86423a5c556b40c640000000400200200848610002000100d01c8d1c77ebf87480ac54734643c22313f5678def6f1341ad220b35593030d50727f373914aa60e62100608bf78b6000405a2269000002dc0000810000a4e4095128e837a07c690c6391454bf84aadad09254598d10e407ef209909000871f2fdd2befff8aaa09ac46085e1d36643e3a20040242840000aa1444411c00580a0c7fd280e247325a2f5545d205bed0315c0b49c770751f75190125982a3c09449713d0e6ebda36425053e7659),(524,[0xcb9a876534201],110,0x27e739f17a3b175006979ca0dc82a00210573330e11a111aca086c082d818ea1020c41062284104a4c4c592ef168a65703c96e7b848e356f9bfac8334cc6ebb894c0f226508040006100352020201024b01281f6748241922941155bae2d2ca4700867b9025020f8419665100cc5c08020031ac49227a00242914541341124539425a5406a00c10068d2bc33370a4b3c44ef061a0cd342cec7532ef123a170866c310428161843feb7eb715205e465befe019a07e88c10818aad52af3dcabf1e0331aefd14837aaf20aa351af6b498b01c7ced398221b9e73630a780eb69c13d33c0fc8780cde91d822988100000810c000480140208000810190e8c6041630ce38aa21d52051ea90052e23cb4a60c03881aa3514969c11910be5cce78e03c6c4d84d44c0112005a07021088000000e4884cc997de95a2721883687cc610901d4acdd20a88c0c71afcd87c288eaa4356b8f7e6354fe1fab7004280040c68093026809201060910c0fcaec0135a2e64f931b247cd211c89cbefa7f43804c45173e87723dd72188014ad762e5be21043),(522,[0xcb9a876534021],108,0x9319749cfc161936732d0d37885305444d041480472b8d829a03900600a2058c87288440075458c6016ecf96a453f591c0da750fc58ee2a4784fa3fff5bf032bb260b942090100288284000078800668019a47a9b16117bba77804ab1166c0c636ac54083059890039918618000e0627e6828550188422241b091516000115152a56418155980aa9334f5c5271cbfa296d6fb91cacdc8189238bbc0d39bec7c8aa362376874677942f37205195861445aab7ba00e07806c7e2be11c8e92b2397cba41226c210728f7c46b44a9250a81e665329480b7107388c93002be0ed96ad54bbe313c01002162805008281000001800380598c90140900d3a657210286c671584953701c4c149367ec2370433acc84502592030b887e61d684650244280082c4001d214088000105101c011412a6482840666fa302fd00c25f3932a98052a550f5dac877bcc1bc63f047bddf650132e8c0350289359814968a03760087409025c7488226221519489d408788d29e568e65afdd12644a133f1154b4cc002f26342b0ac9c6038),(518,[],108,0xb92849c4a8a1b4121059a9878cd85882230450c0808348a468904c706118081060d3a58001210078300bc65ccf037b33d53579a0db528389b9ba13585714a8c3c2be6e288220e92000601109400494205002956124dac13a2d4b9622b8686429ce12d7120464c20e006a032a9e0008c4ac21d04121411030ca8405fd03b5314073a4a9cc6c8051755bb1afae194e01e80c99435b410c835108204c6c0ec80969435960052a867ce355604076ae928216a6d5f425c748b0a1687280e16637040fef9dc42681889c8c8e4548f8065496341e2d7f64b2714db1e3fbf45793ad43d0256c30d2d2f000810190000080004040000100c901c42055c632a5986934e1ae626d4e262cfa692784110e5b683183a160843c85f63ec1d388b681a100081202e918320c00a06208d86f492c9b006244471bd009c11056c851c904062248112d0501c5047a30484918c6c5adf1a57d3cc851d50112809d000c0050c0b30821800c2814b40da308aab1244738282ae665b6483f7aecaf573c88efdd0580816d260b70d3caa492790),(515,[],100,0x4b7e829bcd443bd78c56c74a3c6614675000d6008600c59024188ea90ab5300847169182d10e4e7640cc490d84ed473485542db0ad1c8e0a404ffcf1eac58400048000000c8802400081009a5822108f4e327b10b2b4251b852354c8031314f91adc0a8c2b0101200e88100000310d31044ae34574166cffeeb0ab0ce75d23b32cb36d861d4a44ae0d43800a2b98280fe801102ab028925d0c304c5ad57f3ced16b1f44283a85d9950907ea7dc5446b7dc5b8a321c5b9c1a85a69603bbbd4a2c756d85213b8da9558685223c9cf7b6172c5e5023fc08010403000604108008800012278f0948360f16764475d982a3bc1b00bb51bb604cc556a3103ca8950d589d2882a533aca508118112860d1a04004084828d2a0008041e0a5e8e10f63282b460420c59500592d9a161559343ce0effb73481a35da31190290c04c095807000484000006c2d1080a687800d5b58f0e31bd670f025cf6e055f3736fc84a46bc461f1a85cc76d09fb96e)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : ∀ P ∈ p6.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p6 (by decide +kernel)

def p7 : List Part := kids [4480,4192,2368,2072,1044] [(304,[],81,0x561bc66a05855a8ac6e980480a68804a0209fa5022516288864a0eeb0055b430f4b913a62f55af065abbca97dc7d844a421c58060802188000145e120158994e700f956410d2c93460a82908008888080690039d8634626018481080942118e0ca49b2d0b186910640f0180ef7712c5059a882f8730352a1b50df57964411596a8c18c3a815305c4d03f2288abe7ee57f7ea68b0e58925171c0d49181affeeb0dd39a51fabc2ca63db73b5b400820050000000208000193eda47dada33001e2f565128e16358c036d7dab4e4878022bb59f9a332f2040000901020800204401875203230460bac20053e6303c22144051878a643bc335e7b4d6273529fa0148d0c01c1d6000a400fd00908e80a048438df7dc84f194c23d20721c4abdf082635ea1396323b1),(296,[0xcba9658743210],65,0x1bdeef46ec564a4b240641215c006f36410ccc20101c804489125db07a49443864034d3111a8c82d920904000440181ae0701d9f75cc71508c213c035eea1859425642670807e4900800980839c804029b459ff4eb88a972d4845d4a825cc6082aaee13e4ec5cc589ec3a3e48bac15c58482600909dcc623d98d1c143476f38b39d4486f1d471b593980402122035024220902c6660802ec4a622c3794130210155939b1d90610c3508e0d8485082102801808bcb858af2caf90829686b8e0384b18649baca6b24057ea2502800430334094505090c541e250a496902d98e44c97c66ee2c4f5e4c993a879db),(292,[0xcba9658743210],60,0xdb90bc9d108f4145d61332a8a538408208cc4531a00af02ec204dbaae1c344c1cf957edfc2304002240100000000735094a1f90f750508104822db385146b80a28941682e880585c562c146adb8ad3bc83bac64600c97420c70b009cc5ad3d248429bb60802dd183e8f4b00d3da5dc03a0198022d927edf0811196a19e5c4e0000040c8400001046ac2513ae8280148799c12b61922d42bf873319b65ac0022003420405222a18c2c158a9008944436ca00a20c0c8aed17ac5a6016040441401918820500a3e186064313903f87a027b94fb10721ada0ec7d55),(290,[0xcba9658743210],52,0x88fd26870a298bf5888486541c00a605a79a8e1eaeda8e23a0a16aae4f0765af21504222044c00c01a0dc03912642e94093992f0500a0c0504060a0f083600ba945b25e8023fc2a141401e3cca10e5c3c4d30056ff141dd3cc477aa235e51aeddbdffd99a85b1138ceae6a1f1b4d60040808061000cea40f2c868816e8a0802067f5bc22431e1c5ee08000000000211181eec8ae10640ab533116856145016a5bed8931080258181024ee4380320e4d027dc091b3050fa541b4f8d1a9),(274,[0xcba9658743210],48,0xea8499610276f08905303da40e62d04802122d8c93b13e328c5eec56cb4218000104a22085bd1cf354c22426d8d801dd1d30b8e22229000144090012047ca28eb78b084246eb030dc781c812329ecd4eba1c64334a8d571b5dd874011c060e64f76e8feb36742002000100044901da16c151035170b606d8d9102582cb4205842020e882d05a05070649ca6ac4de1004d101ebc51a0b180355165430600ca0e90904211727c958eb5b2c10452241),(268,[0xcba9658743210],28,0xf64f63304631b80804c0026315e945e2bec03810102464eec646ce00895c90016a1418c2568a70732e40f57506762cd38bf8209a71cf42975ed92710520193fa1746ce284648aa5904c002139083d602ce90cc2756c4b63195c80000a13d06e18c3b430777e),(266,[0xcba9658743210],25,0x17e812d09e1f08008013990b8fee8b2954928055003e0a081b62e8248c8b6d187962c5b02b0ea0b2483c6155913094aada41c389065100480e61db4b88ed2d9776ca80009306aeb45026012a1645a4402818ce80918915c1706cea),(262,[0xcba9658743210],13,0x158da6e2089b53960a88a3b01d0803b40292c080e22e47c3fc26040648012860b745d0287425c548fcc250244f64c04),(259,[0xcba9658743210],5,0x6983bb0059643e4098e3b2447003a19144aa),(176,[0xcba9658743210],2,0x12a393b0c036983),(168,[0xcba9658743210],1,0x1654b014),(164,[0xcba9658743210],2,0x3c48704d716328c),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,2072,1030] [(517,[],97,0x1b53cfa1766b15da9ee4a04b102eb8240b20279318410710562003489a6f8c1240094c56f25ceee8023bf98ea6a1732e2498396aad26bc0d80ae6a50a805201904822421410528a320d048d35db84d2a0e716b86296e9231228954610da430d2168383cc104d00802e304868000c1a08530131092020d902f032e4783d1340d3989d8dac42e11f2cfc2e14250e377cf26800116516154ea95ca312a14844271d247438eb9c16660d530d5c37d1f6e0cd780208ba682ab9dd723e75ea84e1052f9fa2c6a3011cd61bef7f091aec9a00800000020000000120080c1699a8c05447da586a0571295e840d16d7337c35bb1239e87002a0b74f90cecdd8915ae8600429041000084c100000021ec50b5432030258204ac3c69240852e1af51904b3903dec113313a61f532c3833ec5c3d7fc23160e0a2741031080688c01e804f8e0c4094a17a4c9002a192c52ef0728ac230be49ba2f2891220d22d4195cbf7c63f),(304,[],70,0x1e2015f6184b6c4faad0a0c9503680c89488154040b704d095acd31d3f87d5062e27e5f0c7c7f3286fca97ef0981402100c810b0b241429a287cd93c3125070065e461446410400d42204207e20201cc0a8324e7c001531101e6972828fad2083eb2bcc50cc60832e09051413f7b538ae04d0c3ea0a4019a40e9aa4f4074a16163abee024391bab569ff07d822e3c6e721310d1e92000021000400001007d64979514a89a8a96695606c5fa21802b7a8a9748a42fa7b413a8a2020018200110c00810933d0820503077505b52e608a8a60083ea790228b3ef966f1a8002290510603085154ec25123302028a09d3ad47b6be0236b2803ec32ac281d3154d),(292,[0xcba9658743210],60,0xb02d4ca9f53bfdb3c3c96602a45590c0000897d592a4ec20af43b37806aea4588037cd2f98f018001e410410027016ee0023207486e08741bc81c399348b34b848a0da0896049409314014e008bc36e9e0bf7825b6f7a4b028916ba5509134ac660610e06e970a2498bc5c6987f1d197dade5088efdf28876efb7bc7d8f9b7d00404058000000468288004c0fc158dda28484c6f4eaa203d89831d250a902048010020886089226b2a2c1629689396ea2101778d601fbd838c17d9be0d0a00402024001a2043a87901a2c1fa97b72e5e00a70b489071462e536),(289,[0xcba9658743210],46,0xe35f3ed5591500c8911060a830c409a805a540afa1a6bb8c5ef349e0900000000026213698e6542644054b1f2909955c006300502a0a22209c15b6cba7b5cc21a7ec3132031572426bd5a9e5b23c2cef52c02df10e59bc0165c512045d64757bfc1a000100002010dc5b442e7349b00a04746152bd3f0a9200806c813000303209c0372621f820e070ba7534f425576a0886c0a09a43d4c0905c1242d4b67468d5e90e6432d92),(276,[0xcba9658743210],44,0xc1bb139658ad961429de04228401020a9cb03820b78d9a8ee7a75970048400280cec8390d91f379063d144203c0020c01f5036d47346084b2cb5fafb9fa35039113e0d42c97b74136477c084b5a863c8aa9126a85a04022b9af4489f832400081100009f94420b6d81b7a62ee70e050c7e8e60e10042020040e3091088481c7610708da918d87a48cfd0c2aec106c1228100c71166103df86d9e3249117c86d),(273,[0xcba9658743210,0xcba9876534210,0xcba9658734210],17,0x1e5bc23028a2a1c50f4a6f7800c2aca02751151075315c5e2e4f86b9400038845fa20ee18008042b5e281fc2ab400115236b9a03ec788932b864a67da040),(261,[0xcba9658743210],7,0x4a33111550098be03ffa1677b56aba194b8a200d95998260800),(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 133,o 21] ++ (
  kids [4480,4192,2368,2072,304] [(268,[],52,0x7639e702a7aad62d4542b39a07112a8ad0c6018df59db5aa9792a90e7c2e437a00008328608020b30241517265b49520d38a39df452071011c1448add0c6c0321abcfb79392d154b4d4827dc8c81c082cd047530d5c17085135798b0cf9ce625c41714b9d9375bc7723fddf58a19702002248060100d954c14c96aa748c4025b8b4204740923a800091510880000006826d53888a6504a02708036b601989d20d25fd144803225001480b2b8800ca490984288cb58723a7b4e240474b),(262,[],46,0x36a496cd88d9725c894acd123409924441032e8b58d74ac11725b1688300811a2050237018956eba08e2020062198850100811000c3b3c43aa34c88cbb9dc50190282b679152a0435f854ee2162c08402e6bfbee108522e61fac51582578b47a0b4600280428004a7c58c713b281440d102a1845b5822470c1100030008401ae103d704222c06872139ca471eeee6ffe0020174c13106223a28781bdc9998d09ae8555724ba25e),(208,[0xcba9658743210],8,0x6b4790738b804a0c6390e1d41ee1a317eb801d41592508d2f70897606c),(200,[0xcba9658734210],6,0x2b03b24a0ac50178480f1de42207ed2413a6e742c48b),(196,[],21,0x1013f00b1219024a0910f4afd9b829363cb241918250501759670568c7972202c1944a42482666a66cb66f7903000006abbf34581e2728e0a0484264a0856830caec044a5451255b082942095),(168,[],15,0x344080e2d413489fe6040917a04009d2421b2277cb759e10d15141342d2edc460800c50a8c8d33640410e0e60a1933044ac049780400c),(164,[],13,0xdd600534d154cd9a0009a604a050b0202ee124928935c5e5898c6b7100704c15d88a8213424418e4780007b7cd4d8f),(148,[],10,0x23a985928127051622a811891965144200c89515c3f007a41d18c00186dde452ae10e8454),(140,[],5,0x10640a60399907d1653ab0013e724259a800a),(134,[],2,0x2323db3f2390a0b),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2072,292] [(274,[0xcba9658743210],42,0x16864ae560ec302c2108c42134833d0ca82d4ff40b924fedc19fb0c0900249268e1a85691241b4605321b7d2e86314800b00a1181424fa195f4c001f5f8808b97540d2a95e34844e296129ab3502647e3122c078403e3d8dd6a11000000001a8157d908c84b8c2b07d70aa96237030480188021a6930811859403783158c0b297f60f5322860002808004323e1b99b4294306c9c5d64fa029),(259,[0xcba9658743210],34,0xeddfa931c31004844622f40ae9d5ac8175ec6c7abfa00b808c5470004441f607f4001a001106b02570ae4157d47f5724c9f13a200592b1127323ad47af824ccfe30745cf3976f722002040003c5480880d6d7bb1bc65665ab0400000600a659ce008e4a2d179ac0e9d7582401110056f0a99d0493ecaf52d7fd0f7)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : ∀ P ∈ p7.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p7 (by decide +kernel)

def p8 : List Part := kids [4480,4192,2368,2072,292] [(196,[0xcba9658743210],7,0x22484a32700400320bc918b81c1e1909a2d1a230827e08255b1),(194,[0xcba9658743120],4,0x749ad0e0387d320a7020207991ced),(176,[],14,0x38b042344205fc1fcca2810041d4000044f194270046ce81b0ded4667b2110053b24d0881c40020a20b29840209044ab2e63db),(162,[],12,0x9b59ba24ef486901b5848a4870685940840c834e008a33f8d20a070034d71c0029f18ace71038083602519),(148,[],8,0x2e45b2820f02cd109648dc504b1d87b8f0006ccd03843208070a751954),(146,[0xcba9876534210],3,0x306c03505910b0abc412aa),(134,[],1,0x10f294),o 131,o 84,o 82,o 70,o 67,o 50,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,2072,276] [(266,[0xcba9658743210],32,0x801b8cfb80ac914445124e082e1f6aa73a5c5eb1050b100038e0892a986060e440295611aa9620cce5fddf96ac8d22bb12ca7d53c8614e64dd694fef518135a6fdc141da00840480d568880e695aea3d3f2b485828a5f0c8c3580c1797120c361772434f00000d902d2bd0032e7a98121d36b180),(259,[0xcba9658743210],30,0x28f321fa2824247c1d402a0a0ff8aecb87b858086100b09e10381a31e260250c0a13634441a334e8e703f980801d00393740e7d13ead624d8d085fd9e383458b0000100312dd81f85fb6c282a5906550200004a317e7e2515685a00752358042204596930ea4ebc35d3642d742),(176,[],16,0xc9d03220c1d33bed91633002c26c8ad41c5163a64cc11091cbe9186e8adfb723af230000f60c42b85d3d40c52f22af22cf5e844c7b306c413121),(168,[0xcba9658734210,0xcba9658734120,0xcba9658734102],7,0x5a0fc2d9409a0d4301990dc4c32ac700efce4309c0c1613a41b),(164,[],12,0x9558144c30bf5790038e0cacab5508d8dda1259bdc4511585204003002fd3648062f16c0daf81058e645c62),(162,[0xcba9658743120,0xcba9658734120],3,0x70a70611599255246011ce),(146,[],9,0xec1216b55ed1047530581241bccfe88c7476680971601ad4405067ff002dab974),(140,[],6,0x302071131016b0119dcc8282550645b40a114c813880),(138,[],4,0xf42c1086c2b4ad3790a0e0736a0a4),(134,[],2,0x3849075026233c1),o 131,o 82,o 76,o 74,o 70,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,2072,262] [(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],2,0x26c11a6812d1a3b),(161,[0xcba9658743102,0xcba9658743012],0,0x0),(148,[0xcba9658734210],0,0x0),(145,[0xcba9658743210,0xcba9876534210],0,0x0),o 133,o 69,o 52,o 49,o 37,o 21] ++ (
  kids [4480,4192,2368,2072,176] [(140,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,2072,164] [(146,[0xcba9658743210],0,0x0),o 131,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,2072,148] [(138,[0xcba9658734210],0,0x0),o 131,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,2072,134] [o 37,o 21] ++ (
  kids [4480,4192,2368,2072,22] [o 13] ++ (
  kids [4480,4192,2368,1312,784] [(584,[0xba9c826375410],155,0x4c3f34abc9a3703b2959e37cc9f1c00bc4038c030103c1530f21200427602c1a072c22a456b2f00ec40751100948e962016a248a1270a15028a05f46c84dfed9e4842eb9f8c155e01c0d1193dd21a9df5af598b4556b1e88fc08954deb9989651cb0299c14408101122a08824204a00b0c25081868d0886107228ed598360a84a74bf69a38064861114908068133722500c98294ad1e818d49981458808603c16d112014011d508c0a4211a024c0604c4f1801d25941757d0c544844901c4a0a4303104727bc2ede4ed4c98285ebbbf4b616c1bb17c3db0a6e4902dbe5b54a10a3f28d3c522709d32a856ca80abca206855e716d3591652ad21f62ebcd136832d32e266314543040780b1836824b81dde44bedc52d15216e82457aa43c531a22726f024709330027152061bf8ac8b0785de0b7d6f0bc5f60ea046caca47e679ed1af97d23abc4dc2f890002201800100f0040100000014000400200011430a9486cc5521031c9699210016c158283528ae1b35689cdbec0c0df0fdd20987b18aad0c6532d5c0fd3b07418540bc53eba8246a35afe3ce801c0208079a0094200ea0100452402240200804487c3e5a0432654bba009c760015731079bee20104e19bc116400024c04c99cab0aa700842da841e79ec1be50e2a331dc280d21a48c3a3de9749f530021222800f18c954e0055812806d4618123341b4310802d80846c0233a540d2890070025b9131ded21c8d4f6211c20bf36a022870d68816e38dfcee04603a019cf46e5e039a320401401e200),(524,[0xba9c821076534],129,0x1631f0d13161a2670f18fa9e9fd5e89805084ae028aa1025141035300e00044e843350886ba8e60d5517e006787f014035dda41936250eb0fc9fbc61dd17939e5902aac482879d2b7e0a542255b76e74e71020016000000140030910050200920410a135454e948909fc78051026f924d9d39268a1ee55988f4a09911083639b1e1849800704a302211004011601a8280a6309063c348454a0549c3650ca08822a8a54f8cd05aae8eef48d45fcbda25f45d84a86a011300eb558920a014ad0d61183102c4ec00ad850d030d21251b581ce66dee2d6ca4b0c812b6dd88a00404871cf6329e44cbc1763558ae66cd5e1d31bf28170bed1ae830231d3ec65350cf2b56dede7cd7ce544b63ccf063e1e571c46a9b0200002018a00514400022020003240078ce4645f00eb915c8234040a90e01c50a54d504d95060aa09c3f148186000811e1b68b170ca6b105261e9bf3bfb823130002081e12004a2086000020a270010009fa4b20346290cc306f8b840a016f43ac4d40b03a4100249a1434b146017611bd8074dbdd199110a89e11253bf44daa7604860120930b06698107b0801ac2808831ac6568b60848891c200403e01c832a306b4ae9a2bfca4a881609215c025050890c108204b410707af3da4454dc2cd4),(208,[],64,0x45991610a78af113081132f8b82728223468c0050090150040053aa82a4e646a5489e4a2ccd3372502940053a0299c93952191281b820044614a2ba80a966060188ce0c80545130027301302788208545a19e7a266c5f385001abc93f376457b9be76bfd34a7b8144ae0c5204688f50ea518d6b7df945dec7d29617da26b81433d887f34afd3ba45008800080d0880a09d524425908058145a660e0690d47140a072a393d2d27c199001020000080c04231e0ca12a10e20021180932e8102319c12f09fb7a4a3479282600000011c0f092c1033efa2e08038c7b5611d1ed6c4361490f268f742c32),(200,[0xcab9875643210],59,0xd10ca67940de048cf01377ab2ad82c013d800288241be4e2feec31a18a2e416eeb376f42640800c009004021305446c611f1c86b9c3870c9946430009341b0263a4827441480b8183017e39ff2ceb6b9c13859fcb180c6083ab55ef86e31ba3007dc0d41a84534f6d2ee72ce733b45b5c6340816128134785c931ca4934100000008200212cf5c4f663193be53143609ce5247906a5fe8c8210af93090004064c050194c30837045519a01a128f44c4cae5a23425bebc88308709209e182000221601cc24d22fe944655e28a0fd4bda0072a8e9ccba),(152,[],29,0x1167ed0a238481de028b900e63d75547f43558c0000011cf3a81c4c0437d25018d00c6f316a86fe7b81b06a2ba3e5cd1d02f502946ea0f6376fb4acbf4a90818200121220c5559b41c840ab2b4100800146dacfa58e532ac89716d18001302350c440cd32e41ddba00d),(140,[],20,0xcf8da296c45090a8fff9e2d3f0a40250a84000114b3600049a431593e3948baef71c3147f165872b0bc7e00018190440f6e19380100004308eb50d33e88b36854992084b9c9051b30),(88,[],4,0xb4560a23069e1a78098509aa0a96),(76,[0xcab9875643210],2,0x29534ff363b4289),o 28,o 14] ++ (
  kids [4480,4192,2368,1312,704] [(280,[],84,0x3fc071b827f74fc6757f641a39413214a613e17c4cb6086980c4101840482332931481b111fd69ac4318ee2186929a13cb3718c6c206012300220101a000041c0b80857c94c7010b2d009118089b8c14101a6cf132f14616216e00f20a80a0d0001c958102b05707f46d8735fa7cb24abbc6963474b0ec14d020b4c3fa3d2d72395ef2436651f92c4e201a48c2ab05cbd42caa0df28cee87d1981990d799a1c5938e56e4ccaef41f1bde42e885c3142ea507e0001200082250000021008b908ba254508edec10705c2015e41012185a604d81c6046ab540acb8df9c542202008280883120042819114f87860614001b952240e9044d6511c64293d4e31fff0f8cdb8df1274a63292860b1268185004181846141606805c507c1e0440d4c914f10c1522952b4042f0ce4e081641532005c),(176,[0xcb9a658734210],6,0x2668500c0359e509b5c9baee4f0010238127866223d0),(152,[0xcb9a658732410],5,0x1c1408b24c105db280282240a44404695420f),o 28])))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : ∀ P ∈ p8.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p8 (by decide +kernel)

def p9 : List Part := kids [4480,4192,2368,1312,656] [(584,[0xba9c286375410],145,0x1c9b380dadbf7ecacf418aa2a7fe1b2ed4636a322800a0890ca00330045910480088f5250286203b84a838af0a4245035610d32b01610d0b8089fcab5852aa6c49b526d88f28525c88c1a106e9b6804cd2fa0cd898bf95a7f95f9708022d01000808204180d80458254510338913c8690b7af1c12b4f07025110611d32e6034cb654a919a96982ed9208ba8810a2033110901406890046d3d801a0834054046b04000004810c8158d40212dc25145dc5a8882d6fe257b8056a8bae72cad231399c74bbc694422285aa1f24f8141ea250c283870d0204ace677582c718d6061311a077ecc3630b7003c83bce8a4f222c5a77c129ac3cb920e874311f020a320619771daf3d94f1a497a6c9b887cec37728dee71fbf38aba1240cb9358484e10ad58b87328cf327ef0704a488f7d60244f143a8345c80400038100100551200000010080880042814cf26c2f31c2894361d581ce33a5a893140d42fd261028092808808bb784a80b491a004a81183187507c6e04cb21c9b7d02cee71c6a724410121a00051505001188040820460c000ed441a4b22a21744c3a410aa0e865440889826cfbc85055d43a82212805d6e8a22034b0ecb6e9af326ab3be3a08387ba3663f13df720f102000061c4129b4042822118100848204457780a43440d403058521c0311950a08a2c8501c264606042e88e2e1e1c1ee7c2488de08b51a64a8cc9c9111915c2613d8c0d7b1fab9c5),(524,[0xba9c281076534],121,0x9fb00e636abd468571b5b1af224f3890f921003f744085b08201545d2020318045796040898c05021645d042820054e130040b078f71c22d02d0299b6d256001e5bd7e16bb4cfa41a8005a22001018000c10400c802002a004430a9584616421821ec8a600de2831c85b3df2c87c78138e10d0168907c0a808100c082441040de20000e7171ca290f2210049cd15e90a3f1e047021a804506bdec82ceef75dc5b7725e1340b3c67e7a529b7b52e18752619a587e034c6433f764f2c88c363f3bfac21abb99c5474e0ca48af9f6c341825832983a850205497938ed511db636b2d42fa1d0e2a86f3e5496384c0c7cb0e6549243727c76c81c9cab44681bf09bdc5120001030121a000008000800080800058c6302e0b29f4b81f88b1efbc103144ee82110581f04ed0ba81f8188ec2313d891308c151b5c57f05bceca60344811010400010010006084102003011804435de68a32e7068f9081e86a06e94208a058452208e1c5ca9b8447213c32120a06b615c6c526b540342bd41c482a281123002000912240400090601b60c0740404cab43744894aaf05328c694b50086d959080e60b6691c04007c3326d10d4c0765e828c19cb4e6),(280,[],87,0x627760938fecf27091b6f370400a3110d086504100461973690d4814814d6d9773960aec6a7bc2312b70d624d8266b54ea96cc27bf1c100040812011c03041051006fa780825cc1e8e3181d8358209c32830330a298b89401836416080c4c02031021308932000de766c3b8039e97df341f039cadc1735298b4eeee8a1c80e2b3c481ed02ceb1c200bf5bf6a2a8b9e06699d11f4458127f5ac168341a531302c250c6fb430b54521a8be2e88970ad5c2898627183eb09e2c3540800800240210201200012cdaab6f80031533834f6e68d10b970b242e19204ad5a0400fce576a04834d7720000170804a00111003041a69ec128a4a4a05d47893d7a43210cc43e0901f414342430e3f0ab658ecdb9f722cb94a000a418000892845020061e2aa3404fe6c8313caab4c34140798e1f02dde1ab122edcbd3b3f01a34c),(268,[],72,0x1fc209e3a143cf66768c883054d4812062061123cc01210c8385992655f08a4874188d8961d9accef3c6315161aa250044404610440005c8c98b81a88aba1a019861a13d90ee036182858a406f308e220c6922542690851150e14426ed3a5565bb77eda9b7658132410397f2e2998e6c0d7e6d300d5240da2ea0a4caea89224074ff12e5521be199f2cd440f411cba5b59956fdba997d2083e188000300610022200c713b840f9882841e08655750481ce119d012014f000a0ad1d15590123820410004441286e54346286dc808804c88014e8ec288a0a859f1e2cfe024665c94c922829b04a20f0785025c60206905b0683a00f5023826039114419a14e804cb3454485e4),(200,[],40,0x1d95a8fcac73e921ce410406ce219862ae4e510451502dcb8c003219712090054482cc55454408120da300840cf01c5918104d6fe4a308c7d453cc25939019599c30438800e83056407bd2aa853b1d3906786bf4d500000040025458c00040d2006926051384600255a05a0400400ea528f22a01051a323688b9e882b72e8cc300999171343f2271a57253648022183f4f),(140,[],22,0xa976218108e972106ec1b22046244b890011099a436170ac2a3d0c4cb3da9ff3cc206053148801aac71c32887ca8d080802825cfc3c383904ef18a3429d406035028602e9061802c306a6de30561cb5),(88,[],3,0x15780b0de400d07aa0142a),(76,[0xcab9875643210],1,0x13454180),o 28,o 14] ++ (
  kids [4480,4192,2368,1312,592] [(524,[0xba9c218076534],130,0x39a3d5f74b799c113cc86fcb7ed6f87ee21189a1820d01c182c95248e000202b006380968238a800024d0268c10dc6d0271cd481eb3f0e074495b9ce666290637abf9b61d30ed1083618fff3e5cb3d9c73140007000610200e400004804804101230dc421a22381224409cec842ccc63b033a00f8a7406d4790208eda51010a8d654c06004e14452020a8c00d4a9088c818455007c800660377000d70211bd90819a08f15feacdc040bdee442e02537478116903b276b0c255d86417436adb4242499034248846ec70c52afaeb91ccaf466881759400b426aa2c05db04c286860d76e1a8164d892ade538186df676d511d1cfdc2bf3447890f021623e65a1b6f0aa0dac84829d1504bc93c5273973b4a7014cdee04600d2480000000400008841000008100445496ceac012a4e8c3982da2a43533f200b080484a43939470446960ca483e80268c825f1bba866fb0e5443091004181b8e081d90011040800b801880c001984000706000d0a9ad4869089959cbb1188a010a06027c440026a8425a300007a61bb5a3c4f29daafd01b96c2f5f59e1c59fd080024048a66b020008093000010806034ce84ac0006035148d05b005f934564084e8e180e0d684d55c661e5d072616020ed3256d47a0087044d91117eef5d47a7),(280,[],88,0xbeecac501793f9ab62acbd6008480000443d00d050919317928ad41980ee2aae62f7a3563eca0ce57ae9b36652ada6f21039dfe8fa02652000000c05101230200030c2c85ff0786649cfc7a3835ee84b539049218a48fccbaa500016204a3241020281150be048171489105d902cbf8bd5db04b181191633a31d8870ec9f73d18e8179660315ae55a15f9bdeeea6bbc8aac80948080461211995ffb5ebf84ae97480c35617376c91edcaba80bf71f0c514c89561fd8d53fcf16102404000098405c210000210093190921970308a216d0a8ba1b26402c00964190405148138d24af2054824cd6520001f006103542136108006a460cb0c6c80ce80ec18dc8280210200a858088d7b86183cc1355370a16af45281bc401220104206200b815c40a42440cda8311ca0024897342b35837b2348d809966aec6ddd8e04304922d6),(268,[],81,0x141c91515deafa3adc34c65026089002c6600a2400866cb2112e9c4ee200569f972bcd1fdec021709115ee9a585aef8373d837402284040015482013000fe0048c05850bcea41a2e834000a2e0a145f10d843d00980006407008c00cc16993f784dd0002849df65fc093b4149f027664a9e37922c184f81ee5682369add987e42908d16b1c8208017390e97a03c4dad9d68da8b17a6bad8d15d71c40d91943fb5c0adef809127ded1d7b14982008020028200280044014715e9c42422c0e844405786a23e1805715d8eaaa766e039822f32758317820c44096100088009210ac0d1904476222050222004061c2496314e550430af9d9c45b83f0773e7e63008242708b95115292367dbec8c59205275030662e269913f45d7d7f2d596c4915e0c0d10d90a819),(200,[],30,0x300dd65126fa17c404030045c53865a0cfd1df0aa310158130328a104e4284484171a29eba08f92db7b400e1a4a800d80837a9afca13a1574e7387085d6072320008101605cd28a62d36a0b8f90228820024a1e37a6865d04c0430a418450c1588118501031a417498de8aa9d2),(176,[],20,0x20b95403e81300473db5bcdf4d6100080f8014b7a1c2b4a3c06362863bcf74ff38302c7c89356bc0147ce004003c80eb202c0a1ec48a200001c00010783561400883dc3c361cabd64),(168,[],25,0xfc914160047406c881a8213acf4edbf0014124970a240805022a0404a2d52023ab0a57dd71010b1fe070b2270a2c61ca8343a7714c0000005514386088397e79aa200201863e7e0b42250eab959a4052a801002bb9d72400e582b),(152,[],16,0x543d24a05842a0c0c8600460eb064800c40a3b3108850c83a440c18abde5f707cfa008090709b163f0f00218f4c61c2aeed800036df6e8d3eef),(140,[],9,0x1ba33423544d002bc0600145cd1c4f68b8b66f1200c643ae4812093d09027b2e50),o 76,o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1312,536] [(518,[],110,0xa1a0ba7fcdabe5bb99bd5605a3091010a0602c20bb6100501e84114237192233064c0248b03b00241298ee405aa2734d7c606fc9fc93449eb23f40202e2548bf312081d030018204a5418a018044840040141679648128f901111e208e64d8a5bc829c3020600105a0069201caba3808844440a638cc0163037062050919c8606c411c00c872e21830106177355678cfd9c4e942fe213a83354682880094d190124056128e10d845446530ce6accf750359d87602028dc1370f46432cb2321c27ae1031923e30d71443fa1a55822616bfdba9521b1f223aed4a74e35415de04c85d9aec8af3ed13ab748100514824800083223049008d4192d41000054489a14610c83480502f1a090595c8618188992ae70158b06bac8693d9d0122065a61c0b0394ae8510090040854400009001d0a0010a1752468da8409171904d802500a4ad6d91640289d2523c95243b302f16e762c9d72970c484052101204aa04112100b01c002b2a9238b284032cb000583f011d4019a1d6d4974febfd76596b60f8eb081a3a18d6864b0d8858323e893),(276,[],79,0x5e812689000b4c42a9f02688d10254428125c54202641581444255b464727b9313968d07097a2b6ba1f40b366e0d2329ae3580098a1400208848084093a8e89474ae0a090c4065114486500d5c83188d408080438e00e121d9015064172880b20c08407d83ab311229430ae5ec9624e8d1506fa4c60b49d474aa1048748b038b2d551ca19c5f5320df7ba1ded69a7ae1eb856749849e155e6b61a73a4e072efa735cd623f10cb31e04000000508108040008c3f0a59454710243180aaa5402ceb5bb490b5e1d8f19b1994b7094125ea500200a0d1c04800308243f19a1e107848708c800eb124640836161415616432697f9942fb088b590b2ad90100010000220c61224841195413573ac58060f3bc4117a67adf1670380b5534f346b008),(262,[],70,0x19ad5062d8ecca12e8a56102002269f28c110a2b61bb6010318a2a0286a23efa1a07917341ed397ecbcefa8458a0832c40000c81020044120e9d4480fbb07051882a39b30109e38d006022204231a05081be45562c1701496ba36291be64f2cfe7580608874807923213cc85295e444d3c30aa80b5738b35099b7d2af75cc766c900b865d0d2234eb7b24d9be356c30dd96ccd1d8c60180200400012014a019f576a59de058098de005109fe5e08e026a8fe168bc08817a80501d8011000514013037883a8a1dc20b322080066482bb082bc17ddde3de67d2e44e0230ec9e0008782404103408060c441e486f5cb9987fd4ecc4b915c29d5832388450401),(208,[],40,0xec7d1584e08b80e2491630670806e1a6e6440cc49d0b6a4e46043900006293442e430dc80456590989caa15121102058a8d8b2d75393eb364ac6ce0d41910ffa42da9630259932974b8330e2d65e7dc027de587f8d824000000868bc33e2272128dfc073143d4b0cf6004100000268263629f50b82c2522d146982af7f31108802400ee030602a16da8ee99d8d8842a0d3),(196,[0xcab9875643210],26,0x56d04c025031062aa28c88117a18ecf500000031bd8bff34aadc8649205641a1ecf95b553992695b204a8c65954e585dd20c8b6674ec950c0844242520c72259820e88ec20008041089241d4a0e85403820c201560977880180924d0a91c),(148,[],18,0x1db2f0b803c0cf0a0241ad14081020a20f1a204162ca9af8140831f45ca820d5ba3bbe998a4700602180a4c8cbe07e8212160b051c13fdb004442640fce392268d),(134,[],6,0x20723b4140f99227d88a1324514282c1034b31300cd9),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2368,1312,280] [(208,[],33,0x30546eb430414176a511150001292265b2726ed90142412144069a28078e0290ade292c4120c9699462c47a134c8a4a7b3781d08dc88f4388098dcc66bbfee4858a7c2a267bc02c814903c98c032fa01aa038c224568d000444c048884197cc3464441c86e38ea0c804012209280667d906b47194c1e31f),(196,[0xcab9875643210],24,0xc9980ac81b3f00a080de167469effae0048d0e4a021e40108402315ad9c66447523a4b4d0215069c9e43d8ba64f5c411ab57a910020082a5334aa85a289827445c0039018c01822e228b4c5135c0044826745fc9252838)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : ∀ P ∈ p9.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p9 (by decide +kernel)

def p10 : List Part := kids [4480,4192,2368,1312,280] [(148,[],16,0x8cf484071078c72b45d52041833e84824a3435ca4a9da98992366e7d04a8be3971e086406995788720bf0010546083cb8b09022809934c2a3740),(134,[],5,0x37022434306c8d1fba81a134150f21b412a9),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2368,1312,208] [(168,[],13,0x142c8218cd32de7e2302c1c60a0292ab082aac1793113c2ce9acac9810375090c00300c0e8c886e3b00228637736c5),(140,[],9,0x5aab225cff604508c004b40d102322c19028cb981200204010e4eb6cca1a9557d),o 76,o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1312,152] [(134,[],5,0x44825717121c18e0e435307a291740da0420),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2368,1312,88] [o 70,o 52,o 38,o 22,o 7] ++ (
  kids [4480,4192,2368,1312,28] [o 19] ++ (
  kids [4480,4192,2368,1296,1096] [(772,[0xca9b786532410,0xca9b785632410,0xa9cb736285410,0xa9cb735286410,0xba9c683472510,0xa9bc623784510,0xba9c683427510,0xba9c863421750,0xa9bc823164750,0xba9c863421705,0xa9bc823164705],201,0x112979b986e497c57cfb21b2f8931736d692a54b85d0e71b2a786832b44100823d4ccc078180c42de9611410f10d5952c08491c94604ce7baec10900b0380090210a050450856151441411955d2dfaf48f93fb126e9d446a62d81e1514ec3e9aea9671c2b9bb855406a7ff4a9f04e070dc092ac5629007713fd78e4dca3239201653000804d9448a000960420024003824016000410800a22864165089c4815d908be0484083cda022a16547b88d214b9096124a3e20da81801906f0a7ee6f84e55126b30101222cce01496801a0800070021108e0b80518020407490581832202105e0102502c361b064ca16205228530aec8cc4b45180c64ce7486a10b5de35b01986685d04236c9cf4fd9e5c4b8c974aa9a36f715c0dbc05ba998e01703f2ad1e0d9c057323640746d244bf8ce68ba35fa01462d6c4d114f4685979cf4a96c5567d56b85443b03d0f0d69718091a43960512002c8baba179bb0e21c2955963e782d9a2e2a74d4a51a37e203055d95dd8090eeebb432d00062789426cacfb50a2cca012d3b49628fd19196310e24b3ecdf1e578b06f11509c52e2f5da504f826a4bbc256381c68c0d0fd12000002c000000120502000013000008108841000008600006054fd1094682ed107104e97f522bd89b01a35f28803b4d37306235da2084021a890e27414a580d8df12188030028b02090d00a471dd873430ec82659b668b5031d7004a487826c00f0c5e800100993604003c0100100801280010000302821820203082c85d4312240966016f5ef081012083e3fca87a2ce329aae2021bef0e81321c31d06a90619d4130df11b51f1c0948f033839101cf01fb82c2e8aeb7ee94d420eca31b228df9d9b42e593b17296ac18a0106428404880042182604c157431a00119c06504c01100938a0409abd94128300504c8c1b544860d6500184c31086160670bec66ecfdb5051c2e7c4ca1e3f73d847c16a0c88ac4094fdc728dc860c5531ed3338d0a3d4f10611267344fd0248a111),(672,[0xca9b567843210],148,0x6f24b194282b74db997a4ad2d72414ff4e7b68cd128081100000652149c23005d024a00478602601e284fe32d90c0a43c4990231316db070fe5e8e0d9d13134d64219c306afd0f56a6bf409ecf7fcf6c64b9f23f1ac20df13293b32c7c708000c88140c0885148080000111ba21038007273c2308a205638634d3dfb8c2400c20820851c7004208a28450824d01817620411ec8020203e01130902269013bd5d2c3008b0844444e0f81a2ccd064016c4c000093c7a2052a03a6537d1b429bbb265aa9a452dd7a162127c4ee41604404b010f090e3648290cf4e00bd3af30725b86508caf285874d3714008771780138472a224bf8627ecfe20a8e6a1c62b8e475ac7187883804e45476d970fa38572b1ae91caddf9ceaf957a074d8ddb663c9e650671dc855a6184341405a65e81c71d35aaaff57932c9053129420104300000c0081c2184048c4e82000020848163a07cf543ca242005828639131e0349c12c62480bfece1284c21a0a79513018496e93310ea10c834ad34e12148238832216d9fe78f4140040ac0271203140c200002f4024040c0080016394119864306021c741c00ad92c0107a160f2100010009d88851d4cb2901641b0036d0a7e61c3326eb8a8a5f8de1e0b413dc6eec0dc20400c5b12090300f4109493100c171088330830910a00de23c530a622928ade108a61244e107221d133a81d1212105304884409e29963fbd0418a22102e62d6a06cdbb6991964617dc46),(656,[0xcba9658734210],189,0x179cb8a7ea94675aab9d8dc4a3398c555bc5bf74e0bd791824c7f5c90508098172c0984b97f9d5b58049d550a3684062818001375111924440a104214000100241801140c09834d7454e74926ed52350e0f1f02d34694adc1412c1fd8ff66a34d40a2d99082971d66d351281b42009f82475eef077b39d00441a13445235a00611270401884015100004711606100665552941d96e40100d020495e12963007274185747ca44080000510e402012fe5a14242d890288314ea8202050237018a2b22204001c0d20c9964e7103468080820d080918147f3a8a6a0392521f1469b30c0875e049d2836d102f201b4e793e5953bac6e07ef2b4a82239f04cacc66fac94d6e0d4562e53973f5fd201311192931f8474789e0e3181218f44c4e039ae241658f9880431d0f733babc384ba09885e3acc908fc7292d009013f93edfa2a50008867b14431a0b768336a1a5210b614b671c3dcec6d5a404749997ed5873482a793224a526d2461c33a94da09dc5dd9209202e1eff8078e45b2716ecb853c5d45ec560497aa5f651a3d6c0ab93d21d3cf8604604000a01000001022804080000800008401000003000bcc114752267764f4626a3c405ef326db381681d1e323e1206723aa95fb0cecf8474fc1015a7d767b58343988e429c5231c2e768e5dc2575b98020a23116b30425700853a113a45c400021010040060280498201100011051830000000428d094e6e1177a8a60fa0a10261c0196370410639722cad42a0a061473a8a09be4950418e010a7dc10e0042f07bf3a7142f5bd863b043f90cd30ca3be64c0a066cf32fd4934d7bd680880052c4c0d8b008000000a08404310183119840840e01408cc040c860304c8da410001b014452a2e3031cba8402099a13d558f2351c4e0101b477108ff4c440941654bce476b5879a5864341f97c592c7a4b96894d0a9c896c94c4033f)])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : ∀ P ∈ p10.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p10 (by decide +kernel)

def p11 : List Part := kids [4480,4192,2368,1296,1096] [(648,[0xa9cb548367210,0xa9bc376248510,0xa9bc376248150,0xa9bc376248105],187,0x2a96eb0ef767211db4c5098b88d29d34743e8c0c2d701fd0e02047e31d1a8800b952b2811d242470104b1c3d9650e503da3303005ca655a810a1a484117a10eca690000d056207110cd44ff5628ac5efd83f42b02e192704a093f14f9199f8ac133477a1fa2a1497de24eec40dcd873ee48e367cb79845b0264004020682221620c2400a275440020846400400c04173213541010ab1241b61a5f4120477a00cd530de10162134004584920484070540a25c544208198240005eec86411278405cc009628100cc1173cc18e701808024025a9636593072700382932b53c64d410410e00005a2f36e04212ae43d39448e42e0a5a203237bce8d29e47a7e2fb625b19e4fcc80010091067615b672a076008278ee4901b3a03b373aaa0e43d489d8004bd094c3c03d69dad55108591719b00a607828cfcbf5d6608d2b0441166dc0a4429d816471d97a54a9892a1b50924f1ba54176e31028f095f0f9d7f12bc15678ae46919d6e1606712b70e55c47c7400e1b5c5b4ae5981f75493207a2dcb1be752ab22683220de1d3608e72f23201882002800000810400120000000000000590080080820ac6113206991c0dc2112020eaf35623d6e945f60f82ee861950212448921d29a98c0131f8c07dcf42c881c11d55a4cb22c9c808539b887d3f10253a04ef8adbd915b8258c9a0609422008411010069100079218088340510000a800d00c1c928370c01d6dbc24c3640c1088cb9125dfd28a0e0589c49a325b96bb83822082902037885d42c283479d101c23103e8d9962d23710168897d76d6cfb5310f752030f3fb6b68081d4a024228649428de200948a530284a4df00002000232840495040012253204102604030802b62400a807aa918a74474e110c36bc160471e5355388e51c1c94b4016d9042eb051e035612e5700ec1a373150d071f7a012f81aac32),(644,[0xcba9658734210,0xa9cb735286410],169,0x1e275d2d7930448c03a7b951b6c3f8318338f330041606489cb8d32245600c949c86000228cb190010545490ca30809006884f19b121b4f7cea09a310c47d5c3dc8bf9fed68d18456d4d74d5cef6ce06cf8e8724ae97e6dfeb1300d08ba7a3cba3ef9352c5a2d9640bc28808020000140458a14d26210005154002c28241681a713efa4b358140274028236b0150451e8602cf0b5844c510001a1c805428b0041660a0281d044c0a8129311129730ec0410626850019928010155020996289044129040818df400c994cc316b015c0432c21488282e36a2a8d171bd40601d7e5530219bc1c21c490143ad3759317c03253ac3319e9ba144d32c91a0d04ab071dce95570d457602a01882a081e048f84e16feadfd4a00bb2870330e8465a183846b49704568181e91673652040990e531ce1106293144f9c070c7141021f470eb4ed387fb921a1e05c9378dde5246cadcab8014ba50d4c5d0db7860cf96acf112aa2c4c1e6f569a920280000a8800000402001a90010128200000082002fc8e602a1314ff8c20b96091a34e4808b123d1022470428f784422b7c0735570097316a5e266833452a98fa90bbe06c036600e0ae425008a8ad25948f819e51a40420000100a82012009801040020300018c108022c04c053651a0a4316eb90d965a206011962861b84166a96222e09c0b1d868091b367a52124c8109b55839e78560a7bc1194455dc33372fcb535810ddefff419b804204e0c0004002020000e24400100544610096121d1cc4850c1088ac5624b488882ec1a90c8706179958199de0b8192a9280ca7aad24f31cbdac10d709305b13282f054c06f0a486064984baad24051149ee),(518,[],130,0x302b1f807b51fc39dd91752a9b8e039e78a642ce80e870092a3a0281018018e16d0222005f05e1d034516303bf040846004698f5688a07b6bb21e0157c32276b697e30312773ed41cbe3eb3a011efa4fefe1310244844840051200710001963d030fb00b4e1aa8e81a8837031a3192600c308c030b32a9101c0e1c48040322040dc3026a48444416cd912026c024850408024f2004ac883a4099b3b645f4cab4700c64b705ef175b2d3d12ddefadfa5f423b0c1f316d6329ac5d0f12680ce1202946c45869c635054c6a30d20ea7c4bbf6aa8140adc3095b6985350a257c306cea5b9fbd4a02011902eca892aa88ccb09823644ecb55917a96c1b4fec8b1d17ce10c57b0e560ef4aa31ebfe72ed1160bc6ac4ca5e100808000025002008220401000800001831b8ad0b70024605904801bb048a7c8468793237712948c10cc73e0ffe00e42332d64fc6086903394225009242459b87021420840180010400804380030080000a4261d8a6163406b71ee817491917f1ab4e91112407e2af84e54084d648a2c5e2bdd37fd8cf6dbfd05736bf2906bbe8a0103668461c40c00002b1278b08520311200020e0086309eda55006182d830c118936e065e75229faf7ad4a9d9cff5b4a76b5208c838cad2037b0bb1143869f7bbb),(296,[],85,0xad9d3a56584eb0d729f3a22b22d2003644c9a2014deaa6e946780d4890c9c481942a5654c00c5bb4260dbf5977c0882edb85643a7f010819a5102202da48092e21b430c33ee74828bf2487b9e10230446c09241c343430000018d2a020392e720e62b12d1120aeae24047bce0ab2478f401a40ec4b510689cbcca6381a88e1519d829dca8c38f16799030811e618a20a298513154f5a2e9b38de785b395755595596a3ebc0c8f81541c20eff37f9020a0f4c8cfe102000411000202400000012a538e336e286dc04ba7d86468ea09481463108a64a0bd774c15f1201bfc5040410158410b8610ca20307cc28034c7038611ae2e7a020900e3a10a308962e1b3ea76f04dd6b9999ddf494d28600950b48211a4804190243a800a192062409196099808260b08ac5b1a50031a0a5019b2130516b27),(292,[0xcba9658734210],83,0x7a2bdb569b589e2b6648d0054538200100142a1dc1d45708e3744ec922a841a49a906a009cf6050445812f01a1a4f17ea134dd9404108464444c00809180017d2113664256224c04e02109844820caf90c283e9200281802071546208848b4905cfb9f0d12284cf3cec84babe1eef0d0e5c1c03a551112f0441b829065b03e707a24c50022e0e096329861b64112508618409d9e40a884845a40a30ee31aee84eea96c10d651a6ff35380850633105869016021080014044110820a03e846c8a931371d0f9060045a0eea8980a9acb51d4e00701ce52c1e648890208008000400c650000563871a113646a710ea464e4c9fc942a6a046a415cf11515d60096d092c140c0310c0045000e7012200700d26c860eda00e112af0d50b25083ec1282c9982432f1f84fd95069040b99),(262,[0xcba9658734210],44,0x23fa4b5bd540ada0c804016125337ebc6872c2c69574297109f91910c18534084f4225ac936802140842219018a2f8208006351019f67175a07203c6a1c18c03046089a1f1746d1f3be0ec283bcd12adcc187c8d6e5b4a91f610a190a99040008020209a5c23d441bfb2651f8e8cd8b2b0d0707270a8aa40008881501109618b1540229376a8a7762cda600a89308018c24108b06d5f253223d7094f847d43c),(176,[0xabc9638457210],6,0x1b80f2f188c531016e8423bea802f0d520191900ee6b),(164,[0xabc9638457210],5,0x68a054082dc114413a93900eef1d31f0648d),(148,[0xabc9638457210],0,0x0),(140,[0xabc9638457210],0,0x0),(134,[0xcba9658734210,0xabc9846375210],0,0x0),o 7] ++ (
  kids [4480,4192,2368,1296,1064] [(776,[0xa9cb843576210],146,0x347b5b685a7039a3efee291ba58f7de6a5aa6042e814e0a1b020010720156e4664c27100812d4190420503a4acba27a8846422c541af1c659102c88fcbe7fc4cc67b306b8d04e83f810fa35bff351254122d2b0f809c90f0f4af3fc90210011b0325a1e01021a2008148454104009573f7292a1681073324813902ac648f3486660054820d418140421ca100f2223928083bc6a00640d12506602024a2a9a801154408105245ce2dc80204612316404114d680a06cd80b0c1119cc549a25ca75dbee967310449ab38da08241a4a5db5d668c217c4c584b04038b440c879a35c4dde0418c1d206c87f68e266a6afca952f63a2ace4d9685924c202b15a5c140b70a5c2f579143c22378fe6e6ead522b2c66f1131256ac087c8e81998935e2f914200a2a99d5fc2c5bc39a79814aff23d0de8a039998b1b20010020200040442040684009004014500003d837d324c0a28852216145452ac6200140ed1922c494d272a315400048a420d07aa07d5316a2e36312a43a05603a0a2dda9e8eaa810510001810220382220c00c08000413412040412efc003724c1c434451c297456930d96ee4ac71827a10cf8001c61842942b386014c2990284fe7eae56290b9e052cc5a9140fe690661040cd0132600560a805c015a9563a8820a2902c488a8104b883c13c835815a80048021058212c04016ce50156866b976da00f8a55076129e498cdb0c9899d000cb0215e9e08c52a1103),(772,[0xcb9a876523410,0xa9cb732685410,0xa9cb732586410,0xa9bc821364750,0xa9bc821364705],175,0x2ec19c828b897f377557bb46303f08c8bafc9a0665ac48814548d089198050d2a968d0010a34f8a21588cc312c402008102d4ce64a00a808590c68940603502e62195d9c21974ded5abe3fefb1fe276471b9981b7aafb8e8f0e15d49a8b9746c0d0bb09660cab376c47a9ab7b45140041090c940108a18900601200010124008063000694941ccdc045c5883ca1a8024bd29150031844008532063ad2100d838009589024540044036360d462717744802502b4289c6078289ca102d74c62800000a035400206b5728388c4320ba6c284e200433885ae54a68547d2ddee2a86867617f7e9bd5e4e6da7204049519ad39641a04098060110f84b8e0a834ba081d88b8500aa491d1e36364e8343fe680c1dc64548ac34a53673ffb5950979e6a70d8273b7389304b695d13b8e05d0d1484084ea60786b6fe03216a4855205d2800be175a6bb401866baec666656575b5a58fcb0c70e3ffb57270534e34ad44ef5efcc49d92e3ab6be27635f41e6d167f2566beeb0e461000800442901000090005001f00000400020009805253528203100603b040b6a08580de18b559f99f483a841b21bb247088218981a708bf82c02847a256ef18990b6e6171d8a34607d7845341670648bf0934cb1d0006200000020a00000084202823c2000042006214108232872bc1f84a8e1eec558086881021825af71903183b0552c241c217b5c0152e084700810250c1da6028142060294840355c1f4c1deb137fae180c5a0769256b41f9480181002062c0a08721c0021200740308060a4800a103d02d7800306e16e0a84a1bda8a1631e5a3604b0c385c872767294df4c40800fb20d70c6682b30346c3d6e95e430383f46858d7e53fb95010bf36a2315bf0e28aa)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : ∀ P ∈ p11.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p11 (by decide +kernel)

def p12 : List Part := kids [4480,4192,2368,1296,1064] [(672,[0xca9b567843210],154,0x2f25a61eff1c4d10aeb5a683b92aded4ad4ef25888e80090418b10c4808120268160758fb598498045ec984308138a168533764a23208002806cf9d4d0198c9586218af5be7a714f8a402e710849d6a7cbea94ad0545251c02e3e20c414ea0dfd9984111888c000200c00015c08000a090000a0190431384dc3ada7906ade08e8cbfd608ef700d4243a826331d53cc003a1ea3277260743f7455a22003b2a3c25410346249200072c2091296840351ca125407405ba0e42401a9230a118a5a1e02c5ce8baf3c6878ebbc64a118d085aa87b0084a2b5bcb58c480b62a87931a064ed9ded33a0834660529724e0941230a1465a10d2b0906919850481e82a1464a928e1b802e0b3994558e0a12c40089f69c4a567024cefd4313303fcb71f3c25523f3093c79a611819b9769ddb3cff27d24261d3f813a992d70b098e61b20538575580c51b9296e6004a482500108001b08000000085040006002002644db29cc248c1108eb16377dc0023e879b0c53a0b0928c28144a014ee388a80ad12ae80193e2c161f40fa14655820c6da33fdc0ce0b60bc451811049001028071112284510100500084001260f8b843129741c38a914c60212d6bb5d8d0ba22246c92688050d06ac9433ae3a5c07195b334da7972040f9d7db194e7fa16b6fbdb431bda94cb00b00e2400061804610000009100000418a221ba438840b4683062c2354748089822880944440802e846ddb2dc802f658a0a0e30485a1b50fe4fa9108a44066c47ce457ebec5ebb621b3ba2704),(656,[],175,0x222501519e6ae1e184aed895fd8301c4b7611028701621201c4141b8ac28010612883351980001a440a4727c8cbd065d188c83058cd29a04981809e248b140b31207a59c5ecf8906fbdaf3d25fe7eae82e0c066b1b51fb09b473127d9cafad6e1329d966ca9e3d9089a477b5c3800c0e400080814008d0000e12200228a0014b0104422a86002914a8a50b6c0c76a289095aa4060c09ac9550ae86429e6c4d9254488f10001471445d108a12016271240109030222a080038c420201008c4a99e128012008844d0568f2b0144ab044304b0004874ac4388e889a0358fcfcade4e688189e341f881603e6ed14bb1858515228313a0c34a4b717b51e48d42b3f0a48ad25a50272070c9d21100423af84d1c3c44224a79271c40ea4980c62d677395803e1219501ceeb5652b39ad52b204b18d3282606d6c207f2aa8b9d5d5ab21540189d000d6415ba901825502e9003fc46683d53427d880edc762a98ea07e330ff022da449b43ebdff69f4124e6213133446e1eb80000080040500000028020420a20080100000200108c7a9d6f140b41bbe86a1f9c51a81d8009d73d339d96db9ca8076e72182d7a31df102741079db8310354ee98be1c1c812df5708365292cd8c48610abf22fcce11d1b03380500000046258022080000101800a00021088009c10fa402b7411084d69983712a8843ba9630056073c6220cca38c36280096040dab120308c3400a81308a650e4cfc204fbd21363205fb442dcedbc36c1069ee224f126880d10244012a010883010c04840088b58c060199002cd808ca255502a96ae93867e6736a4404a5616881178549a88a0840780e7b59a494d651a4ebf845382d55341ed4298dbbd52a878140809401168090052f0c233),(648,[0xa9cb543867210,0xa9bc372648510,0xa9bc372648150,0xa9bc372648105],171,0x352eafce2fdcdf225e0ed1ac07dd1d3c823e00b4dce0918836e463956a814d920884e04152c1da9c050210c8c4c0035308002a060002640374c4a400a4730a309d661b3999acf7d93b01b866c0670ed7fa3068d4972608cfa7c0e325f97fc1d5836e4d07757536ebc911d180020002a21f08002140c800900468a504001008022f900449aba00ee6cac66444a8c32240143475ec2a28d577da043081423652108179022800298d3208546226e314820400800208b20380100401632140555c824900080a2f7dc76f82e18805d907699111c060440e02dbcdff7bed990e50506e6a8dec860e68662a3b6eef13027776899018236ba06c5d0585f08d469cc4691eeddf04613547b3ca9acea3da3140058795204562982207a4503007128f52205ac82272427042ccda555e6e114785e5405a53e436452b33297634f679c40730cdb67befa708afa05debd125ca4e9fb6e7c7206183040f8206e9fba84b583c1ed938b8df1dbdee6d5f30e04d75109010000022c010a010000120a01000800020000011ace4da0e828510c14c9a31d821c8f02b13036074c881852c513330b13c059eabe32165045043995e1530270121fb02ae9ce727b3dd9d05aa42e9b6d82bf29118c022780422000840210101ca160000102d0a20014cc1f8a0c60216d635c1919ac2bc2b23688012339fd08070701767500d9a295383e81722210c1449135d8094c92f2fcc9e376fc7f0776b66d481d9d1d51c762d9205050412100000a1001080000e98942047090200432f401d6595df4c80184d2075a22c0d42201280b885167e78b1cb5d9a150445c60e833c2e52c04d240a9cb8b52179a484d5209c35c38f0ee85180ebc05a5886e0),(644,[0xcb9a658724310,0xa9cb732685410,0xa9cb732586410],165,0x19677d37b72cee1e68dfaf1e6b8267ecea2bf7282c87a78009c8018018200000802845090cce4d33890342427520be524b2661d7baac24872219848421202e1793bb6765c78c906d4ec595f17c472f6052ad73ef4650ee2bd35cf2a1eb1963f063ca9cbea6325ce341001888124243414061012e84223a021100208080e3462aba09052071c861b201ca4e2cc96458a9ea0f291900fb46440ca7443c14141610582836c24295441632a9148c2348834688488240802b04562c10115446209050146009c08aad89a8a0d2a65c0e0333fbe98ee5625cdc3a64e24a5d05f18b7cff03384ee96839a00810c140980289903a5cc8820c2cd5444b01c79660c353e86e7c23aee107829343080de1ef53e5c297259024094063bb9a6403070206d140b24c63a97190c16e52927cd484f03fa4e11f18174c9141a4ace6575d47c2e8fd69b65b082c325d285ffb901a466611a0a60ba8b7c7e272ab01a601311264abba0040110000415040070402000048000e0600808400a41a52a1f18001a407574b9098244408059be8c75741fa87d804abc9e820d079704c6f880072c14e6a440904461559567eb1442088f5207a82624cba7520000002028000e090074710900180800e200800007239582402f6a8416d45c5412361a8e40ec72a00243918430e070204c8b80008934103c9183548755f1c324570a470a6a1824688bd52339d4f9cdbb90e94904330002000e082ec0940e00a0e0a0810e4d104025d627a0448c0a3689725e0f90309859720491145b75d422ba2b86f58027c46e1836948385dc99c91bc9635d20a83c80243ceb04c69eb44b70515131261a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : ∀ P ∈ p12.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p12 (by decide +kernel)

def p13 : List Part := kids [4480,4192,2368,1296,1064] [(592,[0xba9c348672510,0xba9c348672150,0xba9c348672105],157,0x1fbd85317cc0f4ce201f90cf06ae2d8f460c92124447221038024584b8180194428805006120740c9000a4481dc001823b331148e13ed09434d843f0487ed6fd3f8e64883225d34826004319429fdbd1bc1b4d88e28dc871fb1ee126a6e9ad498a0b0420410a800c1010880204011c4100420021c0358641d300cd9f7b1a2b688a9608b7ec4ae271e434c3803c4fb0012b9c80226398a729042d700f829410514800cbac8a0242cc01071050280004013a5d48110299a013aa48a911c5822d0a8fc5c2f2741f581a389673fe499fa41e59fb5b40540e8ffe0a501e58721904e7e000070b014764a342c02461e02f85700662e69c285fc1072dd189a4a5794ea09e93599bc1c88f0849fb83edbc72c1e281a0e6de0c8888601dc269b0e6ae3b23c68304e940ff285207d4f759a6263b1c8952280d2b82b580434e44eba2f30e1c481a542aa839514d430355a20f084910000108000002205000200488498180100030021a93c783ae096e3c48fa3859b890a0086900889b2e35901a0e9824e37eb7240c4896080a0bcc2cdfded1ceb9eb982406d23ea6246888a65ff6151052002811033040d006624195064018925906423402babb03c658f027448c52110106094407402ac130c0910a00638b840102101207105a692f159ba14b9102292460745fc09e231ef2ff9bb1e484020600aa0190010808805253000a0414f0c558060bc86a849005703a8b5145043b075d4841c6208e9b884c01b697c2d048c26c0d32bb7f9f92121de391e911525b60017a12be81ab0bc1d1034e),(584,[0xa9cb534867210,0xba9c348627510,0xba9c348627150,0xba9c348627105],167,0x535063992b508b50ef2db5eb500eb8a2214c9417f5330a960ca6800080103060002604c4464046408c058082c2e600a5c067150506d892c2755250722043c1228abfba41a351a284be97c3071a902462de22d404ad528695f2e9a632c0604d47e8eb9f469fede849402100401000413f00040083832422900417086080489d0c310a8c3c0017943428e0853a5d44c08d024a284860e0267883027e276df1034c208165a01c0c3404b2984114b42611026f9262a130423082153b010020880e7dd612935c0300d218011c6092b29400852bd70366abcec1f466d3032652888d50fcae576756babf86e54645208283c3f1068204a202e559351bcca88222849526d2742061f7a07d52b06cf155bcdc684032a2b2b2ca74d11800212b4788fcc043402c9284329a24b35472692605ca86d57a28a0a69ba0f132368e605866b48b843409db7616a1adf832c96c4bbdc11225a7812d10116bdef80831f40b593f24587109c840200210020100120000040040400104020000000145000b821940a45acc06e77868253c3770c2f51102ed07052956e83e8377e44ae6f21d00c8c3e297f805545585714e515207e5a11598dd39531945dd8d0a4526320004180c820c24000008082c00c2a008324011b08a2a60cc8601c1a0fe6da26203fa6a27e91b2f410302446f864914c02c1026c29b4c34007249200f9300cc46146aafbae42bf884724d16f35e3afcb09d8400c001249d58000b240006280804005884541128b526724000414f0441a63811034f11d00a104204a820cb33994321c2f05c10a2158247710f454fb8ca5e50e9a7ba2b911ce8858bcc1ec6decad46304012ac),(580,[0xa9cb723685410,0xa9cb723586410,0xba9c348621750,0xba9c348621705],160,0xc7adac3a034965a5b4c9409220f56d0700de875780140889018463c03046610508955c46010f256a7aa973328c0b0c1889090c0aa4600008a47042845ec3edfc9e8c83ea51e9b4a23b86b14efc963a3e3c315f6550448b7d2918cf2f4bfce1ddeb557f1c8348130c400082440400173990000882680080d02882cc1330ca258a989860c0224d216404747a0d7035a073074249180285c0026062225100bd35091044008f804cb4525b9d289824610010101104bd2f10217063b24008044286219a80e503e80a29429bfb2674d9f60a7d083801000cc8a5d09011742e8e36c80d32301b16848302bc5abfba27dd9a588438801143224766486b591c11402002ee233a8650771b5d0811c8ad1a2f1e87eca8d774c116e47e0d1a42776c3d784aa0744a07e69fef212b97c87e012cb02976851fbc53f6b7e4b89ea17b619ed6f9ed0ebe1cdce51ca937f0b71fa24915e9b54e0fe22d0900840400100400000000020a5024010020002080ab7b0a1045d9f507c3e5d141a282f442174dc1520010e0816503532e030601e0225acaff40f5c4720533ca822809320cd988c1a5ae417290c3831501e48882508900832032a00121204d1002831241b413507c0d245218038810ce4c4622c861088438080372210f42854016401210d099b008c858a184b75933c677c323c70a44f1ab67a579232e208eec508344d3100c08819008406200201a10541900288948a008a243705665931b10dedf800382e228509eda2945c8697a5017fc48318c59c29d946e9111ce143196c28074b440969b541243092d2b7318de),(560,[0xa9cb532867410],156,0x4124d63159b2327d4f8175fe530e94a9a29af74898522b1c46e8032471182844a6406c41e09e34046210083391664db842215aa18bd93ba0b200828eaf31b8f6777f457c67bad5d3aab898076dad341899bb8384826115a6a28b23aa12b26c5340f00684b204409242040080008e8040000280040469970497aaf2c3481dd7aab202215b4e922d3abf716b49002d00810b1a55064028a493c80632ea7105214c82390848088100c140c8321186101898e80440279c0e491863ad5001a048108408e4649d004a58ca53f9bf22bc321cf4203daac657bd53c488010152d14bac92098dad02001d0186a706c24a69c5c8b6a3126fea97ff0bc9a818e6b86028194192157c8c0c4b655012143f90ee9eb82079ab4a3043a4bc86c7bc73ba743573c1a251a8dcbed73f4a2ab2952847db35a7f14daa1378d02dfe9b4f781d780fb3618c8cbd990bdc853c09ec537014181002000001140000000000040530200004fcae3e53025c2ea49ce1b1132e8a9b2420a3ff2223a6442071f412c352b6604f69204a460c5a087a8074c5d744b6cc2aae2a35cd0596084935df2020081010508064832000202c00414c654400288c902a183225b192c518f4491b03483120091538cf01c4288c4b1b480842d4c2978a820aaa2c14da4b5bd4f77776ce0b1657633b4141f0b8ccc73c010800128028c0d01c40b0523010248800c8041a40286003d021b09002208a98f02c072120523ac9d43614b2c74cc512c2067b370e791e10241a6989d23245c4f92104c8c8c284b149eb3f0c08b),(548,[0xa9cb532768410,0xa9bc321846750,0xa9bc321846705],163,0x71661b497147d7597cac7d89b1065f361e539ba10495300138203beb4a0421000a28c02a2108380e2c29083dc0e1b880162c78d1e008e29a3a18e8a608720481bd53cc98a184a2e713b1a0ae3f79ac261628c7d8ce74aa9f998e63f9140eb8d139a50900bbb52820810b04800416800010454800098c5500404238798a9c8a432944290ca54316209204140ac3f1aa0a19a2834120e40126ddb82a148859082a9ee6d505414820900204004042a00009180110434314281d14960889d4bd35835508c6408c0410a0128c70882916e98fea92a2c9f4bd4e2663a21260cdc75c413e3b1bc201b25eb884c4a69978214a927e6d6670000bbf0af0896240c17e08e204f20089b6e4002082478a00c28df6830300cb031609483c55040ed5cec60a740474d2e0df626e68b09a1f77cf06be3ac5063930698ffd464e036710f152d8024ae9e1657b7d58923cc8a0677356f38ff235110e3da6ebf97b9ad100180008000000002430180401840008081020010cb8c8cc96272eea606188c06dc9003096f5f340a03c0c954b494e3f2b0f25142721886a1407300b006841d29b11bdbd32e1413194da1d1a3283d5e445818c0a30492810008a0028626028004042070840458616801058a099ac2a6ac133fab09260041452309108462e511b9be1449e1674474f863ad20140460a78e5118806e9c5f337dce821d60cb6d84a93f5721515ee844a802496900119308444c043645a68043844020832050105251948c8c31443d48310024d73cc107710fa22623351e609a4c4f60747fa7219d784117101221b8029212b03093e7429d00cf20738),(536,[0xa9cb721586340],134,0x14cb9aefaaaa4691ce3c43f297405d5fe012190169081a0cc1cee1615e0d089202f780199218c48388904400300088c090400894e2ab42faa1b3efd3f8c94b9eaefbc102402bf8de408fc60074c06db82b6a1457208000085002002454062504004062a003497961da96f2976603414b2fbae4616c19b6cbb210b11ef110b2810407582010728a402322101c60d00802cca031076400c310fd1053a2842c1b8354840d21600f4c52acc2946973bea026a97b5a6908460d1ee301a5a7522ec51302d01906a07e2c29fa32fd39064885c5a12564c98761049f5f61f5411e2011b0a2b562b60f1211ec3b600a69317cc6ab4541f8356af3b0a9c4aae6d53aa4ad05797c7a016470cc248719c703358aaeb1bb50aaab11d95060610192ece6000000070400200800080000872010007214de80214c7c10812e18ae59830d25383ba17c118c9e711512d13b426288e09410e07e5c98247c3360fb084856d603885fc0182282101082488e80009108000401120a1425608584d01dc58fe13a0c64851b27c03d430c14e4c071077c520340320e0e8f6a0a7123c4933157f52d87fc0f3be0bc3d200000828818200095c0430998890404e429a6082556147d6028b6014105180a0c0aa0cbfe31d4183fcad6a55128a491961810cd55527927286e4a26e807c8e98652d9),(532,[],136,0x5130ccc73de0bd6f1f51cb37587313df5a4d10924d11a15428554ac70e46a1313e4930ce04b2ac568ad008a110b1314aca41b0ae9054d6fe1e7bcb83952a0392444829d909695c5017220e7691c27f50ae3e79748b98104548000648080b160509d040502c68640f8200357982602448d2d42eb52542824528082482b0b0602009f8f0011a88910424741b01223009003106002e04ae800400500300061c86529a021168d14b1054f2ef263c9b806054c85649592906f0ec8e93cd0840102411d13401f349a5030353413feb394ac65987e66958441c7fc6d906202be3c0a3bb1c98391bf21712422cd2d4c680045237d991fd093ecb12b5424a0b2a107d71cb7e1d63046631a7e6bd55b10a2706499334da67aa1c3653ad641dd7c4cf1972a98400010030080890020000820004c1000205ca38bb06603022d8903f5ccc7106c7b5180504058393014d30c7e97dc7b33e97d40a3a9a434235260d4565640d5c293e63f9a88a0a32048080e0108a0410248002268101002504900f4b010650bb0f4841601848fa70408093330008a830e10b421d345854c0771b2014a6d791836642f0a56c5bdbd37202c00012676b01112040408448028400959c39300d18907ca08d1b185290004229429141626c08a01933d606d2921439fe7f3aa78eeb191889166e696e0c69b24d49300f)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : ∀ P ∈ p13.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p13 (by decide +kernel)

def p14 : List Part := kids [4480,4192,2368,1296,1064] [(524,[],136,0x2a1ffd0972ec529b882ad338334ed80fc4824f60608205104c4613300a11901005482c108f8539a8e193900c0844ca64e92025d5de15f21d226b0fc73d3dd882cfc3f0ece38b07bb98330199485f79f6743ee67355020400204520d340c20500b82108c09000cd10cec1820b0c120948b545d464266c6d68b30106285c280c1d30cf4758941f2ce3282806ae40186812929268150043810a248041695027c291c5684410ca91a836048a486977de4dd654b58209d7c720c3a5badee7a29e01aa9c6922496082710349204c128a6cd029c9e3353a1647be883da4b7933d00ce4f0c642c4a4872a229c8fa7a05b025d699244c78ef089c9820c87832c26d534c1695a77c930f2216a220df9cd9b68e4df73542e7656a49e0cae452ad357ec64dd0d0e84120400060502a804000208010100000171400951903844078aea2180184caa47311aec604a814ae05001759957007c67851041eca08b69886406e9fff9b296d297d270820100400048480060c00c0002c20a010a193aa92c0c37b2009f2d02c46d00b050843148270c1c30a069982dd11cf920d45299bdc2bd6c36186e696061f67fd1f6d28c8d75400e8001a2100190846820083130a8828a8191600005a73e4c10905b65044d5020116d0bf540223e014f4755c1d7802c5429ee907571e6c46416d243187b82705658f),(518,[],118,0x18254ba36c5fbce896c838285927900409840c8401400112043a082c282562c801c8e92051b3b466171549052a26cf484e81f336f5af9b38de15d6c24f87090867491f8abd5765ae32d2c8441800653b0740621100a54029001c2716864212606e71b8fc6882431249324048284503a05cad55a10d0188044e1240b4504002010819444200cdca0516c12aa2d15192dd88a21320bc9237e00a1a40add69e27223e32a78b5486fa3e41b70c700a80a419c9c8b08d962405301d822d85096ff904d47f21335e585904548cb7b12a6b0d194782947e7227991008287e1b7e6d7254203ebc19b1378270ea38bd0c117f9c80be58f73f6a639dc8d7e61300201100000010000100c024008000a2730b7172b604cd43440a222cb455d012e3196c68e738a5303914e434a49043841b210a8c6a2e4f043018d184180603125b2250801008404107812c872300349256b090b39a7602a152200213461040c8465ec451212085a0ee588f37bfc8bd408cbb797d95f42000936e7441488841c082070814d26b0422400c18d5565804116202a015b97f390b5fa5f52f412b657daabb02879914a0ee6060a60f87760dfdc2),(292,[],102,0x50f422af7fbda384f7301518c28f1042806601980044ae060100828005826471101c4c054483978c5504201ca15b6d25c69ee8ae541e8492fc5a704d172166388095a06011091434c1a02ac041c18114588a93a028192444103620a1c9040d409cb361bd10789185240603041841d41a84202189086e40b26902680204830d0f9dd7cf6f92e15c3f141e84b530d673c0262f05a24799b0b4088dba321dbe7622f964bbcf1561fa09c32c0e0ea1980a24072072edfe328d1c283be09b72174ea0853443c45ce7b3fbc86441f79971dd7d79f3ec3eda215f0d20040e000448800082054800021020440422c0937c24024fb2e74f8a0b26a906e0751c034e86417aa010fe808ba900388563ee3010c036a609104ea942198034829c8c0547c89a010a0019bf04e49210810200b00520806544a5c24a31a52d1301fbfee22174f2091804040a2520008a20080921da862bea4369085011081e9b0ccc7d5ab8b2681371cf4e5afbb54806992c20444ec40730b82),(268,[],86,0x125861f2392814033bbc8728ec6b888626d1a01881884806011c6220011e019992798dfb40be2eaebd2344eaf6fee1308d7fdee6b4658d82002200a04c0100c99040a22a41b01a0a9a8818b3038b145030092fc21042d1212409006e7c804e027131404310444605ea4450328435ac9305de72a79cd7be2897a40baa65d057a202e41188622350f4061296252def82af13e884b8149e616309a32f241e6758ec5a8089bc23127af4ed35012519246f92e1e941147eefe000104100001088440180080b02ca4e1330564009e50ff86b4d5c20d3238720240a08c915c242088c431e050222080880c801882380221211c884fc099102407e31c51c6f002320064c44182e7078a91a1489e61309e97a390b588802025718006213118085ddd1c62216987c2c9112635c206cf05d280769963efe0a784e2609da),(262,[],78,0x3072762368d7aee4f54b5c222588010a41a24a248800088cc0423154122b4338fc3550817cc18632a27cb64e999183851300040060600001820820f12a2e6a721af8b19f333fb048e8a23d42153d70440d0c28280c3472202aa581815f17cf0a07318e4ba6a9c705ed423b1a00a0c4455b6afc39529d48b6e665c18e11befd1060374dc219d61d6cca11ab282a05282cf3b4813ae400f108b3b50bf58b2fe6c7ce748ee24d5410492d120a0105516040904b4081402040a04e14d0442c8719058808114040a00918473888a0e4861404202800d09680610306656053548c050e348000244c6782560129b19ad1d3257a7505f3e0054829404884220e11270ac312641d6040c71826aa4d63322d845bf9e9c6da3d092e9b27c8638c),(208,[],35,0x18e6595d84197828384c10c2b098afbb693cae1990b892110400401c8d0b30809868c6844017104f01c408f201bf557e9d0c8d845ea1aa0791094372c5442150fb7d2a2282f2d6175fcf4080301083cf39804200522310040242703208844041466d25018005c2e48200ec44a6eb83241aa007033020d7aa7f4f4f3418043a),(200,[],40,0x7f7d0a212e6102c2108a88cd254310fb80ab263ddf9298c128a48864061051341189844244090881304655280181a808863c38054e08f711a4ce717a501811876e8d0fc31a8102fba6117fc62d33224245ba236d460002808001e0403d0cce021c0125b4104c743b66661ae8201d11c0148322882106c2a2beae412ab20d04060804621b4140095318385a2a403b4753be),(196,[],37,0x9a85d7655590829889c07b49011152308fc3a045c38dfaa98c08104a910182799010683004401c86c08d3901c92b2abd7a60298088e478acf00735f614b7804144a067987e1906705ec8e93cca9ca0000810008c3d8e1542d0857056c901408f6e092308800b0404208415020cda0456453d87d10410008163c000ba9522460a012eda863d88),(176,[],30,0x2f1e2bc007012c34c0a90d35e9a528418021408112022d103426028482940cd02c9a800a0d18d7267c42af4684b3662a94a30e558700b70a3e8b86862d433af01000003012099d00cc9131009b22d0410000043a249e3b07d9f53e550385418706c059c1046901429450f2672),(164,[],26,0x2599c29d45007882ba21d956f00c209c20810a80460515440346740748b04a0c4396e64f91a732921e355e283a4677899615afbc7d404aa20040432464e282d92032b4ecc000041460e8f27fd594844e61a146e0c32442822137469ab0408),(152,[],14,0x2749829910168ba007204b2ed0684107b861b474ca020c2016ed57a88fa200430c713a22e0604424e0d1085cba0906900a63cc),(148,[],16,0x7cd964350202c9efffab0610594028a9090670199ad6d7a0c04c1b0c59efc90400b900806956bd0f6b2300c00c09ea29e7bf464028b57282a5ee),(140,[],10,0x17389141219af0018ed2367203711969abdc5846e0a8848624010c4002218e702373a9fce),(134,[],6,0x1cec4bf97238e05816423a503901e5eb4a8957406bef),o 88,(84,[],1,0x1020d164),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,1036] [(776,[0xa9cb843276510],133,0x1968eb9a8351d5860acebb9237c7116af3d90d84801560360200cb0001446f300da916034bac100e01ea11a154e59c047712917580d678aec4a0fda310c4e48b0c05a73e28b114270ae50b4c2877b7816947f9066020a42414020a1020040401806c012000b202dadf1a8f876444c75da1f40c901a0751127648b10502c638269e10409136862818e10030a1491c028c090a9ea81046828c3860e032a18013418db4a200803cc6469704103d494c4148b999f78ed5099d631889c85192982c614e0248fc60f758c17c698f363142672e8b8abd8b92a281de4004008001817954682b216a41a6e3214384925e424c0c2d239f499309530d476c0a1f40667592de3c91b57c9142b9924b65bc588630e3a07b42a9f1046e7d35fb7d5900020018140090c00010400300000000066185ae32035069c9ed6cd841c627907bf0e537c8f280004c62fb823e130fb80a145023370b1460444710cf615099d2334b6e022004440801500888981040c720c0400960ee58ca8e003c08131c0c918048b5686203f0c651658a984d5962c18e038e0861e1f2f9f314fb403a337d04a536999f4f4d3820ec0c446824424091000001022b31022e08931d00228961b920cdd8c286823cc971a0257919e1cd2384712c4d27cc84511862bec1011d83904f85285ff71bbbd),(770,[0xcb9a876523140,0xcb9a876521340,0xcb9a876521043],137,0x59dbe0036d036a8cc6f2a0549a097f833b00dbb2267e0e0c6a2e04c211270d00d801d282060c00f059ca48a586a148185282010eb2e64f1eff86681fcc94622db0a5f19419093b6c7d083bfded1bb3d4b3afff0b3d000204080500048000219210004004613007e23152bc747991aee23474730cac4920a6947861a43a5e0c3a05911226adb4e380710226c2292c28a11808007153101205b0b0428416c24842af53a9d7074474921920a708e31cd07ada1b6920738c98e102ad2cf9046066ab041ac59905c6b281b1b20254ea375f9b29384382a4416fa2a5aa26b3820ac0e0221972e142042c845a21131bc83cd6ca79d67cbbf5734df3ed31d21d5d7ba6de4551d36dda6f63eb9419872ce1112b2e244bc21ae7026213247f02d2db799a95959f228001500200800c02000000200000000100343e13f6cb34912247d6c22a717f74a0684f1fa90e7bc0a8664c14c1816327bf441b03b7918c374828759c3d63e28628b6215a8200d40234a08804c850a560a052cd100a065215244122035d9b448d0521840114ead52b4a1d505219d20da21021d1e34829b974dd42322e5b1561fd559abc5f430c9b34f541951c60209104014024004158420421640821500ae90455b64088984c0300bc0245c6f2a00fe365a6c149f20302a8ab181d821a09e961dbc8e387431c43d052e8d2fbb75),(672,[0xca9b567843210],126,0x2d59863e5a7a2e82b532e6e8dc56790780014452222054a260808a3004c0a6157da0080235482420041d112140f4260404c3d7410e81b87f678bf5addd31f276e2afb35b59e150ae0233bbccf7282434084f1640c8082020004004841007182dd48384ac9885133b361f4808b1a21c3c580c9b314c58102aa26092a25a00138b45068020070149c0e20018fc0102b0d02b444b62616850e4333c1c0e5296066eced8c673bab775abeaf3a743c13c9215f2505925307d85b468654a1845c8ebc902aefa9e768a9edc2269825690028a211434042c2821a0163dc8781d9747e018e632ddcb4c895aa17dc5240a92a30df8ea08d8ee8175419a175d634b499b07983f4d0bf68660b72b47292c491040888501101000b000410041021004aebcc9c21b0e8cdd3bca4bcce0e691cc0b632483862894a48391479a28ce4522631cd02490fa6d00d8052f628a51962340812a2000503103240400001080311050e9442a088f105201666cc904e52c0a5700009162b465482b35de1a15fc5ba6764fe6bff974e9c993c785548ccc984148910889a48cc800906008822101924a18004149000002e128184515010a113f57ba3a1980751fab83cd0e888c972f027a1f049a02e20248b2a700ee04),(656,[0xcb9a658734210,0xcb9a658732410,0xcb9a658732140,0xcb9a658732104],149,0x166b52695e44d68e992f0b4ffb0516686e05b186284b335305483116345f981050830213395a4214806123040e71041900070c0825a062202866c276d2c4f729c81aa64f3d1bb8f4f17f1e00079d00fbef3f6db4ce8cd4505e8be2ce73aa1041444800022603002000b22026010018150f54e51cab78c8c0c6e041c240b24063f4250479e08ec87ee770193507b912312208a900202011880080420ad8640c00a8e0c802011008465d60bff05c820018d2071888a80048203d95c835462c53c21137088b0e6e6c03eef53db1af5e4c30bc4559cb659b8de71e10497971d69315a31e02566581262bc21b5344f9a2e7102928fa664ef5eeca6e66898d8230c30928e1a67d2251bb19da81f3acec6bc668f1a88e4c41db5d866600be524b2408edc1cc2ac385531d3bf6ac4021006799f7612416d471ce9627f569da0b6120800420001420800019001080481005002000f117c850d452822ace15d6294c887d433817b75000548a2a004a5a608d9b4bcd1af00305c42cf2b325a5178afe05446c0ed7068ce0633d3224800a849200210b480001210a082480380c2601188b520532268024ef02652c0ec8ea308722da054e1077a424043724a00118605710640868867fb77a337e2059530fd2630c455f679e002038021284481308244380008235034017e2fe483c09634908631c0d210f72c044c0eb00cfc6d801ca552207314e023ac280c543448a12aeb0ba788ef1c3c06d2742941afb50cc1db97)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : ∀ P ∈ p14.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p14 (by decide +kernel)

def p15 : List Part := kids [4480,4192,2368,1296,1036] [(648,[0xcb9a658743210,0xa9bc375248610,0xa9bc372548610,0xa9cb543267810,0xcb9a658723140,0xa9bc372148650,0xcb9a658723104,0xa9bc372148605],146,0x2a8f632bf8efea615328f9cf8179c19df3a614f4bbc9a98b8c00922194258b82a4720880bac20000059d1400c0701a82141d46604d43d5244966d952f483e563367b870f855d772c726060b176f0c36cb230a2e127cc7f20f80c5800001005000100d2040140107824000089323d81e33ebb2e974a4005a6ab404429ab98a16b61f2e2a2c2ed400a838b043800256824600e1412505407400c13891015035008a65aa0022a1b20e07e0624ca0919d29f00419040548243cc8a5508b31e43284744b8b4f74dfdcd256857aae8d0b1b400940622a6811bafa9b7f13852c628569e980ff35424f6cb8d18ab9203da70c1015274558ed43f9dc786129c1027f269123a4e262ad5a6b67453a2021345756212ee65e27b38a1a46af666fadd0767ad9fc7c6449cefdfd03a65f03d9e58b6f0ddff76141b55b120880400211000101442504006001010024103587043528827212021086acc0329f1ec6404a059a6956697f80c2080635005848611184c78996d045a3363a82ad2801ec22d9016f64a8080013440800a03c2060248000c442802080a9da8104801011108123f09a240eab40a249123b64408f16b10c2960653390609a92fd34791a67146c9c0be521622ce3cac8e5b0774df018040c4816318004064268100e1011820416c16a3c2ca2710904a20564e3b8084b86527098306c87dc0290c8ae5ce61fb868328f8dcdf47a84189269004b9aa2b071bcc6e9f48ded0),(642,[0xcb9a658742130,0xcb9a658724130,0xcb9a658721430,0xa9cb732186540,0xa9cb732185640,0xcb9a658721034],137,0x1120c00f0db020d12bf71afd38f93eccb5447014383240126a768c230088003623f828402042c612e2484029aa618344646400eb0e39505c7c0bf25c97002042faf0e33b12820c5e1cb2d567671afaf10741b59bd08f811020000102400d181c865409002000240230a0030a44441903b00801400da8b7400980748989a12f0899580028d4a31029a085012684207001070280619a01a4ac01a68c6d4c214c80b52052920422f42429450080e0ebc526755b69f111166496346a63e49f0ae93d2425137d95715d901aca98b6deef8c0fe1db89ab41f406493daaca23240041104505a054314589e5330bca0de5b8784572a152992836a72a766105eea1e0dd07ef36abf6c9d63b63927a783060ed811f1e3d93979152af6dc9e1b07fdb1704c58abab9e000001400885201080002040210100040821094405aa0521e1b4c0c199016c31589aa0350d2159dab6b91be0b2a05125a72c5d037bba41f06d12748f88c8f5c090c1a202f0c00001010880203400311105200028180090ef3a0a133f840470e4042d4525e96214cab2b326888325e08332b22681bb5058e3a058dc839194cceeeee0de99d2167cd8a8000681228888840025004900005bc0342a0db02368019b3143082f4a1f174005a4206095158d51c1983076e1a410330428127763dc20481ae13d4bfcc27172e86545ad08b),(592,[0xba9c348675210,0xba9c348672510,0xba9c348672150,0xba9c348672105],146,0xfb4dd75c168d83af1a4f93786195e7c8ada846180aac3800f025c82450403310d805000022111940600103828472a9c020388180a52a55e0a318d5c817d2b480a1ddfc898d1f347359ee4168a74aa32e15a3f1bd82ac2d63983cf680000011c4906118140410029800418083420ab664d38213c420b0008b1a18104e1adc04335c2e90a1b6788402b52027163869e5d7805f30801450021150ec4042201e02450844752811c658cab6238180e1e854485b08a1ae4024dd165eebb80e29576955262c64cdb95d85acd882090b0ce6ec6f15884b44cfaae68c6a82a71c0e91678f5345bbc06a4b0858d4ec4d9e2b17f416813d332a04a34a659148938619ca95beedec4606d552be2b0551ac91ac154591b01b6e0a0f662e4e8ecd01156046e625744f48cdc301f6b2958f7fbdf0663e78bb6d77f5e25800011000800040200501800401820000000831238b835b0b27d132a78cceec934d029d0115ffea9040a31919532ce01129a3439f962b48010a233d0476f6462010cbe0e884b33f6e1e00006405883410200676502c0004a13000080953601690108092d0026360213a51a2287886a3192906541c9120801a5120bc01c423af256295555640f6ef47769f7ab5dbab41b35837104180c1b0488104282e04417ad0a4276851a069114981255ab0f534424f010a147225630c2f0dce2ca6599d5c54448d6610a28c1a0ec29e3d243452e09a61fb4968e259c1048242bf),(584,[0xba9c346875210,0xba9c348627510,0xa9cb534267810,0xba9c348627150,0xa9bc327148650,0xba9c348627105,0xa9bc327148605],151,0x58106415527f2deef2d98a6a5863d39c6e170e630203054304f8a81902432030b14456861000006030754922020fc84069220484611032d79aac20e15699cd0fc33485a7c64e516397661be742bf318f4e9c09165ab41f950624262ff676c89002e0880c000400217000300400401700910043e22e41809192f8840ea89f25cc08c15e40102b9011020eea0b1f22003a046142600040010074004819604c1200044140a281141609000cd4063c03092463caf4f05d141064d653cd1367c090454ab7ac928002d110b6274c8697961c9657be949c822885b714a092a8c5fa04000810a690a91366232a011d424cb0a5f47b500d2be0c27f2da9ae18738041ac5111f05101ee19edb04360b2d1a9d76035ba3865261512bc4f231deb07b445756abbb65760b342cd3be3d5cee474884a02b768ecb2d86a4d3885a3952b583322606900069190101000820100200c000000500000484db0d0dec980901278f52b05dbb3bb453d5b021625a18d31960d02d24b18c9020294b26500d112434246341ce324e6d60000e0029c69f449208008102826800a40080522482029200c4be06e372995a32248ea060b8031299e0c88a6003630871f0c1461b196520722460221017ecc404e4e1999bf191c7435cc60c2fddebc2231e08df98c3a2018a44c0a2c12028040b2200418503040c782b78a30606aa0084a033600b3d081101512c51789045a475de1691cc7058428fbafe91cd178f84c5406cdacbe00273cfc83fd871170667),(578,[0xcb9a658731042,0xa9cb723186540,0xa9cb723185640],140,0x4d9cbede9d2e29f94062200a942c9f010b184882f595808a08a1805f051312b50656291201800607205204e51a0926c800a01a0842f811a6c06ace771c1ea1387f9b81caf8c78c19490adafd85e74cbf0e7a92783bbebdf90a842240086849100202093024801020106b109cd93b71602ed84fde68c820e08868166101d591321014cf798946049a17a00a4628c1028208f0122ac031040000080090c21941cbd2cb203c5d50c8edbd233a6ef2b2d456f7aff216d1b17956803f06552c8a587407042d4ab8dec58bc0af6201cbc260b11640a439a7d4d8523fa1214640644b1f006a0a244a6505b32b4404e3a09a3c226e8d100d248f829861defff80e7813fb00750c0f7e20cd6dcfb4dc24d2400682ab41b2e2a76672e47b6372410811243ca98807d177505b6a2db0000000001000000000010000002800010ab187755ece04f1b678ddc77f3e04064286017695488ce634256610da807e2fc7fbf4e49609da8e288a8e75e944cd5aa8a014cdea400040a6220800d4001d08305090008100047939908c410930972e0948aab074202130a3332a509155230884a0334c802d9b7abcc0d11673f67aea4c8c6a5b20737216229826ea2d4010550608202c6c09080428490084a84c030278838d71313121273294534b6194241e36529ecd264dc343061c1a206a6a374a202802969714c72919b21d1bc5aa54213a3),(560,[],139,0x8c2eadc4bda11b4a65b7b50c56ab4c17a5518421940079d2a6879084e4821f8a84c9150b0a4474a00121090c0503272002290653e3af16a0f0d1259fe62d321f359fa28a57cac31c1cc8b0418049fc9f7a2337e88b78800003c060284084b3c06540568000100285ca5f05704065c30986e015a1030379a402511dd040101e28a420620880855868a61185000b9460f518206c00181170082828445056e80c406008b9b01708e85172c2e0732592e0e07b0f36aa15af01705c9efa90411f46e393c812400203c32f430a0305c20a8d7887406634936d9846d5278fbe5325e64f1a4415735ace444a00a353ee51c5809381c0bdf6bef5df2f047cf7dc82dbb1fc588db96a6404c6b2092d9dd8318daa571da44bac3250a5308ce97e0166b0b525135e1b39698923000008016020081800004004100310100007493e8c91f3307c4f411448345d8109a20ca7a4d2a8527e07045f281b6d2b6013115f4a0809bd01edb9f27d3c0ce5e4d20150c6800c2820380000088102c400080180805408366aa2a844fab8e10ca078902f4442504c34c009060da70480ab9004951999b40a27d45366585fb93f4519e6535362d0e577476600648c304c01810380010963182872c44004b00420c01447848c7d1c400438c021715643824684aa06360b1140ac75880af6f06d4381874d28932e2e305458542cb10334d2d),(552,[0xa9cb532467810,0xa9bc321748650,0xa9bc321748605],142,0xd72d4870d994d48a5f9a7998a57f446f7e024019c63482ad3449264e38351bc290242380a808052590000a102600052310b4002d10f3d71f501c5de43fa5a88500df77784435710c2087d0003534a43813862464923229a044108011786008612204000048070c4c8000e6a91212147110481580130a91a30448edc09cd094202161514c8ba30ec063070b06007253100d100580144ee298088353e2c6010a3613b080b86986260451125d22b0146271d13d56da62302f4c19d1d2d0709f806100f5c72458a09c681093f07d66240508b40df21267a86c8f621c85a26b471a6b3b650b8a8c0640fc7456249002104a2b124a170c25e487a91b93e5b34c23b55dbc23bd43491d4d0797b08a8ed49c2a1879767e6a976cec818d02c66570d260f913fab2c465768deb6484e5044ca0e002128001808c09000301081082200000006d6521c4f9dcc2d29cd308182832087c027076c48086a7752c46c0c0446e84d581fca6409a7902220ad8d9120517118bd757d50301028000c2251000020000092380000021a409f529ac240a8eedb522f6c061e281961108e8467c310908903e8725a00c019423d8851cfc83b029b2b16b8e4c7cfcd9d678be7c217210208013806300111332189910100200455024396cb1a013e123023691898c9531c6600f8914668872ba43360fe487e6ce1720f7559a7dc22dda9622939d113c50a2308537c88)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : ∀ P ∈ p15.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p15 (by decide +kernel)

def p16 : List Part := kids [4480,4192,2368,1296,1036] [(546,[0xa9cb721386540,0xa9cb721385640],130,0x1a1d7c0c4d367f4651daaea8bfdf5d01931c486228400330a881966089dadac75708c46420e90c01c1d108048d08010220d792f1d0416b4e0983f236945a3fd5ff9a71c62161ab3befd1246cad767e5ce8958110043300002000f0009945111400441010fed22c6c335f036e88262aaaede2878c38804730a092205f1463a00a32f2084c263b98008800a840422880304412590c305109d10d5615618d5095b144880808b6f51703b57550f43c212e22539f46ea700c55a23d836b3510a060640da45a6842f0de3d909cf40020d424f6f8e061746a9d02f14889497c4522ea4327e138aa78dc05fcf8076f40f31291b8db9c62844f086063c18b88fd5a6f19942506b041b3d127673399109454714af92105d9f220d00282000004000d010004000002000340500a6ed0c4221023ba2cb1c41c14f1206e07c4e57238a22b2eb887ce4acf6564a4a0b60e8f484ac330d2036a9af17c02e6080650c0100509078c0422c28111034204f64b0f9ba01138146c15045d208d1081351a71506685480201a8c0c1020f39e28167c1bdf490ec249b1d84f557153094244400102280a320401eaa22006043125048bc2a7658c1260c7055544781cbf5600fa134adf28ad1c961241417000c3e2f140e27c082e518c98b960e01774ed),(536,[0xa9cb532168740],127,0x68627d1a7c023ac076a15ccea5dfdcaed20300781122e08a04ac8c28c02017da42b1950cc5201c8842a2628605290049fad5bc55f50f9c2dbd707c80efe740aef83b4d4419f4126271099229632b411824a40002014c1100002690f806214401900016713400dd2e7222180560bd104b082b0b3450c9202768210009810a624a8306621822128a040ec04201d40d9122e18002c30b00a0a4623129e45560d4c3a69c4c87160cfbd882390844a12dfb0997e5b300ad16fd924a34212d0819d1af2415c1c174c64125ec2edb6a046e92f1351039e90da425b287a05808efa2ad2a684e9dd5d33de14812e5032e822361de184339b4683747eb978d0f7a2ee646ec17cae3244c19cbbb5759d45ce000190000421000012010000020020004014c6d191a11a2d4970d077b90a88e02ea985de280bea03a5c3696875dd13d41b12571a8cb797c700a5face00504fbcf7a58144816000021242480900181901440470229824e0a2816948ed958a056c400972e84a3572d590308149ae1c9138246d4116499bb5b6b8eafb59597df1dc22000801022343402094400600010a88829087008b20610216974de3754500e4856c4660b0c9c908140bfaaa21765f22923c287f5c2d4d4b61e970ee9c67e8aa),(530,[],120,0x48755f9eda8435304a97d76bb69e3960052652088a3a5900c48d5429486c8fc800a517548184cb30402a8614027c7646545b6ea115ce6cc37e64f4e5e0722e995740efec8824d94cb1b5e98c0002650090304802180380a4000021417402ea4d43275d63a45d1864605027b81a3d4e04238842fc150a5e042051568c800322284c110222a40284028ea01327e004c7230278800b9433a1ef22d05b40b48954966887a59ab728be1a296c6c3a438c4e1050128cd3416950731ea04fe0000cb92868db85efc6c5c09252708817b3c06445732412652dda6c6a5b1b66c4284de71a746360b10c8489142e204b6375d4c88941e921bedfdfc76e6375aea577c2d31000000080184040104901001000004a9cf49d688300bca0949281aa8c2b6b38acd305e59e836330f0e5e220a4a4e5b0e956658125e9001c5c4ea19300080801402000a8800100a002024470f405281fd1224546b4090748c802054305a22a1fff540b66c145b58c30a86eb0000942163e42326c3baf81498c0188868042cf0011081618223301720c53685e31301148164922d40cb85404b7a43d189cab07606db2f12870e91571408be361ac607008c81fd922),(522,[0xa9bc321048675],118,0x37d109345ab4d674d5314ed8fd26c6269038391a0081561cc2083494016b013d0c1a8085b2800865c12982c8018a9604c2c170c0ccdcce272c16ce15c0b6ca6674082812f4334a136b45a1a65b9c8040421e01c02822094809604211851e42118570785551485b40a18844153baa8c1360e114180221608f104318a2306171270400423c8c10009e61000402481942ce2ea1098e8b7c997fcf9cae004e6df2323506c762934a7a837a5b618ab912fc32565abd58b4b02830ac71451385c670008040191433425340905030b010849705ad5124b869a99f985c25f27a91f6e629dcd46cd12a4b140469a8c5b85b1ca3d6476003a7381c2e60a79221004120020080400000800000004223ccfb4c4401f8e0d5b9286de45aa023328d448661b89c0ba47f1aaf4398c2a4364f0b1240831b44e0e4fc4746040d25800000a200804100090014010d0941dc0ff00530fa126cd1c28c38bf05a2695fa4d546e0c54e2ceaa1852bb0eb1cc84402e698aecd6ac7bbd5008970a4c0240200414144813400003c1a1d40d86517d218886500060cd22d09a634722435a2cfce31ba0a8caa0951540256db300b2fc3029361),(515,[],113,0xbf70696573474aeb58da0d4e410d2e6867032020074088581021010820090c646845ac0eb843b46e3a213cf1510f2e91e902bb0d1ca844e1e7c5e0cf214ce88c818dc851545cf000000008080300050002040804029eb5fe10785e55b83c8e79d9519b1ef024f5418e1f02268e3601663b805444818d0000a01a0201020a001b854daf312f7aabe27ad57ea2dc20d96a4966ee2aa4e1cd8db4f124fe3fc26660343c7a5059e1e5984328c21a8c4cc1a08a65c24a3990ef417ecbd110f86b306b05db42b5060450b07f096660683a154549bcc167a963317f0e97cf60f579d52947c90723669c631fa0dfe0aec47d82a90000000000040000000000000000332050ba28f47f59aef1f439ce6b780df6b42d945f874bd6a5eb60f1ad5a3913013c23e9c150478ded7582080880000100030024822000800ef9f207f3e016264661a085eea0d13df44449f496383a92d7001fc580867e90d64dcd3fdbeb676bd387548004e002d800810458009010004c1bc180d682453a3dd3330476a808c0424dd749c4c927610f1112fc221ca613e902fbe4ed1e69a0f20164e),(296,[],86,0x395ae730c78236e25fa07cd5152642e41e1b708d6308a88900a40487023d82630859eb34ca9eedd808c2f1b043892d21969f5e58cb3002060090048020190811080422f0bfe03d151b4aa2c39b89000100b1a40000e869c04cc0f9c438e2d80f20409884d0100c0c54850157bf5224132613ab98e4e932900306e1a0201868c43542349f70ad2ef51e29ab7525ba060842f5b3336a2821235ee5b82cef21a60ac8c4cb3f7807390ce18493c18aa86b50b88d4863345fec0000022000000800108207b8d18521ab42decf38428106a0406434c11b82f3001f4e83724ae98ca8a1920a80c2000a26a42040b9202098000480006e5200022406f3d8540804989264099548c1cf1c4964f41c95ca4f0ae0007ce9618204424060841f42040a59564282562736805308cc00c4f43a1475219bf315ce42862a69c2),(290,[],81,0xef2389a90936d117731ea45f00a23c4a61985bb02d80082041904421d0267bb877ff7ce3485ab4b12ff01eba266bd6464df420408100302a8211a0051a57007a4300b0c02d7c50a1428743714d72033238069198de25fc0810e06078931280c901e1220586520ead3237cbf61160a873918ce765536a10123a2cc300a86e3c4036d6276398206e6a413f6f1ac52aaaef0433f0aaaf4e837c1e58c47bdec61854a8299f4abc3bd0bb51c30a7601802400300000700049d228299905004a83e0021810300b1059cbc1e0e10c4eca1199070b4165d4c08c00018880110901492631f141012804034c506b4cb34519038990820c8450b0dc9e0980ab40a02ed264b022160e5008092400c924a47098d289f94508918b0402043a86068d80122a95679fc5ee5c117),(266,[],78,0x1d38ea90b18317ec6f8837191d4010206004b898030902e7270624e4118a6b25a949448826b57773f42f10a1b3392c810b2a1248100404a0106a820732ceac65e8603c10c0569a5860898408a817e54800e19168445cc86c285408083a4c42805004a429676a964a393be4fc2cff0b3a2022894b20316c11c1a49d106a01e4012f09fd2c7c57720c59434fd1d3f629b6b661b8b37c7845bf216a7155aded9e6282957d2a58d824020000002080000002001373132f742c88fa4cbe520cc5a0403e7457f22c36f2b692920ac30742a3b8100484080084207040180265034c40e870c4443c8b93aa57c425f0fba8ff3b5441b8696e496cd640181b09048d56924c828889035169c2254f02666daa7fce6582a3a2b40ea8bd2dd0a523),(259,[],69,0x61a5965e820ef834d96082d6c6004009a010ab8149406968904275378d8537484e5ab38f5553d1892b6ddbb94906009c9042e07804a686e01a70c8200029b456c8c9c442c1010e321e0498020d251206470adb062f80c2b2c839313d4e7173b0dce99b3cecd03902e122a6e4188d0a739a9e89007286d75514ffa679797d2fbcdccbe2b0dba4f568461941dd4e05c20c72de60040008000000000864d51eb65419577127005b586d101bd16907f54a415be8a4a1a608000a884002108402a369090dc80010c454aa8d5ccc8a395ce26a3e45e22f257ad0a58442162410a98808138568089b6a03b83a00ae2234658dcd2aa0fafe83b0d30025c8),(208,[],33,0x1ecf51e27210281414f743f5e0a0b395e6724428412620800460883f2592011164f958c01252039490044c4a7294b03902a247b2f6ecd564179dd01fe3e27bb9dd6ca0494a76d801010201143a629d6d82033208ce4688004000119ad076e401469a001b3c050ac897a3864384282cd48281157df7223836),(200,[],42,0x285b10f28f0004090601412c7026452c624140d0dde8832e67824c4488058080661062970310950c00c3c4401888c0620a385107e0821ba2901cb1112b80c851b3c79475f734e601e11a1db2367d83ad1728c5d5fe76af4a640085400020424009956126032a21a80b4ca0f43d4e902022000410b4a43fb0f9f9e1437222235b5239345010a01c0626688578425207ea77aa43e2a96786a86),(194,[],34,0x4567831819cac08a000109c027c2c4f2eb7d519d2315e004063a042c766080febc94a41e908042d81a4c36bdcee8886044ea30b3c2122de32b090c25a24ee8b74c6780e3e1a956d0000000000382a5c8063715b8bdd609b90702020c220c1714c5618b9c2854042c2f263800461481aaa65a188a7074c30fc2a7ab),(176,[],17,0x1b8d780643341d3af1a6b8601044658322884903c80e3cab2f305124742c0a9c03e2a185f04012c4f6c7891470a0002487178949da7024ac01a2df401a15),(168,[],24,0x5352cb060802e937e4e5800dfa721c81501c048ce276ad8069408106940cfc55d580a238f3eb873211b0e18e8005465fd30eb5400004a7195a252df3333c2bc4112430860b13a0536d927fa021404b42266e9ce6dc5d89),(162,[],21,0x4436541001147331349b282f70084e001984648416808c19090e490bec2133217e5eb325379d479ea11c86c17000005f7cf65bb2593d60630004a7afc123194c8b300004acc2883673d8bc33),(152,[],15,0x6d2f00155d94afd005e0a044276d0c10051bd5811e8ad0e51e71b904922114960401b2fe05a2dd110c8dc643051d420109cd6b964be7e),(146,[],12,0xfa42d400b583feb4001c9169096861c000d471e2010737404080120604ecbc82ac11250112f710823bfa886),(138,[],9,0x163710077c2a125439401ac3f350a02c5390ccf12422a440401bced9c061cdbb31),(131,[],5,0x16510b483040c337821cc9002fb1740945f92),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,776] [(208,[],67,0x1274ab3daad89569427ea000408200312eb0212e030c3810982fd7c12501011d83558455349ec3fd53570600002040118c40a301e30064c0ce44c1842b4866952840fc000021940210246021a39b857c14f971804c8963719cef04bc4871271336959ce564def90f8992082770a813a5100c81e6188c882a95e4fcdc7c0d156dc0cae6fb8ca6343ffd327d6fc1d8820100000402011001bc8377b543bcc0fc553a2b342aa0403d167a032c21746a536f4ee0988c302106010021246821310d06d2c47581862d60260bcc50e4e68d718189b290b88118043002b08988c3444c10fb0841683b5883382845df83e82adc65e0a7e1),(196,[],64,0x3e62c9e2b3028b295c11aa0092787808020c0100448287b15b7650e36e649b9d2b55474017fa7d3c080f000c08c4803093905f62f7095788a3e042a002004c092a06721126445b08c5b0856a991304371cc6cd1098d16bab0089d0c228486a3f5c0c0726973f27b108e19038cd621108813965c57908e0c35922b6e47f32119f33aef66005afc0d308e886088401014060062142082832b1921301a262b2443a9704407061b6740f2001284009012100c5b21190a4e0d082429c8113a4e80471a2a5d3adaf1f22e6021042904234a44ae4ca8d2ebd43192157f098bd661ecb0461ebe642ac2956e0),(176,[],40,0xe0051d826c41338820f1b4cc31dc08723dd7d1d5f63790c3ea003680a31006091a1cc8c1c83044e2428d6a4410b4320090a5ef2f464f365e1477003411e716e340e9f0c9452bb5bcef0ea5a07b43543d1bd52dbc3d72000008088431dd734484135674e60938e043e10880201880741ed2c30c01298da36763132db4c0000490a02129924a0d081d76ba2d3c08f122d196),(164,[],40,0xddb9ccb2972e4b81369a518468c861758fc6e079a6898ddb000212723100b9ed81820f40e58142d00a020050487458b6a6a426ee816400048865dc8e0376b203d58c2c847050d94cdf6643ec8dc08269413c1a666f0000c00000ad3627411420f601f76497d514e5cc3220200010cc578c0ce004181cc02a0149d0e3200060a10a21b28212e5542d01c628f03f0a6150dc)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ p16.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p16 (by decide +kernel)

def p17 : List Part := kids [4480,4192,2368,1296,776] [(152,[],27,0x6b9514f8685234e021196f3f3cba83f5d11100600ccb43e080e40ab0540829e00cfa9f859ff2562ab20998590aa011769cb7fb5915d2a2143d010050005a142cf2b0ae261d13a310042115776314320e1a6e186380580841c48e01271ad97698d615),(148,[],28,0x8fba88886004c531f4938af86b5e126037c1591d11aa06060a0442a8a12086000d46817256db42540400143779a52e43f6dad1a5b68aedb8aee535d02880809930c00c8657696c51a6a00408807caf26c823a026f5c3d138c10665306119212b5cd8372d926),(134,[],14,0x26c22395008c2da69908011ac04b70040dae67f438670dd082a6234f1f2e004112002b3baf8001ca7191151c018c9102362f9f),(88,[],4,0x796454aa4176291d20d6b05270a3b),(84,[],3,0x44661f104a355290809144),o 70,o 56,o 52,o 38,o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,1296,672] [(296,[],100,0x293f737c516a7f415884734fc5a5f257126b000721c080ddc1a5a0d00ac80ba10523d18022a9a643e1a8a6f999148ab94f077d9224152c6ad9f2d07613dce82482280400158108000405001c958d2b80508721152ca60242527510c342c01092bce848454427e98292003c5ca9e04a20d934810394ceb8221101405d4038a5c0ff17c0353e9d93cc9cd51d500011d5712ee464600b788b683c47f672616068325534b38951c56c02dda02940d024927d62c3ec41db287b5ec51d0518fdd82e51f474159d72bb2b760eff4261171d3ab36218fb6146001001100000a0020844200603582e06cb7ad5899b2320da116a4862816a861110f510813985eedf0a920f7481861a25708c00c00002080012292004020016a2396fd92f8201298ea441534a14476445104c4443282980d91e5c406da1812ade2d40ecb8000a852811024011a18b10330e19468938e79a00800108c001e2d7cc5b9f48421a9110a8505077923976e70a1262a1b19e5),(268,[],79,0x7022cf719215b9cfb2ae00804f09829960002081a0ca206cf28d08e93827da0e05c061cafae88426437e654dc63fb02fdab429080878062120049053ac488c0170bd1ed60602424a021a444975c12cb070399130c810d114c09f1c8080002dca158065b4e18e858768e48e350f081c0349583b973e191033030d248e8afb8e76b3c21381da460188248984b119caed874b26c1ca8c9bbcd34b20f5875fec3a0e3c430dd2e6bff70c500001400100020200011150d17434a23a9ba39e34662a6f01d181e5eb2d4218315f433041cbf049004c011206244000018c2424990182a35030e09a3ac70ab0004849e88928fd7688e06eaa0d4c4ea2803520083c3144d00022d014b2a8000d004b01ca5880ee632bd00964caaa148a7112be7ac9273),(208,[],39,0x3c75917d7f4ac02850046851815e71f0b24b7a68b58d2117a412008c0495c88622568a34110328921a068202c94b60937a9757b62a6400f0acc086416c5719f5a00c014dfed91e922e05a781534fdbce726a880000000400b413add60e4935cf685f75d2e8c1a11800840a20c44604610b9851cec31ac62cf79f40204201405ab81981494a98289311365d08919),(200,[],41,0xef05dbe714b9010a08022253608a7644983f2b5d676f35e951700401241c0575f64021e6a678a2d0aceb00a3e0d08a3f0c0196b8fe0283f2aa2a891600dae3ea5c9b07974de965c5aab0de5b0a85e9c97a1f568ca5c08800100100200520531a215ea90ab1b123d1eb809121020804200652caad84ca0925100643a258ec869a70800881018220510102094325761d5ab5c7cefc5),(152,[],27,0x764628f418190574ac9b074b9ee96a46470860069e12800a465c41800520ca2400052b91094108cc3748688a84f2238c0de5dd0ecc38c6355dd00004002e0e7a55ea8b74e4f80c080400141f5ae79922cd7a432a243a0860281622325c1885324763),(140,[],22,0x215f4b02812464602cd85399d7748282006010d5c45a7741880218db8e81cc5de020e84b2c503a03961536ec3290e5560002079b6a8909c8660c04480164c2440335ab2400300303270067824f7261f8),(88,[],3,0x21198142f570b12b1863a3),(76,[],2,0xc33a3a133d6119),o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1296,656] [(552,[0xba9c281675340],130,0x21658aa938794ba8970423ef2d6c61b2a3a010981a01418d440b20dac3c93b4dbc11b259404e0918805026494000902890b9e8e5a54a1ffe721fd7645755aeda3b0448e45a09f884a1c34ebac3c23cc3d6f8c6850838484454181060b14010b0423d080e11a188064ae843e3c20fb2d1e4206311001c482aa2185c28e4e104f0b2142e82388441a60ad2200c05298a400008001940ca6690180b3100c6901c2b88ade76647464ee70221d60cd47350eab4c24c50be9c161882d70c11169b080ca9a3c1838149aa6dd2d7e23b99082a8470d26e556aa21e4e34928134b22a351b95a563c6b5662eea86d6c28b5e2c6cd40bad37361ef8613c67ab440f7eaedc9ee79e4a689aba3bd41a8bb2b52df29886094ee88dbc080c2c82801000001810000140001000053cd40742811ade88eb31c98994499f3c193126c1bc5073362c10ad28a3e2adcb804e4c91c8213b4c0002eb4245693e4051842000000811620480200020c00002a29ef4a05a69d2220e022037c3cecc83004684a9f96818a190240c120cc01e5f3d6b416a25857d0d4db11ab2f3bd8f5feb1622c0c1a0a10164c4060006201640010201410687902722880c358644a009291a092af23a6fb872501172a89103e24da070f01be81872200e9de1e2d448a2d77),(524,[0xba9c281076534],119,0x19dbfe92c91b2d8f253fa2aab97afe91804b43521060e0144a00080f170a189e08500b5f1838c443a6a7e1800b36974788de33b15fbc782ffe01ee034dcdd21c0e1ab25ce2bd72a3463fb0110008b80c099330031001d220000d9453ec042264591551c8884a264483387f811a4b80810261a990022c215d031f416641280c0aa426802072d145c84075120824e18a31007d9f18592ebc4fca9253a0598bd25939ca80a4a7047d12f8152c89c2ca975e23f104b955451ef1e44a4726aec63304245f4d3c5cf0108900804401c0084382ecbf9070a253d7a88e4664a64e79b319da1b89c041583101b9eb5604c135a02a59583452839474d5879fd9562ec000b002000084c01420000000000069b48b300aa0121083b7b1adf549ac763d2a12e1082cba0b6b3245a71158e03a49413183190744a3c8e4e938ea80240508000102002c47800105440a8b0441a12ab17ab426205021411111230a2003f23105760a00c020a88e0657e2ab291f29d1273677aa7b2c826321d00044180581181136088080a721b444c0428d246c859511407a12235204800c548dca9e99e40c2fd193857dd1c65008f50a254605e9930328b),(296,[],85,0x5347c634ff3ce59006d7b02494c01a0274b48330a10a8958f905400212420a117bff861791f38c35a8d45559e6c06b3c2ada427704229804144b38058800e206282c53042228900e90cb055108e0610004082105325c112314211801061790d51e46464e5713a48f422023a4ca30d93ddfa0ed06345afd0553810a39bbca041f0202735f65c995e3f48fce4f8c2e0b10f100ac247b2fd43fae8c85045b9e03f559aa6fc5491d116a23eeadc220abbab85c0d64af5099904200a0400000021001325c8fa02cf9bd226431018a4843000cc5104f738480dd009885595fc4b114084240482823998a10200489c4303a3e63318416a40d800d85c0c71005012071d1074a323333bb15a52a331900384500111110003003129c3001072002026c12b028f58bd54ac9ff14244066e0d3c5ea3de1894a4d),(268,[],74,0x21d73655b6e74e55965484114896821912010a503a85125f01ab759c4e2fd81166c8abf10efd3032a5faaa3459235810a00512002404508829c4020054a4d2cacd4460d18857288ea2e14226838820a448819514444a1d6644400718322e4a61d02f84daef23fa8e03ce1908caa0cc05421a8d668743b5d514932f081c441456db172fd12fc117e07728879422e2596569fb4d39a7a0e6c70d20cab97f21200000808414000002a4c8d9dec808d57e898dd94c2017b425cf69c34847680da905b0897c258d80802340040080008c9b51312f7c8a061d250213e583900910a0e2d4074788e214db050254124150080186a8332a314709612c9c10866afb57a3c6ba721abd74801444021c609d1),(200,[],42,0x41e339e559bc0059131c90d20880105c0d65b859b0987d149589104100210a310ebaf51d02b360a56844c452e99a0a086a0408686ce7f68ddb171c71a0254a10633458e897efd0f120266044a1fb5cde0abfafa8124025671e00080080103624de9c8398b125c31a5c68dfdcc63f006004b8316c40b080e1a38098900c2aa0a685798f00282908a03a05408806a120628a03a72b7758cb08),(168,[],26,0x17eef398cc20448c856213c8c7343c52100280013e19b08c0113c56374800102071c82f1e90435059e5720bfdc37930f493e4f5aaf119840080002dde2a8fc7061f2509f3480880004c91d2187411aa1c324610800a1adf0a78d33c06e29b),(140,[],20,0x62d146c2b180c40cb5ff2b73f11430c0b4cea0401ef4ae00154e0eb4e12069ae900ed337532687767e0420000083497119253fbbe014116230cda94ce973018200631a710df523470),(88,[],3,0x712b0e61a3efc1ac012515),(76,[],2,0x492f182716364b),o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1296,648] [(560,[0xba9c261875340],129,0x11a24f49008ddd93f82d12f4b24a0df7885c000c090f32210800068403291041010087218000602b48f9d82cbe232005163f1563afb8029e329d6de04a64113ee76bd10b32a5eaad08e80a86821df4f15500041048a50a1000714000000810188188fce711ac684577404328bed233c09730c4330190001842c0a803280dc2b9168885405a942e080c644941000e08600088080552b14898d180980014b08b09ddb681e79ba0032b3ad1c5b18751d67de3d00a87b4490a921f1880554d9049a759690504901282f67a491ad32bb411a2777cc12600b286187850c84c6c8a0082e801fe58eba82eddef1ae2ffed6d7934b3b92a5f8dd237d96e0f58aa430175ee410df460ef1cffe8e3478e475fc353a2b7d6200400000100000010010040001202002214b762e8240e34365467d8b5f652710944378e828471a323a7942e493b6c419391620fdf167d85d4744d35b495b19b8b881920e0281082a9c521800922000161bae2288d89611c880c4324600c723e480c2983c53078404004800b0d807141029c9a109d0319351d5f65f6155072487ed0304000000004030182411252a0015043e6527d637d090052040904820a1e000642ab7954222c94e461a8c7c5ec456933f4c01f817b57531906340588aa3b15a2),(548,[0xba9c281637540],129,0x638bf8c3d37b8773c01ddc22cbd7f65f8608e802a88a3a9b200204c2030c0a51bc4880fc8aa022a06e44799a9c4028020f94a6bbf29a7f281edc6e765c41cd0f3cd48b2ec429cf37722dae9276e3b03b7e008c0000880b61810018002410040b0882888af6a8824d0f425291a816613018640059181198231d8a4930a04850c01c200183190022080544011d54008448ec289b36214f8af81c5ce670406b28c9813d2689eecf0a2c35c7015b845c8a93f16b337503159942c912ec7ac43eba61a0086233cd25b344bb32b8509fa89a6c0aadb1040f551088a47e464672aad366b970452e819afbae1f7000e08e5eb997d34fefb310fdc703867e2ffbf617cdacdf7a98fa389e62a52132875858258fd631280000c88440040000c00480290000000079f10a804d6454b704f404621a71f47f5a188d8c826c94a6045c0ed5074288480044626946cc028601f44d5a02a3808f400480d01028052200021815c15001822f70bf85e10801244de423600f513102212e5cc192552880094910120000c01d5019e1b5a9db4894230c777a994ff42191061004800060276a205903048008805404d4a9367d07c00043c2244c9d0b08d1a8c49112d8baa32f6fc628de20fa9d655b91a9581971c272b19c299ead3ed4a85)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : ∀ P ∈ p17.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p17 (by decide +kernel)

def p18 : List Part := kids [4480,4192,2368,1296,648] [(532,[0xba9c281067534],125,0x17e8fdfe725386691339034cb2029b3e40dd09ab6cb0a0a4218ea92430b6a7113112b2049a1040cef288325210000116b605594ebc4563619323b3c619c5a14a41a7359bd2ebd5f677f1465a745e708c04120807170960001980290040503098cc6004c147305e0602208400f57c5044317c4e0a09814901093482e022f01ca210740e5a6de711015a0100ae146f0244405d8824908001252746d08c5294439033c0138391eb041328bc26f9668fe1a23320c6214244ca814da027049042f023768e86dd990384a9993a8dac40c1ea160588168a300f0f34865ea80c37f05841821022a4183c04434f54ae1e58eab1e801ce9d06c90331826c23405bbbc94fd47e3eca2eca18b05b69a6801088010042080000000020831000c1f478bd143188a44e8a3ce0ba604619c8d104a132230d6562d6d6010d1104c233066c91ca23ab44dc521c2631d51a3208982104004c802800a99c0029a22a6a823823c34111740418a11666b24885640107a009e88544a2d5808385953110dddd1da32758cd60024d1149c74b126524a2008980a060086205000060110004002dc8b388508b8c2642f4ccfe35359053bd8066d3b35be5a3c58173a7e1222343aea0773c64e363313bef6f580),(518,[],117,0x180df0d0478a260f6013fbc7b5f26a04034c06908a881850428e07230406c3058a0103a19b3c646181c4a31b0e94d6c05e5473ea93ab453201b2ea6eab22fe6f2bd8a8de663171e39e6018a04244284141a002c0a84442028f2acdc05e34b5224d28fa1581a662905080620509a592ba4c8486894c080102084020c985001d500db210a49470a61032e112079101339064705bd3c7c6de1dc15944272449638e43117084693f12770847e50b796cadc98842445554a4aa1513d790a10c86aba05369d008a89eee22af2b514f8928c3ef26f2d50648942d8c91539a5ccfa2a92394b01707b0aa9cc7910624266c17f4a791a0ca8ff6e5408dad04808023006044c000400000001043d8237ca66829896658e2d849d705c045d96214a2468635a5dcf9205bce10607e21a1355442ea63027d50871000045003c0502400a20013cc00496da8907b00c8265fc2e71c6181bc92f1260a4d0723e4db517d6b08a0ac2adb70f60da29cdbfbb53e8639d59f48a400228844210620c684600456002896622835c0e20400cacc9690051b0c97e325ba93cfa6489751b6fb8d2d91458c7f5b95c2ac10c44baf302),(296,[],91,0x75ec7d54cdac7d62c44a2fcd99624304812605d0b48384444386096412214181608235326392c156cac5aea6c9d2e4e444c7979249e71fc7a70900b402040408e222c94a98d641298c7b68e3398084a7519404b224675803308005921cb0e2811004380050230904014187049668b9b47980b8483cbe0e25ca46650b5044e37b198ab1179315072a1f48039095cdc25a8191243cc61b84841337100a893b2865e33e5471cb585123288c5f4f772f261fb1241873a4c4893f1ef162a8c83265adc690080006040800002060022412f3cc2708e72b6011249369925ea32705ca7052404021e24454612151a0830f0aec020121029210040025182c11a3409c258d386f7a0cb26ca53943e4a72ac11223040865ba51b3eee957f6f5557efc0a00604201b458a08648a474146230b7813021c72482410ce929417ed80a9a2a57c59c46de53d025542c16798b),(292,[],81,0xd1068b31f0f1bae0ffee260cc058c08aaa3d2900a8489580849a28e1411b28d8198bfee691fd4071de2d5de64bffdef021e00330084d0106002015009260ca986e58db20b16b132359a082ac777492a6dab014001026730007d740a3e00ff568c638c8001505a52a50f1b67e9d7d19c7dc51f57d59b191ac08ae24e78b91d6802309772a8068aaa38810599a99252a673afb90da0a7dc42ba762ff1a468859fe2636f83603875a0e1f96cd2100204008011631985100a0a1dc88f630233000419d43807c351a3080ab9c1051718c08dc104811ce6243d002201004090c42009007eae7833dea0152fd23035c2100a84d206366e35bb3f049a95ab34ebd101220a0000134147c1c05422125433b41e180e199647a40c2410bb4ac922364f12d36eb8011e8b83),(268,[],82,0x2f2761fcecdc45be655758c4c4228c400338305241c684c608ad6a31608062f7013841c5bfd47b3208573b2c1af9afd036a09e8140080118844005405043aa088d111ca9222a0b4d084751a42329f48b00b2a8c52c918423549c024a004eb01096600a504b4d0e71363ce10746b08ab4ef1147993210307f80c0d5861711bff19ac20f66dc945ba7581c606543973aec46a78c2c2c5c8338ed4eb8f371f18a5893f23439c9e8a0cd8eff4073e93e10c0a404000060208880070a84b0c2b244d05c008e9301b5930f20408524361c6946484eea12154c1d803180948419e4a804204f539812de2086c186d3289081e28028008530010835f82324d7aaf80ffcba64040c022200011164e0001600c95479c4a1040303da65151df3a90c1de1204c4db610c4f6554049853),(262,[],78,0x376fff7960eec11d95cf1a19002292d0686b80818409972100845211012ed23ccc2340980df5692f1466991224a6bba0330088240030480000088bf10a20770a114334cd8dd4790d78782587af7460233822702073a4b8012c7300222262012018f07be23dc328c2468fcc8b3b0a24431a600610b72bc0b05602b43b71204854a4000ba25384a8ac887cb4bcbbe6ef909de9b73a15be766defdd751cf8e65238c92915994a56200103240002100002037450214d193098a29680c6604183fbc01c04c38697af22028a108a30352210001a85850811801271888a1001015c18919804be2e02038176c500385aa422ff1a881f54d80424818ce090000240050d0589006111944686e6fbe3b2f7f6515d8c4812243904e48bea94e604),(208,[],43,0x3deb41d50b020e34e44925b6204016c1387961fc3bb693bfd39f2014008460c0f14bad73c120a5110c5ce022cac30648088027162638015fb40df45734a1c94d92da0908523b07bf76bb38a943943813a6b03485c1205f5a79ed15b0224008000053127c96ee6f04b589564fc4c790e98a001c88424057a06a22035103041086b699c7a8e3a8309932096040e8c8940000a730e00e0950a9678d0905),(196,[],44,0x483f1652b7194f0e2b614242080c49a1ca2f78e2275f137971014000011306100296c20b96ab925088b0e480a018009e0a150e4ff2004211fcddf51b57c86a835617cab61e1c7a09470710a1f8d380f8502baa1d1d1b248acf584c3447780708a402101c8b408dd47110c041642c5b0174324860f26015880aa0d08ea32d120d8e026304edb28a276483e40484081c8124148a7a1fb1852c1806001d998312b),(176,[],30,0x10e9926f13004a2282fc065a5c6d149b59e400044401032e6b1a0082928075eeaa3f20400500690ce8c2c3a1b24ce371520233ec82e6197e95bee90a039d3f1200004087ceb4a94b145232111064c240092042265202e1c52d332ca0f526080c402301444c084908ab5a3a6135),(164,[],28,0xfd75389a9d92425006c898e71923104d815e120203060742802184f842a2549b50d096fdba7ada0324440cd460e55880682c8133173428e7aa2b1ed0020008d594b02fb04615ca11d77001134053688a6d148ca08ce82c32016a2945210d6cc0521e3c03835),(148,[],23,0x7e9c44111013015d48490bb8b9894103408c787e83208870c44c14542348c796f5524380330c29bc23b426186071f4922f0020002c8d7afa6e6e4eb6f0520412116562a0a921c4ce59002609a1036065b139cc4),(134,[],17,0x2648a40420b11ab2608b2a062220205c30c00900315f9de8809400e40a9b9461d70c12de200044ea9402d9c3b800032945cdc057b98010b597971d15f92),(88,[],4,0x3f06d8044af2b96344b3a14e802f0),(84,[],3,0x6a8c09558a7a88cb146435),(76,[],2,0x29c2423e3336008),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,592] [(296,[],90,0x1840c4087c8e1eba84374b9015232001581201c82540a2e093024721e33a80c6a8c35012ba8f1f517b6829fe92458ccbf707b01823ae8b0de082407300200581311012005e02420f87b89ba3b8fa7b8790f0cc289e262ca0dc8b149121f35024860c802c00c89a948329b64e708fc44a46e11b187236e8e0e55b02ddb040c0f44f6c299c039d64876eccf608535b9010cf6e4685317080eb082029c820f4f46da4a158e1d1484e7ad61e2ac12fd1449802286c83b5d020ddb4f9a744c634fbe0408000190090000000012343884d78b4839216f943b28b97d4d40c32e0359850a540ec08d712c994a28d14db300061d0a2081002c7c0008e85618b1021604906064ac00eb982608242ad500338720b91ae808ae768f9658b969e250384070000207073048472991c842a9ee5c3612610460955c00bc008860539780f637086d4e8bb580200687),(268,[0xcb9a658743210],61,0x1cf26d4cf50cf46844870623904c02150a014c427c85e357be161c0a9f46807474dedb6c6fb9e802084030802011814db83428782f41a464e162491262052767894432a883900041a4940a38e1a2ec56fba85def32a0f359b9681ea8547c656331d71918505becb224ae05ab63e4de7f771a976f60c2e0ab9148564abe1a2260a6ca00005000000000403ab9583d049e106a90c3f2ce51f3cd58ca04a5b74b8953900e4204c008a4436c05ab0950b00e03644c44c46806d5e87ebe076ab2c44404a080100092844352f23e51a10998b870400398b92823bcb8bfc624b00),(176,[0xcb9a658742310],6,0x1c78135b15a8240fcb1b4ee1de0297aa8422842159f0),(168,[0xcb9a658742310],5,0x13c82ab034219521f70c5e035572601808968),(152,[0xcb9a658742310],4,0xd4a6e0ccb0bb0f8b5004449a414d2),(140,[0xcb9a658743210],2,0x2c56222101e6818),o 28,o 14] ++ (
  kids [4480,4192,2368,1296,584] [(296,[],89,0xaea0fb24cd3a1da755ebc6d0000589a4d102290a2a4483fd55232c122ee170c8d49de6d685c22ab2175396f66af0dde142f6fd18c9f5d4682d011c42008930180282128928309685096183da1a75448608c03f108211d4495800e0c1a001b21120000a90b50f072c2b24e12fe7b0b424292307a1e9a0cfed754c1d03a386fc28e6bd0e37a8e2fc1b6696810b7df626e026063116405e3611805094267afb38cbc27d5c3ea367a2643b7fd2107ce993151f8ac43d27dbac54582a00a50f040041400424108841802058d44015fc60e3995239cf3298e0a5e0d49849ce04617c44e294d40955a8b3487b211404c0a13c041c82a32486615d90034010c0ac864036a0a687909012e8081126ccb9b38b1f2a487be9c78fc601009010499424222b5110425a05a2503148aaca1301a1c0f4ce4ca1113f19261252dfe13ca8243a40f9cc5ff),(292,[0xcb9a658734210],85,0x11c3aa28c4154cb867e2fa81e030e30b1041022ef501406c08438459372c0855856701349902068a960ede719515526bdb09de006300480088182c6180740180159aca88200c22940a6191ac26d878d4e60800068aa62110a02d058004acc84180a50ac68591d550191187944b78ebe37c9373acf79acade5b21f4686da2f36f102a88893cf800d0c6581a62e2a8b790721445c53e6d5354be9ffb1351f2f2d1d7529cc76bf767f7f528ee7f9c3e2a0b7b14f0af490281140440800000002e426aa01e9883545aa0c684230faa822188350145300e104d10350ef110ef8ca23218008006040204016b80c1260a3c4e8a635ef082da4823000e52b7205405039e2584a046d844604fa4fd04201a80060000002101810ae2009b0259b0901312d29b2e4469856115015af1943b85855186a10708d0c),(268,[0xcb9a658734210],67,0x1e629e5a815c6a910859a06baa303818645403708831e008f2640302cb5666eb0b6b6d847209efd2c55ac2c1580009002110062640517cdb909420140a90da8a450838690c0a025a9f036742966abab0a81a0316a3ff4b9b8e2f71c164b1dac118fb29c5903a4538e8dc0a4698b0ad9879a0613cc835853f0788b3b763e3f5b28473d116e3b10a1095076001363390800000108000200087553e918a32904f8823835ca930110b53121ee4443ca80fb538000008d810220040b24626403cc292c30882ee449b2a12ee27fe93b2ae42091192202100000001008101bb18a80acc15a8c920945a60566f6ce47faf202462405227),(262,[0xcb9a658734210],44,0x6ae0ccc27e5641052210149a89a4485c90405611c066a3f4829fd54802622198401341086219b17c10de209c82260084d9071c01c1a0033b3b61c0ff1b50eca5c44148f81caf51d0555023198c711aa0d08c9edfd7b96077e37c19d00db0001400004aba5c1d0d2941bc026ded00251c11b79112c02300808192748f60370c08dc264a6028d46d1322a09302000043f24407a5a9051a7277310844879abecb7),(176,[0xcb9a658734210],4,0x61e532c84a884edd92995a400c3f1),(164,[0xcb9a658734210],6,0x2a446a5cc4e21292e4e46ca64801de42276530b11d09),(152,[0xcb9a658734210],4,0xf0b3bb00015ea4dd106e20052034d),(148,[0xcb9a658734210],3,0x38c65614c2806181234830),(140,[0xcb9a658734210],0,0x0)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18 : ∀ P ∈ p18.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p18 (by decide +kernel)

def p19 : List Part := kids [4480,4192,2368,1296,584] [(134,[0xcb9a658734210],0,0x0),o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,1296,560] [(524,[0xba9c210876534],122,0x2af6d56fe967e0c2d8004a031ff6c70098a6d464841112082201f7081a0041d80240641ce30b04113f0234c90b09525242129825090821be8fbe15181265f27a1b2e151914798fafca54648bb021210081a350420808d0051206015f57249e5b13280b78a90ab8830867886965624124089a422500160c8111882fa4882041000710030440b8000e1e20060c94a9840a334d048c008e200016ca17cbdba63a642cb9459927b68efc48200014cb1f8936b617b25ac773002ab2f7340d30478052bebe7a38b999296fbe083dec4a2e311e00d963885b82545582ca87ec44051c0bd93c44d8ec589ed5239adb7b5c00b4595a5f281114e30fef1deac07e36251c1c1d9f2fd0038000001018292082101010081403bc15d88ab8d90526081a1053dc1874fe862ec480b40c0450d430e486788df5d0867ba731905b05d53a88b1460dc0000010a0000c108008840000041022c80cf9c56374b20a5c02cf8cf250f2ee904480704028c473609b65bcbc85b0c6caeadf3214f592e6f8f692a1314054d05100048020a0820081474268042088288aea56b4961c05d20c2664e2cbcaa66504664c34810e0f599586865125a875bcc32f4e93f1b58108f6514),(296,[],103,0x2ce145a660e7933ec53d68ff4508c509a2a20389d5609a7802092430a8b03a6820102acb02e34d84131d359d4284c8ee43cfc0c822b611e399d14b25dd165bcb0c001901d1000402009443190745e24054580cb668b840408cf1009382308256a1a224ae8012c294a24042210388020a9e12494254106e5311d0ecc08243594140654859883763fc750adc2e5ef940e41d00b494e6ad4244ed380b968403e2e3270d80ba161daaa0c410aa5f059d018a107843946aa911a264a48ee5a1d232a12d04231ea9b1ababc44e8f6e4178604f123c8a841a988a1e39f29002002010200001730914489091e8e0b183274f59100d44241c55d7d001980ca11a119b24988d8f4360df4e644e24660704ba1310c2118ad811300422002608630a20c04a430983778119a2c3094425185499a038a550c0439841249b81b731076704244e9566300210012140188a984031c20808b08d500d0e0482056a8010ebaecc6898d575540a68a64b412d48c446f494d617e818db08883c4),(268,[],78,0x128a6c95fa1f8392a52cf40092f9a8e90b02ac500348a419501ac3614c8f5c7037c7fa69dd8c4ef33450a8abb1c4415e592006a1989018010820164b412900031b725a0009070126067013231884308c40400a0b40006ac220401a7314501d5250e1cdfcf4b9c9264c19a92021768b0f31fd62856907c185c2543103d510486038133a08b0500eb343db9fca71f0c896d5d45e12423302e71a0ae132e1000cf143f74808224401080400001080000001b31a669f1621cd0f8abe4754a5effa76a5cc5050bd9e436562caa2f919080200822618000f0006dea2553546829e426d2105dad4991609cd00ef8127c4cec70ed9e7419381102150000241c0a0d14990683db220902c20129d032d644b3ae0d446170a138b4ea772d58b6e),(208,[],39,0x2c131415df40935f8b9334194028d1c1bfd7615afaea34b740a84118000c843ccd1c001ca99ca2902300204490b1fe3a5768a0dd5a3f43b4d4445f83cb4048503144946f5357e66a6c7cdaa1dc3a23eac9c8928002020200aab81b0a7c9f45e7249bdf0ec4cf04200003480182f45829801820e080c75e26384304058c000046108241c0c04cb323d100e00ab27),(200,[],37,0x13ee1e93175f0780594105813531ea1dccfa1d81077415c009ca08456f80af8017bc0870a431120624a2504dc21262c2ec1b763c096ac8f4cada823059f125c79c951a12681207186c5e28d134bcf8044010010d11b07bc5104a8ae189600b1b7ce0500208402425e50d23680f1d09cd8b2db3f41224002084681440c984491acc289f16be340),(168,[],26,0x11a6268029264a94a468d6c506eb05ec80200220b11140c45b51cc524830a84122ebf72a858361c93d26988720096eeb7258e9f76c69365090000a5279b042cd5a390135c8830280c8020e1007175e7a6694200090f09a98052a88cecadcf),(152,[],17,0x1c023b0f222846b7a2ea39112135025904b43405c55db06061513a2ec5cadb9fd69bc575000008ec801250340c0c1271c4349362da6180c50184c4689ee4),(140,[],9,0x1f631002d9ae700682d4c105722883839a055e040036da6f00416285930e31a698),o 88,(76,[],1,0x1595456a),o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1296,552] [(532,[0xba9c210867534],126,0x2b810294f8619b763acb99eb298ce5b43629986a9f3422059232031590150a2101510c4482015269a20292a10421076b3dc0aa226c4da82becc2c3896e712b3f881704aaf49e431415e530a73eb0730910620402889c00b8240a810810061b80aa316235988b28110a15b20da987056a801d27d46425e4500315a00aff004042c8b8124c0211a820c01a84300804f2748903a084e7b145745d056a231d2ad9d47ffaae393db9995b54af619d04c8c2dc01b49257b2302b067712f120f094ba087d6d236ed801918418a480f870dc92410c15e800865d5c0881241452ab416bd019c89199a10743dab4bba7c4d52636e37bcaa18d03fcfc412a4e196e5cebd69bf74e5d38591a31759a602dc008180080100401000000000041008028038ed45a8d4200b2e2f2e688012469425221d5ce1a1ccda4184b3460c903154021b30cf364458dbdc35d5cc58741a0109081002081218c1a4c03c10000840038b51bd820304001008c30386975c0fe5484043c144c413248230121f11290428b1ba6dbd248fad5ab8de9c4dfaf3a0c032d094302184043016f2c654d00c1ce31431aa2771cbed3e840024843c82144c803a091ff7cf61e701d13e693e2265ed2a52c371b0c07988eb1b02833ba),(518,[],119,0x3e2196c959b64fb24edb2c0c4260091260a008b100f01a236260342846454b3082a894920e0b01030480a140474569d87a599e5fc2aec1d66ee72045d83556ebc7b8b2a5ec39d6d3dee390a401802004422048060c13c2440116b160b723a2100f4a0103101803014d4d813d21c4646205460380c0846850c8201168a12040404080239320805c24978802bd9e004b6e1da851aae26542ec0141089bcb5bcf26d896f69f9333084f826660aab0afdb5b68e8b0811c48b9ae6f13e06408991f0c818f0b039cc18146c1771c2295c2d0c1681194c660744cd475c101f16559c501f4ee5d20f49d4c8f3bd21fc931139a94e28e9ca14964b59e751dbc23b0003004400000000000010040000108cc93d777b8f5b46c687c054fdba0628530a43292e92373894204ac72c90328265d4b1665c9d945478c5af0b428218003030808030120080008200143b8053841432b1975a441b62a27ec1a0872a071db86b1194bc992184968bf2fecdb7bf734ac4fbc91ce2a7afb202304641a8530109515494280a06885291022ca449d5854950902e026086563a30dc00e1cdfa35b7ab02553fdb86bb9533760673aa7412c7e60e8b),(292,[],102,0x796ea0526a71a942c1165a38f0d0d6400f1ee000279481c24dfc0820f700843e3721a0f834c817c8de72c3fc70b4a228b0879e69dbfed6874d91874a503893f4206001449540c0148a022100032e730241aab84c01824718c4a11173002629c0ce07028d6a2498906a822829833de00811413094b404800008e008118f3203107f14981304332712b8ba94a6caa680a3d45e0ab00772e8e40713a6d05702c12a1f642cd16361d582fd43c2a456192400e99ab53f99cbd862cd9b9be5b20b89179e41c6bdbbd6051010696d05d87868685813d6613351c734a000000051007022200000000009b77cd412ca0c655407c3b9eb0f1921c821c8c95cc446fb11356fd30ec822224361c511782ef40c0082001002402004020c45a70b0ca07b2080c860a7f548e1a00123827885918c88b2100282ef064d0d073b1e01822b46652a2220e30080c080000018380111070c222d145816bef6160938d1b87ac6103b10381e42df8f14fb0dc26707824b7befa9a00ea),(268,[],85,0x4189aaab99c62b2bc8a1808832a209d2254f0c62b8d8902824112ad18080c2285ea5dcaaf72d5c4f54751bd62a9bba0e274d377c539010800820306a14a900215c70eeb07a2cae1014a481c84c2430824142c4103608d80e42a7912640a99a50192e0c0a0002c850220462493a5c63e2d8dd40c2b4c1c873e850d926cd62834419e12a19438642becad74db9f3801f08fb8c009f40e7e2fa41ea1f78ef43942007b2daff10222206b36a718e4f0373448870f08550024000c00000a80680001ca0e14964e2c0a883a5bb54242d454a90940641ae93c208da692df42b10f55680c846010933504d500d02c18cc6a6044104055890d88c844d991000488a249f121e9662e646edc911a8120a001022002a89ea40212c008c2a480c8310ad3012fcbd290a074917089a09d0b1cb6aa5143d672a1514),(262,[],77,0x11be60579ac5f83616d0e0004b0380397e8700783a4427c0de3402c4f7ecc390979a2ecfb5dd26604199f593e8e1a504682800024000800004442aa40e24b3db7adaccc045adfb21a6519160260099190b626c2398294513313684a0988310813067bf0bc4f09c758c604642b4151717f0442cce45141a1157c5153ad745860fd50a438674448747640715fb15f3ae2a65c07740a6b36385e8b94b5bc9c821145c4755f10421840040000000803418000a003c20d16aa838e60894e4d7db998cd8d020371b4437dc0c5a108000812224c93a802b23ff085424d19409149087bf1bb30408b019e468470d9a04a917fdffe804880a225022915181188a008a855e816151d158fcc4f935f2424b45d5e02c5822066bad3081),(208,[],38,0x3620534529438080882211f8695637126ef44accbaffeae00342710c05d0063307eecad0250c24944049406ca6e4d08e0e9c19a45b7de09246197db928724221048a918478885cbbed84a66a21ad0b55de300100000211c1562ac0920a91a7f390b7663e0820c40881865804d96004432647a5e4735712016205201090058123871ed7fa5bdc011a1779),(200,[],41,0x1f9c5c5052940a04a16a851211a6023b6b4e3de5b1fc4e39125b1000a480b1470185b606100ed01a438400132a1d84540668a03b4d91c8320d882e1a320074108028668cb461a0783daedebf157923247b8d24d3beaf47d4001440a0046e5088a81e27024b44261ba87609e71c918093c010902d001988d09708084947d09019980b06d5008032149156b015441551824e8b55545c),(196,[],37,0x19d178230d4c82019c301a47031e0a24d2572971b03fb2e8110143081d2695c5b1d31f80181d04540083014502c2648d157156772511860482f591f0f0e6329c1653697377c4792def5e045ed519dea00800408245190d3110a826864cb6a53456080201500215cea061008a2c291148d0b33054230050298ca2381e928a0310c5501eaa7e943),(176,[],29,0x152360fa400400293583c600011680478a2254091100108277ee013938b02d72d01a000865428cdf8608a2100d9bc9b1b2b59a6c9755383af0948e947f090000040030ab85b638de5030dc44a402100440ce0bc031111cb846d064260640160b4d0040b53ba9c204060),(164,[],28,0x2b5a3fc1e51a62a08850deea9431577ad3b080044406888bb00123010b002a170724483b26184d0130c3cfdca5205c9090859c9c8b94e6d4ed3d94c0000180d2162468b6601148f3444220000119b2b48c96dfcea6d21391000420614514c1c8b2f0e7a6112),(152,[],16,0x10bad60608595a05753000103742d06833180486a8c43d2ac0c182ea40adacf4cfd40004a2703390c0430682085dc919b0b3600102d890f6c8e1),(148,[],16,0x7678230b44b4a147d2275408aa2102353810854ebf4a0497395f1260a63b264a821f0000b1eed1fbc2a61550288a0223230c41003a56ec96a941),(140,[],11,0x31985034be3ea8c0c4c494214216cb8663e96694b250960008205097b02013a505f9ea041c772843),(134,[],6,0x31c84c4f1b046017da546540d501ad672959080845f0),o 88,(84,[],2,0x19192320c053795),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,536] [(518,[],117,0xbeb7515f211af8e2aaf50159a6015bd17511c6c26a35108076d128042000205530c0c0805752bc0056910277e468c6ccf360665f639d6ea24ba3ec08284ee1e264063fdc9c3a22c3a9040100070302a004420808001c42c31982a7c182487311281b391300c168b82c5c101e1444ee3c04c670a5022a3134314c48c2e20a42b7002128822a40101401108824a82a43ce64b8715bf283ee3ca6b236af2d2383598b32cd376c8224481641218dcc0aa576781304198c0cfb216bf2b0a2ad9638218704f8584cf42006e4c89806a3cb17d85346db3686a2c122a086697afc709209086f4a022e3182bad5d68fda1cdd4090e9d52b68c608e22f11002400200000200004000000000025a81c527e072a5a30860cc7e5146a1090c196ed75c201dc36c529beff70f99088144b5f0add8470cf7ad5cc06024a3a1002c0a020804000610205864d282039a0902063246aecc18a98116150514d05824602496867b53e34aaf90690cdce4a988f2607975d030c329410026084011000b278c014820041025088d3180724084c380a4121d2a33eb76a25b6bd6216b63df023a5d2e71e87a2366156f980066504)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19 : ∀ P ∈ p19.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p19 (by decide +kernel)

def p20 : List Part := kids [4480,4192,2368,1296,536] [(296,[],88,0x51115a0214bec8e213818f9ac904a41e4095a0422a486406b15a40396a08a51412d540619214ca8308b2220ea8df8450eb9d6851dd552124208c81849201110204a852d672662b0556481df2175b12111630096ee4b1c0410c120268cb7226900415d9d2a96913200989063900228a2fa6e55a012a821954e02a8a2bd354600b211baaa649f87361aa981444ba5573d17300acc66480f4c0544114f1e593dc7ab17751e3fa69856e734a34009a5399937d6a5e6b04d148c6cb17b8820015000103054109c0006cf400169060c818c41c8c24fcc20e5c9caa0c82173875f80a1b962432301410c1202030888162852380004281cbc753340870c86fdc801893c421128452c45cf691ca9222be8747c83087bf27c114208001803a82c0c0413883dd1bc02e81041900205c1c9d86614c0b3ab1089da9c3f13c246c31f565ca16),(292,[],78,0x3fd4abd15b5d47e94fd20082d40f4cae05b4fba189642ec20c420808112b8c25fc481c3243b1335432b330b5a0eb10462c0f0cd0180c0604000e03c008029804c66b2281d708326c32328f015713424224090ed98a7e09c4f4c60a4844184600980888287b0f29edba36af5a177ec3b413170135b69382ca21cbb0a5ec0c056710c19c75eb66a6a31bb7c7e7bd7e1511d74d0f0edcd7a7d6e600434bad6f74542dd426e531eb00002c84c400002040026f2640888f327126a252a10c32011cc4003ab3731d50900c2ad4146ac3043a0164219102815060ad10024a4883f52216153c0dc824c20b5740a86983d16829902e0f74b5b014460080008428300505028554ec21840e35e4e31ebe95f3d92aa11699e8a4238ac45781ea65),(268,[],81,0x13a1f998ee6ea411d3831108a0d510249098486c2a1b8c807109841190c062bbe18e3250a2c25292f1cafd7b4dce358dbafe03740272000636000062080480c018c4e41a60c0cac08c213a826236bd6174c0db60130209001102459b82455656ca33560cc01119096f1e0c71b552132eb820f991093cc88adb35bae32c23a6a5a8280934139309362418c723d927f5b4676b11b3c3c231603d5efd2290d971a19540bce7f5c5646890e53d12e0041440102281820002274c449cf3888d38f84aecc030e9884400920ac143e40d20ed288f890f2bb100aa03022004e040300907806620c4800356e6c842044a22209e814053c9249918f9eeb82cb65e95e40002505c03264118e02470c60301b46855308105470d0a580244767eab367a84be576e0b7704a15a),(262,[],74,0x367c74e076c482dc3224832145510026830900c83426a980a60c1008efb12a55c87c8c7462573c682d9a56208778d042028215406115808aca1415528741b81405325c109a28418607c1454003054d10c8006818a9913aa081cd50a519dd460b6a70d1e8ab979a33842234c0352e0813ea5b0218e4759a04d40c8e19815596103ae4ec48e250b8e0295c8e47185d8ba92381a12c53089674fac9e2b5df30000401000404200201321a932b5ee8b222023f8c3d4bf325a48a4bb4aa49e2a6c6441f472002060014c01100101d1442439206b326e860be1e0aee21b24028b010731ab66455e22e7f18440d853ae305c82905a0909090412400808afcfbddaf22bcaa363400e6096a1040a5f233f),(208,[],42,0x9675efe6deb000261c2c9347402810c70efbc46d971514d1191e9145200101188e96ec3d1489ac816808003c216d40f1305320074f2f9613f4f4874ac51a638e28cea5ecbea3cab400403668360d9a581e81087409c5902f3010104400006a9a20c8142a8ea31e39712908e8385c0800116002080c0b857e62512a680087b79a0d312f32445f05cdb204e0028091162f302906bcec130c14),(200,[],40,0xa0be13d3f50e3801d4147101f02ba2660607367db641c65ec40250980846f029639339d4246184081401428354a97a9854a96f2fc8b37523340e2168d44a879d30be4e09c00a53ac05ab44859f9ac523988d18b74c050282100090e87d043a9249144f8560197d43ad1004014201edf3a620fe8bd97019785520ffa2cb1648a00c84001404c00b467d8d42570130306c2a),(196,[],35,0x4f121b60b05d473008b00509141d73a8f9637f7ba61c1040a2002160e12043161150b12049251009545008f426b4afc65066e653d74074570722f556add4486fabca59e3827e0d3a72fb18002104006c79137a0eba7bc0213b4174948080412944c8979881c8188841f317824d10d5024199e04031ce5591262300dc5da2a),(176,[],25,0x4225a34401f49cfd01b4ef09405ea7c8400ac0124a0c48840c2011136f505459d57e8a598063fd251a08a4237226a507d7da91e5850108801a409a37acc851c62b64010020cb0b40e917a7c4a1b390011324a524004395667e210),(168,[],28,0x9c521720a600017019fe23193bed6575f12240401042ba5eb09c37662066be19e9040ccee6d758a28e75b7b710a00996b159e12f947155daa9feed80100200645e18f026618e92cacef0182c602218093bc6829ee34b6181804010655310d01c442c9b916df),(164,[],19,0x1317951d001841c54831f88a211008841e4b0613842889317b735cee504235fe699affc951188a12d00013aab1185d03f690b9224041b011120f6ba00a2c461a14d6800def),(148,[],17,0xf1c03f9180033db4dfe1a09020274780f2109293143c6c45a27a0626e228ee4676d8ed3801005c59053f934d704025d4850466c4e4a651200359106273c),(140,[],10,0x33764c48e8a6860a0d0c422c612cc2495d237f5a38f003a4c36a680840265ff3110034a0b),(134,[],5,0x16aa8af045144ede1a531d16111824a580ac4),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,524] [(515,[],105,0x234ddb186daf10b5887f7701f2b109a21013a139894a008c1204251b0a716606413b480490f4109f97eaaf7791e3c5604f3fc73eeda0c4461860eb28b2e0215a4130200080108400d0108362049114ef9f8a32a0a5810782000d262151530962c22c413986002a0028812ab9892384041800064813141628031b223cb9f3ecfcd97464dd1364c23e0ce03bd0f212b861fa332d899016b5580104418824825d21a8a1fc24b28ded19a87f8d524f383a12d981eebcd0a920b00505e5b821dab8cd4ea3da05027f376c331433d1d143beda83153718e0c3c56632c8066c605e3b0001000000c00000001020000018e077ef1f94bfe036f7e8a8e2b37eae4d1e09737ce301051e2c8fb9d89081e24b57e6a4b3d6398081420a0611003040280100200183082884550181c582cc2f80b05a8c091a68b671ede055bba5f9402fa7b12b1eff80b3f5709b03b9424442400818c44e90005b002252c4980db943901890ba525bd10a1c574643daccee1ff7695dd892406160f0ec0d0270b1b3027),(296,[],90,0x411de2364f3f69a0baf5f110ae74b84ced0a25008fd81b444090e0c424500c9400b1afab98b60e40fd1782c16b95a84662057988aab4a931004c40400022020a4300202c88ab6c01b579680d066785022270e36d14001187b51fe0080094101d29e9b4968901fd985a0008b58490ca590f2e4306934878ac9f6bbef983573d078aec67d1df80ed8ab82332beb8033421fdb77c1238050341a6b043852118edced4715b089a0582271b46a2e90c36463c85a06c778faa236cdb4567067852a040000020400002044002002ac7c4910e1e442268f659584d8ad8a1960399388009025a77ca6c434fa3e25ae6480b10c2240a2b21000200012429c340ad14001ad82c433808d1c02259456288841c2a7b97fa6efba790f02ceba80010c12b07100014285f2416fb84b12c3a0aa0d40800686a372409919540a4e9116ec790352cb221b4568008c9),(290,[],78,0x27c8be989b093b4bf18cd42085c40ba48081554c8e1c88459009e4208845d80d5fec000741646031c3b7bc436199fd78c9082200206000091029054f67f55457ef4336182971c20d0050bd6ed82e3528230004000625484020050228e2ad63225c182fa0b6b54719d955df5056c04afc169c6e1d609d89757e7a699407a44e001110022889235606c38fcb0a9d79d28f03f3edf6d746efe2b2aeca890a419b0dd59907e4133b00440100224044820203c84058570640e0023736691921211961321b884aaecc8a566fc8422e165008a20e0186400442422dcd770619642ba2d442da70011c240022931047567ee349f054038dc51111400009021021619a2a88ad3153f51f0220020f935418dba810b2a35f702af2cc190cad266a),(266,[],82,0x369181e4a98ce8cc7c9fa9b45800012a622e6013c1108951bf356660222906f944a2048d1160ab0237c58c35fbdbe2aa86293f100000200004b00006ca51909fb2cd36d176a24d61564601f7702005b70200981647812cfc4156aa0888ba42020400842010185fd514291c026fd533ef50710455cc8392905e810091b8cf8c3d89ddc89efc59e3e2b4658bca5e87499b5192ad112537cedbe9d748a6f8d1ef2ad0d67c1fea480e94d7fb8fdb22276060810018007000014010e21da0780461da248b83b100adf00088455500403c09b3d4910e2e1800eb20009828800050120412abae183502f62bb0481a0444365c37fef8aa59b85167bd5a30fdc3b2bd172858004460204020280423714802e3846b53b0607122b4e10fab1804ca93a18f9fe7b02446b81f5371fa1),(259,[],69,0xbf78f013ad740e660825006194e08c203086465c72000312625a21ad5811c4dfa88e0aeb823c05c93633c601020004c21200380064240389ec445e350002591048703fb1bb641a215400500a80204d00e0139c0a2234f69b029ee7bb849c4515a276800ae120a81ed1d504bb9042e20a2a572783734f01871bea89f89431217a0ea133566c47ed59ae0c3cfd04fbf27e84129000000000004000003026c6136a05ca79642b496c0fbc68f474cec294dc463e1c5971c43102000a040220019e36eaec819902bb0c43be5cd06ab4371d78ddf3f09b790e1a610000c40000082492a7592154bad8020a4b5188d61d957d35d1443aee715fcad1a6a3),(208,[],34,0x2c03ee41b2341b448400312e4464fe4c6b34d1ecc3718072845292c302a9c43801a8a4200c2284b0a8d34705e0624dd7154c4952629571186461025a9f2bbcf384cd9ab613dcd1acb028a00513c056689a21416aa881485589240c130002280008902d08016f9f5ecafac2802009115f3621038c71e648f4041b924),(200,[],43,0x4b54ddd1055057311649083000d822caf38a657eca43c624b27f9410003c06092856a8383ac9ab5000c41a0c860310b25a231301e9b0fe6349326bc1da018f66115c3b7f16094c6f4911067b164a1baadbd4f884f05ce6f333e44e1008440020018c357593c52416ec5243be82481b084a8012180040065c24e6837813018accc039b46f2c24c24b88b82320028008c09a21118590d53d5f75224c4a),(194,[],36,0x777de0ecb62fb8904180041690c1bcf3cb3e8ee50e3fe0c3000008c108d8bf7e140c11a201a025c08e04c00091e90b960d56008ba8944b30ad85a9f9945769fe4fc2bc77c37d5980d1ffc4140a10200800121c33658183dd91744858ab09950044440483a0810b0856988122b52355e08091a2b1b5d00410800ce2855050c146c8d09),(176,[],18,0x99041422127114923e1ac51008b15dc2b7641001203f8d3b19e014486569b69df42f6b47a89b000060cb8e8873ffcc03005c38c90dc8a4106e20a0638019e0a314),(168,[],27,0x5470ab7558dbb54460015ae4f021b304712048280ab6d0fe4c0a03a080ba088fc88f7e298905c76273ed37f8aabb345c4842568d783b2b3d0150811001e6c1bc003b19fa9341fb4080c203a80530344c06b6fd899a2400149b0a2123640b4918d4a4),(162,[],21,0x18469b793e1422030788462442391080015a618105b05122641066e9e77734c422eafc5aeee5aae4c80fb4f997010040a2cda082663c7e2144c2701923888b0a801900418125d255402400d6e),(152,[],16,0x94fc5603089c9b1e68ff0848a7064300d68209411e11e0e7d66c1700698a37deacac8040513f79202ba9000080c0c00eed90005a09806a20516f),(146,[],13,0xabecea1009b2e72440088a2484811b9442050c11325a88a5b09a14b00006ea058ceb000a399734a46840100648e6e9),(138,[],11,0x33b25395b4aff6848821819314840c8a9c1bf08d66155ba0043710a8b90009b2fda01040f6e2103f),(131,[],4,0x7815606fe062dec3907c141934933),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,296] [(208,[],32,0x61e428cf31589b80c40504626b3adbc9e7210b4b10e014812a17a9142f13e21830c122454d14c8a06f0208e69684062a6e135f1f784999944d2793e8cc65d26d3e490da104000082d0e3586c78d62134a9ffc81000504400d82aa322aaa001c69ccfd7900006598027492408c90e1628aac0092c),(200,[],37,0x1fa0b145f576062ef13c078e087416a68ef534dbe70fd050204048080ce5c98a9167e545ace001400848da4595319d2835e3e3e60aa4bfc290d3ed06e6481456c5e03e7585b11eeaec3b01f6ea73c20000080002e7e418fd2113255630d2582c6d682080a82b12c1929205d681440016d16eec531752002187002106202307cc3c22a2926fb42)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : ∀ P ∈ p20.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p20 (by decide +kernel)

def p21 : List Part := kids [4480,4192,2368,1296,296] [(196,[],37,0x6daab513986088090b0c792f37004d4554ec902ba70d9b1040c05c026070d51ba2ab89e8314222f080114a486a6344a44c764ea52422d237c4c2426a17767d21db4361c3952cad7608790d80299d0100000b0256c4a081ad3252dc2c48e71581c244814080155081899502542599b10f9289f6a0244010c0121c4d4128aca4ae01b216da0e4b),(176,[],25,0x1f1760916830064360c5079269e61e190815023a911a00128107012fb45e0005fb3bc5491844c52a04b018213eb64463052356ba90200048609f90400660a0c53450030300720202c1222418239638000900443252af195e534496),(164,[],26,0x3358b07dc244b8824a41f90bef8e656b948010c0c6c9c835c6d0188400d9521b00894e4a4665fc8a6e59cc3441b6376a703ac0feacb5e21000108003b29d8a0eb4ace6bdf00a0402d1521ea8001b52e442801200022857afd175c60e13263),(152,[],17,0x119e3e4e70188041f2579001c40a15810a43001436503e590a0b8b940e516e78fc15c6ee900480cc94e25d5b062c102931c4d813422000861d36ea1c318c),(148,[],15,0x5ac601835c286de55182521a5800970926a5912c2aed5a8b204820c1ed12013000018118b052b2b40a12a222d1f4774b03290ac2aab02),(140,[],10,0x2cf051231da875c0072271203657a23bd58ff31a675002b77b8e9801752ccc632626b9b07),(134,[],6,0xde065590136d88008ac4a9fa801957142c0b6819045),o 88,(84,[],2,0x33b488a39376060),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,268] [(208,[],34,0x25eb26d008768be3294054043032de0a3bd0a66a610a210501002530b70048ec846f51004a98c12a89108df3619a4286ee887c92c315413ad521ef82a1a3b26bdfe3db087b115263530000042005737ca34bd08cb0a3167b2a4003004002dd0bae709484835792749da939126600208b6445b6da478841c07668d04),(200,[],39,0x412f9add8e8081d00a58049840e94926149cfcd7f1713b5a40514031224d0d5289b37a329a13108590200e93c41320a00948e1c8f856661f400b21629c9491dc7c42a013622106378cbd7bf690354a59e900cb00c000810062180844101840d0219cf9bfb3723c2a0193a001ab2818a84f4428a124ed3e85753061040604293df593808e0f16b2804834195e08c),(194,[],34,0x3287cc6a48600cd84d20f08044cf68c9963b5233bf6025041100521cc13f29a628a06003472c73100a24420a9c53d72a520c022ae2f222dc495f3fd87b13011e8f01d2f5285aafb44004000000881ab7b9c5800c59fd6d88c952158140023200a2f5c02403ed880c4aa46420561062b42a49c1ab116a148d7f826c8),(176,[],19,0x44c215020949b0fcc11f0f3700801567285de2460185200ed6f4d3bf00c827a7db8b37362ea4c0f88c100a11dc0b8c01511204010c63cbaa18ee57711010803062111bb017),(168,[],26,0x266d97294aa3450042041b1b1ff73ef5d08501035c2916450bee4c045898440991d7c589830796566e3d45a172b14bbf0e82bfeac333bb020810003c22e7412c35d2511b04c18004481a848021e6b5f912d8c84009c80f4de02c84d4e029c),(162,[],21,0xbd475414408d51c9eed386a1e1080000a3cbe0b870a02640bec4a3f83f4e94b7feb82818c3344acb8db2a89ee043a40c829b841042602064401015cd20cfd361f9012031144452070028417a),(152,[],15,0x278060412e6c43054600148b02892c031338588c29ce85369c16670336ba2a3c20013d2a18024c8410961c2a04e1e30006edc3cd012ed),(146,[],12,0x8ef2931287c8aa2880725025f20018b2982965ae77b50d1359a000833d00cd52208940da0d0448881482175),(138,[],9,0x125006773e409e0a8200723f4f1018176d67b0929783412604466d90480924e2),(131,[],4,0x35aee218616a5086b048781528739),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,208] [(168,[],14,0x2e580817d62edcb233044322f329a60060fa80c25ee7e11050a5d606163834020690a5e0ea020ed64d500f6c0020605c569f51),(140,[],8,0xc54da05a2e017e5c24993e46b09b766951000c28cd807d2b11500dafd9),o 76,o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1296,200] [(176,[],13,0xaf44e98892063ca94909268ca1c201e89e8de8a04e790638c097d4408163d3d19e08a208831031c3b0805129127807),(164,[],15,0x51b18a00e0c973e354180406d7984504a0a0a08df154053fc9820c5fe8acdd3908480d49d49921188100ac085377b318014f78c6fb7bd),(148,[],10,0x1768a110dd411001bc275a3971f190fb242117ca83a0013be35e3420460482b114a8f9c92),(134,[],6,0x1011074440f3121409a42f252e2705b605cdb7032854),o 84,o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,176] [(140,[],9,0x1154598364f81c40506c30a14e096877217e3fa006b0231000622fda80868e1f3b),o 88,(76,[],2,0x34b3228ce1a2b3b),o 44,o 28,o 14] ++ (
  kids [4480,4192,2368,1296,168] [(148,[],9,0x6e2062140c00448001461c0f8085535843d5bc00aaa952e7a40e06f3280bc49ad),(134,[],5,0x601d2e82039368ce4085e005342431b819a4),o 88,(84,[],2,0x29a81853628191c),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,152] [(134,[],5,0x73052c0546402017fec18020b4066d9907e8),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,140] [(131,[],4,0x501c6960b4f407c580ff501b60978),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,88] [o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,76] [o 67,o 56])))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : ∀ P ∈ p21.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p21 (by decide +kernel)

def p22 : List Part := kids [4480,4192,2368,1296,76] [o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1296,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1296,28] [o 19,o 11] ++ (
  kids [4480,4192,2368,1184,536] [(518,[],106,0x6e1586292f27af73c1f32c3be346f3f5421ac560039028800669864200a63140067310905b502580336876bcf565c8752a667ced9e14198b818d79d57ad20391bb0f02814100300040a8001062080409438b310219a6c022ca243c6a165609c67c450af032e4b80f4980098c111c2180b00402040484041d1caa18a01143824d463a840ed1f042c62e1e8e05e591f9d1f0d1e910e915c1102024f298b0003392b3d88941d0b58edb4263f948b9565836052a56ade99e775984c13e11dc3016e6c6922347322e5efe607df6f8f77e1c8d0a8d81efb60023ace703042de350cb79e5800140400001008001002010005448288f403c06c18db042c32a245182439c42a244ac640dcad910b6380e172c32490791ae412980642140084010002a20552000218696a240e5f2e3a440003599f19998881d2b4ce9f814aa8d4050e3b78dc0b52dc60cb5cfad837b9c924000c13204a00e4a52a02049196e488922785264044004d688af2e8b85e844215d3e9b356b1378b018106b10ecdd829f37b256fb),(304,[],84,0xb361b9ccad1ff9482d45c945441004031030e91b5828a88022a00c10d0204040944a2529b7d09f16f7acd5a57fef828db2463028984451100501c8a19080c01898608d04a365c084c2e29306c4823210466b473010ac11d24430248025cd9eb13aa280184926a90020369f588b4d1dd38251dc404e3e824d9c582342222754f4d0c3448b77031d889420430e33f18ddb1ec5ba7c551e74514ccf69aa06e91275fa1ac41f1b826aa4a3f13e2f1c1c99ce324713010a1000080020001008064c0c066a1929b2445474eac4cde7e01d1d4903424f6f52fff875641c9e4642044042000604040c0014d110c00aa21c89a2141000a8138121011190d21061dbd45f765ac0c732cda550502c2090054121e2981002e00c10680309401444908808b3c2a75628ed38d7266665213c225081e818c),(292,[0xcab9785643210],64,0x4d25a3229e0e2aff6d1c845e20f2d0000261220191040206e99e0270e7d73d6c07a218ee72dd3ce25480700410321500234b8970cb01e8632a310ea9650988f38026190503cba0012f4044e06c2458aa7db5c55d7774864928c245011d4842b015be8c104b93bb1f234dcafe34ee40c22e246acaa56c923fbe09a83990dc6b8955decae0e5bf0f494a0000200201042015a1c8c308a2888410271b8bac708049a4ceaf1b4df0c14f8818a0002040401003461ec6452eaac4210017f4128a1e04ca45df14171092b3908481e0aa0bc40602283e0e11f40a785720ec956987585eed43415944e803c0),(276,[0xcab9785643210],41,0xeaeef12070c90030a40c9348c400c91fe6015ca41e16937ffde2188a81060ab308b94810388c5b8c652928f881824b69021c1ebedea11a4267c60923144effb872c9c8040a218a717480a9046b797de433893be3f416f2400020440047412440bc600014c88b605de14163501000080843705d0080cb519cd8940ff06724f3830908d10100bb1a104356bc613559f81c55a5c8c9a),(262,[0xcab9785643210,0xcba9658743210,0xcab9567843210],0,0x0),o 22,o 7] ++ (
  kids [4480,4192,2368,1184,304] [(268,[],51,0x7e72d6f21ffa6080a850dca5f08daa80a40b4044946f64a7e3e94e3cae36d8b7005090241085c1d161c05900400a0d1e00300092a2144ee2418523057622a704fa6097975a2c30950930807e690de17157fa9aefeb9860062ed724d6be8956111635b1cf0ac417de4c7d409500148011848001294f20830d48aa0c40800de0cf650b4025a2c124200002020b8102ff49060e8e46006635128103914f101936ff90e8021b0d000ce222280212d16b010001cc69a4129437182e),(208,[0xcab9785642310,0xcba9658742310,0xcab9567842310],0,0x0),(200,[0xcab9567842310,0xcab9785624310,0xcba9658724310],0,0x0),(152,[0xcab9567842310],4,0xc0b35851423a44bda011984244372),(140,[0xcab9567843210],2,0x3cb30a1ee12296b),o 28,o 14] ++ (
  kids [4480,4192,2368,1184,280] [(262,[0xcab9785643210],30,0x4a6d4456800520e0c78b7894da8e2c950886e0900618b0afa60de24d8865b201263123fb421d9c452d18a86fa035f4a7d80d18451bf8c5cb5094bc18dbd6c1f18100a08933316d84604025043587c0002811444f1d80e70d6c099dfca840215010e8201a282aae6a50f76718f),(148,[0xcab9785641320],5,0x145546a44419001d15f1af590102294701f47),(134,[],5,0x18554d70618591f6f013302630904d65123fd),o 84,o 70,o 52,o 38,o 22,o 7] ++ (
  kids [4480,4192,2368,1184,28] [o 19] ++ (
  kids [4480,4192,2368,1168,1064] [(644,[0xcb9a658734210,0xa9cb372685410,0xa9cb372586410,0xa9bc281364750,0xa9bc281364705],150,0x1f129578be771fde43ce36a3e919cde1a0258d8209269229226444030650052de011106eb680271a6183113424c7e1a08a82087db08c402169226d17eb64088401703da8c3b3314f25f6765e500da79351786e0f7605a34ed0b92787869304c10508412230028308014061060004d11848e46a0a064b2420c4e3d1c8c432e133ac111618b1628943611cd19705130000a0976122aa014fa09a43003e86486b090f060280110a28102500310232fb01025c129a820521d1b980410a4880af1d135de6647c6a74a647c361671f03de970c2d2388efc083e22f0ce80565962e00be7010e57f134310a4c9da495ede430ac0a14bc0800c1f04b4c1b14bc0161b955628e0dd1fa0801274d039dcf0819a55b254bc68cf568c18930848271135d6a24a51b1a30cab40c1404c00ee3dd5d0e8dd8ee03694a207a1640f2eec57338ebe00006204c20080040011049000200210010003a8e6544873c97283c4936d93bd53d003d0cffad3615e0202f21235e0053044a4c3c66642868e798614ce0e0540d1c1885092c5b921368e6018018032010c8020a2081104202211482098030701be0211c0db3c33180829577598c23c046c3fc5ec0ce1065d21584c2a00b0800331063cc3ca9c0b7b61669aa8cb95fdfc208b593998b02282842002040f04a4c0b8518589780020120431b1827784c6c309083d1c91804206db10a70ec48802574c3d05bd37f8a2dda462d22a06ac223a992748c4ff07d20d489898384020312d0c),(536,[0xa9cb271586340],118,0x11a602a017e0a777c0e26b7a15d954ac6244921ac0381d8ecb8448c2622948240030840d01810001aa00125449ebb09539181e4f07a18e17fe9de420bde174150aade476b4321a167d81e80009022e014030004400590413201816c98703c0a4074aac2a9bed101020824f040e0208e15a0cc2009acc0001241040404f548e920098358d15f92801269c64c2804512cc9c21c2030c7984f39158d9cbf86d60f1fab06e3254e5324fe820874a3123420a2c8d00ad86d4908e50f09002c1eeb1c60f3660444bbdd241a2d470990e45706b2673e7933f6d6b62658545c926e8142716d9a763d191c0426f7915fbddfedcde79ad0464355873961534fb044013840024040000530106001c82cc431180e665420aae32f2237c0133088c842e1c902f207a0206110215feed990ca422304e2d69003e4f704f84980804a448022884004c0a0000046d1e9945460e604ca91cc443a82343820a16a1b07ed06323821c4aa8cc2cd75fba7fce86e978b7f5be38f4c604703a400800d0b0803e0009014003c208027400981c20190240dab08093c493cbc6f9a84f070e43a1fc5c0e9aaa1036d8c20ed315800f813aa035),(532,[],120,0x4b0cdb34e69feda251f95f868d16aac082e8c60100ccc3903486856549420b14162946f731106dc3686a1a200d3393fe29a0e1aef0a07e631988b3da1b15241f768674b99f1db79e0b88e300428000c111088522889156800400e82425b83806c40890564c214e208554197027284235509d536c29598962612c163ac498c68821102023800d0e06c2a184132101558eafd544205210b2d965bfe55ba89ca9100a8921fbf67b23d8e16189f946944578202c14ff3c04449f129625c75010291f78c145c4662e3e8e1b9299e461573d15c82aad00a3359e80e9778201260b730738a5cbb33cc95402a895731345eb43671698721cad30fdbcd09ff04a57720b0400080000a0000040008042211000334615f2d15a71d73da31924c48d9378b3e7f6475bb91908851f215064b98bd8f6a55a1da7ad8da208154089964040012001400002e6a130640020000f2850cd1e0b33f100484f917ed651b8ac400c68a1c358011608035b82164500eb61484a607c6eba261a9532a3c0630917291040740205382671ae800700a000d40398882520069984115a8d54073239ec12ce90238050a4f7370e890688001ad48379147bbe925117),(518,[],105,0x1cc1ca346d473de496c8b738abd2005b883a1003058de43045a342a9820082636c3400054251041fee93aa5cd12a4ffe09e99db7213a6b592c340c4482e5c6735c7280000023402c080000140022c21fcebaa0476979c8dcc580ac06d86a22002754a0a84dca5533007513388465124308512a618406c066230d00641e30c022cf385c1eff6968232dc662641f26b7e915e7a7155c2c044e69c59581eac4862810c0713993c31f0e3c011f187559a0d01b403152fae7ec24e09c2ba0a6a3a405a3233cffc8911a718cb38726ba540b020edf71f2e23e86fbfbc76139e368df800000100006040000808000000ce0c655a5886826f535b63b1afa969d68e134247d0502026713952f1f4cd2602b6c7989206f93500020a500008008600000c65100562e845720b3584cc8f61c140e0644d485369ba9c0110c40229626bf30e2c9765c4d8c20bc3ba0d52000040008941810a0200114950a3208078324e08281ca5b3592a9a69b2f61b8a1beb4c456cbc1d892ba7936efa7d1aa8879176f),(304,[],83,0x237fd02884e1b64928344892100440064684981bd4683ca870aa160948e083ed200aed7ca898120b58c0889e4fdde228716bce2008300048410a254d08248c017922b21c3814462b055c3520c41bd30201580a081101a020e00752208f2ad4cfc20100130591a4067b586944e465defd9734ec79c97e6457284c67bc90e09899a68226a8f53a74835842454e8054435185b50b01552f32fdbabfd83172b096643ee45ba4523a3d9ff7c770f4641e38c68c040a41101020000a000c5354911578a3cb5c1330c3238058ba263a58159988190ad73535c905f2da6000884805141000100001da24869049209c680ca3008116906b06acc92436258c15bec082a90a9594da09a2c9120841140431a0968a86c8bcd64476298b6f64205462a2a8d7346564ea236674e157810c41502),(292,[0xcba9658734210],74,0x10dab796e2c819e6b9c206c158ba14484a1b491a0620c130c96d3821114b883d236e8772e888defe3e4726cc8b9ff9e0080290020190210986a556032441190038600510d25a4726a1a818041c281560a0002080ec88252027c6e1d18d0a600fc5a89e03b7fd062217a28a008d902c6e41ee86b76d1d164ea188c01507142a141006a6956d5a1c16e18afcc2747c343f279a670833ebf01093460f837af8108040408050000201239e44021f2bea9e20261602b9e05a08ce538c308016394490715160180244884c04000019c8e02e5dcc1026e0f10878021208208e60d83581dcc23eb759ee0cec0802050421c1010540dc1c1022840c37200d33c5b0c71d13250341db90140a4f08196cc44),(280,[0xcba9658734210],48,0x432080b75227198f60063024046007a1cc1143a9c9f156dfc75b482a77a708008007032081577fa0589272a141888c8109011240c20456f40525380388ee27078649aa28db0c44cf9c0e97f771ac24e704199f53172c1b357f22be11431e6a8a7851d6e631de208084100000d63d50cca2d89f0861a0650b13735b2fcc5c0020429102083a5b0826acd5fb0a814cc872f6fa563a7db90427044a8020110880210209b00136d8f04ddd16f3b510c3),(276,[0xcba9658734210],36,0x2512236c10929d5a29628602456d73e416ecd81b1ea62000150002e0d6a27e928e806830d9010e42c02fe90850955c24e75216a86f85d9b79882ace142727628fbf0be2f0289007173422c1cc0480000017207d08185b2c24dccba65070ce330ca910c4480506d38c3006a53df43c00df90742300229030065d3246e41e7a6b117bb1),(268,[0xcba9658734210],25,0xba494aa0c07a2b81c06d4dd29daee65801808089380d6d1bc457080a444830cd434253ba779356a03b15681ff50b042b13ee3614fe400000965b2f86bb78d48fec24005024c38428bd0be05d9c0100400b2b444033093d38e70bb)]))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : ∀ P ∈ p22.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p22 (by decide +kernel)

def p23 : List Part := kids [4480,4192,2368,1168,1064] [(262,[0xcba9658734210],12,0xdee81c0e34d3dcd0927243285402271c087df077f8ad5b021210023901150145c023d819cc188002c7caa5a),(164,[0xcba9658734210],0,0x0),(140,[0xcba9658734210],0,0x0),(134,[0xcba9658734210],0,0x0),o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,1168,1036] [(642,[0xcb9a876523140,0xcb9a876521340,0xcb9a876521043],130,0x34c81de812ad2dd4148042385a25f951003cc70a0002df00bc9ce9688100006875a046140a9d002390d040258c3d02e000b9203c8fb1126212e247b948b5a25471831fbfb64253fe15df7fde9ceea870b4d100001000040002824d4454408a6304cb8db1a963c02e2f054c8ca2088940300c4c8c5ca7c1a5fe91ca0bb0992110099350e14a308e28c1d0d18c82c88114c2080ac184234c110989800cd5490a908208350c0752e4dacb6475482d6e511f100838880279a22936963f18fd13c517308235686bd1ce48085502f511ab4c7031e3260582916429005c3e4071130400e742c6c67ae1398a0fe46bca09ba4310c525027078c1256f66fac27355f46d3a46ea7252f41045215b7ed88f1d5b9b15ac57d1e9808000112208410a000000041028140001c0b8e82638a61957c0825afa20d282598624788c0b00e0089376a026c0083970ad6ab6a9600429c1db0b9a0f020a2ca192044000083100210884000231141024015cc713f54031e209040f6a60ba8b805498b0a533180ff96c1522264444aaa4b87609f3e207367878f7743aef309a74649800b0049b0e706404a149c30ccac12029a9c1de192042e24e530c06188c01a2b4d67c9bc4d23c1161216a9250d9306a3a4ac4540d03f09f0cf497c0c8c413a6495),(560,[],123,0x25eb6dc2e8cb0f772db2bcfe5edc1e50284468218c09204142e05201098e080083725bc0705956412150969e00388e1246d01f5103d7aa01ed4c3fdd82b0ce887da41a5536dddb31838c76e6a310008481701100020c0000800340045dd8ab4100cc52f92e68c4a84785b8420c84c11000318f76c441f0fdd01dc20691402187830436a1324358120a4fd821d0eb01009c400980b3103d82260031add37c2c6ee3fba6476e74f9209b10b20e6db1672f9550104c5cc38a8431ea821bf54154549592a9361d82888b122cd840407175234628dd347b2700b1cc812913e9e7c3e4947ad2af212d74458e1fbfca0ce9b86c14a9c1cde69723b64665fd68561f882872532f83d330080600400401000000000081014020d4450750cb501f28613529e6de0141f59fc3fa464d328e077c1211892a100f03d4fddbc5291d26bac3763f2d5d088200a4002140140482021900840302c8a30a215896ac152f1238d9850f09a00235021002408f8871149aed00c3903814765751c089065bb2baf893473a9802402150202082049200009b005502c8a27b9541aa4d33401194c80b711a03d4d86e4e345155fe4a0e31c80ea5cb8f10e4759483ac650614f25668f26a),(552,[0xa9cb352467810,0xa9bc231748650,0xa9bc231748605],121,0x1caaf1c2da4d341b6e6447c081de99f1378c00e82cea1a2105012103082c46000966888002902c55556f6012a1000ac1c800b0e0da91506192b716640ef1d75f21d862fc7393b848a83ec140001940000220000800480020400088cc604c48542550c1b0da7a85c3e6b13be9201a1b27af19254497006bad091cc70cc002054904056004810943212110788e00714a5d7c02c4a23046432518c743cffad3a63d51fce513bbd382020304110c28cbd851145b5079e94a44b53c8d7c8b99d6dc12d254e3893e1c23312a38f0ea144b689f5c09b0c108f4ca5f4c1647b2bc7a38e15a546f867b8f53dec368d65b06253ae86254c9c65fc0b16068fd2332c396ad9e1020000000000100400004090001181005637231a66c440054506a2cb55015ce470f40a5b92c8a7712e52b99884237e097b48a8585f5338f5895949c78ab00092420094809041a30091040184e129129e4a1516034200769219072803924227760a8400a8073452ac7a1805a352555b5d689bd1da59e87f055cae88880296e4005432402138001002421bb3a8a4850f112002044267e36ace4a7ca5ca8bb5361041615444f66311c24c3a1d2803053cc7f95c1ad91b64b),(546,[0xa9cb271386540,0xa9cb271385640,0xcb9a658731042],111,0x7b8394f95d8f90779760566d557080e368070601c064889d69e3d60c121925c171dc22144c80003811a657f46872a7ea0188d3229621fa8d238b96927ae4bf4b62b1ce57b3710e008022202020c4438400000c15c1be6299a106b4633864fc5bc419804d98501c187828402e54c54bb63014e8827b515ca4881022c8c8939c4622a3085900224d9632044c8c483b5dc8161be4933f09f74da99a06099094250010a0d42e99082c7259425370863dc86c753104ebed9a837b152f5a741b48369c5bf9646011ac650d193b88bc0846392aacf9dc0935c2199e5a4745b48a0de7cf90bc49cad9948bbfc78f15252800004500036044000000000000a3ba055131d8044019a510668c064a2e5821b3a0002acad9c33c7198b5bcedc670a02d0e06ebe85ae372031902c85e410810000000806019e841602e4244ec4f11f42cf621434219001c006ac39f65f42de2234402fb0032beed30c14664b16418000c2800305020b4042112d02869b20408e68c55b801239c520aa126154fd0406b032114eb3c0abc089ac9f0aecc00ed630ea315eabf1a0),(536,[0xa9cb352168740],113,0x193327bba746d8c41d1c7a54dd9b68005900b0c480410526a402f05dc8e7425ea2900e59592820c4038102dab13a10d75aac13741e55eb1e08d0872989dcab365f18e70f7abbb43002044000880309c0001581e421a0e4c9085321663815d520130044127e48c7fac944008232820f8422142a8042042404060231020064012588a75c4140adbcfe4420e1014f0ab0fed93132b41d4b5f8fcfd650cb01ada6892732911c39fc05781278699ca1f4eec027032bd38be11204d4111558be99fc6cc182dcafcb95892c39e5875578cf2130f20c419d9dd7a7f621b77e8f13ab94205b1d9655910a9c1b54471df8d85475ec100810401402000402000080800821e8811144dc2b494aaa958631a1ea80236030dd30249912321cdad0c044cc77fd2808930437bb49a45ceb2a81f0a80000002608a000c0804868130181a489d3e868887894080340050184d2f17f726c4184c0950437ebbc3082f8197dd52751317b54015040c0424156200286102101200302821a1ec310e51000568850673e2087e14d3c95ed21f4827e324977f056e49a44f0010f89a2239d1801),(530,[],108,0x86390d00a641a65dfa52f43b98a548a123e18514800055c14420b188546d41a52022ce72a08118a0cc1aca8e6655d013de8799c0cf5c67a178950a6a6f314b45dfd217601824d4488a00c0020000842204a07590bb0413319405c107800594c0ca0a9555e41719261f51805847a6c00f6716321124a0008a84828183c8088088d6c9848ff144076801c87e142239413086cb3ba37b5d1811e4515a4d790a5f8c6c67c237e0c470fc3a2208c334691a751a630cb2cc88a68d25cc79a88810227ae4341122cf170c7f155287389e517d9d66014e1bbb3302c5014d28c09783fc5cd7b5859ee15009000608000e001000800000203169b794041a1faa2154a6929c3be03ce82653e1062b7a72e2b8526362d49b2ab11bd25b81c854f130a10688830191006084d0ca0004054101364d228110c780a35ed09c02787514ec264008132801c0b1553d8ae3a440b4a367be22fb68302a0860080c2003468024202136800771a33a34ef8805a12d4ce0088209efcb987200205ceaaa0cf948df60911d1c99f4aa3104af58e),(522,[0xa9bc231048675],111,0x219669f0db27c8200410daede5278308084a51b8d8606005334880a0a9c6cc41080c0e110ac50862681e7e9f2065a8ef6acd6fe00e3045d3c898d6b43c1cf45aea2c43499cc50000010400000046420002008815bf6030631cfdf4004ac4227a0c8b360ce1603f291406419001541a6800461b986274042a554502402c03bf6048cd220111a814400b010368882ce20fd447351fc9d7056a8e287892e888324c6706089f7895f5abcd5203a22fef061c54c8ac40c3a2182f8ccdb68dc201c442a340588dccd8f28c8e2c292458dd5306f148b1ce30edac7716876769908a8c381ddce4513094d84b0cbeb5ff1000c108000800000500000002a01c2c14a369ae137cc405ba69fa0d8b306214da8e32d62178152f217751a8f4b568ad8dcfc37810a928c0004e400a0442008802026108c81d0b236060906050cfa83a3c0a211798427bd36667019632827a1c8060d6b456e21708e4f7395008c79941000001608001484004200800023c9976043a2b342d3fe7a72ab5935201d752d358874f2fd573227cf14e20267e69bdd491309726889a3),(515,[],102,0xca8858d5145ea2d7aed9955ea6168428a0502bc3a37a4f0c1684858955440000804006404b24d4f122f336b835abc281818c6be5f89994db510323c0d487f7f500880220901140118004001002d81e24683e820391b2ca0d2da3052108c04a628241622dc00044e450000d2e91909110801204e82a99b00a052884a3319b83d0b5ea4eedc747cfa4651d3c2f3564b995f17e0b3a9f2f9e4c2e466d01b0272f97011363210b60af4ff685815200fc8e24285e21f8c869f9830c1278e1712b9bc05d474652433b8019f29064bbb657d17a4e42e377da70fdce604100000000001040000000001069e5b42ec5282e66a614b02bd30675e312dcdc311feff3c4142316a40421fc91e2d2ec347421010a80008a1280480110058431f9402301c205f20a7a38816d696f5199f54055724ba6baa5a48ec01c6ec06bd9303121b25032108c60a20010c09810000054a63008491194a0e4822a34528cdac28ccdd52a01004ea6ae122d3948c10636b6f63ee3c7000ac),(304,[],63,0x59354ebbc43754cd803490409c2095242302481a030450146f94ca20e19fd4ca5b4206ca4c93f9e64a02432c8c0400806aea480022c4d2a281102048420c4160240528080381340831e003ef10e0854d9a419200e707edde1917c340d398864b0096a799b840432a9c92b068af84bd4b5b433d9979065ced79f06935e5ff83ef0bf86958c62f000000100120800030b6025d959c55afed9833b52a50fc4c6ab393289031a0341000085016000007d5000b46d38203012840920a07be1aa4a1214fa15a16ea2a4410800a49a734a901066e8300a0809030f2a42a88409613cd73070d313a8),(296,[],70,0xd16043766f3b79889103250a05160205b24b234b45492252c812ede2ecdb376fc51620ae99c5f01f4d9c87fb0120a35a00045808401378229665e00c0a062421881b58aa0531f1200001570a1000200051d9708097280468668aea6a55bef3a503026b4b004850bfe25ee8c15d1ed0120be04d88b182ae6c304040b39a1804dbe1c1612b12079847b282fb499f8b19d8171866a7300004001400000d22356c627229a62e8b540b1216443e0b562095966e9c5ab861f4b10558124082306089a0081d042df4107041638a4c11c00811232505cdc61720a60cc94fce08b4ca004818808701cd24840416045c20cdd892791d4e35d29808df8b0d4866458f9),(290,[],63,0x30f3c53dfe5912fc1c02d540f006ab2a0702106a024289a8ae16decb1e105619acd192b6a5cc0d48000080800080410dd944a0e3668910069bedd0f6cc86d1906044e0453040080301523c4418438e450bee409c851e21cb181084c00c02945a6f8dbe77561c59d2ba48aa4a92549a024679043054ec3f4aeec539cac9b6b3cfdea26628291e51088000108019010922014dc8fe4dd283d0e20b95711b5d369adba1087922d000004a03b145200c8c6461c80174b8cc3c48012008234892de017b9b8ec49e1e0109b1048008ad0024a894146686a0a8a32688eff00428a2a822f920e7472),(280,[],58,0x318a301da7ce989784255444b8c49204140aa40146db9330a07daa48ed3446f2992921329d020055190a06008706ca892d30602b136a0024560012814029b11483d14405b412a20b00be8ff97d85f52788c9cd7555694bd86808a0ba21198e97962e61d462949de290f4ea3c537cd79aeb0a28557f816bcfc31a9f20000008e000100f5e0c6c0681bbd8855c0f6120beae36b5b69c0bea264804894011300820fecd8c62a1cd6264a10924e8503579787d1bce71a99010ca410401015142402d147019a19598878ad7aa4910988c760382950),(274,[],53,0x1da5419458f9918b052554134a0385405015440a7f60e4c9045221de365b8a48cfe4c0003151a03010bbac21408a028de9232992b30d16908025828093000914d32b4e77d84a40f4eff6866b4078e720e0c54c42868c4853440e00c122ba3129e7006ddc219f8bb0f53c363c85428033a50000022280081768c2e24203835c375615544dd12c6431a239a9403028118d2c24a42a2541800018b3901104047040d649d303eecc460080212029a4ccdb8e004230952c164ce18d113295389c0023b),(266,[],52,0x5fcf536e3b0b00b236400c0561940401701909aaca8ded7c6c848b0d773c09a1fc2083848c40a8098403003a651317643301840404c71462ac020e200890d11601c887dd6b25a6272c57a1c5039caaa940a1c8151c47294d73d8c98b29ca335dc604f2bbe4fdbc7bd9403a37dc42e003004090b9045e0b29d0840726c4abaa49045aa240faa2b00490000408010024d85f017a6594a0379b84b2c1dacceb6e23a8f597748140022041009608fcc8086ebcb014ea1af4943607cb51699),(259,[],42,0x34801b26a31c288252d0c0718a0b404dc53a4a48233b1ddf858c101089a400d1638180034856a125a2a026b48133084050d02220cd6b85b4d4ed6012cbc55042e3512ef80110528701cf64974745894b02e62d925324ea613fa401000006128eb679622a2f0c7edc8a4690f244e580144848008062c1886656a82b40737497108b2354288100029101d696574336056ab5d6a58323c7e6882)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23 : ∀ P ∈ p23.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p23 (by decide +kernel)

def p24 : List Part := kids [4480,4192,2368,1168,1036] [(200,[],23,0x76746f02484970660f6d803ad825f7040480b3e68288a006920200c281f8fdaa20a18be622c3362833e9f95aead5348dc5008020ec8519d1171493382801020374b8d932e37d71b544081116abdff067d58e951),(194,[],20,0x7e561083c0f7c047cfc91426a28010c6cc5c2ec4ec05802a03e849b031fc3e80e95632a8282b972988fc8c000000e373e154237dc0901af4b04b034083935233691c012c3c6afcc14),(168,[],14,0x197129c350d26bd0da0424a8239c91a3b1308e38578a2505821d8f9265d6008359df044e9f4a6812030812708d10088602396f),(162,[],11,0xa60109127ad50001ad5313900963112a130dc4771fbaac053a11c10826013240709846351285141),(138,[],9,0x1c423620c7cd216c40800c493930c7031c3449500484983c8435cce290079afe5d),(131,[],5,0x150fafa0ea44d3003e706a02ddb3272b0c206),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,648] [(304,[],80,0x8754f6cd5094f65e798e007246007b005b86360c598039d90442006009c0654d1d5038fdc4f47a4d386759e5fc0d4c5f5485a2210c2020e200908803094c70cc9b04c54445184082721603003d6202200031151193880a34c072754e2aec4412c5c31401da85c0494e1c916200ba43aac18a0b27368333488f713a109558888ee4947c53fee0d46b84150447af0f8e837abec6bcaa9c99765ec0b11efb2eb28c011f72e6bd7a2dce204b420042404000044461402cd510011545c3919eb59830b1903e3432a386b420019c0c84ac013a0094042422010800734a014852120924709908216007c983402060eb8c845e02ab16c37a19e619fafae94902d0054a441003248200b00452b400862c930039f114051794f059304af2a286d8d9a0077485b1),(292,[],75,0x7a1471f1ac0649a17b7b80a20e821a768808448c890022ac800018f40c539e924c695f477f5c4d97b7336cd83e54850804024308838020a8de025a04124107732882502922931c81d6544004612a0b200c1420021442902211b23819d2b448a4fe0d86c837ad1d028608c93010439181e9907bc431ad432126e2b14514a888d16041d3427ed0ce3ef2074b8550a5480f97b713131e7fda1102973c90465342711010002010002010008c6953f815b1a8a4e44a86a40d262c4414acbf60940d2cb5aae7d07500004102c2010600000b0b309026b6c223e3c4dc700ac016a881810667cded49da06b0ab0c41209a3832000002ff8853280039a6b2352006d1a4065414ab3b7df157ce03f778cf4a04019b),(280,[],64,0xf83b55183f8f92ae54345104532040322b42a48a288eb28cabc814abbcacb13b7e12c131ad3ed16d939014a4220923a8206eeb088074905740646b10c4441040221644db481a1a094429bb2007c00476c162d8858c84df760962140c87624444fed4028ff397a10987035f913041ed52b828a1150c10b140a6396298681982bdfe3626142b5a93f4900801280120608129d1e69512c48f3240c19a13bc801b624f601a0736d41054002a028190004020f2c0e078415d321f7001414441902353d483d3684a65cbd90240f15264091012c8a2040090b6408482eb5034e29e31a6a1a187a20c0485c5),(276,[],61,0xa216ff5427fb0ab0d08e421cc02895c910816b19dcb243ac6e6c67d405bffd9dd42bd82f41ef2400000e0008000813302602e22faf9093629c3e0cff6586120f200090154304670272097300ef02cef8b1ec43e04dd2c8a0e2061009f4089e78e90a7accd11609e1a1733a2039c89ba0a58f8722ede5a61d1882d6a1d12c388b96a00000a0090822023d29324695b6a4842ae6c719b8425b35892611a14382d20c200a080900061498cb8ea49499c5348308000900823af43375bb91b0fb38d808135446bd4221359500484210079dc1b523c97ea1241b881571b08bbe),(262,[],50,0x6fe3606021e2284829d8e005002c808940f8f2e6c982f2c125b86773f8e40410000021005cd0434e8735033071779d0f6000c808810d30874c711f2413acc79f05861384600d894b443fd2971339d871a8dd36200a1b1d58c90a04f8700f3ed9fc283e9c9584002c42c800051c000080c4f4303f2f11150aa02741d00a9a82048ba0014000840000310f00d6e6aef160a9c1ba062fab3d02d4fa35141404d0211848b29883c58981ebf1d3d087a9078c240fb28b),(196,[],17,0x4fe082350ee47a85b5eca00ac65a8e644ab28804281a0c62a7586c3014aa2a36b058e00f000136a744c122ba102c0141ad80c0486250d24780625e1b459),(164,[],17,0x1104704385c235ef557c100806f99c04c054c30112509749b50c8195a014e98dcdaf26ef3080040c8f585be71d0021636607c400db140c85590440687ea0),(134,[],16,0x42fc089ae700d9a42edd00506604482a10a32e18974a840f79c0b37f9b12ca2a0a2e010568cac840fe900080572d45124d52342080939378ad0c),(88,[],3,0x71303818360fe0292931ea),(84,[],3,0xf6009a762d810190e18),o 70,o 56,o 52,o 38,o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,1168,560] [(296,[],86,0x185356ffe67965f5631eec1f42080022a3624952808000419a9a4530369aa539c916df1b966a32723c57eda526b4181a9580fd26e66822048808209025102020914228485001292a2b34249847a00750e29d841c448637a032060c051623142042207b33a40c42a362aa5214d2168ee29840444659149230b46de079b388747040239db05e24c31cb5b76cf25cd823a54c060621ba8e15bc679392bfa8aee676d506175ca6f38ae5f6168ed41a8627feb58d1b83e9a1b10a0600010000000084140144005988d7066accc180f5169e822a95d396860689d96848911e0afdf4848253b52501209012c004100a21082223550cb0c92bbe8464058548828a828c1a94000941a0907785bf757f36304104a417010184a21820f072e02723b21929750a781e1b0144c21cd08306cbb365ba2e4497a102a64c0440),(280,[0xcb9a658743210],52,0xc202ca89c6d488050000a221612ea539b41d69eae8449b3705d989aa0847ae12d0900502b98009f68184c0219d430228140629e4500c82188db410d920887500243b3732047197020320482469f2dc1fc1442d05490451f9713322bdc077f55991f8ed4d1949284ece9aacbd8fda40d20080000000621273f9bd61dd041f799fe0fc82493218caa2604041040000949b7b6b03aa22ac32a048c61c094e11f98698e6740b60a2084c10244031502a3c2d56e082d0e8008e8961c519005),(268,[0xcb9a658743210],23,0x6a286a1584e4141610f3eb8d7b81cc241a8596c0862c1031807e8cfd038a18151e40f1d0b43f8aefa9dbda109206157c0030024115c1682772c05a4db02990152c122b0119ff932b5222a10aa83e01cd0fee2f2),(168,[0xcb9a658743210],0,0x0),(140,[0xcb9a658743210],2,0x3126b36fb364a04),o 28,o 14] ++ (
  kids [4480,4192,2368,1168,552] [(304,[],86,0x189d1a513666203f3b06df1066b80cabc90528b04401b841144d40d02b5034c4dccdc33ac6be6f1bb02cb7a2d29695258faaffecca0270a0208409e0e1b0390000217f7505984c081f0bce98c49d079c20f144304e4806a0902008100087770506c1651f4f9a84890001434445d55c60c853294dee3489496cab59d30e1022a98f22a9567a0359af917015d9771185137206462a48069c85b798c1e66f31aa710013e2abe90c259a6fe76943e92bde56d43ef89e4f306e200082000008102200001273a450e09b1f8b646b25b945b21241d2208998510874424519d35d808161e9c2284090000202018bab020016f1258f0465e1c00026a80114ad661a1200000683c0a524768b9650634777e1421004ad02800620c1426ac0a1ad4b90844200a0664c28725cb27a4372055f10c13b06dd240876342500d5),(292,[0xcb9a658734210],80,0x31c73eb3d8cb5f2cbdfb56e8249222310db6caa00815c84c588c004911042a1c2be2197a3c36d2a0cce79590a5f27d760bce0ab601230002000601055108d4c0d16c75a0983ac409de4487749b0140401c0041d1a08090802190a2f536241b5e2226146aff57277581f2ae849d770342812a00287059a70217b83402a75117aa226d0429a459cec8412489d5106c8a0cca0ceaf18019dd7ecdc8ccfdb34ef72a2c634e8bbab97040e911000014420100000020023cae001542d10b9dde059f3fc084d4027c89049865a1c11cd00016cf07dd0028041410e0400000006bd03b61e8000f838c829bc67b63011010b9e763d391935e0b967d18138b082c10222090295c4320a400c0d14c6dc680209a45cd388e96e3ac5f8585ff93a33d0b5ed723acfb),(280,[0xcb9a658734210],51,0x7dd004944493a201876a1db0a315040090006988ca34feaa5db69023bd3d6ce81042084484201cf198d7687af698510e44a458c32828580220359220242501f83fcb326be93dcc6b92a433957c208af67886e5e919314ccfa814726ec160a36aa2f9d22034471f7a51d83ca2700000500a0009108d14f0073458c9f49702239a5bb290887d70014800009445071054e42c7702004a91f5aac980956f4f9004808a0886200188a61a6709b14c5f32280607959f38189b922508),(276,[0xcb9a658734210],45,0xc01fcff551f58030134020d32c6f059c001d8fdeca3994ae1945d7c744904b6540450805208429c80005048727b84400c01c621082d1751026bb4a30a27d160821384106409e763922f3309336a22a7528ab519363acc1757087fe4e0f83a65040c860000030c938221acb4c08c730c7c6664e2cc7d4081402020006820fc663e7548a8520428be0afae06567a22110882552caa60220d13d166b0dd8100e3c91d6a71),(268,[0xcb9a658734210],27,0x2b55ef2ad80940a0c200a2245428a1fe8b82248003b1295086205d005480954120c4ab72b90436d32703f98bd3003ce356490535083ae50d0250840000c40c7829c4245e2d7f872100200b59bbb2518b67c4796140100221959713369260b418f145),(262,[0xcb9a658734210],15,0x6bda50a048975a9b6300010c6180282e9282d5aff7203c9d255b7ce2bebde8e0000a215c44605220c19e0a3080528401a59889a67ea3),(164,[0xcb9a658734210],0,0x0),(140,[0xcb9a658734210],0,0x0),(134,[0xcb9a658734210],0,0x0),o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,1168,536] [(518,[],102,0xeb567ecf35eaaf8b1ea748bb10214826015008059890822340d4720b2360a90029858cc400d05b414d2c8b4280aa8a38026e2d6740262b4a35a0c6f3828b8ff0c80500406000085400620400244cebd2ce36620e25e2000519e2638c83812c5d301d59558f282144ea80afd491081e84c080a400e454cc402108180588d9b84dafc2ef0cb57d909152defc094321802090e128b84438022155f25d6a2e01a6319be2456a1dcae449348709cc1c22e44550c06ebae20dd6a2344188935f05132104e51da498f896cee9a83e0b88157353b6287d651eaf1852d000801008220c0a80000840027ba8638d57000c91a394d0c6e415d2c6a3050a3b11e35e2974cb4392a26154787d53c0b46ce74402c0dc22150324912e20900a8564280722a001299044190845bfd2901408ad09904418c0874373c6a8260c5a9796e772fbaf50da0201e261a1cd989d401153000544805230184000024f929132455801b72efb361459bdb5d781f1388f25818334de9380a1a),(304,[],85,0xbc85860e321a9bf0c5c3a40a52c5fc0019845c88800029219001fc224810b1f142980aa4c645e830867552e404f12fb85cfc7986ca2904000202000008404888954e1186cf5aec99048b24383a567368180d6a65d59f1020a4008c0240445a0107283a190a1d48ad5005777a49a092918da05783408329a1a2c885a15c0946cd6ab2ea5b6074fc34be0bcd97553009e8d622b70e416eaa797931deb8fb8dfb9bca17d1e60d500489c155342495be6938fc3858a990000000450600000406915a68d105954f03c4cc0a05ed993ba490051d8c3408947eeae77143665a24d059002308840690030008600d14a1920781496745a07823e015900849233c3c642d1a66734b898d453f0a3cb224504a8cc02110a968004e850423011cd75030b724d65228a446548c9d060d3a2b5410e0d477963ca6a3)]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24 : ∀ P ∈ p24.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p24 (by decide +kernel)

def p25 : List Part := kids [4480,4192,2368,1168,536] [(296,[],77,0x1991ff60ee82ef4927d45646841b44201324128800804b248c06061d22843d6e9dec15a151a4148437d5bee3c3801513a035c40800080852924c5840cf8ede3838484811d20ec493e868e10840a08d0ca88d062dd9276a0b01880b1380813044074941de25b508250574046fd092188303400a38fedb892a36c3296acc2e65029b359055ac2c90dd87d87ba967e82d04e3a0dbd85c8ab532bae8dace7f653a85f3d3ce96000000081806200000066a3adf9415468b6e6ae605feb4919a070882fcd5baae274b003950bc76160200004004414440094ea8c73db14d2411a43a605d528c64cf8c6528699a3b67e0cbc466c1a101080184811090450236520d5140e01030430f05501bf0645dae99423185f3c022c18a8f248),(292,[],67,0x38b7823d33ce89183081a26c16b80f8023e40a804428320cd8028a8a0fe272f4e6f3bd03396d36d40b2f200000300000034201d196f1a9c646171a2101810d2fdb2040220742c108015c511a3404800e2590144063d411eb6a877cf9e0b00b510547744a7a38ca45cd8b3d2038fdffd32f0600670a91df8bc98df0e0d3e41311964a0780f52d7a009bc123a84389b00014008c28440000d65c70ac68801092ccd80f1d0f1e065c786dc15b30a08d8aa3481c4100300901c0a4c003c7c02a03c4ea1882fabe0e83386110a02b867a88a4ea320399000200204643960449c3b7b97506175c8b735b61390097341c8d6679c255e3),(276,[],71,0x790355494eb3d4d08a4281aa94705102814310b8a8971b0cb8850382dc6265199d51e75bcdd24bed3d7126948014082102500402019e8202a03905b22004670a543aa60b2b75610e90a11a065e014000a09a38c2a103b95c3a06cc40ec3d6c14fe1d0202a4a02321cc223014c8874c0b84bf00f1d588545b8bde4e8c0975fca3ca0cd189603f4bbd01703531448fb7cbb0d38154df9fcd0600020200800800497262811b58b6eb2e66426d0387c8fc572c8b0906caec8aab23e82002740044884000001142031822a02ff379e1102db24510c295f5b32d26d3a83262fc5d2003088293518a10039af96290805022c05a4850caf8bbf44501e53a0d5326e870ef8c6),(268,[],54,0x189cb945e72e820e63940f00085b44110a83755c82430d31f5ed7c30254a2539b7e9018a900080290d718089005359858414c4f10c2d0000c82502485145bc5e082056292f1d85c7bc30be511ce00ac944c54d8ad2af4b118049f4f5116b985b5aa02dd53fbb395115302e0f5d3c641e1d903a00020001002021d685ba3920021fbe581084c578b12d7cb32f6152822020889018012138011d8c0840044566240227c1d4697d5a228448a2885000040a8d50c8baa86f4e4b3f545928bbcfd71b2ad21cc8),(262,[],49,0x1154ece6d833032c80a08c0a6228a32ea0c0077b4eda3769a0d6edf46506da84805530410024a350258e49c2568a232c9e4090c43d80490d81110003c1405cfb8715175504e6c82b3533374e08c0102000cc7f19d4c1373dc552a35c13b86ff68cb512882756cedb5040080001208bc853cf0a49084054f4b01115105231f89b88101801a8000253a3090180e28b78b401ff3351954a299826600238031026801ce15440c824324b6d28877ff85af8c38624),(200,[],25,0xcf76ed13011e366c507fb7da2c021f00280023496ec2d546206205310868236fe04bdc86450b2a4512def484faeb08387e1a16295804100008411552da8ff74d75c000013765b705418c0384b96b1a28d9e0821227136818a6a31),(196,[],25,0xa3f7ad0044a9309821410a30ccfd8740a80027805a4cd03131895194021135382dbf7c8428014120fcdd084208a2b3def150cd3465000000aeec39a99c7ad0ae2940060014746045ce0373bac7400184403215c2dbd66994ce2e9),(168,[],16,0x1b5851eca602831eed8c0006328878414164809b01e88da57013a7d45588d0ff92f6800051e81f646e310c00631dc086c7bb1491aa64f708a142),(164,[],14,0x160d11dc180b59159c1363a06a09d00290d6ae284055a951b10a8971d4c6340022cc2b024e0821c07214e93dba201516d20043),(140,[],10,0x2ef2001c5b3b2004943c8d4888fd5c6014308ca421000257a138300f8cc01710a2d1a54e8),(134,[],6,0x132b5cd50dc1005e9ccf200e5002600c6441977802e4),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,524] [(515,[],98,0x3ac87f989d89c1f0276f57dd9a41049043221a114803c904412a885bcd20783b206e0d144c0bb45a4bd04dec2b6c6e2bb6e4c9926226117839276ee20b29048b30008208081b0d408011840d03bbcf3d55b030acd5786626046d42c23f1445214162ee215021d01238289a806bc20436236601a06160010f040f70b7cd307e3f6556d091e60e9d0ce22fdd039376be15c4d8ca28d15d20640a326acac208430828cd37a59bab3055a9ec76651252c40995086b650d3f6ce2b9072c0de6e4b141063f040347b4652f8e36a25603b46da8000000100204000000000000033e9a12637c7c2b5cefd97695468aee569795a0dda8e13c19b9a6a41c22a60757d2baa1a1044021008188a4000081005020ad130ad40114a92386a94279a224efb3c14536a7a74c021b770c3b61a2e736719235aa1f2046b10803d6010a008a0921904e51981c00403902c46505805d10638dc1d26d69c25c4a241e58d40f72a4262247dcbd38),(304,[],69,0xe7ebd52c3828521e9068e110480a093b237cb0206d15aa1620e54c0a53c7bd7e98362b1ecdbcc1292e462a02400100400000080dc0cc310d9ee0a836396780030130684d002cd997ea406a00d832092100880823a80279ff335c597fe47db4c78ed45e5f51e20e148110654b71b29a9c8abf18104c3b6d0b34613aa25c81589a0725ec0392f67c8992d5dd3f41dd2fcd8607a040014080040002053d17f42204962f4c046732259438290868292045700582c163014001900020488782004a3040f8f52303c8c6e60a1063ad121469a613b1f2457a26c5bc0004521818114846075b084b2b01101c4c36cb0806dd41aed64688a18142523e230c),(296,[],72,0x7fbd32a1066de44f4d071c4c68d104a334812801b0100e2154cb7e7652c62c709bcd01284eab31c6f1ebdd2a54004030460200800012ce3f0821d0e82be84d580049b0495236ec441830004300cf0006b0238374986d10c7b94c4901b8fc0d4e873c8c0f9a5990bc05060b62c06ef04d91b359ae8358908e2c4c04bd01857d0c17160a29624b176423385752eb49a5e886318d82954aa4f2e410200400000001000183dc089c6c2454904aa5de38c8902130330cc29189b5c8f010f9a422260008c1882e6011d90138451050c0180a505119e22415d01cccafd0f950be58dbc2d22019120050834d0e6e0dc0e403834490500060947169f67902a8fe41e9e302a7f4f42281),(290,[],65,0x8b027a3831efbd80a724500300860a70084c86364728d287828d822bddde28464d98902573b1f88d4008c400401000008ae89d9e83462c13836dc0e0e78152a8585040805409ae0094049424c54028d481063a09d4ba5f2eb0e90207c2468800cf8a4cfd0a07ac21e6ad51bb41604096809401631c98e37609fa61c6829639681c5c1b48f14cd58d197502020280400000114ee0469408e20af76c7f7645e0befa911ca7be219027d2d1940010004041c0180553d04380140a117853934763a58be94bc73847fa0a0cbbe6918a10894018a686b718d40104328c34220ac9e0b92d904443328427775431f8a),(280,[],62,0x11bf2d2ea9f1b48024c30332f823682b6c80e21413505807bf59b432e4cbf644753966ee24f825408118002104204090eb9e76796c021a4760119c2c2c2981c3480a44a0150cb8401c96a4578bc1ae0650add700039d9916875c85a5281429e89c0e84b64b2b2694053460acd4a0de5e3472de91ab71b64515761c5eca4611d953affd0b000010a00101000172a61168a82a8140063cc4ebed6b78ad39b1442b929d3e12c64b0321040801b0821260108b5cfc82020fcd69a832866a98ce842e55ec804606aa44010804d864640045930c41e863448a980b771942163cf62b8f6b),(274,[],56,0x7e80b7a5a058521d0a918a70300940810c31874230f621f5ef26aaaae4d2c394be62b228a0410262f9011115080c18029ed21194cd8c04e0866cd00850a481199121310612529f9ae2ac458237b110097685092a5809d40bb584c2414142a0387dc46e488cab38f8b87db5a515081b141ffe246d2c04aa00000000a00082d1ae9c7b0515586510fd020b8760e6d53cdf5cfe310080800081808d9f5e3751284902f846209932117015951c1af2303011112808407040a6021002180ab008422a1ca83482a21fd04741c2cf),(266,[],56,0x96dbad950a83fbca1c000209090d00c075b4f4d0a0c22e1bfa6976a8cb6586ca548437210a0080181200d684425047c0901861086d83e1e50072662d80acb054088192620245d875e5a96d98a908ce08f8e741c5ce2903511c07d0a2e12a20e220157e27ae0267803bb968ae1f0385eb76d8fd5ddc54c54008004901000cbb33592404db80827309a0da4b201545af10e8d2926804800021004105302643800d8e10e95e8394f3322049e9d4ab00ae010012249030008ceead514882fec85ae103e72922919842592c8b0b),(259,[],41,0x50379c33a18012208880045427a9a37c571eb1988ba29a772398900018100027760020680a06d123002a4d7408024a4001d37a73b05a1ab4b1125572722bd1c906052b1d12aab9294b1838379fcddc8b3b9a34e02c68d0004140080419c60c69a1340780c80c1b43d2ee0f10808441441790808d51d4c902ab8ce889baa5d34b1da4a260047001044d1968d0fc708c9598e310ed8),(200,[],24,0xe6c26222ff005c0083d17159df98d9010142b85cb8ba8018ce309d000c222b6b93804f346101e9215adf103cd1155706037b1820000011b566178252d65024000586fa4059709021262d002007a94b28043a9290801c09),(194,[],21,0xbe86305e03390d07b098455210100027496408242604e17e00103e1199081ae167c971b9b0e119e0d92bb05e98000012bd68736e21394d810041e1b406b0a1b28b1108c124a8b7678c2c00ff),(168,[],15,0x7bd308d606126e052e18010c4486500330f91febb7c57259a84e2ee1d12371ed000889acca03bc8412104863242ecc91808811aa0b19b),(162,[],14,0x2b510040a67ae1cf780140e839618431ee10c9eb0b1e6e4b43c7e552e4730215c022402b42204606a4218c0e02005347f66f2d),(138,[],12,0x38d393808737e1b080a67330c040281d0e840be46ac0bc2913f08065611634805018c7a2b5721fda0c02ab8),(131,[],5,0x1f4d9980bb4480059281ef002ec24207072e2),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,304] [(268,[],46,0x13d5de9ca9cde801d608840c4da0a7098708b053ab28d6b0645949039a8488516008214806087e9612960a809839ca48360a5da096190792086d26fc433669e3ba402954071000148231b074098c00063a7a18f6623f58eba2db0280438e864c544c10c0a2400120a8bc241c533cb13000020d81c2146a9b16888501c608014849c8a240a636a1a198443baf84f4f29a006100089220e4015095003440868f80d32e06eb217bd0),(200,[],22,0x3684d234414508822a5ebce8dfbb00c4012c2d7012bf74894b041a813f9a33bc3a891e460712c231a344bc10526d8f040200c38068160ff203712060813a7ce549241dbfa84a2c08c34c0bc044992825),(168,[],16,0x2909b165000a48801a550000e4024e175251208c05a32ae7176e490828d92c9730518824721b334a23d08c4143280016f06402103582642a4c1d),(140,[],9,0x16680a78a348a2065728d0024431dda33298562801e81ea35801806d8ba02501a5),o 88,(76,[],2,0x30835827e12120f),o 44,o 28,o 14]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : ∀ P ∈ p25.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p25 (by decide +kernel)

def p26 : List Part := kids [4480,4192,2368,1168,296] [(276,[],48,0xf7ae82880c62ea7bccd423181184222188463f58f555cddabafb77aa0ff1000080040210f40b6b1a28c4211e7d202ced2ab3022200601408681165152bf30e5f9b3a50208b8d108faab83c2753719699f3a885224894441a4a999897f437815123c924378208004008400400efa1500019d5481f133ee143622ee19271048100881006286a0e366ec9152267068e4880eeebea308f1a1c8d10850a838102a50095740590421655b0d026bf93de46),(262,[],44,0x1dbe17c1ce022c6232c2830d18c042414cf4c5fa6749d30cd40b8d100000202181e59591e0a5ee0bac928a0c0404040520799a918385289bf918f5d1331201380d304e9e57aabdf1f180817662ddf25df847d61ae299be3eed12f6875a4480806510400405e8a2c071763180c83a955241202390851000500013a217e0e7a22a02cb817129ebbe117802025922064387486c55100637bdc7dec799d26a4a028),(200,[],22,0x3fbf229222b0b72515d908d6b1742019653098bc2e010714c1028039fe28c831fb6b2a9106844d6006f953067c3ce80a108917ac3c4a74955bc010288ea14482e040df147020887150148060437cefd),(196,[],20,0x4fdbe94d004a036b0a1f2465d800430778c32eb458b41a64b04b66f21b390f5046a45bd73128ec2d1ee8d81431480803838004a486000095f1f02044564a31040e26a303f018e2a15),(164,[],17,0x155cf4d52185491e36ba6a010a5510dd98215d314067956b81603c46e785598c0aca6785219002217d9a8bcda9002059811544735f1310a27009be0cad10),(140,[],10,0xbcb2006ad3e1255220a10c20018a2772464741b3582000c4576a04b81582138053e64c8a),(134,[],6,0x1bd0a64c01b5111a64c0ef291d06ec8c0644bf81b7b7),o 88,(84,[],2,0xf903b7209310d),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,280] [(262,[],43,0x20eb7392df452ac49550491aa44840749ec0ba6f3fb605b3b295f088aa00486808c8ab34e29085579c524c5b3000324104016fd09119ad71481124ccda3f370284b4b05b0ca4e4157020dc9ac1c8de2e2ed87a01ab93d0f16c92ea1080830466008c6f1b512251ecf1c024b30c962944a3000023500060b83a857b40099e301ae04c80c7c9e49011002904307c4060c2002b12e0418ebda6b59f42a3),(200,[],23,0x67e3384ea1104028c33b819a0c12d4808446aad640090ad481fa527809c0673c3f810706fcd79356e7b2c06358f126e352029001020b6b050c064a2c71408099540a82c08d65913b714100106441961ee0c1318),(196,[],22,0xaf788d17504b80028bba822b6c70000227e300c05b180943554a62b89bb3d978080692ca853c04f65791c352434f84014029102d0b010ce2a612000186fef0959342f3b402d2a050a50c9912e559054),(168,[],15,0x55f80271c9191cb3529002189116668641b2003f14a4fd552501839ac22cab310081a08f5d309348046f971b2a5dba110099c2587f301),(164,[],14,0x220d08d50c8c42095788855d406308214140c42ad23a68449b63ff933eeb04aec90a353e942231342d84742e8398b10086e980),(140,[],11,0x68f41771032502144516847800c214e1660b505518e3a7e0812e61acaf0233387562c50d4866910d),(134,[],5,0x17156512c9107266c0e84b03f87142be06d46),o 84,o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,268] [(259,[],38,0x3f7503c6bc210258200420c61f4bebdb8fc22a5b12db5c152c4110125d420918048012a2840a100f018028bec3c97e5d7442e78f71320600d238238ee4a18f635829dd5ceb73301f4cb65f45c63d996afc00000000020c4eb68b658ede11dee82e07090d1200000083248f687ca6c30562511af723ff958932c921a119308a515046e208602195766b93),(200,[],25,0xf1fe6603e664e60c8c226d597449c2338c00041087bf04ec8940820016a444339cf3242213dc2aa47605f5ceda64ed8dca7cefa847c0008007748c0538d007126061a100020077fa17a5e815724c00c028401c0b802cc6d689d4d),(194,[],20,0x1de4b440a419c10b1476c77cf008e858017135120801867cc5b3f4ea55f73e36052e8645dcc8068e8818c000406e591950141300342001114721cd480d4173320c48c122cf5ac7ca6),(168,[],16,0xacab1900a6483dc409d2640092328b8824f58908216d9034aada40c1359368d4024109007209b03b52e80001dfd8cb6083ee48808018c2e4a046),(162,[],12,0xdcc8c462039c6104089e2053041022d89cb4679b499a4f70004201d4eda85b214080d08fe5669000c00c915),(138,[],8,0xad9542ecd6401d29083721fcba45290d84204a155a842a098e08a26844),(131,[],5,0x1d5521a41c50645913923b07076156389a08c),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,200] [(164,[],6,0x2440d01f06ecb13bbd0f88721a00eeeb2069ad01dbbf),(134,[],4,0x74abb07d0249183e8025f412401e8),o 84,o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,168] [(134,[],6,0x2d10b6090162008dd18031fbfe01e84105c82d4a4018),o 88,(84,[],2,0x1c722198f3c2d97),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,140] [(131,[],5,0x11e0bc124f10048604886b26378808dfb062d),o 88,o 82,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,88] [o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,76] [o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1168,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,1168,28] [o 19,o 11] ++ (
  kids [4480,4192,2368,1048,1030] [(532,[0xa9cb432187650],105,0xaf22d2fb10c364bcae22660d970c8c33044cb2062d70c10e24402191e43998a2bc49418348a545d7c710e6132ca72c0b6bee178c02cb52da86dfbd454e8829aa86708400a824041000001008614006a49a810dbd90d353b57bc053ce4434501272ca1152e2b0c1804605d52201050ac9043480002c004c1144772468801064009568b3a7b1464391556fa7397f3b278b01f93ce7cc1c900402a05914ed100c0d1c196b8602bb69a58328db6019a21a3017ea035c21a2a1aa4140c31cbdc0f7e89b46f875f66146e5ab734dfbcce87f963909b8d4f907eba1fbfd3f3fcd990f880000010040000008020000013a24ab0e0608283f1242c43db7480d1d96372f2dd10c244ebf1c8ec2c0b758c70cc644bf972db7014112004000e0428105050000810b10c1c9ce005ebb6171564cb20c80732804802141008c3878009e8f4b07b2e99ccd78b7067ee4808b4008088150e02040dc3929800043a0f19a0608c71c11212218443d85055ea4d2872ad8f2e387636436e08b6cf5c85cb1b6165)])))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : ∀ P ∈ p26.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p26 (by decide +kernel)

def p27 : List Part := kids [4480,4192,2368,1048,1030] [(529,[0xa9cb321078654,0xa9cb321078564],100,0x6cdd1de00189f41d4927178432118850002924050de8e8601944a020d430600da000705834644af49aa1a3dbf19658df0442a384ec3942c527e681a61b66209300a058002c608691100013f003041824dd08d1164a89ea0b6cb05fa5314283386c0e3304503140600028014a099213decad4c939e3f012ca524254c211a62159e966317e6a427f56c749280d3e1353533f1460c1c02c80b264bb4deac400b862cdcb8760f0b44c8144a3dc6e010052936fba22c7c4d99b22b3cc20e265db1eff54d0d3b5436a1b3378963eb158091af5e1a1cb6bb1000020004000008404800c00c1c01077ab8e7333beb10b01862598927e33808171607b506f4066c437c92cbb65b337e5145900012004c848002548000c00415c49a012603ed0206eb036e074ec80b1049031ca139632584ea09721802662dc0f6fab720804a64008b45a10000082034045a518e1501206daac92820003929db352bc566a797fd4c0690e74b11600b894bb347148790),(304,[],66,0x2efcbc023a1a01df7f141e00094912830818484d50a53249105d48dc5129354ca9c01307c107fdff7142420004145800000305236ad0c176a40bc99a76b83a372af9620401060ab80602810cb98c5c5054731006a12cf8a1d10d73d9500b91c802887f0e0eb7ee6dbc02645c604140a069d51a85467de604e1b604232b17770d8e3453e4be4f64228047e771c102000008010101013d617e24e904811c80cc8cf7482ae06dc0e1ff74102062c8f0700024801620487460d0b20b722640a0e8a88185340c604004bbcdc60b4a25bcb014d24140005268402248482510e2002c98f7c4af7f29d35f55801296ae27b03cb),(289,[0xcba9658743210],48,0x53c63840e549324040912285c83e1f04916807da4c64743b19b4d46e6df740500050229080abdb24c42a82abb18084031001001642dccb46bc69a022b5666e5b42aa1e57a5dc20929a0c7567582b80b24a838c404783f4b818556d90822a88de3550e596ffc9000008801400644a7714c375d15253412227c4c2b538833c0000024c490000824520a0371b5d44b202a56baaf4a9dd1423b040f020e0404b240b980a48029aef337d4b06f60d1186),(276,[0xcba9658743210],39,0x74ffae9252819b01c890bc8994681ddf093d84c83116cc094c2004128ac13ac348c240202bb584902ae2091086801800d882532fa9c46444356e57d215912f007e28f06215726c8bc74f193318ab1544b6bf620401000800d1c94f434dc849ed1bea03324b9aaa0080518081ae0d403ac0f0689009b7684935e550033a054a123189446a11ef2cfa5dbba1218e4),(273,[0xcba9658743210,0xcba9876534210,0xcba9658734210],15,0x659934588508c2a8b1d8220d1ace32331608c1144fd530431220ea1ce14345b522008087039ca9df0000464047f5306d8004e7c16c909),(176,[0xcba9658743210],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 21] ++ (
  kids [4480,4192,2368,1048,532] [(304,[],84,0xb7d8139372b7a4a1c117c7c9113810205a91ba9421834e8432296a522012286153046a724b2fdf068b43f0a9465d0e4476e6c915363840810a2205512c822e001286a21c4102a100d90882a11af00c30ae1208c0130506d03194d0f7c009c28dad12b446320000b520b4059498a181f0f354139592c5407443064183700b27b108002218bbc310390f45b1e17160650a32b9410edb21d66110a4078a222f8ff93ce73ff6a8c64019f5d384f992c0e9fc07f304006020000028408018113d713952b1917af41470c39c8f58ace7053c01c68e2e5070a6750448d3e67c802c12a2888800248801106436d4d3030bb1301e44c903600044646b124514c14e43f9e3c3664b06a5c7700a0a1381804289225b404d551a07e0e282644002b510a59fbcbcaf751e8504be67c0c7030d4587c06e1),(296,[0xcba9658743210],68,0xc79044b4fff5afc4a84d60890b1e9c01901009e2200204074439d5a1fa9a07c4aea785c7f49fcfe8e0832000004a02080272068a5ebb0f863e088e867ae9015501d88060244070324040404a8db008840901001205eed86a691d7324b319705209560eb0a5470bf6fd4cbd18b0ab848ab43ca9d42f7cf75c341697cfcf2fb1ceddb7efe3280ae7c426b5cf9e28c81fff92000101044020180141ca23e013b1d413897072207b27d8a76a1ffc076303f9b4224408641060130900041511a618668e65c2b35109a5096c3429e099d5d7474dac0837a10004150243400a02614c84acd80033525c221640169d65248bb2581e4453ea79170),(290,[0xcba9658743210],54,0x2f71cfa95178f6432ad214051216d210362a230683cc2f8aae659c5b3bda251525f7084c800905800216802ac0492b113a23f76384fba8ea33002004014c460210604e6b8c38c121845d484d69bc508d4382d8630858480bf62c25846713d6536f754cb10203f584971903d80bd571bd63cdb54080c000000000d5a8d05bd63c3b40e3b1b59c0b8294047e56f472000000e8c800521bb660081b16a54b39a0722bdacd5f6b3eb4da163bb09c52020a83000806957451940455973ce3781a34d00a3d5f48),(274,[0xcba9658743210],47,0x7bd018f969bf0ee02662c6c38217113872606510854f55f0271638233a4010500100a56e461c4018a12dbc32eb156a70470361d0a80e10f100588cbfc483c73b72fa1089689a62d5441c080c36435005fb3126fa50fecf2d4d98231736ba4c80cc9f7c3d000000010001a1d4178d6983cbf5ba6238e791aef3213cb100135204d01c121102b616c18eb293a41057fc3863b865a2601890200610088e5b2e2084772480d8421aa8b0807d3),(268,[0xcba9658743210],28,0x7297e85802ab792590406e11d1c09243fbf200002481bfdd30e44a4aae020ac5000b03616269a26139d28f6c177912c80ddf1d879cbfc0b419316aa4001010a21e8261050c0b0ab0581100184905c8102094a0367fc6a6102054a0bcd235764ece1f85d19ad),(266,[0xcba9658743210],27,0x79988e7ed1b8f0058021ae44b8b2fb29fd108e100de225cd81849425c160d20700a1f204d4500c4001c2186f7dc2b56b35874e6dda984a7cf75006080485260013c2862e2c6ab80804021a600191d1c73591b9dc2068477982d1101adc08470eaac4),(259,[0xcba9658743210],6,0x3b529a065c080a020009cd694901f6d70b9c35224022),(176,[0xcba9658743210],2,0x3092c031e283e63),(168,[0xcba9658743210],1,0x340d703),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11] ++ (
  kids [4480,4192,2368,1048,518] [(304,[],73,0x2ded139273627312d6c907860e4112691ee0183c28c8c30249700b97525c87da05696aa5f4656eb869aacc84ef36880102084ccc8e8094191614d21809289300055b020468840849d141518400c6f951a30d4a03098f988304263126b40a560ecca66d61cb8812865e9902c0cd2849dba853ab52c6c10b97cb58f649d5c790e89a0fce30a0f48a39da69533f7a475cd5a7799eef4f26680276bdd000002c0080008005006ee4e83a3e8b01c1796c607401d34509562119b7f00e69d5ef2116d4004082405020000041c3d822d494285d0edabcec8e60e3e021d4838d69167dc6c6c1fccb2266169d0200020202ce40d41100a7243e9a11a1564cb945e6fdfd73b701f583f644b1384),(289,[0xcba9658743210],49,0xf8f211a9847c11516f0f0f2052574818384b0d718a04802db051ca6ba702f4c0124330518106d6c404962cc1086f20e01412805049450c5010c359415859783c94c1131202139c4b21024fb681f0252ccf49bca16c1c89b6d931509132cc2f8a1c41928a82ccddfb05100021020001712124048ad2ba76230e6bf11cdb19dd0e8109d148020132131253202c01350981707d213314a641ecd7000806118418d262c4941c11840148d79aa95a446009054a8),(276,[0xcba9658743210],45,0x1d0c50644a7c51044b880040728881b570ca3d290eccbb09ed4bf348d02000000820181eb699346227b2927d922c84010004c2120f7442c90da398be182dd084442402565c96481049474ee5cb3a22ba978cefbce8606b6eddce524faf18a1598020800002012cea2febe3098215de5b7ed3149aa8d2f100c005c480456929d111febacb24824b8534a80f0aeb01002914488063140654033f10d0bc3b7f6b36b79c6e3),(273,[0xcba9658743210,0xcba9876534210,0xcba9658734210],17,0x70fb110097660c7fbae0d03129620040b504a734042543a6b7c8b82d116e541025229687c1081b08041067d424025d10021228cb2328084819a89d3b93f),(176,[0xcba9658743210],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 21] ++ (
  kids [4480,4192,2368,1048,304] [(268,[],51,0x15a4d1dbbb7cc828220873a0687aca08900840bd51e2ba9b8d888b3cd78f7c90012001c852012ac11980d10f830a3a589aa7da5c0304d200b064579961a2c1b028983e6b24d50955ee08a2cb02f2461db1cdd563865748d692cc595c94eb320d67313442fe12f5733ee45f3b10400008004845d76b6e5de4b428bb7edb82ce85da34dab891d54b101600400d00147810b2a84891840094400800629e833548b0081020124a28729590d486005f251d529100fbba43f740cc6b),(262,[],47,0x62c3ba47acb3b8840684b2080c757292026baa4ed046465507f94dd0a0e04080b008001b645602a9a26eb8b118137200809c0f0002fe1a0401c0e94b31b0ff0ef031bf9674238640535df2a1a721016216b8aa1c56cdfb58dd382cdff011fccf154e5d65002080c8100d4f14964a92477b08f8d72480c0bae9ab47906540031a0091204bb04afa6040210395552f03bdfd22bf204669220500257208b0443913765d2ad41d44c8d68e870),(208,[0xcba9658743210],7,0x90084e2801fe88058c110a901271805c70d514d404e711e326),(200,[0xcba9658734210],6,0xe0070248072b81515b00070ed2054560291e1523e8c),(196,[],18,0x231e66513a03216ac9e5d7042900a0a79d0a48800d902e6fdb8eb516a32e141ecf4c953cc11d3000004fa835999ebe503000d079c452a793780d91fc1ad4294ba9b),(168,[],15,0x271b1e50815a04d1e93640136924bc8350e1421bdc828f12d864542650e77ac20141fc3bfa805590210db86811cf2d6812009a2db2844),(164,[],15,0x44fb40845282cd4a61f4040646a4041c110501384c786fd30c5999eb6c3eccf40000b728dbb06424318408cf30e16242000912124fb15),(148,[],9,0x1498a803635d0046a6e0b7a4990341da52009fc40970a53a003e8c90123462605b),(140,[],5,0x1de02ed1722c030ac856700714d1002a05e50),(134,[],2,0x315631202342a60),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1048,292] [(274,[0xcba9658743210],40,0x377a2d345b44c0394010831e429c25a7c505ab2dc495bcf410020020c4247dc45e3296fdc981115008c9603400972697c3a70810f54428884c0fbe54351f19f3ac6332a64d6de21973759558c5d720c31fca2f04a13100009000020b7202f8ca3f4a4ed24458c667b4206302010315009472799208a8865d0d83ba4692040a93230de8906cd8e8a2701909b713a5ceea9),(259,[0xcba9658743210],38,0x36a6c533e123b8508008110cad994ad75b77526fb97bab0000000a043b98ae058405132f10884787115000e163a0ba452d608e8bb45fa54554c61fd1eaa5d184986b69b46df16e5795910c8fdfcbaa30120020400003a26e0ae27f04f0cebcca1784b64c9003a93c0084014a05f467406c33cba9e03a99d20a71a800b750195b167943e97f873b60d73c)]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27 : ∀ P ∈ p27.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p27 (by decide +kernel)

def p28 : List Part := kids [4480,4192,2368,1048,292] [(196,[0xcba9658743210],6,0x32111a2803ad8189f16a228e5d0194f30252a800b00a),(194,[0xcba9658743120],5,0x134c1130356e825d7057670f206a250506866),(176,[],15,0x1d7d432061846155e31630011c0712e082302320c3121252e3bb0f6fc74fd781000097907a86fbec43027942d35a6010114a0d8848a00),(162,[],10,0x16045ec1e95b00868d55011c888160132275d22e05001223281b800074e3cbda0113a495),(148,[],8,0xbe00b0d10614804a69066b7394a7b44f64004afe34042b8bdb12c90499),(146,[0xcba9876534210],3,0x27210486430ef02f115818),(134,[],1,0xb959351),o 131,o 84,o 82,o 70,o 67,o 50,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,1048,276] [(266,[0xcba9658743210],30,0x1a153bae009900a0318169181d5aa194ba31930120080b700098d0290a3b4120806c01413a0dc23d4e4b88c57f16915e5006a380849d6248185cae48d384012e0305002b61c3445405a6c80224a3b109001063514f0478056e90015df3970202122860b025033b78cf150e3644),(259,[0xcba9658743210],29,0xa0dee29805b84334c03c44baf347db0c776c0800002c234c02006659c00a67a42ea0428ed953540c8e08825a2ed275fed92e119ae51c0408ccd4315c56d400100003783ad0d569c8955dd18b112a3117660c5753a5303b0895b12803004c3d034c97d3242a252de727),(176,[],16,0x7b7d04f46a01655f2e410001a73c120a428c0d126bd1308d424ac440335b7109e1334d08a25392a32040700007e40a827fda0420b2998f020149),(168,[0xcba9658734210,0xcba9658734120,0xcba9658734102],7,0x5d8228bde0099b642407ed114abdec00167fd036803821020ac),(164,[],12,0xd52cc3128425ce40049538d90c1d3e9da5016df8d4079c68e3080071a777771140eac89ece3128093f5548e),(162,[0xcba9658743120,0xcba9658734120],2,0x32a433c9c951f3e),(146,[],8,0x5944336e0803908803008a1119a0c74d0106b67670851109bf8073482),(140,[],5,0x35025e00201314c54c25d0578ad90140e196),(138,[],5,0x29a1ed905ad87f0e8cd2e0c848820e8a294c),(134,[],2,0x13124f89b152434),o 131,o 82,o 76,o 74,o 70,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,1048,262] [(176,[0xcba9658743210],0,0x0),(164,[0xcba9658743210],3,0x3c2103c5d85810b784b1be),(161,[0xcba9658743102,0xcba9658743012],0,0x0),(148,[0xcba9658734210],0,0x0),(145,[0xcba9658743210,0xcba9876534210],0,0x0),o 133,o 69,o 52,o 49,o 37,o 21] ++ (
  kids [4480,4192,2368,1048,176] [(140,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,1048,164] [(146,[0xcba9658743210],0,0x0),o 131,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,1048,148] [(138,[0xcba9658734210],0,0x0),o 131,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,1048,134] [o 37,o 21] ++ (
  kids [4480,4192,2368,1048,22] [o 13] ++ (
  kids [4480,4192,2368,304,268] [(208,[],14,0x2962082b1a5927be3c2a8b000112782c01435b00d074f718e25835cfbf0a0412cd24b0e28b290048a90163bf148a098302d12c),(200,[],21,0x1283230b407aa01c378c5da95fa58005427690980406db1d880400685005edbb1a3bf520203e2686ec2b46744d802000da3491074e202443004044445a00086a58292438045c22f754c117c5f),(194,[0xcba9658732140,0xcba9658731240,0xcba9658731042],12,0x34ba945006e75f29020ed45490f250a67e224a91d7a7b611e20025512c5a750872585085614000891052b0c),(168,[],13,0x9915c611870f6291006738e6233106552ca0175a94f97bd726dfdd40207a84a32b89480016e53901889209062d4810),(162,[],9,0x16600474bba413327000c4800fb1400c9fc928601214b940204746681004476a91),(152,[],8,0x9c4221bdb301569e9045ee0df28706bad540989c3200c7237940aac58e),(146,[],5,0x2818f2157a100436521060173d016f7546a2),(138,[],3,0x756d422bd0cf00e12a3c4a),o 131,o 88,o 82,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,304,208] [(168,[0xcba9658742310],0,0x0),(140,[0xcba9658742130],1,0x1385a871),o 28,o 14] ++ (
  kids [4480,4192,2368,304,200] [(164,[0xcba9658724310],0,0x0),(148,[0xcba9658724130],0,0x0),(134,[0xcba9658734210],0,0x0),o 28,o 22,o 7] ++ (
  kids [4480,4192,2368,304,168] [(148,[],4,0x405e70d942f99277818260e0b4b70),o 134,o 88,o 84,o 76,o 70,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,304,152] [(134,[],2,0x233161681028224),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,304,140] [o 131,o 88,o 82,o 74,o 67,o 42])))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : ∀ P ∈ p28.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p28 (by decide +kernel)

def p29 : List Part := kids [4480,4192,2368,304,140] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,304,88] [o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,304,76] [o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,304,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,304,28] [o 19,o 11] ++ (
  kids [4480,4192,2368,280,262] [(176,[],10,0x89b151a8edb541a00b6111a030984e2a460e4d48c20014b299c64024e9dab57222182f15),(161,[],8,0x8420de268ba04c1400e66554d68ac2b2ac0251c0e4205b9a610411846b),(148,[],7,0x2611591f50170000af6c0d14c59bbc8024e152491277115cbf8),(145,[0xcba9876534210],0,0x0),o 84,o 81,o 52,o 49,o 21] ++ (
  kids [4480,4192,2368,280,176] [(140,[],5,0x140335e0081824f0230c7e2210a00a0b8319d),(134,[],2,0x23235b8dd324227),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2368,280,164] [(146,[0xcba9658732410,0xcba9658723410,0xcba9658721430,0xcba9658721403],0,0x0),o 131,o 82,o 67,o 50,o 35,o 22,o 19,o 7] ++ (
  kids [4480,4192,2368,280,148] [(138,[],2,0x1830519c406b99),o 131,o 82,o 76,o 74,o 70,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,280,134] [o 84,o 81,o 69,o 52,o 49,o 37,o 21] ++ (
  kids [4480,4192,2368,280,84] [o 19,o 14,o 11] ++ (
  kids [4480,4192,2368,280,70] [o 21] ++ (
  kids [4480,4192,2368,280,52] [o 42,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2368,280,38] [o 21] ++ (
  kids [4480,4192,2368,280,22] [o 13] ++ (
  kids [4480,4192,2368,176,140] [o 131,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2368,176,28] [o 19,o 11] ++ (
  kids [4480,4192,2368,152,134] [o 52,o 49,o 21] ++ (
  kids [4480,4192,2368,152,52] [o 19,o 14,o 11] ++ (
  kids [4480,4192,2368,152,38] [o 21] ++ (
  kids [4480,4192,2368,152,22] [o 13]))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29 : ∀ P ∈ p29.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p29 (by decide +kernel)

def p30 : List Part := kids [4480,4192,2320,2120,1284] [(1090,[0xa9cb746321850,0xca9b876543210,0xca9b786543210,0xac9b746385210,0xac9b845376210,0xa9cb845321760],262,0x17a8145840584500967943d925757717d38780e616b30cdfb18e422d1cb3bdd65b1039808c2440d1a4a4009b33121090a00590b068005a9d4008902050280a8150010719208542e8282041a5130327adb10320102046d09508978037368d5884ca0b34312e0e9d4402eca454a2c085296347558652f330b32190e0762837194d090b146bb978a0ec580d93b146c032568a76d1f9d8fb9a4d69175e5599f6cb54218156549818003358050880c8001002869178822140090288010c6c040680008006c0164085078e30082849acce42b811a41808703a7c1be587f9cc4fafc09e0c43046624121a4c50020a2c4620398489468428444d60fb2e511a2d001e0b065cd0131240094610c76100485180440c460a80f0beb805621a21003aaa118a0c03c20607a02a0e40b8e052f28488684e8ee544fc35011a42041501d5144501540e60e782017f06c0acaa30d538ab23e6e0008f4d22fadeca5647052c1217594f68615050551085adaf4e098bce16d2630e8330eec40b6c3050c28009818a70a4ddd4a4fb80117429b88cef9a11a4fc8273d1719f46edfa154327b1b8e8348fa06a5e203907a0902c0a4c010dd4cb7202fd31aca103d5560300f8a20ac60806c1a0d004d51142e97e27c6554645a90a8413847b1f43ee8cc3e7961ba491c185d6fa984382012ca40dac9b101f4667837651f986cc0a3201fdd52dd050c13f40ec6a7b516343b811868d013a352846c42d68536899813320786786174505559e06c2ac78a98242549a3dcd8582768000000000009004400002200000491000000000040408080084000200022000002d40b283056106a6c31ce56d4682da20025819a0408809cd7cea32842ab37c6d840ce514e11e823208b60f59d0c1834e006c7a868cbf0a601d4507b4cd31886141d0cc56dbbe7809fee4a2cc76c45f2db9bb4d5346143840b84a42c7bb0638249652144400100048931200a4089404080808402001008a08148004012a38080000000726e96b8a8211b1012860992966c101945d5778d806ce0d21e2c213151c4e3c13a4020b1a13500008510409201100700430b90944560310b4e8a004507b4c6f43e8ad460ef410900482e63d61a1524238b2b1bed5f71998ef4410082902bd85904f73280049400d2800c02488d200880b50d950102f10c61090ea4a1804040a0609405147e848954a5868d04054351ddc40b81a2a2200b0852c8c12d102c7cbd100d05aaf05782dca25fff340a1c230ddbf75e4139ae00967e084d6067504a3fb14074b791504498918b98c7923fcc91b149f08cd301ac5d80e5af3e3c95b7feca708cdbcf2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30 : ∀ P ∈ p30.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p30 (by decide +kernel)

def p31 : List Part := kids [4480,4192,2320,2120,1284] [(1064,[0xa9cb543827610,0xca9b786543210,0xac9b746385210,0xac9b845376210,0xa9cb543728610],239,0x65cf93c8b44bffe18da176180ece372de8885e0b2aa64eac1de7d8f0c2da462378130140d6077da242202a1a0a04470b4001420001085834c438600640110b88f460404100394b248b08e82330a07680326331a04b90318a31139d98bf13197440a16d323aaf8c8178009048fb3850d11be00b00879218439ad4fe63d369e74cc6c038929f2f0950443940dc70635c7ae5c282742be30a81000008007501120011400006080b04002944400044000104020804104284f37c6cfb04a100bdd829b8400989a5d90d4615621092fc03a2a2a400407b56cd02340bf814e4226aa2a64291ca40400ecc12c344302c4247c7003ae0008401202c1808a26ca806521007c1908442900103d40000505d000680312010c80500092491020ca04ade2024968072c2ec100369481540b15c2d9c10b64dc3d3b60faac3c1ba024275a6e69919209e78f6a304e4b6aebea85e224028cdc81018a124121c7358dab4485d620e5e6001878c093100742302da859f4c49cb069670d547ba0ae164c94d01310b4f1520ae1c3d0a04c04b3e1b54278989d9705af2c41054b4381a251cc30f1f5832c0901d8bae218394bf6116d8b872664598e3b2319bbe659681b33d168c37cf5d41f9ec69111d69ae3f146dcb7e001646a3376cbd312d1e122f913e9e666966e32decaf77c52ee9d7189ebd92b6a9a309231a1354c6c39668eeaf1c80d00002000000015000021200a0000000000408008002a2080000000080001225d0e2a9cc115c189b11821007c4d433c3e0b822781908b6a1f25236bd9956c7bb25585284083035454e81a3108cead408898115c3600b87e00c4d0098445f6b0da4677e0b0e187d1b38cd070723abda4268b034257591161d6500480008400000029011082840370204b000032003102001302250018064af445e4322e3e17a0a5dc6a9031198869978b098c98622311d304e240c004e85e8d6732002109918c3008102b58123750031b111558b072681998e5310b2ad9456e6c46574a41ffeb7f8806ef595057f2d441e97ea09fc256041100106444404004027a1b12a820c09402119906420002001411110061178d534c37244d0cb0a202898aa4362e5263c4480333d4124b82c4d08518232f0d5d1c5012b9985494d78d8411fce32dc4022a3ba1b6b81f8878b411fa715c240fda94eec276774628056dae6b0303ae2ea2faac8ed2205d38be)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31 : ∀ P ∈ p31.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p31 (by decide +kernel)

def p32 : List Part := kids [4480,4192,2320,2120,1284] [(1058,[0xa9cb743621850,0xca9b876543210,0xca9b786543210,0xac9b746385210,0xac9b845376210,0xa9cb843521760],216,0x712e479aa864a86928a7299e58e45a3765e5208795dbdb8ab8e1004fc6700a0805101047a011240000d4405814106968a831cb00404620118ba5636200c9181648cbb72d09ac044ba0841710ca343fa7a62730a99580f4f7c80c603188becda364606d4adedad244ea8c00cc492772e98012c340900738af89fd1238c5a3c08ffed4544103499804322360a418408d400411020000800810360448201068240a00040a0d04864a249d321b106231280d7e204a88d3a68349809235a294c98dc4070a611c721d61c4e0227e1751ec418a154c0d82cb446174fa028a086050c21164c3130402070981a18082280010860000003001d814069e2c29ee1a04808aac50524e0a74540131e351f486d904d55dc9fe0ff1e1d45478c81c226fa28880ab3f4ad0d78568084bd2e8aa8d0bdbee39662ab818b41c8a35caa340881d81a5415498b90a0741400520559c98184163092276f69524e09284941932292e4c34b1cf6bb88b2023c8627b922be0350a37d9071c2210acb9964134ac4d09b4e5dc293fad28d1e32cbb130218af161e38f5194c1139707cbd89bb940076f0388f96e7b36ec57d0363d9a58dc1e46256d55dd55f5bcd4bdeec4a6858a9bab1fdbc586cca9c47f96aaff0f43f7e640081001004800004002a8000080c0000000800004800400000002adb720401a35baf618290397010005e66fd5403839524bd2dee0880715e4c209039c19a3e100b74e5e0431dd523df47114bb09a9029d26040b009194069aa30945325a731c769a835b30436a83ba24cd1800a009042200054880102500202006c030401c0102044c0080006c494db682054b082124290a12d1dfd00002b1e27e1492b2580956836644b683998e322335205a414a52c1348032606865231128354e1010078d9d821ae074b3a4389824e785c3f09b94ac446b7b2c8940e38201a088084880c054a840c89098428180e8c6005828a442e3840019721c4153167139805687322803b91e3500298f208448190c4bbee6005643c5118342bab20c153aa9b23c62548582804405bc0de8644807a911b0a763a0ae4e5709454391006d0322f892e1336cec186a)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ p32.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p32 (by decide +kernel)

def p33 : List Part := kids [4480,4192,2320,2120,1284] [(1027,[0xca9b876543210,0xca9b786543210,0xac9b746385210,0xa9cb843210765,0xa9cb743210865,0xac9b845376210],194,0x2fd7f924d9ae5f41bda77046b7c9b3ec643b98bdeda43490304208d0eac0f90a107e0701565218905194c92f2588350675011d40c04401983b603220224118c9a11ac5242488609e02cbe447417ec31251f3b8496e8d93f472477e14041842cbe06d53548134cd4f1f1e1b8f53e4c5205906e9db18f5976382e004c21324480c008400000008304100000208080455080000d8047b06615c395e68b50f84f20d32d70c0c7dbe0019c2c04d8046090b223875817ab5cf1cb9ea824e89694a10a71fdf422480a01c4f0521408a024028336c0210800a01287128820c3288d2f0e81292a958314430e204fb395ffc5405e1b5c43b9a0a288f669e13682ed3ca6963c8b974a441f18dcc41a46da3979c5ac3ad30c8a2109f91201c89fe73105a9c2a10c047ae3374f10b0482c4c150501396444022463a2351b94203a8d0e4a4a3c391d1d69469d15aeada0ab1648daa2f9dc63d91c3b6087c6bd8f63cc308ef5f3b6c998cd841924a4aa862b7739e58807d8857fec9fda50e0a7c01a440ef106e78cd5dfb8714d65b34562aca3b762a96486197916b13d895b9c8bc4f9450000000001000000001004000002000200080c040000000026717a904130f971e1703687045c12f24f7dd484ff556ebf5e939ed543204a4aa79c6c32c3e758a78e2413320f3a045968c99526f7e1b962a43cab01b82b01cdd60dcd86cabd47cd5942281000008080800400102000420104600600000400420002407b52fbd3938e8eefb954caaa5016a076005720ea4f5c5188289fd736c1441b3910318d9185cea1929473e897624fac0253185f6d8570c07b1b0a1716f7b148fdf0e8aa88ee0f1c084002d2502242000393154440102092c218aec5501219630d26220209714a1bb70a2224ac2284480610d00a22ba71a7277a60f25ee2db53f5c3804b99ae7d1493de141626c69a4107d28a42faba51650d3895cd143dce3c9b539bd8f871f3d163),(770,[0xcb9a876543120],147,0x152f5f32aff1213e48be20572377205da58f996110732082c2481700c7600b71fd27e08448434d809a0320869503420312818012022572af017e13bb231fbd4510036b8002278b40d2c8ec4a92493d86c16ac94795ee71bb84769574c0028102a330084800800090001509009901028401458280d2f4b68c5be5a3b81c8f808b0056613be4532f0092b9ca28a8e5a148559b8b2a5688180590e3a002000682578d052f048188b40c20b3004308f83df90d100e4f121c4888b6b8c5cb3acc6f328b72d591552910fa139e7392a0f1e85113a06032509c05025e097c09233d25615664f905716ef1ac9b4a4732b9cdbaa1284e713499135f7f050944406012d8ca90f1cbc0be9ce80cb80e2c857ed88b901d017e61c642d13c5e69b9ebde0ec02798584f9207355c00d6e3b7e59721d92956d4236b998c3825c840000d08041000002204900401206130d0064578a018516c9f6ba0812c154ec021d1041c065158815aa4be29b674e9a64af21e0000b180169380799cc64b684a24b6fd39634e4400180012200002ae00010800000200060221129115ed93db81a2362ddefe25072b412f9ad8098e2d17628de1036a41d9610e42fea3b050b590e0194fb70f4f9e5a8998dbc8e1429192034b210003083c768b1002404a020c44b4c100d92c8b8280384122855233e6909e176041c3e01202b3d8801812233c13986431e290cd4e1d383a5d1679a55c0b909f13704fd14925526011f0),(656,[0xcb9a658734210,0xcb9a658734120,0xcb9a658734102],164,0x194bebbac10b21bbbe06d0ae623ce2188b00cb99dc500940cc288347da33e19900c657320ea08e49442ae103610d00c38248008029d2108006041302029ea2f1c0a8bcf975bfb3931e95155ac498268e1a523580f071866f42911f5099c33f13ccfd64e34f0566025904000104882485400280a90c080000120011029821897744b3082008f912d0272d6e3506dbba81dd2229ad2a180109500b8c7e14e1a5c017406406cdae36c9c9954069533fa418c0a442a2918892b2810410832304a001288404ac11412314c421729054ceaaed85b6f5cc9d80454804e5c04b633f93183f52d1380f76c6a0240978002aa871a655e06650425234b033c01583947c2d3dbd9e3af6c9e1da0f020395888861aa1c9b315a274fa05fda828370c10c0d0df8afee249622ebd0d0d472a5005227116ce424a91da159b7f4889566ecbc5c53235f468a63828eb5d157af937d603a72c7d6c66a63416148e329e0a1a9e902000900000a0004010480000080031000000081485e4a4d9f3a1802084c00a04b125246e14e0a5744a0f066b24781e4683af162a2d03230687da3fa42050cfd09e379124dbf4c82fedbe4ab8aadb415e040009310a4084825608438800500012e04044d0156d3908ca4aa2244a9602025c52dc4c81b1822080013b944e641b585d09158c31b00fa2081298800fe285f94777080cf70c73ce6d03fe81643e7a7a4686210c0ca02c8040ac4da688b3c110911121b78828824c02355105e34428000244c02e66e86944033d67ca3621c7431b54a39db057cf2b9112c02e9248548cf52e86a4c0d2002421b2834c0cd0eb0dc40160a109),(648,[0xac9b746385210,0xab9c476328510,0xab9c476328150,0xab9c476328105],169,0x8770563c7c2e43df29e47a5b62187b9e1e9ce740b20092680883b002840101783118426c14e14568e01045a002083a25b4b9957d4066029041340b510b040515e51c2075d459b1963da66e7858d71596a5b4b12e6e9218853aca873470f81b3ce59d71fe5f5353301ba1cc04529014020101614300001000980961def288110865d636a5d602364b0c7052761a214b450080b3860c0e611968cb6502022837b82879d17c8208400d329851c2c33a976602a40691001010089e0040884c008284041e40144458a534845115a4e920734c13d1f3f601f7694ecef82c56984200c80fd41632b0038113dd91739a6c0a011061c81318e0f2b00308b130481e1119117943f8367f7603434a475ae1f9d582181e84ea1af75840c97df8a118cc409e91483c2ca9f0f1e88b71a394e37f6e67a045273b391ba3145f8a9c32658521568a48ac7dfc68189f38ac4987efe53b8d1634cea75762b052f8e652136eda5062a7f6c3d2c7ab27d3012010900410010c01020000040001510080100200a54c4522552495014c3036ae81d3ca0073bc1080488196c84a14303098b9aa58dd9002808bbfd79a8d74979b592809605b04191522759912964118225c4d2d6252120000100500848882202004200001000005090446a6dc95a7106b9902b2a92d34e383b9796b60696d486b2809539e370200dc76d04046131e09a10a9cac4ae75c03fae4816ae84464378d94b15f2b4f5354090010d09102a03a0b60104c00048446401211088000b2b787120cab203a0645c9eb0ca4088b82a11a9d6d1e1be8d01db3e0159e1642a40a6ca4cab9209d94f1187ca96d700fc8bc20e888a04e8df42eef791a6b30d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : ∀ P ∈ p33.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p33 (by decide +kernel)

def p34 : List Part := kids [4480,4192,2320,2120,1284] [(644,[0xbca9846375210,0xcb9a658734120,0xcb9a658734102],155,0xd016737dd6096b10167ba2f1f25434d7cb7a3141a0403d4d6b012c44079a001888d026538024938be0b016000c42123f001140c68148348e8065bfff6ac453668fd2e3d1a71ca8bc54d6c27cac00064f539dbba24e1c3874237ebcdf8e56b67390a48052240d4048486008028840402028040810884e30b22045e03623d8268053c2e1d8a02074f40cc00100cabc5c860512151c2e10794b6f86a2834e3304020ad241cc061d080458047a42b474af00008262ac00b0024e305a0174ab20068161373c2dad55e69b5e0505e51f0ddbc00101da5e5433581816e442410e602623e2087e7b16ca18f8f9d4e6c09b81a5c5e68501ab7804a87b2686662fd734bf800fe58107732fdaf69b4271acbe96256c2d7221dc125e182c0762fea4032d0c00fbb0cc51417133f29992b79679d1d04af43c1fdeb006033bf616f46bb523cc56c208554316a1d24d1300804800120a000040a9020000000002040044278440deac163041642257bd13b193d101020033d05046679056d5f4605a040650483f3723c420031240c6000a9b25458142edb36bd6fa89a394a0051807000005000109000005080110000e50056100830df92d4423c49147064012c9697e113c222a81e1800a4293b2524022001d21b56884036e808f79c12cfef1b06fa9bc013954bcef653dc9e120014014004a000204c5602940423f98911b83112452c057d017da8e43132ad6b09000e8080cfa24a7a68bbbe1e4a2a953742eaea4a14129f24c5b341c75ec09f79a74d45cd31200a2f66b018),(642,[0xbca9846375210,0xcb9a658734210,0xcb9a658734012],148,0x9852ab832a49045bd6e13154f350c769f6b242c20e1006710614462980828ddf0c3e94f0805212141a104d18ba9523875700053016a060f63ade254b6d3874a3bba2582c116b6c7b0bad6912cacbbc3dcd6c4a0a635f5e6a60e3cab31021100000840102a00049a00800d124104004e80a126813b8ab450a9341cb3fa0a10640be0990257ab4226a811026b04114240a010404b1949a0d30824818301446148a2448511c054524a21f2496092608d2031092040168000480ac96f385e77d0c463c6a4357d6a1b2c0307a785d3462817bf064a5009d9e195dfcd12f91870c4a222ea16255a5ab520c42cd50c6ec25cd47694659032517bc104f214861206318e5ef539064d5e9b71578343e0daf16584d1831187b12a863de91d9d63524a433308408746b54c15c868bfc5626b82bb66a60e1ea732efae52e3520e01020010210006000004000540202402010184afcba8fd83d68c138a95cfa20c5d288bed03c4b878c6c07301720bb302281b969a249e325e0e47be5de05c874fd8048d89ad543b8b47e2007818b0030004802000063000000500002984c01c44a6036b11c1f23a14ec05808e887546d38640494c09c260dd16c0488b6f22e30cd619b3798932dcd74ed00f8796538340e4f7c0a7002ae40020000500000d8024134005891440032410a564bd4209aae6006db00916a76aa32d636789cf509a4abdaa774f19aeb50117176d85a483641aa4845abd69aef2675b0e8c0a015c),(580,[0xbc9a638457210],153,0x94742e61616091722c68f581147b1f67f8c0870b5e901906c582132444514412840868d6a784000085d34c8938f029dc824ca22d1880040c3197e2163b1d4ad494cf422b0b56e09c8754236aca821c6fc78008a54cbd9c7efb17f5b371ba0bc009090681c0024313580205840433088412020438316cb31580002002c82118e0007a048450ef89a8020f86160d090088560014602d10ab125a80f400180a4c10018500024c4522008c3c33002d041ae3b04174842838b458590a3fb921a63672bb800e7a5854866dacab8d0269482cb18a5f46170db62012a81003dabff10f77dc082cfb278d106da42854c3d2612aa4503e63f20871b59aaa0cdc0cbeeb4832b523d1c588a20659b1a03425aa36836c4ece5d3c5b7719c260ce17b5ab1ec97b12001c72bf464ac0404010069ef003c308b2ad0e511cb8f9c412701d4d71d00d61f129a9d9100200008200000000024000204120110401023700763ca2fdf14d221091712f524d63415800ab764e6f890fdcb01dea60169467a4101602aa3d558371cea81f3c1cb7b5dfd320492c1176c98a0e144040050048400400104103004210801010f0a0131c8c705085b5c2e0ce4a20d46713c0540050c42c2c266c0fa657e3ec243e00621b7a72d61d8d42056b520370e9ccc8a189115053d91c22d94720131001d280c52c00ca10602d071d904c12082c244084063f91201d0813cc4934703624eb4822d012c5cddf6006cd42e354f6f4020f41a000933d0bf1cda24a24bdd297c0824e8278b),(578,[0xbc9a638457120],148,0xb3b7fb70ea873b4dae872cb83ab795c06377c000838465458021e4d1113a079386160a0142adf687110003f4601286601686068c94088ad3757bf37b44f0d39cc936ea8bc4f1a5c520ee1a825fe43f735a76bc5b11a0df1d3dc896707904c0880080225206190028009200085002220c01c2749589ca551a0c052f304a19426d5850921510af170ca048e455070445c53620290c001835e40006004215540444401109491005959630a01b66165a062a193a82de8a420a10248dec1539e8811da70b75b675e4e18850c905960016e831324e1e0a24480186002c4ab4450c8c0a08ba9c5e96386f8256822c26382290ac0c711d754ad6a3c5d9d3d3962024558d4603d77603c847bcfc3882947a54584e7035b7c219e9a700185189d259a6d831c942acb656e756fa66b9c6254595e5fd0c2adc692b8e6196de3ff2580810036080000020001100000800140008c23e7e4f41d3bdf6b8bba06d205a0cccace401066669d416065e16c6258afd4ac3148a9345582a4ab4c094d8c31d2e5284337a7338a7e140a0000581022010014e188500000064918820a0ab552140591609010230a2dec49034c048620e965a68114641b6a0a400588360102040941940ac10ee26f58b3c768b632db4bd633937240d8a021268264220511412a808d1c004c48432250b9ed04911c078a41c545d4221ca022488b5b0a6b4132d84b8906aa8e12b6a293ca8d39aa588c41dd1213534675f80c431009894454),(552,[0xbca9846375210],141,0xb77f64c6b0053bb4c099619dec07bb4aef519660a127e4a129cbcce301b4200044480a7208a0a60000b021000806b20250f90427ac3bce1528042c32e69710677dda4240f1a75a095edbc62a2ce218d3a295f8187c5198381a18000820025404000800d0000384880895260de42c64881e90c5b5f067d5a1daa3b96119ce25134928ee6ec05c08409f18d1a818b1828020421661001a822d402892084208606300f251284ce2fc23049048122a0182b8ede9a4173384161d67c7a9c3e09cd7ca1f90a0190874020407f5302965f2e469d404000bf5157e5721bc8208cef08c3478944f3492817c6461618cf1281299249d5a6d5736cbf507dd350d80700f2d4e408e5a289910a49e2d3e14ac67b39365ef7dbe2c2ab9c85e6c5f2f16b30ce397b3b928c5e426a54cb9b4b920100020009104810404100000420082020088376a44203699d5d01b4c7554e08246ae19035ed6e2c994dd1a24e30c760419062a15050ada37dc087080b13205d3e80b4690d81841000082203005c14206000808950406828005b59b02a20fd0c1a00b662f90120c08c08d09b60076918201886022ac21d80cd00b08f0fa569cd49015055e3576704868f1e7cf8c80846c40c042020794226e722010800002186bc811f8c900610214ec8026d43be9a1a85ee2ce4105d0fd3108a464724947cf98b36ac85aa4d6c141e1344939940493405ad119),(548,[0xbca9846375210],142,0x1a7d1bce89ae63d170bdc8035ed2e913d5d8341c01601a50946956c28491912e082059020f8f5a3e10b90c48a0918ca9a807ce668be6704af4d663e7819fcb69739fc60e0d0bd417f6b3205c41e5ea450891249fe05c7e4d520083244a000404080011624a2020408020086c120e05832d254d2e8862d17628f45d7097d40c130395a92a432e699110b5114024113ec425413545b04e6c03a0613a44c416310000a34a3122a912800a40065310284d8420203614f28cd5a3ae6e561a0c138e000b785cb924c4295378f6d33d2521252098089628c0d0ba3761a00665ea03e87b2fe70dfc1c1a9048a4130aad7450d62dcad42811db2d05505086b41da4367c8bd29b748442b810353c7ac9f44631d58bc9530955881120a32ac8148f025d775a2cb11699f2374471a237bdee8d9f0a0002010000200002050080120400000000d04904d0aa0600351582042f11a90cd3074b0ef0120d0e21fdc65528c43a13129faa509933bc6aaaf565d17860b293611c4259fced010090005000004100000015400d8c48480173b5a09a09e0b61b7d61118a16000410d15ae88073306020624e1b04da0a4e0430300d61f4d58551809c3041151f352547dfef1bd8449804a4e11f052c0840220840024780202ac00f4d6859014100921443d63b5281bd6d1ab75c05c721182670623d930aee7b151c03ead1442ee7eb322631bc63c2044a4e3a8761),(546,[0xbca9846375210],132,0x8171a3f2044f0465e2d871175dd8f1b9930900320f23a2220c55904994166201588f03088e050095423a26b104960145022bcfb169af8bda471a53e512b629c1ced43dcf5ab9c507905f0807aa05cf5db58774c41140521290000001500a0210000000912c60ea08c6b79e8b227e42161c6dd9620362138840272cc5aa83312cab09221e0b1812aa06800e4602148d481d016142020844100b12fe03168086232029c9228fe13bd8a88148c2bdbe8bbc8c5c7cd34fd5558d0809d3264aa4161585da345337e127a90e7c1972202a3dc0108a49f108456b0c30bd2228192159ea780109eac090081202e071eac8999c35f556119601987b86bf44daf5f1794341f0eeff81ba2c582b0136e7666d3ef12b3b2c408aecf0aa7768000000404000901000001110001010005032440ae2d70216fee5b04649922e61e28045838521d4028dd1c988a166c5829538320e2143f2623a6aed44ae4c7e06c88082920080004d101100aa40014044e840c2908f26daa324924d044a352b71317b4f69459a5044a06b408705875e242a10299851c081fd658b1347297c4083180002580d306ca008d02198a08803c0a900004e090cf115fe12d94265337c80d021f1c801480a27fc0c2d46a677063b72102560b82f644ca5721f8715a56a950bb250160f5),(518,[],123,0x13a2c41fb0682668b4d040eee1318b5784914c0133ef01c6c0440184c31860092cc21cd18216c503456c072708e1dd71bcc7a93136deab9119f1e96bad85b32ee3691887e1be98956f6c73e60520289a800830068422000000a403885042e40d30381109609f3a7e000986e35c1180ab841084641208da2d04508c06d4032b000011288cc42c0100a50a8b257b90076c04d0824338641ac30e0e3fc3b35e678fcaf42152337276efaa4ea079418d050a924ddc930e22f0709a612f470802132d02899e6c92e5f149e61c0e15ac31564904c992e6e204488807f0efd9eaffb3a0db636e6d9c2747ccf3bf042aa46d30e3245e579d568298bc81938d2a597584285900284dbab12808013220481020300c0000000000c05815c0a2505883381471ab14741d415383721514c18c3838818c9f7cec9c2bf2a9406bc9364f864197c91d2ea2880000410090809100002002100204000ed3b59dac83ed1dc130663c0b303593b9b6c96d29a0a2ac4f7b20b0c0412fe1d491191b671e0554020701c878a2836815128004b000a38d042c0000108292084923e52135a908123a5035458198dcaa3dfa287b6d7cfb94d9f775d192cd71fa828cb619f4485504e338f1),(515,[],115,0x489667449968249dcaf8147c4caa034c00c42008344b08983c192410108438e37150200416c8a80c8019f16d62e05b41547eb6e7eceb8aa7a97dec6cc32f88406ce7855f6cf60e263080000014c24012a2000682000018c7efed2d2731ecaabff10a958bce180bb65628600204203204e5493398f8321b0057d8300414228000640800302c959500e1db4d188874d3708d9e9d96037f39b94a8c87d1d5798c69a6b664474d9456911dc8f92cedf018211fb2a00f2941266460c40b48ecf3624d823c8692ea1139815e91834ce5b0497881013c0e971e49506832866dcf3bde7c9972f59d3df41451c9ae9c4776cfae2727e62d5cd000100000000000800000020000401adca84a9945570a63f115adef36cf7e271d8248d505d399c2d2668e53780374baf9df3811b6bb6c5cfa0548e0c0002c80d108800000016005a4e101f44a040144c5ddd4add1f24a081c25cc007882c0cd4a8b422da85aa5942e4dadcc139b89844326c200203a12900110c010a210428008405930ad08ef0ca4adea2d7787fe56397e81f448b2dc25fb6132cd95cf7351ea679369e5f667961e168ee090)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34 : ∀ P ∈ p34.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p34 (by decide +kernel)

def p35 : List Part := kids [4480,4192,2320,2120,1284] [(322,[],104,0xa488c79bacc09ab6f304339ee8121ca04759a110211f9098735108821320005e268ac040470c8e4231e8082d8e642fbb9cdeb1915056d9a2cb5233314adc39b22b000080054109084050081882f0f42c54e894d2a2002fd6204008a4e82ee01ed253a8ab1587710558693104530991440a08a306088790487b2cd62408114448b95598a88f1a703f09860e58d081bb7bc00389b15585f49aeb1526548c24b8d4ca045c19311293dd51558a855a13e0ba2ae31460d30f34d05298a6365ba9f094f159719b2d189de316cd6d08385310bc9a65b24faaee0b3c0e66c3213e8000600100181001040009040043bb810ee3c4c85aa0d254ca6176e2969af504801028cc22234740e113906745242cf9c5046246c00a026f189680c400220c010020701010c56820229bd9022a5737f5898042412b19884c92b0d0bf6b848e2d49d970ab2fd5a6980a345a0408000411094f90402500c88450f0c5d82816102b99421a89968c5def3013e8543c778815cf4859410c8be0d6280f3409),(296,[],86,0x3b735f5d4801ae56ef4eb94410886047491988182d42c2841c48e21b98048a42d916fce24e8374c8146a698b2b0872c96faced8a421e0080200c410080b44308105c6a654e585d1828f10cb0101180330f856430c03e1880cc01e1c09a3204018000c4c41810c5041380295dec380c14fd0d3726245062c8011b0a59da3d0839140840c305453f7accc4f3ad4c9050c8a16218477441b294db5081a9e4686b57d2ad8f59b63a913baac6c3a4a06c47e682212db653d453000440c0602102000020048464f8622b38659dbb42c353b14148896dc998bcbc902c27096380036927d2e4210c000c028414206820435a4b7ac5e0a3a07a477049c6035a28d520012171d000e7d8e1045b3ee11a929403fb41290048858532063c4010610b304948a230260229b25f89536e56293ba0b2500e8596951a97e2767c),(290,[],87,0x57f8a96e5fe1fe171b6c870256c9d443f46399045c388b500013381428c8630702e4610e6bd0d70a3cc8980497d8ac8092a6b5211f5d61000002101010080086020cd6fb688a19996f4ec3f2893e034004262d44c5e215805680a30c060049818e004802368006d33444780029b75e64c498a326be689bab15782475a1b96d24c2c27a8a2445b00e8d8e455e7449ab2e762321cce939b7a1613141615ac2d803310b40e2a8444ab1ad3b71f30cfb341137ee97fcd015444c8f0000a00080480601100080b6640d2c856550e011ae161e0178f874c1022320d104d1689531082247d1772b3002815281008820644012129858482844048f332743e26118054af88f0e46a1008ed05c10d40ae3bf8b91bd144c32221020010404124087028819cf25dcb5f00904b0d14f4f94aeba4ca193d2d44948ca0cbe0029cfa0b),(259,[],71,0x28807dba76a23120e7b0000284de472b108c860db8a20230a14e602e14ba9d31f61883553bdaab3704f418f7c1330aa2180a20030f0111c8b2cdc9b12020e10054670d536231c304058101010a408000f1847df9d4e92eeaf5c81690d7678025b60480a504303402de7580b87346e6926c7234e8fa21cc11530112200c829848c4462e8f6a1f380d1ef1b296a2abe9dbde5dc68056effa0008800000000000003f20f97126d3d0d97c1ed91d278c599a89bc4501a65cc5a7ac388000830001000000208068613cc5bb65d522ca6cf2e65aa896b23cb461ce34e60759df4b504010000320075013184dde0fe11cf101d004386dd5d95750a0332d91024442d3c49a3),(208,[],46,0x28e2efdebe6c92a55d780040b10a8a11c4b4ffc203e51dc1aa3969795a000400105013dec7f3840da05e9cb888521a420851802892e692b8dc1baf0af190b9b900fd5e8c4172b730a306415f320b241631253f58b278cb04ab6e332bf8829518d7c40008004020128d018eb34f15e361d8d0a806e54d8013e24002700019a036f2325610483dc0e08c00d76a68e66c7e4692899680d6e4818820fc0eb42a25a5aa8e3f4aca3c4e),(196,[],44,0x938c32e2bf41a809401011e5650850404c23c69106360feb78ed2d0615200000009c29ae1a5ed0204e4faadccda24880107000133152508962de1011910c15453c12337cd3e6301ab9b21197f3803e35246df4eff999e8b30e76a8f6fcd02104080000404c800b8ed15820d72a423843867c8ab100205a004882359851b25a8c48811500826671b2522130482011e260d009e441c2c183186560d2dd2c0e08c),(194,[0xbca9846375210],39,0x2944dae0382005044e55099126030714d8ad9ce9f2a7a8d86c048c0ca72252e706110dc18dc1620a09dea0004144008e301c77e7cd8be1e540f3205000764d3f586336328396c04a2b9ff05027dcdb70a5a4aa88000900806d81acda3d9f799310c0ab08230220001000220b80476308c5c8a38e432ad1cc0210a014d04508a3d24e64ad218f3feb72d098b80b2),(176,[0xbca9846375210],14,0x3c1b38c214e2478c782803513c5a4831c919cd70c02d96803b06ef6031a20b0302064b4d314300716a4ef08e404884caab79c6),(168,[0xbca9846375210],14,0x3a5c089e858257bb27201710880c82e440436f1c150f243ba1f1ca6c17ce120225589aea1700a0b00511950f14402afd2bba87),(164,[0xbca9846375210],12,0x17060000b6dc5fe428190004200d11dd44a0a2d68ac16fa66ba000c68ce8f99101ab62ce14210003b4580c6),(162,[0xbca9846375210],13,0x136e130223a4f0243828348d519abe2a0b1618f1356b9304d23a675210003d484a4a70ca610a04119cd489138dcb82a),(148,[0xbca9846375210],4,0xd61d02084a18e45c625dd016e9227),(146,[0xbca9846375210],3,0x330d1c027c31f09d54517d),(140,[0xbca9846375210],2,0x28526510f2c841d),(138,[0xbca9846375210],1,0x2410307),(134,[0xbca9846375210],0,0x0),(131,[0xbca9846375210],0,0x0),o 70,o 67,o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,2320,2120,1168] [(1064,[0xc9ba785643210,0x9cba745386210,0xcb9a876543210,0xcb9a658734210,0xc9ba567834210,0x9cba537468210],121,0x15b4f41a22c8d08827a0b39d695b9b6281221b01982305c78dd0ea170b08ce3e4a7213324c1d1009178a80607b197bd6f82ac5827a5b20e034271702d8b6073f57502c8dbce0ae14b1f704cd83922220000490010230521000550038362c8a066890171ca3d08648404c00082361ec4251f8b10100306542b80088a100ac881a123100020874a0f02b99201da1b290d2405a8c5bc1090301537c5b023916d09a4c486ae55465a9c08adc20ea2234532468a7e331ab590dfa93024b017891100028365c8a8071c3508f97157093325ddd20b019b87f12bcd051bc8593e00655464045ab653a0bfa4cd5446642ad7c4037b7246b42f4d48cd80c520d8bb6e608a6453800000020062000201404480000010284b80d63bce16f4920d1c294fe20051560e9c2c262c957008eed50bd76b6787655aaee13c398e15f5450033d5040504101400031096000004102c08056445a051137c03305e1a44c221493e88281bd0dcda00da057760ba6471b1c8b5fb6232f9b5e9a9aa6976b288e40110814004090ca0439084a0d0914247008950e0991806d027b02117a15cb28ba7d43e139fbc960dabb9efa86579dd8515f7a4ac60921d4a4a680780f),(1060,[0xc9ba785642310,0xcb9a876543210,0xcb9a658734210,0xc9ba567832410,0xac9b746385210,0xa9cb473682510],143,0x62f5c461223ef572d679214f839ccfc044a609022ea510b02984e58850220284a9826098c8ba021580198cd600ec4f1008b684633048660c0c23544db91918e08d8b6ba494014604716e9e787f1071c39d1382018ff7365f2168604088251101028083881346810304000245002082914dd8982c80a440121889956f9b5c5e741a40b1200034509400444300cc83a414d0688a25040804ba8129e30d80a054d58002570e20b152e40602318821a058a716505b2d44eff3d30e0235efda03963c65ce86466a642a82493527349d1d06c7230378a7793b6101c250c981ead15745101acdd12581c42ea56329b2d2114a041a2538a927e3981a76b076609ae1c1b151ccea7f15c665849692616d2d6c60f063f2d54ab0325543a8a0fb0aa4d21621daae828cc186dec9e793406bb9565d2d2000800202204242000801000282002011210b80984b79b81872560825642a88e929c4251e907b30e24a8400b14b99316466cb6c110cb14033a6e41484ee9e3df0bca32b04fc56640415506036009000004081300051432c01022450531902ae84147a40f995c7193082882bc68aa07524dc05989c6d9205863a834ed3c54d5ac111b5e662f95de64c92ccaf659dbb408c008000a4c10544ac088432606c00c08648c2489cc8207cb4420240b6803824a81a51510c0b7a9c1686340496c6c74336648fee2dd6a149e9c2db67d31a189b476cae13e9abc),(1030,[0xcb9a876543210,0xcb9a658734210,0xa9cb483271650,0xa9cb473281650,0xac9b746385210],147,0x103522df99a3745b950aa123b8398d3f7bfcddc982d00164221d7a04120a224ad3404849700047044a534ab010935cb623048495d0e2c07c7b6b13d062e168dd8020177216e59472523fe03e44b210620647bbe13aa61a215bfae0200104104500424800042201008a22184041c0425650f15df0107b9021a30fec1b3c2691075331408600c0669091842581e5500498d0785440001189423c92a06209422200318e813444211d04481208208821ba97003ff9822500434a2bf1214a264e89035534ff638b6742bb07194b3360638eb9d228661944480228ca0335092f9358cc2c7990953abc50478f9e54a146124eceb4560a84c9851ec3c89d129d29ad94283d66eb83389b92b5d37d395e7611037e6cda7318e49b4bae09d2a26637ef803b05c59168486bb6c6136db67407d6c0910b3570dd41728aa6e000000800080024100020000080004000000876c5c681160d5044a90116ac4f10723c788a7c79dd54ba4e972c12dc64be64c75cb68e5c8a2bd6c9ea3346a14558abfd26a4fb8c1589b845001900552000804008421020a020a01643010b3cdcb40b83a9915084994a4b6129500016e18d982e284344b40a5e622a4d2f0d0b20b2e7d80fa4705a1a267daee7ff45a40916fdbb02e0919004131450c142c054040021a1088402828941f9051010c18605143730e30bc6a400a76e88273a30348c409d722a7450437bb5f7838c812e54a5393152d4dde2893f77b0d37968)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : ∀ P ∈ p35.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p35 (by decide +kernel)

def p36 : List Part := kids [4480,4192,2320,2120,1168] [(648,[0xac9b746385210,0xa9bc463785210,0xc9ab785624310,0xa9bc483267510,0xab9c476328510,0xc9ab785624130,0xa9bc483267150,0xab9c476328150,0xc9ab785624103,0xa9bc483267105,0xab9c476328105],141,0xcbf3e5ad84f8ffbe7c7e3e9d8aeeec7441042004d010c400cb6384490ae0548ac261a498a2490d494b31244311a1a89019896cb200f1b4f55bf269582377c796cd6c31d32b7f2f4525f31ffe2959f5ea06f54da9a9aef7ca0000000010200200029488288004a4101013de4a93701aee6b85e85a3a817c58cf147972a8b275a201541faa108dd0850e90886851a805004c250b3e0c8448808242a60845224286d5040c92220218dc892b4d8ac9b810246fde56ea6c4a8b0e4ca4602b1c91b61bb7e943d2280053029b41d1d80102a1e1cb113118600c8a6e0f61c244c5f4c4a9da919dfd59b4352b35222d900613c106cd42ae8e30218697370814f6d3d4b46a0ebae84d92f4ef3dec1840b1ea0da994bc899805fdfe77060ad102f14a8e642d771f6459b4e3a513111430c400002000091000040800000800000000804138404216942f28c528c6f8a05ea7e46b26367be60ac82a4674bcf03b8c2ae204af1366185ebb99c41fabb08f117963f6340d68a10011114400e4c0840000130841620a4b0422f76655caa011e393eca7618800a38100807931998ed4c4c510f1eb28354da6516d285378e1a0bf810389a37ca032182e39c14e7ad00041400b2c041e9461114040c4009118405eb025682002800814931460188c881100be262f626a9a252eb47c64ba761b16d482e4cca3e100c285f1809c1548410f25300d6344),(644,[0xcb9a658734120,0xac9b746385210,0xa9bc463782510,0xc9ab785621430,0xa9bc483261750,0xc9ab785621403,0xa9bc483261705],137,0x1956698c6751ccb8dbdcccbb2bf69ff83dec205c109a0b204d23682024a8ea03cd4100641014322049006c0a64c523825019582ba64b57f0fbfbfade446271f27c4b133badd79aa69f550b18116a4a8b3a490efbdede008081821840109021000c00801064194562ac172af391a0a5246cf8a9ba05002219644a159060cbd890213e08031bb10089a2b2806545002603409b6c060c6a28165b1b10b84c1432c0601c220058b80041a4405221428082f4a1054f59227c2e726696aac321654d4f1993bf17808c800aa23c2c58994df60126d22c343ca5604c29a12322d7f2802097403a30a05a1294d6d432649e8cdd2366268ba6b93b9d91db3e633b53cf4ed7895c974265ea64b54da14ca4411df6d502eba4339cb815c49aeef1355287c6d9a288a2500040080180088c812081800000080000456753ca072b9b392c24853866a5db8e7315d90288b0085d1c8b3206156c02c5d6c5a0a517ae2fc782c444d1ab8f969a64b343d204aa20c411050808008a401061028082430d8a0b9dc41100aad31801a6454a9c3cca06c53540a31281890d0c0359e208004f6122f5cbf0c3a6dffc08d4469d49b83c854170b208c145108624310461284dc509a5408002a884446388ac04010443511d3a24503a90480ce23d82487098f395402c4d60734ac66120c8f81652d2bb9716f2c49541970c),(552,[0xcb9a658734120],112,0x8f459c170ce69b490e3f3fe3764228d00840a1aa0260e1aae0042088d60aa78558545d060450096919774716a8bda4e0e161f3f2fceede3ce0590964fbc1e86b19dc9e2cdafc000121218000000320106c01850b1f1cc08e7fdae1b402c3907410341c8294cc0d20fa405643822c200460210cc822063044e2cf02018584828ab31694d9cda90c309dd64a0b910d0d947b51095e56116951f92233a0267346827fc27904016c67595c0e5b281804e488affb08a681d6426c3c15b3a31872d4245180ea0442346ad0ac4e5a0738d9ac86789b8f42fc9660ba9b89dbe3b8319b40a73b4ea6b8f9df1c8803029d8a510483000000808981000000000804a12c4c35bc58444a8d153c02e072b13c5178503d1224d324e9151659c04841703314107e22b0ebb10628a0040813000b400014208000346242101440c3049ad7810e0da041845a120380f400211f03544f1c8980c4b20ca4ac37846349c782c0035f0886000010384220d00e951210a40741f029c5850558206028688a5bafadc242955d772491aea32097bb861902384ec5b5cb23a1501dcd56),(548,[0xbca9846375120],124,0xea3340f693ca249153a5a511217069043207450a8c97ac07c41008c280094a3c0188a71136053503a4050085a2625e2dbc28261ede83576660bcd93ec613aec9acd9e082a7cdbb646bb46af92422600cc820a2e41100800a201050080441a320557411848174681c2408d8552889412056500360420815dd28a93290648600c8228084205901621001120918b119a345d59789820e0054406c52266fa166e7dbcdad7f9ac0b8dcb4690e729c0462480a0333ca53009d4ba14497923e998c4c41c846545d805244b38b87d74138334b91c220800c3255a8e8206cc99b3fb57fb2a6df4db26f4be0c4a505bb66db259a41387fcca88f8e50b821bb156b6fb309bac32728a8a81690e0020508142101041004000080408041eb5e2000094a4e1a31bbcae53884028369d0b5c19a6693600339806f342e00d395032289a0663e90b4de958ae761a180200201404220026000800280a204615cf95b89d21812c95dd3a80225cfb26a8808aa01a80d408027078440456a28f994cf1815300e3e97092dd4ed1fde2416804006158a490049871c0600241c8e1652021c22086e12210619175da731c69560da412badb001381680b20904b61748b402ee5024db06a89d8cee0),(518,[],105,0x19cfc9634fccf078389a952a6f48c196c1b4f292314d0e1425c04384009221009046181874080212163629fc62a04288153e4a63d730e786216edc8cf288f86c43a90402289545000800800200220028b28a20155d529b0af2eba453cc350100000d144c920515d419e671224a68a0e8eaca83f09e0064834652c9a40900980a072095c785dcad3487d7b71ed1ae44d34b0261ed6a2f42766540a9096a4842c43046cbde2b8baa9ba0f855644324b9521dea3c2635932530ddab49da798ee889fd80b6f45925153b8ace6632cc89e41c9b65a79ff549b65ee85fc2cb1216c9400404200444540000120020800940b828c1cd017f44d699c02903baea72dec6e2fb94d149e71bb9bd47129520216edb4daac3cc5e648200211000011000104040a20c3a18a97711582204e35d9c8aa0c85e620b39d922b40a2461013dfa46276a0dee245ab8994edf58300002100931c6041808804c10e08f0481f20200c8a1d13819016cdd33fc234d90757e46bedaf6f0f43a0dc2d9c72950ee8ae02c),(324,[],85,0x7a8fb3e0abdad6f53ea2f508b49ab80100082c201854b85b082611e8b61c190765b554026a39f52ec2984d16fe56846372260a9cc40c0420429003040024010f9cde31817f27d2600f528040366b08bc24f5c222800f4aa048003920d300b421000aa00f40323122221af871ed5a01e6b4e0632f6197a05a494b0423bc2897ebd949cd8525c2910a8854ba14d85905499b57cd704822bc70d67b4631d3df822565c8c8837238985b951009680a79f0b84772aa3fa1200008800c040000c00026023d209d16cfe7f9ad9aa6af749d9862d4e3040558b47fec96e7f613ea3e9f1402204848c40c0000100b590491b899d604ce314798a103a46c00c8aad5407c5015241f9da268a6330af4208ae205028c19441280824aa04245ca1c259e00fa5799b42c6b47932905e256f24012d929c562f14896),(296,[],57,0x63d356490af338a2e15109cd02922c8d04331946b09de1b4bac9d21ff6019600ad3d6db20068c39c28000067821e10c95e5a41a0480071211a01a8002ea00e0039207c88a3d8600c573b4c4f66a764e08c35b0043e60d7786b6a24c02b841c38409b8707a4245c02a9a71d6a3a33390c19f9df3d5b9996f05400001100a002002adf5236a464be3d37e29015ec23538a481500ec219000150621420407ac845848482d9f69b00062a61c3f5c2a640c5303b72220a22980d488ece784290600280b14299bff84561827628084fc369),(292,[],63,0x9afbca6d3e66f4c321da5ca00182a711340806a19c18a1d8e41cbf0dd597f848d617dd57915f1c48d083800460483120545007033f0f92cc09e1f18a404c3aa48a7022903020b8b662178a8b0c329ac1111e4b8cc7969451d006057170f744c5838ac553845498bc618aa430d342dd08363e5be49a919b015d221dcc6a0ca047b91c64855f8008801502808200284cbe049a48429d0508ce28b4f8c7c00abad844e8f168f68030a86582222000fe9404003a831129902c4600c037220a00b44a9c178c3dc0a0c2085a686e15982e22a2480321506c771e71b31671de2b81648529b38a43),(262,[],51,0x18ac2973faf6faa503241862088b1c8264c3386eef662b584ceadc8d1a5a6efc082403e9840916c93682ce08155b2f60410c0a8d46033ad3300016100820901836fb4539a43c7c6114290660a0f18db78b3796a76aee5bda654902fd28c447fe8e02d5788547c0b5182f780e60204440008081929254030e6c4b1aecc8b46da502d9ccc3190100920000102a1085b4ea5c729794a646dc18139c2d03cb05d66228204f80c8858238000d44c6244e47a9d85c1896028aa44879),(196,[],26,0x1b66ed41108ab1ba0c13a87669ebbdfdf0810000909d49234c79201c5016b84153241d540c2fdfb790ebe409850215204345b22b39dd85400000017744ce3a5727578999c00a2301a5261a1f080236fa8d5007200156110cd888d0a82748a),(168,[0xbca9846375210],7,0xa721a8014060d83419a198677307a218e78021184b61012330),(164,[0xbca9846375210],7,0x63001b52b4134b84e51a44d285e60e90c0824d410888194dc10),(140,[0xbca9846375210],2,0x2c23c9e38024a25),(134,[0xbca9846375210],0,0x0),o 70,o 44,o 38,o 7] ++ (
  kids [4480,4192,2320,2120,1160] [(1072,[0xc9ba567843210,0x9cba735486210,0xcb9a876543210,0xc9ba785634210,0xcb9a658734210,0x9cba547368210],132,0x7343183e4438c472d9d9027cb6c743efa92992a1230088c28cc125080a200012c8200454a44f426017310d282c18148093606823b2a3c506cbc63b10983ace7b163e046309aab132de64d6be3092ddc857bf9000824f50c02201825109a100601c642113b0830801801c25088605e5d17a091c4455390085015c3c040e341a89990201c888200f0810e6b000ae0416056a640a8092354b0a4831108d1506a0888010a206069c8d94800cfc50c6970d7268b7a0a519049c1890aa81c08a653a2c850408d385a6279ec7a4620bcd49a6932028c11c013fadc4d78698a31e2d8a87dee648c205124cea808d1784f7d5f870f53aa8b0c9a4c85e57afc509314b00e3fd31c04033a6bb9e0798af2a4144f09b279c4004ea37a8934108040000008042000402000000000000a1188bdd19624a994e3453059574ec862a0341b038391015fd58fd5b1c58c57a3e654e0c684fa47b423490cf3a61e6f4d6480a000480002201000a9030020830860047115d308f3d8668d552548a0a34e38f81803d023662c8b4501446c98c460441c943ef3e06bd3d4293cd80dbe9fa453e13208b9f0041281b241cb20000a009380818d1000283212c4400340ed8112300571e1225f92815da9bef49db1c91806b3b64ce1ca42401a10e0585520bd0e06d6c6e2c5),(1060,[0xc9ba785624310,0xcb9a658734210,0xcb9a876543210,0xc9ba567823410,0xac9b746385210,0xa9cb473628510],145,0x1874d6b1e607b0e3e457931b74dc5aab483f580d1c70e9072b01210209d82140a102eaa1d17161c7014c622d4b4ac11206092e1e022f0340ed060aadc7812ac8087c4f9b0454ade795886aa1de89a20edaf02afaa2d6aa464b33990013246004c080400010000a210430202478bbb420ca6484a38fe9d63638ea60a4c32dc335d2022248ca1dac1181e84430acd29414800ce4a1081c61454828447146989409610406f005294a51c8545babccc55813216a4109ec04001792fa93d25bbf5817b61c301cdbc8d516b442a8f29ac61203b6e425491baa5366a089431feb0e3296039065e8ab7932c784b5a6b20c0500e97756d631020ed806828956074dbbb00c64ae242a47c766b46eea4ed1d128d0a22e2972b2bf8ab3d7c0f77be40ba7bb4a16d4e3327f445c56fa5890fc585e1f1fc2b099933018002080142100200080010066800026200381d32ebbc14f63ac48169d76400426086414104c471682723873c0d08f2f62020784378ce01d3809750a5c1a1daab2843120fef00a580001001d200420901c35105012041288604022375d90499188b451e050014201248203cb554712f886d4b69a906229422854f944e245e9a0714a043f120fecbab541795e993afda1c2011243011a1021860042c2381004114842166046863d72a3ed04f50e0621b34cd259800786a430981be5ff6aa7a924d9b2c40ba1ad50294da5a8309863c51887638baf23fc4c350e)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36 : ∀ P ∈ p36.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p36 (by decide +kernel)

def p37 : List Part := kids [4480,4192,2320,2120,1160] [(1030,[0xcb9a876543210,0xcb9a658734210,0xa9cb483217650,0xa9cb473218650,0xac9b746385210],146,0x23ccda992444ad5245ca8e81ac1236e4c466f7129049a6200d940918620000b0d4148b40600a0a2d0035dc98ac99c60d8d538a708c23e23174db8563968c042209657ee2f51a748308dfc232ed9d6994ec1bbf3854c942f0d1faaca10081000344002000080122442101631110089a002cda203304d4bd11826cb0bfa023bad8c8202f45c08dc5f691648c92a04cc8462ac404106362bdc025005924402002d12080045d06938701100f26b420208ea58d0a32cd2648952a8809fe40fa64abbc6d0cb348c09e88653d48a8586054b788c320540858f681c35c360aecc1e4c33bc604c67ac2dda5f81298c228c28eb00a27b8001fcb0024fb102029c1090d480ff2049fb86accf92992196c231782d30231704578ea30c96d3aa471bb39022928af86339a03dbdc12260245b34dcd1238817e640da756a0800000230082000000010300000400000410d1177a0126580c5b5545962f6b46217d2c696686099cc4230f33e9738446e19099ce4b1ec101a613327156ddc82ada90ab6281f9de03b004000064448e0c44164e000204150100ba0006d29f06c6d0180cea20606a20eab619c04e3e02d71812b41c30360805d110160fc58417738b2a0a61a1ce7643c0aa5381461393d5e8524a1200c1b844640261814090202180c9219240217e4000e680194111819b66768e40a389a2061d088d6a306cdf6ccbb9bd92e0b9ce5157240a89c53006ad5e1dc4040cb86829d6011),(644,[0xcb9a658734120,0xac9b746385210,0xc9ab785612430,0xa9bc483216750,0xc9ab785612403,0xa9bc483216705],139,0x5349601bf6ee273daa0b69b47c53ef35f47822402625264110018230af598228c9088053b00a39501095550401ea000792e400adf2dfc02dce11c6ee64fba346d9dff23ef637976e22f5ae1d72695557a9d1e67ac5e757202401a14008000405404044000601808633b0534306f258954d42f1627fad29862d202b231958ad0d65226a50306f0885d905a400909fe0494874150c53084325e2630014348c24034600006156008272904381166410847caeec1439f98314430d57dde0a89f6850e47a03a69900c11e122b8903330fb0264852349ba0fd1b0a4da099af049b11b52a0f00227541c5c722338147dbd0be34481242c22d08b92fb080fe8e087863d0c0d492d36689f91ed28715182a82760d69417f34b76fa157c2c2a8d4911bf49f51d9a4b4d687dc21000840004210023800020a010000042100de04f64df4ad3a20eb611e885eb4f9121c03e4580e820500751134c144722ae422404b670b9cd44aa768e3f878b29819628c2b6e0200088002012012200200001c0000020000197284dbbfc3f92be12694b85674e939c5255ecde6d01921874ae49ed081043651ebae4ac76026be75e95bac3d27cec95be79be4340102180089800117884c0283281a701c4945cf9898c443428002401ba20a3090c002385612aad8a2770686c930cc8a0442038a007d398b8a291a776c1cd104d63a0789bc),(560,[0xcb9a658734120],117,0x199b2c6d56767f64d10814666288b010122443804d348080601421a970643f444002548409b950a648f22464d277ec4f76315e3d44fbf3f4881d404530ba3f0cf55ceb9a17b0793d0ab00075000a2018448000446205428013c800a10e3108db8bb8c042454bb4020015444211ecdba1c2653025098a0106c1ca046700c4700002f1008ca694c1d0aed047d0d450474872b386c24456ebfd1eecc3f0bcdc4d7b36b79033708c3702eb696d0e36c2d827459aec3fa2002769f4d72b27f2b9a28092ab8c754140016118620342b0123c15eeefe6f1649918df3b4768a094f452d842017d8a2ae823311244b1bf3310dcea19fb82534c7bea6fe1600008200000000102040002201204feb6b0126d5886002384fd6e7d6ee2389c063e7327389a6402c026e13c270a65ab304daf49f34197f11059106610229020410213021a000511022487486b000006af60ea2560d0774b461bc11b7344a00b17211908b11479b5cc96317210a62c351ee4206e564385200001424431b89820e8a00b008206319b14419830281c18b2b3a0efa6cdd04030e0ac643208189f0093c21494f776137014de07081034c21),(548,[0xbca9638457120],119,0x5543645cef7988125e992138c816ef1084041024080c12a04239846031e88294805313c90312992808a1218026cd7913c055e1f43575198e004b85cd0eeaf9b0fd3b847b758fe89b8a5aa8810000284083d0100026001000000c5d595c8212f0129011903016293f588215614c296090a75965ea3846400c130006681c88cc0300260201c8064618482102406645793ca3303c20a3bfde566b32e32a583004fbed95ff1ae720efa1a2010528e1e319ef6a72431a6f47fe2e517406b8934ca1f157e0e965017375c275808af148c44d4004607cb5ef44910cc95e011befb630de10dc99f4d3dd1798b85036938ba28a22a62cf0dbee95e5e4d9270942480d0c8100010040c80020000657042380a6f4139923166580af1871001090c88c13e5b9043c8e8878efc482ef45011b83c776b0412b102667050788c119110008009104008a10081e0002008d8812c0f69d6462c101c1414a52618a0380cc541a00308197978186f513385c8bd2384e1fba072de06922d802409d54540000900021200c609384aa040500156a3850d1309fc1249800926442068160244093a6712566868b44723f589324280ade642ba96ad08),(518,[],107,0x5580df2f843483a0109751877d8f054004bd3d84598b71103323681a04d1200847504081cdf80200684fcc1935384ab6a5fc49a67d13f29c63b741e91095b0fc90ad04019d000210005021020120200505880c64986e04e0463488e1c604110b21371600a621f60001568220a01104aaa001881443484408894075d628801246d051900218e725076dc7859eed6fcee86255ee74b2e42a51be63b0f2347ccd10b80062e95589129153873423d789ca364890a89ed540192d17431e843e180b0050b3a2f85d1de6bc9870d13624143b216cfcccb62429141497efbab6f2f398e69de579c80001410010003400420000440054f4154dfd60912fe5a9775036070d2269180465017e5717ac812a305852064547408698c803d0281201080408310c0004804642188db41e3106d9862749425625000d374081e45a0080dce9cac6241517ca2ef2b2ec7c21ecf082cfcd54888100b0240882a04844c42e0b60a713a080220180906361181c0deb936bea37eaca28f73d8117a9c32284801010a8bcf2041508d2),(324,[],87,0x14868d08b5b8aedee646dd109900143081130ec00242de0df6140c0cc9220fda22993cf6ceb0f779f5883e1af5c60865e74d9373f421d5212204414042588000012410b875211d6900bc935d8b7b64aaaa88b610bc539010881011461586283c30f0968ecfd50154b305860411cd724824b37f2e7bdde1d731a9a540335d3a0c1cbd3096c99449a046081a0ea883b27cf6151f61c84cef08ebae2ec12095984944dc81ad632156bd5913f42c4533d347ebcdf633992c0f364e00648124408020800800017812f8b35485ae28ce002758251b48080c68014fe5be84c1e6c93288d8319981e5401a000212a84c08442a056c48d9e2822425ad0021487b94be54a45c8ddc830632be64af49b94de825e8359809004d1110833b0020220364c24195521981bd9c91982d24256a753433c071d1b424fd320362773891b81),(296,[],69,0x4e40442978bb97c83d06b7dc8326c5f54214ca0113a288c0550a45589b9f208f40cd3b7356bd50cfc0c80000540008144b102858cc0d519855a63e92de20002c9a883a253404717619040c080409c8500f044e89a7d5f82cfa4b687f923907a2724910875d591183e06b3121188d662105cd016f4209b988157b287da18ab1042ded73709d72f6d97db34117ad56e2c78b87410008254006093405512188006ecf0456a885e556297424028821558e855803e587a0432c31000880120634c0045389a937448b60302296a08d304e1a31eae39618e241110614001012044215c6000a10462c45cd41ca004cd48036e52ccbc220eadc6eb7e901f),(292,[0xbca9638457210],60,0x22279f5849fe3011052584804b2a624f29a605920c4802926983bdb5bea611ad991c4d69f0ab6080abb110403c4912750026bb08201f4a04042ba8820b1831152204c24b0628e4288c33430e86d3d77d436d1c586683d6e6c904be26f6e812a60ad123109c07419c421c6301d02b55906e1dfc0bddb5fc426a9a411d3df6fc5849100004e000026244d62491b30701a46efc2b119b1d582047f7008d58c00d400084000b00c322ae01905501a772020543b2247d79090dd9b0002cc886018008240400561b638e291292355e60bdbf2809670397d5c519601e1),(268,[0xbca9638457210],43,0x7b53bb7095c98098d2c1a0862c80830b1a43d337d22032c7d9123108805c080b8eefd45ac68808e4861d800c8a1480b01a6c1441c1881fc99d3f4c59d2e596e03963a5af339941034115abd26265fcdae6dc2b29683a1b76ad78546004b00601005201271ec866ac1581089771075c787e0400000100a7469bf948898bbb256b853b29119970c9020810814895883cecd4d087d86a99d0deba352e5b),(262,[0xbca9638457210],26,0x5ed308124130826221873abb3ce4f803024090334dd9c200329829c83254845165614908140e01685c2e7891aceab821bb827f41a8bde1084100304506853ae14f1443b872e1404140274841481b3b4960004000064c201737d73f16e5ca),(176,[0xbca9638457210],3,0x10790a42f1f90a1215062c),(164,[0xbca9638457210],3,0x31888040a77e702e00e543),(148,[0xbca9638457210],0,0x0),(134,[0xbca9638457210],0,0x0),o 52,o 38,o 7] ++ (
  kids [4480,4192,2320,2120,1156] [(1058,[0xc9ba785621430,0xcb9a658734210,0xcb9a876543210,0xc9ba567821340,0xac9b746385210,0xa9cb473621850],141,0x13abec91a3afc904baaa05a1028508f4785822001216d0c0e011401480c06230f30855360c5b4c093888d2054a42c1b08270672d414acffa955f150f0bf30aac0002d24f48af0673958e5250f1407ca86dd4d85b3dac53d4244340140000b33800b1405c022010e0126a91207b4a8eda46062a60480a4c4d20fa0c94c22e8043aac1201bd20f408e43e046f10000800c409486342811b00412c085e4901d0ffb138470508c143e2001de08fa504152023c6c1b3ec3b7dbf0aa98e34c50fe61b9b172111eb84e5820481ebed1c37cca494e0d02c2362cbe2db830830a18db4001ad9832499077dcd10e7277e78f8c0281a47f0db6699210c3c7ad984386567b19fe7b884fb3265f2d59d13362e9b95474c91d77e9df34367c0c7ba29279c078c2104934ca88e124e6ce2bbc6001081132045005000000100040080400001d208d7400c52146c381ea551c5009de7f5fa21c2b1078226c04889bd82c00c812588e2de44a8019744a00508bf4847c2b05a40eb700104202200000408000050100c10201000a76688b20654cf0b931c953c279d48be23cb4ab2c3c1351e50c975bee88a7cc8a3d89fd1ffe0433a5e1138aed1f51530d115af7c6c08f3d0801c810081ba00800514f120021591b0412b88127159302c10e0c51066ff89122ea80b8181f52d140a48f91bde115e461884ca11ea5324f4c5130e3c5450d165b28e778)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37 : ∀ P ∈ p37.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p37 (by decide +kernel)

def p38 : List Part := kids [4480,4192,2320,2120,1156] [(1042,[0xcb9a876543210,0xcb9a658734210,0xa9cb473261850,0xac9b746385210,0xa9cb483261750],151,0x3e1314a78080e02f9e922d93c23102977f10496b4104860810408448b078740213a2c0d3073329488421cf456cb76e970c155b40886441d00bac6758404e03044d8cf09d255522c592f13321447fd6460d0e89edf0f9d958ba140244027756c080281082244048460082000201904128003068f489007095036431f0b90d7bfcc34101b084145a593c336af4000020c149758188d81aab2ca0100600ec10230080228c634411401c213c221dc9c18826d4198e1502472027d439011c03b042de9a981f2422652bb0242334e05c7afa03236034c22468d42dc8437d9f8a14a0d37490b4a9a98c04448204a01fc581d6f381140895f7b6404401427a4d04899a7014425d2d23965c258a1ac0c6f5e6a320394090c0f901d7608c16a0238e8d20c6b5688c80425565a5b2444594dcbe89724517d7132f48566af360e574c4ce0dd7b04201800a00047008900628004024601004084659fc4461148105228401a1f144b2339053eb509209a2834fc03489b5225ae6f7241634c29ec586e13f87fd1036a06d8829845694693f55244260024820002800009108441200001014400011164a471ab92907e8cc0b139bff9cd9d71eae1045568268910bd02813ca4c05a2863e8a31ee9eb2948911e69f959c69b15a9456cf269d13f90004451c808823d83480000820050050c26721f16341025a67b84102208d859e65c852121016098369546422b0190d9437ca4ccab13e04091a5609411d13064847f3b7d40408bbccc341e87),(1034,[0xcb9a876543210,0xcb9a658734210,0xa9cb473216850,0xac9b746385210,0xa9cb483216750],149,0x165f402bec1ad271c5bc848bf2bd81a171a3df8365d08cc106381004b94840c72808d48007dac0003a80e34a116fc2249830c0248941c50122a8d0488b518ac78489c2a756bc720e0eb04e66d3adcfdebd0fd9686331b19ec933a738e05001a5200c50c0010104221001940000002014449284c31d49ea41335e426d1150d1f4f67a1c160297bcc0c1d89204145add125767b192926100c422cdf4a00219c02268907004640323fd04885e819058d70920488c32306e941142c00785d2bbd2063199c92f9c4fa33b35ef1db04531646c8b4e60da090e90844833902214e14d375c0c8166a4c333a67901e10490afbd9237ee2187eb918ebac02da4216ec0b222921107acaac2d9837d3917b294a0c396c9788728b89ea60f0c1c2ccac705791f7525a865ca016c148dd62c444e159185c38df8e777e23005ca1239e9af120048020000008201000000250080000101066d84bf06de04e04e51101f5e81f331de55570933cd61393a9152071e4508223f0e9c30a6370b2f4ed8ed97947339b159b1805019b990fcc010c020043124480000480840001280068941063930d102501caf6f4cb224330e0a1681b1606048b6c013b28d372b612ca5c3601f740c09216bcb3bb6fcfbd4ed820d13923a94e0f5040089276049288041d52d0492410448091300401036445d321bec5106119940a11514b126ed7f1ca498a8465551bf348242c84406f50f0e07de3ec10fe44b6f7017f5d98231e3ce528ef7ca1),(1027,[0xcb9a876543210,0xcb9a658734210,0xa9cb483210765,0xa9cb473210865,0xac9b746385210],129,0x5a61745329e1916975c49fe53103c7e100daa434285aa48c330510ba027448891a0021206240ad39c0413002bc414a920210cf7a6eaad2c0874857c890e738bae315fdd2b768979c4d49d80bf404660b48410002020010002201011400004400828f5de6429f7652e2cd76709406c1bd14c095767a4fe89d66239c227508eefdd608463e50344004a64c289e802010404821d440526187c5a4d160908281b74e42a53f773eb6e79063fd81c266e0a38bebdc906d0a096f33dd6fa04ea09dc456bb9aa54126cd08751308841b08330195e3120859196da7c61673b510303887451f514229888440ab2ca5f4c4f28acd6adb95296bbed65ecf494525c9d7524e6a993c27c3c71e47c5f6280f4fd94b8280c8d10012800002040020000000000180000011763e038a60e5679a94b9b31036651ed3b141e6f7483fd51312ad0c710e90c69cc0818ff63e6b8bfa7dfcd3b9882fc9fc01032882010002800804010000014080e67e2b988c2e4c23b909dc2c2d7b530c752830cc59b25a58a1aac51b154523c05766d96f3a08f78f58759b030ce46cb561000140629108940400042020000a60071dea52ca805921bcfdcc82ef05120fc1acd1af4f5b0936de8fec95562c9da5b83fcdcd697a38a13dccede53426f38c9),(642,[0xcb9a876543021],118,0x3ed77c0c7114ebceeab284e55edb60e4005527402206281fe0012d80408468cc8a20ad03620100647100ee14e85f8eade34ac00154d0ea48c9e68426f16276010d8e681416c7a6e8ff33000126085280608001422923030043ad2b24028036604a6a724a43514698ea881850d039b59a40c149cc81390b4001c0332081ecc79a125624b96900ddb880034010440084a627410a524daac373058f958aeb7cd2c420ba43f037ecf2b6e1001b548c82028882fd0a635c152c304907c6c0e23dce16c1c462a8ec96d72c802009c8d4d434ee3a8eacad2b76b286cac2454cb81fcf0413c8df8d5b185e85345dc4ec0fdc010ab17e7c4d3361dfd99541244000402402010000014000200026005b3ca90a441a9f7e10da1d752b4628c39014a496ac305ec97c91a9c802ee460a52d30c966bea26bee7445424200c0c9088180010104000208000c12a45cc285102bc9288f57574b1607d380b061316346c08d0bcdd22f0513dfdb828e7c6e9051ba95bccd7762c540e009008d42a08628205410220c0a7819105988a520055f2e0fa24706f291c274b19548b0a13a21e3db802021cca2b6ad8e102f4274627122756),(548,[0xcb9a658734210],116,0x173c3a4a7600e5a675274ff4c6af184694914c218b0c61112a8e0556047990a04209c10d296c40070a028b99b83612f97edc22bdca64302272d7b1a5c18eb556c9e510d56c2a8ec5700c0040100c80804000040000880837007b7654323052d49faa87c4084521d7a683906a25a34e42790525d0712810207019031092c69037193000a17665787c6d8644d106d0082057527d28128f4a4c8bde4303b27db81ae10dd32c83f782b115219daf67cf6e32172e062043df02b9764488880d000e0d0c1c73a8057092d9f74475c9219e701847a0ab0f4acba64dc47f00d2391be8923f8e5b30a8dcaef4062d0b223665d778e7cfdc35dba30a06000000b0081010080000000004199b54f124210c1e29714199000334e83400bd4433404d946872557f381d9f566c80221650a9268344d4f00000110394245a0400406102200022ff8a4c002c9242aaf9c8efc9e089c75024ec684821e14c2400c58be50931f203b54fa47662f3228babdbbd6a5548d28302002b020392a13120025881220787d6894d894210a8e1c09901bf9a6581b4f0c1e028185c1bb50aaa64d421a45836fda13f72782f3),(546,[0xcb9a658734120],109,0x2cf700f0d289d49eec65a25dd574d52321ca676139338873e0784d1006809000409004411c20dc109125899444710b5308630b0a28e9e829d9ff5dc77e49e512c97e17270002a0440120010020880500010068aacdc8e632015288b8553e02cf1e05cee902202d43c09624a4a200040c3b1d06fdb2e24d40382c810082920504c00060ec90f21a01546f7fd69d1c0b9274ed3a4b172f19920045a140c29e34e69a5d18990b075ae3a771f223c88a39d1290131fca2516de71af3e1f27928cd915c94dd9d4c07b6bf24c0423e1e81a2459e43c1576a786e409f7a47fe76f1f43ee20afccdfacf9e8040000a2000c0400dc000c80002049e9e863f69508a806751919786ad6c7163c84e867809a684d28f501284c2b4e832396428742aee9b8007024003208808a21e2723590078c5cd69c4183ab84a02c0a4200a4818488102dd345410163508aa257b1cecb9ed978dc75adac51e9c14170820024048042800085c8b9c5a04a8e58844bd9e00823c13a1038869a210dd6dfe5969f2e3821717b59642b9506aff01c703e167),(532,[0xbc9a846375210],114,0x1dbf1071c7cd26c581e0b13a5e62560bd8137304f548144b28e05a576a7909932012808188e43007896220362cd017459ba02f003b7ebdb400722a1615ea29794b2eef5cc8945d700180b00b004f08d01440520240afa887d26404e41d8140a222726e8448a6441301a10b704c8b7292c3c00255091f911744524950849bf0844428b880081824896d808258024cad568756e5ea20ecf8a4ffe07598ded5a99304301026417c022e049c5457a1932d7336643ae1924480466010a46d4f1e7c096b620291de1a48203db6760c640be0da4312b233e2120a6f823c0ae6e6126f9d2c5b281805afa891a623b3ae899b7e0efdc6e00200040000004200040400500064f916066740a8261a643ad6c0ff064311f93698aa8a879621223880181e86df417f78eea1ab6f657a30c444211104a2014000043860924a3248f320b0863bac2aa071e682083320a8262d249362d878182810800082353d720492a5819753b8bdae14e3c9a203282884002e842888a4840e91155a01510876a44c01dc54d6540818dc00dee39c1e9214c075077437c929be4e0facc10a7317bc0f0ed08),(530,[0xbc9a846375120],108,0xe98bd7fa855d311319eb5feac1222412fa222448ed8e10954ce4a4cd9450550108600708440320049e9d58445475afb92d8fa728101e85b35653a3c323b35a6c7eb88e090960290084804208010298000542295807769499d65b6d865a3ed2d295c42a4a6a09d588704274e2290710010446b3100482a004010d6f82a482b9040857b1413d82efc711d0308ba9ac9bfabad082a2ef71d90427d7ac99d83cb4d7c4926d942655040506230a6550358610a2a18b93b40a99cf0961c8b3de000be8660aa8b571255d3c625c3544d1f89887342653af9670bfded85147c470f0a7eee0818e3db5000801a45000000200000008042d0e6580ba72a2864f9f318c6a18a895061a2f6c357de96aacd2b954fd2a8198bb102a5168623b0838111a10000300000440000840320a0c4a17cd4036b030a223132000e825aa898426a5111e33938e45b4417e60937bb48641883b8e8b448c0240420b0004a480828501241401d3cb9103c8a0b4608607c02e3f76d43b5cbd4983ef98e4b8e09a00cbf6914aa64262a3711d095e),(524,[0xbc9a638457201],114,0x127f955b4c3c49bbd1d464c1e7edec80d92a6144906032704b250464140f402467ac59836202041216c47027b5e9cf8c9feae23a8c3da144b5a74b819371105587aa7206900460e8080300c1480708050041102a8a84cd7f0d4b0c40053c37a303c1181c152685114344040c20798e00421400025195008128208091ba450830ccaf699a3f429457d348014c15b3407859c69a8b20826edd2bcd04c49a2cd0900f327c302d8d0a08917610c9e4f18c4ff37684bd5332ad69164904d4f2cc883e36060a5e4080188619ea327f6c84f5a771a201c7380b07e763f8e994dada64bd796541acb3d4fa8c632a4b87bea9e019f2c190004020000a904010844400011102e906d3d03d5a671004ecc82f8a84938a987ce956280603901397e6260910060e140526fbb4a2284dd028b14020142012100b014402804f08420b34c2702b222d358eea06843de66a4d72b142ce140d0b1f0423065a545faefa4e9f282ffbc12771e8639c080814806404c8e1198047027008a0c8325304328cc3b908c61a22d14c4416d081b650142266a30ae29aed04eb63cc02ec002b1c31972411c)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38 : ∀ P ∈ p38.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p38 (by decide +kernel)

def p39 : List Part := kids [4480,4192,2320,2120,1156] [(522,[0xbc9a638457021],113,0xaeab7b4544cace79eabdf07c379b7354826402ec123491b941141650001036c1d48160802502041044109974b26287b5788331645bc3caaa2b7630324f808ddd7ca5fb7ebc7866800020402022201004426830804c9bc523c5cdc4aee5fc808a27ab005886a3c120540219c80400f00c454cc900e4863286040810ac84cac1490a778c084410c1f164882c1a81668592e7106d28572d05b9c74b9068b38ceba929c1003ee0c220204401af7044ea407d31e04c4ddb2b99c44a199194ac8d8c09ce0364d7d87880836a0fab4b81311800c1bc692b257e2986d3e15738e701caf33b800ec6e49bf1f85a6e0f8d6f9c51760109001800802200000004040221454b2682d7a4a807a4be90841461048d9c587f091442149918441265a618c6d8decc99ab1a3ac11a601b1800110404850010c0140808007440948351ad391c3709c1188b40800d6cc08e1c04a8b2459a1d4d44c2ea4d75fbe2e4eab983e2b907ff64f161482d0d30a0308a029821090184ca08a8000423c70028936c5a21010d8e44bf849184392b29980ae287d1c438807d7080236023088a0a6b1),(518,[],108,0x3d596003396ede3d4be1ffed06c688ae01131e859938003895be2a1751082646002400280004841d0f9594b304eebe1fc9a157be8b6119fd048ba3839e2c05cd3efd05820088020000001850001009350ac473650b3ae1467a5734aa48ae440043f120a4e3a3a1a1e2904a9400509600b91204089485848040d090801390625dab04b203a23ab250f543552dbfab8e7b05541629525c30e3327247e86092970c09e9e8a5d204fc42803986b1111ea3c892ce92b1957b0fad9c46fd0050229e011d973207c328f4a348c12203421bfec5848be8a3ca4c3a363210cbb1a94523ffa97e2c25a630004800000043000810c10051284a3146e270b1c6836090651a0053a637909a5ab88b50631cf3a65508883de69e6882c67262c6f825403024100800200030010a420482dc4d985e7ed1f248b5681851054888806f222e4ff54c62e030da59367c30f8a4b226316a2ea7e56bf824a055021900448e008e4428101120000dd206e0a41dc0033158bc0ff18bade20c83dc7d78297ea34db089efce75af9304bc4e5d7fb),(515,[],103,0x793cfa099de9a444427ba437393a4071c100a4a03445201a0304833c0c61e636359651980009a48a2b97f6164010d32c960d72abe8c8ad4e72586635970fcee1e0208404000c0210000000c8300e347167bd8331dea7d63c638a6321a9226b8d44022183241c0b9c68280920405a90902144a150c32c85cd36480a5e5bac64ad5104ba09f1c87af5cd2254fb343a36eab002aeb665a624a152b171cda2c3abe8027402b60f089408603c37416d540d9254c0d3ac7988200e548a1f213616e4659bd7d1d10d56d3e8825bc702a6b17c847d8cb97f21f141883729508408301020000180000000000020649adbbe140c75ae2b65082404500f175c9e61aeb2bf15e22b460405043bec037476e0e713212e002402010000000028821035a1d121a39de35eded582729c3844b9049269894816890de6a62d0e28dda9cac2158af55782e9280f349057750294041480088e26809659011532d257c45102a04921011ca00285a5dd5cd9980a8106125837bca974cc4046cfe),(324,[],85,0x1a0402b46e347b53ad9a7349a0641c020c44592485a48264ca1ae21508004bc0037b35a10c65f6c110cf2f6af7ea017ede868d8d6e782248000035c8100002241a60069fea419b69d36449a500427f008cc0265022cd8214008420840316000502241eb19cf9c8640a5c0352d835e0cb3a80204391c978c6904f8dd9e3c02da5d5a74a7d0100c12e6422900081fad99b38a18fc482a6886dfd0fd0a9af1edf4ed17ca1cb23c7b934d324af019b8f518049cbcde065304000980000a84008811241ba1136ba58848e19a05209619963d3008281cfbb866b1e0f6d962728ca38d8220a601008c12084014008ca28621410a2091081bc707c2368300d1382f2058e06b0ff52d7cf8f3825804391c084b0401af00887382170619040ff2868924004c883c878d9f84a3c9db1c9f6a7181150039af9e01),(322,[],79,0x4c06c63d7b7343cf1a715cc030a25088d9060e23046286125eca09a340a986544333602d8373d65515b47363a5fd03819d16020609006080d0000032bb10ada906820a938f26e1e01be048dc0ee855030086210c830144ab8228ba720066793106a8d83270be2e15ddc2e351930284833106b8dabcca29080cb079ff8404842218bf816f3e4434755c0b04b270261294361b8505d6a8eb98a5e9d0512512e51851161ef04866ab51800014011060001000003fcc15289b3498cfdc81134f0ae18a607108a589c4dc1c7424568e6bbd8081000200002280068a02501b40643c88874248cceaf0426f18008064503e3c6c2a67838c08b93f7134404084ce156e945200171122b46205028011faaaca761c61a83ce6483c372440c701f98b0f6),(296,[],60,0x50363ca36e26b85816161c02140c6478128a245834388b68036eaf11232a45108ffdbdc6747088010000000015172049dea32db086739442ae2dc7004000240241903240ac38b24326e498315bc0c36f10fa5164a2a8b04d1b4be091482f2187606a9f722a4691a14da69ffbeb38309e86eca2fc0d53b62831e8ee6ae642fce08000040100080003b9ed39eee322250e3d1b60b1315cf2c5ea83481e4d0405c600084030808501835b5ae0e009d001d6b7040e37277a7a9e59830d4040521c98d168929850de0460495618d95f6f07a1c5272198190f1288ec0),(292,[],65,0x19a7e52add4865cfb7aef01b340089808008852064308a34adaa01bdba2250ef15fedeb9a89d641cbd821895680c01e4003a51314ab14705d99a089820681c0447982580121c335a11022411e6c10212d669b20ff4e5bd651ec724d52806ae68a8250b0e5fd7a4479061505865c02048e572694958154cf088f9b485c42e189a5345156e3c00416a3ffcf00000802004200004264aa5c8b521ec8d13741716da143b2575cfaf282e2834924208202400a400000c7a4ae42920fe9228004020a200bc7bf953fc35158ea126c109c501940768080170157720b44940d4060b95143e64581962307efccc47ed28),(290,[],60,0x8a0224c2baba640008b006f27504a2d1209900d02ba5c0cda759c73816f46ebcc5d4d6f646e8010040881000613c4c78430e37108474523f73e1101670a072004b025620e08858c00f129c902210044be3bed8a02312231026ee52d7a9cf870fec954fc1440eedc121086dcbf260a784c183e4dc647a8e16366d08f7d9565dc0020010000000002d079e1ee73894f239d4a6c9f9f8565d09d8cd00823b1114010200001710201f220112e48ce848c4ec161ec88720a193d0af0a6ef0c14140018c4110d1e301ec6618642e2c0053787a1ff465f7e231f51d482),(268,[],56,0x74ad3a0bf8839626908e02378024194b6098086d992ee1918c8b7776c3457779be17fe99816040a40440223e1e1d4a7ba7400a013d1a201c4e921068521cc0906d46078ce2305fc515be45dd8abf20e26b843b01d05d9711d89a464966406010a5bebae2283279ce2dfc9f4c550f4eabb4df1a7583bd7702020208404006780df113bdaf31a8e43c670484292134c07613ab09400080d0000990aef23a04ba342b866c442aa6420a5ae4861a5353e5144084223c98026ba333800202b8f77bfeeb0a459d429128cd70cc50),(266,[],53,0x55bd5454d4f540542133038dcca00a5222838191b8a46b791a8375e99100c2312b20040024400094a386dc8978ca116ee4c0a7b30810205b40a0212f0c0121b07e040930b6ec84a576308f4138208260ca20159e2da8381c9321d20e815bc549579f98d84c41a17fe9c4fe08488d7b460004001400244c0a88e714884d9fa004502ea268ed379311bd8041000170500440065bb4705209a0a0f7a3211c8e767bad35e87fbbfc05800041840504d264ad720800911026b41aea90f408be0ef851),(262,[],50,0x29faf63c2ed87efae008412ed00004c98000411298042dce4026e5304c954670700005010a0402ddd21a200eb8044aa8a81599a2520a1c891187086128c9a87a739e9e347de8100c240950b5e4d6f091fd61c8e17f688277d366210dd902b99ab818606562bae71f19fb7284088000008310811af57f07c52b02b74025b02641c230880080072040c1231cc806688010728409215388072c84db62c6b3602014f290c503662880114a6efefe909cf7c226604f04920),(259,[],46,0x248f49b6034fa8a811cbc831050988508a1199ed7a9dbb850559e6cc6000c130488c4118102c89cae05000212501d40303090f602952d2d940009a61a78e51214b18d5395f40c11126324e7bd71b453405a853405e9d0544c034de73a413822b5647000840010002e84aebc1711fe55a3a4639bab54abb06a7028003200020b06e4376db60c1990035989f5f311e566e0a605910884352308b3194e5b80a2afa3a155df2d89c3a),(208,[],27,0x286682372021bc09fac06d94860bd7f6e1b0010008bec4083b5389fc06d900732087cf8a7993f0c3008a848e1a3aaa4c384cdb160d4b445ef940202091509bc0ed144c21e783b70249801c104d74804161d26de4b141100586597d10fc94ac85445f),(194,[],31,0x1f38839eab6180d8a1100200f23dfe5d93f27df40000830039bcf8a340548300407960f82f0427eb55ffd4feb4fdcf001440d9aced72dc8e00b8784eeb40169c18620801040aa994f00a05a986108f33d6a008050c410030c76a84808e4974922a00824b08e46860ebb4711e1571f5e49),(176,[],17,0x1c4af681c0b51a933b117a0820696105415411a1062e78451cd16295be695046653916f0d000266d4b2243ab2a1021312d10f4b321c06000c726b1b95562),(168,[],13,0x11a0c4709058970692044bcb42aa0024b584297b82c00939087d1ffd02024a06037b210475de826d80616c10ac24147),(162,[],18,0x6b48850556988e7f1635f20241362ea392e4fd0c40bc789280fa2201d71b9ce8342bcaa8b126c0008e0750196035ec018838910c020304883b05003a258425995a),(152,[],8,0x270e31b9dfc0352c1d00910049c3ae65e700631c0512c1402800ae54c7),(146,[],11,0x6ea002c9c36be061902c149a2c8e2ed39894dc9cbba27d04040e6350c020b2977544c005d8b770d),(138,[],6,0x1e403dcb039b948d6ad039d63e09980102366305849b),(131,[],5,0xf60c440084326988b446906ab80aa8645ef5),(84,[],2,0x13c931d90092ec3),(82,[],2,0x3992b3d082b3018),o 70,o 67,o 56,o 52,o 50,o 44,o 42,o 38,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,2120,1030] [(517,[],100,0xff58931749d794f0472f45e6800012209508022416d214950aa87619942e3e99bc121ea4af105660c210bb0b1763fb8475ae5c0e844d0797ce050ac2a635744000041004500000208000080b5d6abcbf3aaf8f68b641694800ae6b0a50adc5180173a6c72201004101cbe0a88802483369970712820001d04054194c0809489d7f5adfc2bc3db35e88c49600611a44cc20c1882a3a7016c7ea5e60567ae0a144ccd4b7805c48a5a913c54838a1238c0b79d735cfc6a62ca3b50c6873f75264c4471d1bacbcaee7282a7d4020e24a536fbd3f8b23020140108019081100c114086059a87a13406c54cba0a82d21d8b2034757e081245230a3121e478a4c13e66f0e84d042bd0894000410a440010a604b8408b99a5cbca019420711d00187546053b3491825ec150b3043d542b55395d955fefded2b8b402b2100ac470800c048a010c0250a480419894ea28a61f8531c2106be0554644d31550a773eab91bcc69116448e31fbae7aa9a13),(324,[],82,0xbc1cd7f6adaad714ead700130b043470281c21a52803280e50e0a1a02104910a5089e7060758ef043eae9527130630162e35e10020c060c00020104708536505a0012de051ec210dbd8068015e30f2a9803880c93838a840906c2001464d00b10188dbc03106229f2ab483f20606cab89ca480289001e3664f0970baa1c790ca35b66a2ea1e1d1785e5f30da71193cd017cfd773b44ccdd1bb16fa372ad49b335e10d32218178c55e35ddea512df000001000000124010002f3f623e1d19c307282ffd02d3a6c7602a82f684163c4da8a45e1a3214808c402013090242028100220f51e0049c41235a0704009cb60a28d906c689c51867eecf287fca6e64e3578240160524102b82c9025c0880223013a500440c03ffab9eac91af56317c21d41a8cd5edb83310e176),(321,[],79,0xc02101583b16f2f1a7f07306e605061b0226c0dd10f001d5c0806322344cc5818c9fa7f62c9f7237c66cde000b2e6cc5bca11000000080a010a0703812cc652c541bdc04144a0947a568d968a93a18043c084c59950160198bf481622044105d2a00503c10c8fb685089a0ce2cacbeb8980c478116510c8c029643b470311a264580d3081459410662213c87c2e72cc5fd6790548e0fe6997c46d56e02b50c289f63243cfe41dde000238280000111884813db88402c8ca498ec62637220459d8ae8a8c04a3a54e0e38711c1619d94228116140031020c4821b04c4396ef1112e42b3d65c022227f3b4780417f3315f47ce7bfafb500f264500c1b09b4422430333543c58808142a858dbfa58d1823fcf4110cb864eda05615225702c8f9)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39 : ∀ P ∈ p39.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p39 (by decide +kernel)

def p40 : List Part := kids [4480,4192,2320,2120,1030] [(296,[],54,0xb2ef4f6f616a580232d4140020487000870dae0ccad09999dfefccce0d7e1bbe5216040a33042195252097334969a985a100c404600310028210220023a5d4b107228e632cb6a7b12a930ce84405d00726e582d6402b21b708ab35c0addcb87e4db044015f6f780e4478f344c0fe7560d6afe806422041182002242334199432431205e8e67c49646e220eb903c00288c00495483e75945ec42a857e4701f9a2092dbfd38d5c6ff5f8c01110161b20143c010a2701671b1c392a10f1a70fdb3342f93d9),(292,[0xcba9658734210],62,0x374165ef0aa03cb642ad22032100a1289440063302dc0142e0902aec8b35117345622bba470317060110c04985005b61d1847e9841de180126b108660920408182c040083271ac60c092ded8162ad0128828c97de3c1849b12f64712c03bd81011201885fac4b007c2599da2e7c5c78d187d1003210936c740ba17e5ac5be7a680c85dc840600000000a0004ca3a660361553b0108d123ee1e4fcb2a414affdba47a0820e40082200024012006bd566f596884e1b7d20151a417a1f607954437322630544944000c862e30245a835ac442057afd58d3fe35b5a3a66f2e1e92fa65),(289,[0xcba9658734210,0xbca9846375210,0xbca9638457210],30,0xf4523f700e35e853c6005a19b7949e066bddc20a42002084b7e35a185316800216018c06a482d171b64210f11603fd121a42f8ce36a22b70f4c5397874198e102004010e6b2941d9d509af130c8c900a400e11105c465108de0049918df10c887d8304cc019e395963b684202),(261,[0xcba9658734210],17,0x6a5e9543905601142270d24408d80140d081788801e0c0c31bbd03685f4b8aad145273210c104001ec11f26df4100c74124b702e491200307b46c539217),(176,[0xcba9658734210],3,0x38fc130ae81c3540152137),(164,[0xbca9638457210],2,0x10261a9b9091999),(161,[0xbca9638457210],2,0x1078519f9384327),(148,[0xbca9638457210],0,0x0),(145,[0xbca9638457210],0,0x0),(140,[0xbca9638457210],0,0x0),(137,[0xcba9658734210,0xbca9846375210],0,0x0),(133,[0xcba9658734210,0xbca9846375210],0,0x0)] ++ (
  kids [4480,4192,2320,2120,324] [(296,[],56,0x5173d9c6cd764e343682289add8a81c018c54022544e294e24418c9d8b3d9c4ba78c51000244048484507c8132fb3961032d2922e14b60a4311017014b294d8ae0401a10d232abb085acb160e82ff4037172844032cdb2591cb900453b0da0476a1c817ff41c7b83b45feaed39a62213e27ac8681600920902000020400090c43c84c581bbf29c0a8c96a96ee2cc14385d05e620000280052a8c0a350014a88111d3982d41c05422efef4ac2e4f99cd1025092185a1326040460c424a48a82d57b297f2b07208c80f60180),(290,[0xcba9658734210],55,0x1a30db1f21fdf0cd809e034c6c00609000f02201fcc0828d68c6f63545982d7fd007a01aa0040210c4034aa67462404363046a2f05a880700d0816419d021ec4e7c340411acbfdc1152ea73d4f4f16f5427b46c77207b07345aa529bd0225e62bc01184934a567448d19a33867e2a4f34c329e4c900080021002000060eab19cd0ed680921a52a5523b1a00f07150e73c042021c0a10144029b982e0831244e1d68800b8007e3be3fd28ab060701ff00876221407c005aa00014504cc0b268eed108444709ce243),(259,[0xcba9658734210],29,0x61f02da01d08000301bc1ec7feb74fd4b6e1090020a483ac4aec10349624404a0addfd8c1a680a5e5225715d3c59683e2f37194813215193275cfffe7e260800004fb2201c505e636260fdf6000800863f0288d4a5ff04aa5afc9008220168bc2fa7beee39040bbb57),(176,[0xbca9638457210],6,0xa42053791b446207e6e09f24301e340c0023e17078b),(164,[0xbca9638457210],4,0x861f625096a3344314b1902f14b89),(162,[0xbca9638457210],4,0x1506d4a90a8a49d690ed610660133),(148,[0xbca9638457210],0,0x0),(146,[0xbca9638457210],0,0x0),(140,[0xbca9638457210],0,0x0),(138,[0xbca9638457210,0xcba9658734210],0,0x0),(134,[0xcba9658734210,0xbca9846375210],0,0x0),o 131,o 7] ++ (
  kids [4480,4192,2320,2120,296] [(262,[],47,0x55e0acf7febf88864500d10c061010025805ab0d65dcc2df4a4ec24a574448008000c0b40ffe203a5e2810b12c900404410848b030a279c9041985b7b5e883d11bce00957e00552232c50866e4e5797fc1880561c6053ac6b788546e580cb4d835c26e45000c20808000cd068cac65a093ca306162bb848433f8944901a02011360c982e1add0280096342932269cff4dbed340208742306b23b460498408a1cd10d5140140a147093d3c),(208,[0xcba9658734120],14,0x19fa3f800129d8c630140028d43c256f620090cb341a01423dbc492ec5be0005af0d5c33da0303c04f8461f1124b9405848805),(196,[],26,0x1631fba20c50a430619683ff599e8d39a4140a90bad5588c1016acb89b10914110d7b0cc77990c481043650a8904b47d9126271a564c8ee0028002531278384063ee65aa7050d061ca4b0568f20039f826a0204e20a48477c5b620a01ee03),(176,[0xbca9846375210],6,0x1564476d60794d88e5a1db31fd85061a46623e8107ef),(164,[0xbca9846375210],9,0x18c44095165c401e8b303640c173425bd453f1a000a9227500050827e200725a51),(148,[0xbca9846375120],1,0x5372736),(140,[0xbca9846375210],0,0x0),(134,[0xbca9846375210],0,0x0),o 70,o 38,o 7] ++ (
  kids [4480,4192,2320,2120,292] [(266,[0xcba9658734210],48,0x1a03261297f9069825aa0c0a59238244f115f8e26c10110710a14ebe0f7c0201200008087d5283959587095e157286230001050b50482166e0b4058202e6d8adbb81b08ed0ad3bb61219071b40a549164186750069b0ac04831daf2f6d750a1b4434e9472e3b2504008000025a09a972ad21904a2e4038e142587e33c04c008000c44c01241f76318392f169e42033529fadd98895bc14a204700842a30c030b74a4b102d9c43e46e0bcb20a268c),(259,[0xcba9658734210],41,0x13eb0e13a324c2c50809cd9e803b2b08ce0072b004cf59b337ad0dc83e9644800a40204c0080d00206860090000c0c99b1cbd93d013d099d5aaad02d83a81c707fb420554a642390f15b250357740ae3e95c13633f9f5a140000000004dc14ba443c88ba66e5aa60f343f764216108002066001212cf60a41960821983e15cfd264534b0c0409d25a39406d6a24a8e69b732d152fc),(196,[0xcba9658734210],15,0x612e53e250283ecfa9220208839546182080835134c064211a9986a0da9cf2bb01d4cc041006f1021753c164a2e0cda8b42a066c28a8e),(194,[0xcba9658734120],14,0x4cac2204324cd90af00038daa7a4104d383796004914089970b24af0b490e0bc780013c1c8404e560a18d8a10c094548485c2),(176,[],13,0xca05c0009a0d8d4004660c86050de28016684c09b9024399bc50c254901a0c02e29b528901035c93b2106b3b6476d2),(168,[],13,0x55ac00079ebe05ed00204e50d2f2c068f8e805aea2de6d56a0bdd994185210d9c0c7044e5030815392020c0f94582c),(162,[],15,0x1bfa01c1e44b16e0802440176142279054d842a87e324a86eb30c7da7d59c90e00005581498c2540413b39804b3dfb40c06a2151d0dc3),(152,[0xbca9638457210,0xbca9638457120,0xbca9638457102],3,0x317118116395e4241978ba),(148,[],8,0xbe20d980bf046bfa89226949c4a73985dd401fb432008418ed817e5aad),(146,[],8,0xe415a8a5785881874419205b14ed823b3000a21583056270f8861148d3),(140,[],2,0x2201e4225299097),(138,[0xbca9638457120],4,0xa61cf09504b310c6f00c69249093f),(134,[],1,0x192a2641),(131,[],2,0x325208665844005),o 84,o 82,o 70,o 67,o 56,o 50,o 42,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,2120,262] [(176,[0xbca9638457210],5,0x526e8d64c681258aa3dc70311126204023d6)]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40 : ∀ P ∈ p40.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p40 (by decide +kernel)

def p41 : List Part := kids [4480,4192,2320,2120,262] [(168,[0xcba9658734201,0xcba9658734021],4,0x624b90d81c186378d0a9508250027),(164,[0xbca9846375210],6,0x1f02f33c42ca51834e13342b2f10b86b484b4a8c0a98),(161,[0xbca9846375210,0xcba9658734102,0xcba9658734012],2,0xc9965f03c08661),(148,[0xbca9846375210],0,0x0),(145,[0xbca9846375210],0,0x0),(140,[0xbca9846375210],0,0x0),(137,[0xbca9846375210,0xbca9638457102,0xbca9638457012],0,0x0),(133,[0xbca9846375210],0,0x0),o 69,o 44,o 41,o 37] ++ (
  kids [4480,4192,2320,2120,176] [(140,[0xbca9638457210],1,0x1b203287),(134,[0xbca9638457210],0,0x0),o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,2120,164] [(146,[0xbca9638457210],1,0x2868729),(138,[0xcba9658734201],0,0x0),(131,[0xcba9658734210],0,0x0),o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,2120,148] [(138,[0xbca9638457210],0,0x0),o 131,o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,4192,2320,2120,140] [(131,[0xbca9638457210],0,0x0),o 52,o 50,o 38,o 35,o 7] ++ (
  kids [4480,4192,2320,2120,134] [o 37,o 21,o 13] ++ (
  kids [4480,4192,2320,2060,1282] [(769,[0xca9b876523104,0xac9b743286510,0xab9c643281075,0xa9bc643217085,0xa9bc643210785],122,0x1eceb7d2d9ce62350c674cb983dbc2633042c2486103a43a3800014712790c008d492c468d10b030039c28106034d9e1474fd6e62dd464844772b8870e2ee1017f00dcb0a19548bd180d10d282400880b1800583c49931106011018a45150c508ae21e04c13138046a97805a625234442c22433468a009b669a61aa8c21e5c0280a801230000082ae40154c82868f30f54b1231d5ffd00428c0b7fd29aa42a060a23bd6e7682a7e26d1185a56814185e363f02e6fe55a6a5938b14c5cb3242227771dd40276a3214e6262a278d023b5e2909181aa4a62d64cc0313958f4624abc42faf0151996e3fc26ef793cce836ca8b0d87383238de1bb4367df3b3ca72a65ffe7a1006020088400004880410014000000a924213814f062009c048700e3539e4af99073329862a8152b8d7897148aa6f6540ad92ae4a2c47c231c0f4ee1a8400180100041211010a81058044020a4ea97ea2365831ada910160c82df6c084e3947d7a280af850228a1a9361608e1d3161529e67e7c9cb157fa892f161009001d8b882820405d1252b000006925979004147505a1488a4142ceb992dc001b90b161518a6d2cfb27782224fcb11292d33634d6b28a611205b86),(656,[0xca9b786543210,0xac9b742186530],116,0x57b39224501ad742d779f06e4ab259253a6080d030d8fa5b9c16e1420a288c00f3f240d20018000880a01642aaa6c8e55f2c13db37f8d10a5a890e4bf4d31959509cf60d3e911c191002004ad108118004800104011201470b5b50491a60d0a76fce3066094e6dac1520034449592c4c303468e29102daa92c4118128822cd8430092682524401138e7c900c810624216445cf98c30955361c129d7cd6a6d5f256f5b90011aa354751148191c6fd99912fab9c0f43c39b6e85202a103d6fa206a17f5a800e68e86794305423d2945dd69ec3b6b395448145ceb390c2576eac3812999a6e9c5e1c15dbb6e8043ef33b33b4e758a36fe0a010880030000010004100080040123cb209583729f4a46068892248204b2123290b29d9a6d42cb0c4c6bf4134c26ba8c4219a7c600751247a68c124802403091260400c006020012821035438860e19e9f7044158b68574516618c854c005a101118450a2d628c72bd82d3ae5f6014fb75305a0a005181060845000a023880840d01ab0843810920af960dd077c7952b458063c954c6557ad51214735d8e18e1b9c3241e4b2c4d7dd8a510a41aa1),(648,[0xac9b542168730,0xca9b786534210],117,0x1b5ae63b5d169d4fea93879fba2a000904005890d2260b4a66494a1414000747e519496e4a200089b1a949042de1f0728a4ddef5601d4bb71f49a9203a3c273c6776018539dc70e541800024005c8889184000340010244139460bd913898718e98c12243684b27e1644a8cc041820d862d0d1828e05840cae0e8830404a0781a4013c46138a80078a160ca08183f09e201d0280e8d8e2ee3ed39e8a64ca150e77b5c9c2c54a8cb45c4ae13a13a558a8a0b9c7dd2d623010b02e28f2a8a818878e0c838c88d18f52a1c956319a05efba9460f8b33c212e2c42b0c216b7210c2f50f8e295033893be206c69854015eba3eed5b6719731e142590000b0001048000821100410010002eba036760933dbbed2379a59b2b26f321081bb48129064ba4c08a83b522a8c0d11114c97a29c5bb4c1904e6244c4cc4001400882c0000008001a24d0d91d49b5c618a1a1304d90df0e4440c48559ae0c90439ce83d3bf965fd1ef4969c26a54292158fa76694061700cb08012000080300101601020540b8863056ea04ba85f6544605860e2500a9ab92f10dd114a21aa954fbdaf7e29e43ee49c9b74adee3b48),(642,[0xca9b786532140,0xac9b743286510],126,0x6c04a9bd4a362bb18fc2308a5747f0402000869e093556180f084802305060a5765920828820a30e00505a523022083957d7775dd5016cfc584d61a2208679e4f8a0cc43ee4cf8dd11dabab48d20b08800000200d201ae0d0c444b0906007d8d87058050a290000ac60a9318c594e715066297b04684170f2a980b0b04f906040d1410901b95008980218118a0b804668a88052c80236058b1798b1c2d1b4ae5db37553b782a702e29b88f1735652c6942c05eff02d604421923137f81eb0a0a0589b08e143554089302b152a9feee2d0303140003148d1a6e0ab2b22156c37f9e00d51e8fac1753d0c97b0f01b625afbf510b399947f2fa85b8fc94afdb1cfc29064a1c0582534af5ede4f00004003081000010000c040000800024ea861a1590ba4d8a5701e9f8fd852e2f08a52c83a1030e979834bcdb52b2bba3e2e5331882f5d0314cc033b80259f94a015100600050300110011000a0000285ca3274489c113329b4f226e14ef1095a82a389958a742a8e97480091f268af583e5c9d32be2c9c12cfc42ea980d3864808dc1c104c800cd050902a8449004059c88280b60cdaccb48d9b454243862c6f012e1965138d521a900eca31e4cf0ae0f880b0876cf0a9ba598419581),(641,[0xca9b786532104,0xbca9843276510],114,0x22fb292b7a2c75c99d40db5389e1c202721c4810084c2c948902d146125540582181b96c341801a348a848edb0239c08d7ce8e804afc80e44244d4a44b6b279b1809138f0a449bc4e00b2010c060080044849000046000f4303a07a331446a94c3a50ae7808000a2f25178026392948faf88708080ba5f99c4405d521800042220519ac168108a84a088315a8ca7010d909c49e4014aa66b72840f9862c06ec54e4450476fc0062c00084df4c4171c654bcf8dfd34424eb06c11fb99b0f79a3d0d816a0c14d8dd52045efe937353da08cf8bd398978808318baf3f63a9c327d0f34dd660894a9dc793580eee864725d522b1e00040808800048009000200800403d6078399c0421134ba214847c8c92bc880b07d9ea4936f7989b03691318eec6d892640a5987bd00dd0464480408000000000008425610a280252485b76b746f3cccaf405b060168438a3f5d3d7693636302085486322b6b45f5a5e24213e45066e4cd9220f8262002c9038588101020404b6640c044ac499b0e801928f3cb6c008d99d4d4b90f8747264849dae9795c92ca0ab4e2cd46bd7669a804e3),(584,[0xac9b524168730,0xba9c438627150,0xba9c438627105],125,0x73ac4ef3f6f9495d132b5d9079b0eac02004e31001aa600ba122442290a0721e6b0063456020c802e225062b4884604188e2581034b552d7be67209835de65b2e6b72bb325665f99d18583c1e2e35020204061004061c40000014000004958ca8150c100e43183589db0d3293ca947c700e43fc4440acbe4c2ada3e10d0d044644c47a370004821408404c2020858d0448902c0627db29110d140e3cb8487d8279317a281cacce320da289857b3848f8226200111c5ce94122561d94d67abb12c5cd611d504e5c8a26ec0410794323b0508a9f002949a101405d9f8ab7c9269e53e255ca4a5f5cb512f574318adfd97c9e56798eea95f49aa22dabf3ae31aa98dbd549ece4c321bd948210800000110000122000040420009044736e125821f9504288230ccabfa344684ae1304190a25841cb04a0b08d0901daf52119150e449a84dcd7e5a248cd2c402880d01a0000c20020000801620e0d5828990e0210f88f221a51ad446124e92418cbd17d394b6c73c54458a168e30e0bb620c8d476722f756c2cf9f38002002180a3e84a0d0c001014881608d8a004b390c0258496179a25439c05b9c66d6b0f3a0380296402757409ac529561289d4c90edaf04dcaac6c3391989),(578,[0xbca9843276510,0xba9c436821750,0xba9c438621075],123,0x4b9173cfe52b7737ab02be6d61c9a86020080440c00840103044d610820a438af0c913001c16edc82605102830a7ba96a003a75f027a1c03ab315883baa8c7efe4ca263467d79f012957615670440126500624248408802018821511f62cd0005219196c2e8ab2e8a1b414bc2121043c664e41cf40bb039497a0a912209b49878c2442139209a0014f2a9198c41640067937b9092608b4d2003bdd3b7a06ef42ee3b6ac904b95eeebe179822f83d82932943ae7dce840559388ef0a5162e049bb204644c3725507b642be5551069fdc891600a358f423baedaf393c7c18b354a8aae2dcc46f9d57fe65c5a936af98b4f00e02048e9471280f4ba9eea13cd75f68034b4c0c2000202010d001000020250001844401fc72983124bb97be33391a6906101edbd04528b01e40582526683309a889eb114322d7827d31d108a152201c09c52800090020200400a0584a3a048838025f6aca530ba4208be4f6b80b08207d457c0a2c144fcaf400145710810c112168be39b29d662c9c0bf1d54604a48014100a81000d10a0021102211680830d25380d50ae51a2c414c4b1190b06031710e5f068069443302de32bd61b07c43ed950157b4631f2b4103e918589),(577,[0xbca9843276510,0xbca9843275610,0xba9c436821075],111,0x4b0b612dd92655592277a3da468f83191008400416280c0412a73466c8c9056539c2d288841282809113968bfeb67b3c08cdd4e591361c48c79d32e6cf5040fd1b2f353a8b14c400800001c00082211000300c04128aa1a5a05016409457d1192028614511268075d41650ac6508860029d61600d0201040010da0081b57000303f816be8c05ad442fa540c53b16da7f99bb43eb1967522c78a960ca8551224c06681801b149bbc73e6a1206ca45b0866ddef0440c10e38e61d02d8b1627a6a031abf6a0e03be8c377333c07a0a631a375441e2158e719b88bfd7d2a13f062b387744c55d36db76d74e542450010060000a00100d90000c00401741183ff948a2d784d21504cf4c324356111851a11048a28c81e88131f7549297af923a91695d09342f8c580d81086341740a00440120088549c4642e192c06ea0731d18ec00a0088f31c12202a06c0edaa31cefd26cb6d22442e19de15b65325309662484e1820b880015e980d194e51396802c3b2882ea900840108059044caac846405a56e221e9074844dab648fab14b5b105188d4527),(515,[],109,0xf2cc6ed88f7120dd29a72a18df62b012b490282a328120330680216a0008524ab0240a103c24006c934d5681846568a8c031020e828113ee248681c619359df131cf2e3c0000000002201624440208306a46e015e08a6e5502814b0e123ca9f4b9080daa623276e4967c93816cc03164100a9016811848721141017e340d02887348651c280941366481b476ebde6b4ce4fbfbbb3374038a1f072c8558184b64f846cc95e1a904009345482cb55839f1bed8d69f337ee9b4a866715b867ad403149e6390dcad70dff32f236c6fe343834c713f9ad3b9b09c31cbe1646fabcb4236682b6b597a69500000000400000800000040028077fa96c0593191a62ee160cfab2ebbaee9625ad045ae0100ad25074b770df9e1f31887182e7e6b50de41020a02003c00020a054620840484e727a3fc0816abae148ee012c583206d0e10fd6f5c3aaa53cc3b14872bf11f8debbe04e0a0ecbb51400000ae088806802180e81c0210a753f20009bc40e0f1488801acaab2e49059411f54c2078510fc2136eab552a5df856973a464ba75),(328,[],88,0xebcdbe41f25d1b029a655b8884022758186800a0466c575a99c8806687b45130935feccae09ea5112c4a71d9065825fa51b9ba183b9c953e040006048001100002044153f690b271786da2719300c94959ea4c322514b49900a8aa4809952081664628bd5251358028857818385788c1d172bb9d40e37cb46a069b01636674170f8c568cfa933e885e202f3f726319d504a3dc301918603115e13e6c0a7fd34f9ef2ed846d3e5c79325c2137890f87f1281c817316cd63152fe1e00000001900021000019180c86e8a40ba9ce2ba1c4e145bdb7de0b904212800422b9e6796c2e03902731240250408000000180004501840b8c10c94fba2f07029e309d065d2efef674a9a8e670527c04e692127630a0a925a22064a0484886002420130449904a07222861408808d8e5be0d2c401bc353f1f09bd94a87713a71d722dcc07)]))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ p41.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p41 (by decide +kernel)

def p42 : List Part := kids [4480,4192,2320,2060,1282] [(321,[],75,0x63834a36a41894f0505c1a28425f00486051042cbaf28415e4b260916097dfd1e34e375c543e1773673128c1a501a19441b02010002210a82c3240f2d9e8090002300051385d2fc261885c6320d212010b811c42419a811431400e94461253718ba0122c75310c6c8c0e26484ed868c278208f1c148814ee07b85ec5975498fc5e2a18c64d35df5b54193d7c311878c658c2203d0afdb5161f515457870d78b000812606005000a00444669a2b2740eb4b6f6f888201c25cb2191caf4f84486c9c81d025a8030602140382228020029a3b385808a32e4b860380d00b418374670e57900eb905fa4455642c40823012539700402c45288904b48903a0585481523e3df2251bf00c363a55e4c7a15e8849),(208,[],36,0x27d42814f2b810200c9034e18c06e3f08140808c959684012b4040a8e500d3d9fa1032030038920118b836c80c953098938704909902d9a4081742085b503305b6de1f1349eb48089b6cc55fb4210006002c2e4980c90ad0c946ac25459490900440041622a0261947c2a8199aaf1ac1328d18480885067b6d6c78d3ffd59328eb7a5),(200,[0xcba9875643210,0xbca9843275610],32,0x6ad578a800b85280d9440c39d69f2b38840dcb5a800420121b929be01393dd2c658904008816e89469ae41c025cd6e448e74f2787ab91d3c9fa587fd7cc793a61a21d2f4006440012c8007d0da092838d1889176000a02a8b0b14c4575b115131877769d40a150009340060d5e372c3ea89c1cc3),(194,[0xcba9875643210,0xbca9843276510,0xbca9843275610],5,0x6137208918006c4c629c003ae3a29042a147),(193,[0xcba9875643210,0xbca9843276510,0xbca9843275610],3,0x1c351195a572800d52b52b),(146,[0xbca9843276510],3,0x2431088b8e9715010bb85a),(145,[0xbca9843276510],2,0x3904fe4616332b),(138,[0xbca9843276510],2,0x383172c18363118),(137,[0xbca9843276510,0xcba9876542310,0xbca9842376510],0,0x0),(131,[0xbca9843276510],0,0x0),o 74,o 73,o 67] ++ (
  kids [4480,4192,2320,2060,1168] [(1027,[0xcb9a876543210,0x9cba741086532,0xc9ba786541032],125,0xc2cc9c25670992e27168494d67e6a974f00a0068950a900468149210004400503881cc3854ab2c10a65b4069140dfa47fb41a2d0aff8bd78348d58ac8e9a2ebceec5e39b8519110652e786b1fd490001069400002910140090707210060531618b0f643ab52b58304460481bcac442be40fd5225a0287841a38123cc06708023702e44e9744045400519c0044818c4a45a0548205c7c801d910080d423dec65326e7e63eda9f4b24d6cfdc3870cd0806cdaa599881d17aa179721a1815808d0c18203f33a020b9ac3070013ec1c7b3d7266b026cdbf33690f02ed6246f2e0b2a4f6b227bccbfc06440a0f6928856490bcfbf64b7b897c221d318780646e4fc190975d68a306cfbcfe50110065182400401000200008800000217040463a9518177a62ef0a215b86a0cb8a62b9e0ebcff3568757cdd5d0ebb69d1f11cf249d359fff2df74c47d9799040008106102004918503200e14000239b00963041c2602715146800e4e1e01cf920d065313f8599a3b07a86a034a1627bbb8ce693391988af113c527e447a8b120081200c0185324082280340222b21497bb02383c2d24122480e401a6a0b327dcb1725fb7a19eb02a6e629062a03693acc5735c86013bf69e39d24ba),(648,[0xc9ab786514032,0xac9b743285610,0xa9bc483267150,0xab9c473218650,0xa9bc483267105,0xab9c473218605],118,0x369de7861589376115bff022f54f59f2100810a000185c2da2618310493401b7508046671a03006020e2380b08264bf51c261be12c33bd7208856317628d9d9db4a9bd99ea7b70e8047e86c0300420200e0148219042080081647e03070d2bc78a52499c810a4582829880a1ada21a092422e01115b518e9245440570564900c0c963b85328c4a0824bca06a0db84acd20018b318d93d34ed4c36a5841d0e646a229427416a2442c0c40311462b908b6314ae0907aed15301616ec648b894df504a78d93f318128262ccc0b82ac402a0ce481f73beeafb9872a5b277253fddee4e2de7afa842c7b38f6b1b5bdc2889387f159897489a0dd57deb070011001800091080000c0100301403ec9ac498fa408185a4c3d2562fadc680c6b24e0c2a132aa829454c82218a89062045f90141bb00760f91dac911838043020420004806321224100000106650258f1a9ccd452310663bbe01408041c59984685494c8d12c7b48da3d2fb5cf06741e604700df83a5291840278014421c2a119109000a005b9022212e0e708805a8839ac5c0398b19d1d019811c3a7e5143e686214401305e02b3e0bac62f89bc310734),(642,[0xc9ab786513042,0xac9b743286510,0xc9ab786510342,0xa9bc483261075],109,0x17d10186f7b1fab73e283a62c39b812081800014a2b04ea160288428d098b207cc12603d8240980046260e6e21c341a2a30f6117b12215fdd2b26364cbff5316dc7b2ad58404302c0201801a00600e2001034ad45e0d41701124045508fdf2204ea0e0560a81690784a4443a900022a490161502140d59a0ed44308442d24d0453a14a14027885446b2b5f9c40d26b7e4b98b6cee4c603f034cbb38966040c6d70766c813412636617765d06cc303a2555a6478428421dc01c5000e24a745d323b061048ff7a4f55b5c0356d8ac45d675a198e0f3bf1e8b0c19eac9c8db172a882bade185a5530af5010486003000000800800008010540c3c060316d5798cb137eb6043c18c808314544d460dd6d801025e006f130041bece5428aae4564820084124e2028050100a0421403cf715e4d82be190021b0104a584a6cd420687444303d9c100f70085f5211e35affa5c248d3e07174b051040940480155ad0020445414684391a5b93b001085de21d01756f22bf63880ca586680c6aa3f6cba5ac28a5bd3ad4c859d87884502),(584,[0xac9b524168730,0xba9c438627150,0xba9c438627105],114,0x23b3173c19a8e99e72614b201f1250d6ee0500ad984004010099b6239a00440286508900447cbfc11050014d4a20dd72ff1d48f0fdcb4eaa5236cb992b4e570d59f52def13fedaa00c44a49004040088081005201040d84804d2ac624dc9d101e6a0f8696b10b0b0f61a01731806c5816413c37042011385688a18108ca0043883012e7d9814a5551170d80086a086a26640fd2f5cd5ddaa8ea08303789679d56e7a22780ccd0a0c883073462094cfa867e997a13686b0599536be382411d6c16010bf0545b8e0e23cc68ec81c5a7b208c83aeee90a15bd96d1b1388639a1a3bd2d0f80e09c598d964e0d5ae371ea815ee6d80000002000208808012024a000603b948e1430954c2d7cb2f050f622cffbc9d9ad69d2647f418114fe3891fe9a581b7e11924278022d2bae7f1021060100110c909050000253009125b63a1549080bd1219cbf4a380281e08bcf5eca34b2aae386d249a6c395d424e9c64fc27952e9892af1002030a5810c504120908003482085a482008b148823919942e704745284f546284b454eac03c711e8fa64ddb83d6d2b4a28c8851128b7400e),(578,[0x9cab713086524,0xba9c436872150,0xba9c436827150,0xba9c436821750,0xba9c438621075],111,0x2cd30aa8b693d723aacf9691a0cea252570a5026808b089590b2a380935001884b8048c144d04a800884a26da017c2b8f7260e7ff502308e67e18c8910fdf4fc533506c0c2fa040415010000022101026021010a97e1c51c3b4e51bd7de81890a91404680a18df46540209101a01f2311088119208a0120b0898b4282284480dc45b2abb91e884c293a8829d78e91c777d536c700e193cf35ec05d6b24794e8cb8aa43eb9361229f0108334e222202ea008e0d0f2ce9a9fb225875eb276d7201671ac9c5ec857810f4fdbd3101d4bc076f3bec514bb1b4a071bdc0d4cd73e00306e10998f3231fb9070024971a020004042004043100002440a081f9e1e6770b06760daee306309c12c52dca8e27e6402bc44102c56f036ee64c163f174a4142d0cdd2100094806084009605b2769000190c8e42051e178611d483004a7109561ca420680851838816253a209137eb65ef6838834b389a48cb86ae790005408421808a0204622454000d52507e7734b043d10703a753629008803a26dd4545871cc1d222aaeae570c978620de1119e4e18f2c),(515,[],94,0x10350c8608e158d8fb6b66270062c206572144f0ca4908297e4497c68328ac2840594f05ab772222a08e89d412758110ece8911a8650a64035e2694002812080402a0100404002b465e050964f0102629e1d10845020f1e2b5592fd03ba134d901222e51a2000a02400a088b11750298416c55d2b74510cc1f40368f27625fcd3dc00325175504189d2121958f44301b6ab31783097d312881b13738d7a9bb237c2f33a7584ff038ae416b9bf80401edabf144b802d662e61fcc7b4468c8683512a442ab31c62a031280e1080002140020002183b53c014dd7428220684e584685d022155e80ad38eeb427d31600bdd04e6a63830443190e01041c248600040402081505c1c88c0ce119e0af954e8b19c42e01b69db1163d53021ad73a5c84094a18bc3f0df223142880448531c3210c4039018b482aece3107120c26c0b3c4d3c9436e517e16e13663304fb5b4b724bac382bfa07),(328,[],71,0x7977dd320f8b62a61e010a8020173052945edd02a49b5002084103094e3fb516451edb730857e6b1ad5eb14f7020200410400268011f1ba4c59e5e6302e4215a7b829c16761ae28000854444754e003ad55e4046301523050a530435f41a7ce56dd5b639aca0d94daae36359008d035e2160100066b524a9c3456135bf549506b300d034b037613236c47425d7192f1ea734d51a58285200202180200280d1016603bc3aba6a2e1442e43640745c9150992c0090e2e4be02983523102021e00012000a91d1a70839588b60caa2191540144b3484c1938b11bbcdfb0daa020860e498b28a012400491c32c48ae090942877018950ba350455093da07a60cb8321cb9),(322,[0xcba9875643210],59,0x1d1a2c0a66f374b381c2c6608288c00704a1308824229e14910b62eb2ee42f0420a09fd0e502022e2000840295058231f0640027b037013a4d03c18215420532093113b4022b418ac994bffdf428af12dd4e1aea24128e70a54be5414898f6fbc49643d1e1a40c7731ae7d3571068cda851a93d91270591f13ed6181f4f50008002004001159b2756bd05fa8c0300c1f2a27da1461897a84f446022142000408020011d60a030652bcf92284cdaa8da471083b40dbea24e49c1109e2d82000843044c204282141502b11e90aa859cc0cd1c05fef3748),(259,[],37,0x24003dce2c8830a8900000701b7bd8c56638b973a5f3bb891bb70440000241958121000800c449110629cc3304c49e30880498359899033840b124bc11c0b0b600bc51a3d1f77e78a45c87e3152f020004000025538c6cf330eea57b8a80c25fb3440059025589e804a846d6009f40298d413a642900411cd61600a21174a0e4f8c3237a84cd),(200,[],23,0x7affa2824a24020802f5e13af31b1000009b256252d4048348e0d16e20e72a836d51a12cffea4c204d8868d482d96e317f5c1000404efe073c95191f40aa800c20102141b1fe1b032102081151a1b0463ae1fdb),(194,[0xcba9875643210,0xbca9843276510,0xbca9843275610],4,0xe248d813496295a7c06ba14260ec3),(138,[0xbca9843276510],2,0x8c2139b43e4b3d),(131,[0xbca9843276510],0,0x0),o 74,o 67])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : ∀ P ∈ p42.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p42 (by decide +kernel)

def p43 : List Part := kids [4480,4192,2320,2060,1160] [(1027,[0xcb9a876543210,0x9cba641058732,0xc9ba786514032],137,0x14121e8545aeae591c56770ea61e1d42959008242180480400524843e8214c018b04677925a81e83a51d505a4a09a951dc124849e66b568d516d5e3b1ee954d523b2b3115f4e2cc7d9c2b072e64c5e4cd1bf34ae4443a2010428045631000000ca4608a0481000027c7dc1bc942062617918d8b121c8e03bc63080d1e68a229c53bc400e4cc56db0b64b6814acc2850c8001d1002924508808348a43c1a89c9c30987a050b2969923afac52bb9c22f48aed94dd1afda877247cf75b5cd6067f1834952461d0075b94813ef320a100b0446b60114d6714144a622d318f188f74ad34e8703b1cc8a4f4ab8ae1b66155f9b2f2a3a9c1557e24f1ea77ea8b3b6764d972afb2067e80a0b2164ee662bbe9f5cbc54ea4689443e3b6e2a4f97272cfde05b3d026000004004008000010000048c0000200004e977c470ac13dd0e611f1db80104c69dd546d5ceb63045567817dcba84f111e26fb1b39df2a7018383f544b5f60802966ad47c8008600102404080022010004068d0805421e9cec82e185692bee1942351820583504644640f860f0b1b6614b05fea658094c8e69cd6a4207acd68f7865e876e500cd38f2a32400085080204088412a6000552e82000a4997198680655b18c16aca0191409cd64a2efb206a54e3416dcea1077c2117185eb8c038ffea8fb21ae37653dde9115413f8c),(644,[0xca9b786532410,0xac9b542167830,0xc9ab786501432],119,0x6b33b0a4f5c8a5442bf3a973c3bb9e24552c6218e06f0081607068ccc8239551a33b0c2e01eaad3d162e202623f5fe343ac2a991b5c916370b7601b8ae66b3168d4bf8c7ed33a6efeda118094000008000a1412c510835490c0ec0557b5af30c2470a00d4c952443d68a69391c51d9581006b05d20530ee80d104285009c6a480b1404810004244559382422810a686003f22164a13beca82ed9f4647e304bc3697e2eae8345eb944282d18fdc256e50ffae4ca66394f70c821fe01181c36608463372b0c3a0621c39950494200a402489d24e0a47e699c16134cef2417f2ce8d69a14463d7abf43c0b4bad2488f6f1211591c174dd27dd565c5152a0510024923000020891440002800414158732d29a33c8e858032ae2cea246cbca2d140679079082e08144548a04d73809426e206a28311713cbd0d0554824080ca8020610041000003801404a250280ae42728611d4d8f382415a0f2145080a0781834e0da3fd1a00fb51103b8a05071d1437e7f6476402819c4024200062004b188c86002084a0877824880a338e21ccc4f06582d219464f253684d033213a44516cb8ce1d136d16974c6f2d0aaa509208d338),(642,[0xca9b786532140,0xac9b743286510,0xc9ab786531042,0xc9ab786501342,0xa9bc483216075],115,0x25e234f87ad71715370d19707f456c528e8de15b02b09527b8fe69c2e024800a00041ea8a54908c03284a392509f1017006ddb510a21ed439d2624f4dc76a0adf9042d54d8af8e9a8100c00000500c3008054000248081d700e290713200748742e9fb29c1cac8b145568f892d87c2930161303509a38750154222386e24050014990a4988047114193870091014907f2f23e2fc73fe339f3e0a7796964e59249d311a16b992c341a66994412c8a2c4994c13b5a02b9582ea174a43ea47e2c81a01d111279320058b95709e1bd8e15c35c118c930e7f46df9d86f77e28aecff649641e477a9629aecf5513eb92f5c3e0918c6fa720001000300842110120000010090094187f391211b08f4379d0fc06da7a1b16b527d4e4a90129f2cc3411cdad5427e7f20a910843a67f82b050000a02ec2d00010a0180064c00047238bb20420952da0a088a324e4c74b192300a40229947c122a645e800622ed243ccaad8b329c5d3af7ff35a923812145a06c05594282cf802448cb0b08124b407b10148884092a294553e2d266e06c4a0226b1c41082a1268da6e02d4a375fd59e9d70a2),(592,[0xbc9a843276501],118,0x1aa98ee2afbb12ecd9b6ee098c88002112e0090dd220122b416c5237636a2380305940a3048500f0440420104a9bb7cd3d6b54927239a0b7af4931a5e930e128343a4effa2221ee8b15808800c0608060004800328185001034c638a078f273ac93a7341862542ca51da3701338b1217a5406a28e20010070064493c082815947048601d5000837a4c13015e5da9a83c9019880622689cf1c716ae7976d19d1647d2dcdf14c012bf3904fc2c4aaeb164f24dcba050e9491e508090903928017462152346109faf8964b0be09db42b482c0e02e90c1dad08ccf1ed07001bf1b62b985617a5ecdbf57265504c629a9f7dac5efa57f23e1c19b6ef315010010000189c00000980000000084dbbe39e6c1d08d51e001ff135c6c2e8f1e2a9de1038ccfa251b80fd585a8291a3ea79c0a7dca01cf6d908510111041e20801610221001026044222198a50671a42190638cc0621a80468cc12811c6a08e6d12ce2d40dab04fb7a9e1ca5bb900dbc0e8b1aed2e89008328894a320811404836800202a644c2494247271d30908700ffd5d567102f894ab08ceec405e70ecc6c97ef581446f865b15da5643394987b86),(584,[0x9cab614058732,0xba9c438627150,0xba9c438627105],128,0xeb1277da0932ed9725f25a38f5a402c61297140348388a03c042519143a061302968437c2686500803808060005e088f821d398639052acfa09b5cc7c860be8ad676f776b3365ed16ce482a6becc98e316082200291800c242001c009691c129404011151286f008b1dfa1cd612810d22052ccb140a2421c3842c1040906000442a61a506000a804083aa002128052e2b449a4258b4b54eac50512a9681f29048ba4ad5d2e1dee69859d270fbacd5eee274da8b000e0a3c0c35efbbec1932c105aebb70dc190bef1f4e281248ad3873a9124073c226b5c3d252960405f28aa4d22d0e9c07fb5da7714464bbf75c50aa977494f435ca759436ad2648c4733bd83770195789dfe590ecad7df07e70ee1fb0040102004000008101040000012000100a50d0c010e0f950c6c94e5dca5f56a2b238618929fa53241039322c144a9aa991ca6df93991400ac67204490a5bbb0201048004200808440430012c0c028149aea11a1ad7c5d1a9934d38c1c2ec429072721fabce01c70023029e53a2786684ce67b502d146ae8cd45ef46c43ba8fa7040000e588011a01000055525f00a4f00bb60c1063a04030aa7b08058075430184e17082c8b25c6e52a62b6f62e0efece3054c19154003455cb79ebc8852000),(580,[0xac9b524167830,0xba9c438621750,0xba9c438621705],115,0x2cb29345d2dffe0a81ea4a7ee2fb50049c3aa11a050788010304c350075b4810a85839420ec082136494402d2f6d42e3f69c22f6df3af1c1f360c813e770f87e45d7e6da7f7780a711000038584808115a000000054428c5fac0b4d65e385001cfa81e54211a253c0c844693ba160d2b9cc28001ab0a9010bc0408047e020844cd84c01c84690016325a00009c7124012c5661f0590c9fbd73c96f66abf6a81095148820848900820c988a48081461a883cae418c010dae3a485e2140aa3279fd4e4d90d860b033958dda10c48bdd6464eb40c14d6ac01d87b5e21951f93066a14defd07a2c96c7cde642c6bef0d43437de49ba5a044c0080014700000040011042001c1658e578c2033f9f86a8c0953b28040841ae0083d097e66d4a2411474180fe17d61c38d77dd4bd241a5578028280089a0000000280000230104c0b8fbea437b39eb4856e84183c132515df0006f5f062e5758096292a14282a10c9f01826bf538bad20352990060510216800001021002103108d102f40d3c0964949614c83811f0d20757bb6196aabd9f760d540833c3164b8fdd6816687a49f4728f31),(578,[0xac9b743286510,0xba9c436872150,0xba9c436827150,0xba9c436821750,0x9cab613058724,0xba9c438621075],114,0x377d587e36541a2a914fd19e61d1f807e051c24c5071495172c2d046816e0269826023c3a420210d020442864ac0f49c76f98db4474e2b965f4933125111098eba5bcd8645589ab80208b68418010280900842100200e4080016e0b68056496c6361056e261f70901809258246a00346f889f14f4808069052503290583814010328242c3218410af1494051f26dad4ee61a983225e8c413d61a9ffab781b0db43062c2817dcce419e4270188f09668e1ed24f2f41389bc12419803b6ed9381522341a1b4d0fa88e4a4fb6a066e8680fa579f0781f9e7a0255f050e931634a957b5827826c81c0c060ec57fc14bcb144c536910801000a0400900002100008c0033d9e22c116859851285346c1c12e4104413f53a7c250f0c26a42018e5816a05543652491a7f71e259c409006102d0881200022c8005ed40200e64a400989a38632007ee0004a40e41ef40401e1dd815231ca129c41c4a5a5f6402c9dabfcfeb157892498410420d004014ba80d040a150c80ce3473ca84b2a8110816400804470970f3413a83e607610d15c60f05fdb2c015347408c72a10b84238fe8),(530,[0xac9b721086543],106,0x9c9f95ed83596704fde37659b6aafd00680b07b2c840c081a0a110403021700c0245c34f0011528c2250c5b51e0fc53c74e4410de07d6ee8799546aa206db6024818a0010480000100d1400610008817fd989a8862854888405b9954f4a3020059e76172c27888f97130a4f8009010c00091c41d212e42d440e098cb0029820e602390635c6febc9f2c828de288aff1ecd21e67c86888b679d59a00b109a573b89128ca15e08018d8a19151041018043d448e1e9847b062c1b7c07888860764a0f150793cc23f4fba9cb56b2884b4255e383e04804545218290420f365dd61e2de00044400022c310000050000003c7eaab40174e03dc604b2da742ba983bb33c430645f638fbdb98965cec13a264103518360c6a18d4011b8410024300011105549180439004cb60661b52801e2a00988d244326d4c107388a4c8a1063577f3eaa96cde167c22da2e2a97e1000206d4a2c9891a42857060842334520244011521400881011c21eb1c9e24ab6081257fb1c870aa9d054497b436c4a684599c27),(522,[0xab9c432108675],114,0x1646ed92e0eb5fd9cf4a3de09ed7980f62809889d80204e1011513c321d80144c08d88ed40411a3a180d027166b459296ae43ce4944c4578bc0fe7feb6c9c4ac0db1a9d0258958c00444111000c42815112800800001aae230a255ced0389980a0df682898223422bce0a00002415041099209068d3820007998a4052401413140a25031b1332188125cb2ae81018ff6d80f70a57b044ee56cb10f4c77112b6675122d1f5cff0872e23a309b962e3e786c641d4c4d2d8d37492872795842592cc290ee5c0d341965188a2e05e89cfd9b1b5404e1e9f90b7865558b7336c70a63c10d9d7f9a6546883ff33703663ffa06b056b10020000900200500a2023c1240409f975a413a071080500910032ac023c886c027d19f2e009c40220112e2ce3a2141026d2b3d21120c30c284480003830100c048010024010008c497241b073d4f6d6fa174661c190312c405498572037b03790a05cb30ef3fc3e2c4a0f9dedf953e33d2b89e0420800008425cc2000a2600218864341445e90848034c551404c03e83911551d4d7964a11481329b3304497ba7bfe02a02427c3b530d03),(518,[],105,0x52af70ff23bb55159da3f66ebb881011008830038485e4c7414230e074603122e82d140c9c0a50ce8432597a8c0e34fb983ffcbc9322a70328448f487b82c3b5b3e200080c00000c002210505a0506e3b8a9bd0af8ae2c6286409c6d53852c4047c07582018ae87ab2021b108069066117426000b129dc20110e41784a04584f06a10947084bf05fe6558e1fa5c33f0390d088aa9ed4abe90a98a084899c2528e27379e29154200689928248b90ac6081735ecc5cda73f8f6eeeeaca026653f072690d1fcfb4f049a9a211cfc2fca5761d09969c80ac405ef442725847e408c000080802820088025a00032001e0a9da9c04093a90d0cc626248d141116b5906d8064916fa22233d1858ef82b66438309faf90410842004a04809110202a0020c968d2d182d48ba326a0e0174f01b8e34aa8565e502086a50c420dc1d85d22ee04f1ade2e92c5972018c18590002890242100040305720b04118e6322048a7011100a9805f66be6a23bee954ea43cef44a2cf09f26eedd95cdebbdb8f),(515,[],102,0x11ca6bbcc3132d6e769b00169d04545918d481a4f4c070232004202a099c094820289003715427bd328ca91e432a14843150964a762325a4785cf01664c1c1d11c0000144000064100081001c005f2a12c5f5364b9c71fb2c0ee1d970a21063d89c84a44f501d920a108090ca2814117a01095921d590b1205147a63a05a998af78d1335ba577e86be36dedd3d53c1a0bcb1b530230a3850c08eb02d78031ca16ee64e0899932b9e61c210610e75cecef87302869dfb300ae1014e8d6a5fa197b53842bd9070db6087573878cb39929a7833b4a607e90b2541000080002008000000000010462dcd8d501f5272a8dd70071886c20099b0827355d80aa326e3247c82f7f7a54cdf2189ffd8225002044201a8800b0a1c80032c89018a36d8585113910d67730073d598c16535ea0c54227e853b1fa62c53161a53e856b211237004c69582118602ac483277421a602589f6a965950c0a1400a845615241dc23186535f118eb597c3096038627ed480d9a0e32),(328,[],83,0x2d2670fae2c049f0f56e5020881892906040c0440d8384780989a0b5a2f6107557aa2940f4be80ee512e45967b4a5d978e2eee72440900044888086400a0451442073044c68321a2620e13b2a6cdd202062530e6951d088854c1264890632d4c566054459000cdb11fdebf6667aa58298e7c811d3197280ba1381eb2665ed0d335417a0274ac0a41845c924d108087a85266e9a69464ea04a672125f3c8919b03141bd7d0e0ceb2cba17fdad79d626f48808101004000000a400204c098c892324f12117d8088127b9e5445f8065e42aaa37f2cd4c16e389bc8409005092d40262201044205c44a1011da3924db742112294300e400417a66302644444271eab41e47800818128880020710580504c05c2228252311740a55439420a20e0e3e5baa6106566298016aa040093db)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : ∀ P ∈ p43.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p43 (by decide +kernel)

def p44 : List Part := kids [4480,4192,2320,2060,1160] [(324,[0xcba9875643210],69,0x8a872fd0a841ce1628090c3b0c28a510689f35880100a0002813523370df902dab9cf32c1f761fab4ba63882010010200000400a0b435b78b56879dd1d151459a10871a02c000811343191048d0242bf760c51661801bef2c60205fb1747829c819485080840a5034f1fb02153014b5c355c181694c80a103ac73a6027dec7dea189b4f06360000bcdaacdd6333d10afd0507420252c00108050001c42d08e8e08e56722d786b085100428da538c30248a967909b2840208002013c6a101c8a7bcac1760ca10dc68607e33a30e058badaa03c51b142305b8a00008020160180e98fc1e852860623a8291f4108875b8b1c6227940003dd0396128),(322,[0xcba9875643210],63,0x4a392ae40b9d6e847155a4410001108b0c0407694ef156c946543dc0dde0079c2714613be62cc0860800080450410041c931afb3187d06644381cd2a8233d6041680e08128432122829a08f50d2095f7617ddf3e84edcb3e8193ec8c536a8a54e031b60380ceab166a0cd8f0e802ed9ba2f606845907414a47807531f663c3cde49ee4abbbc7800024200a00041030c5b51deade4789e32c0e0485796723ca160e838e63dc1548c408104000b0116a25c84252609d4898ae4c9c2b74214c153019855dceca610b01800101d00035c154bd01804a5a19f95e352be34534acab617ca65042d),(266,[],59,0x180e098746eae164b0a06cc064012d49c92244801e480085092f64a0cf49aa9208ecc8d1c4021420b0220202182c6300208239b99206713b654420a67002284000144a203a90c4a0bc007dc496482091544d585799000c08a236d66ece3870aea2340095c4982c5336b640583c2ae5388a8704c69e4526330d5fd9f85db70000009000004611788164261bf3038612788197a400094a7f872d8ccc18010040c42442a82b9f95e1306223078bde38674af477de4a109c5b43e031800036a010c1198ad2b80b1c82570e10ae337f746f1f3c1bf41640d4),(262,[],50,0x1d0b6d842cb2a240047a009a116302814799117052e15932eebe940f4bb79ee0c0c2160091600bc710284a84c140860600c9c4d818c0c30392c139480b380a2ca72e6e6132f00e3a4676b4073a903d31197a014821893982c725256a21e357e16dc7cc61507bc6aa87a7b0000201000812c4065905b8a08a7cc5acb8481d0b45dbdf46a400119880044af719981606e1bdcce2472d087ba6a8761000a01258301032872328a0c3f15e6adafcedc4c0f74cc5303e3c2),(259,[],44,0x5273e547c100847b212042c6304c0cc203658c4947c6569f9d401e868015502801062608f9062075080b801210242819c9c8b0a12003438dc9e2770c8b31c413a36bc8cb345c0846f002460c7066a6fd053956fc00ae38461d0f8d5e728000000000908b7af20990422cdaacd16b7e9085b974f40404004420ac0328a9adc1a299cab9c6dfa49b0a13956010a046a1896270f291e898c88b189ca31093f3e65),(208,[],21,0xaddb842c201482b43a1a566bcf14048c4712021cd985a61080863dada55d3e52e1c9c8b1ce51976301ff13fd40080031a8238cb0aba0f7a040804d9305814a02bc094004154c04d603900411),(196,[0xcba9875643210],19,0xacc750405171c117fb8810c4908364c821253382d08085f997f84521034e108a7c1f4743e682d738000012f1f491c2bbf76003f91a00137006af4f2440c96207e58524085),(194,[0xcba9875643210],17,0x1c8d425100804d1d38e175c12011238626c21024c18d0478e4eaac45e79964a5d5cd1e04e008056ae5049eb0ef7000000f2373e706501506a02ed9192d35),(148,[],9,0x1b50c395d74d424ac84c491777405a0f1011c050001d708510202b81608085d0da),(146,[],9,0xc4a10f12ae20424031754271b9bd109112311043826bd29330511f3841c0e0c3),(134,[],6,0x1d1220910dc83205a8c3a3af9881328928416016a2a9),(131,[],5,0x18911ff41ca0fa0265b2792c3080220b8005d),o 88,o 84,o 82,o 74,o 70,o 67,o 26,o 22,o 19,o 11,o 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44 : ∀ P ∈ p44.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keys_eq : nextKeys data5 =
  p1.map Part.P ++ (
  p2.map Part.P ++ (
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
  p17.map Part.P ++ (
  p18.map Part.P ++ (
  p19.map Part.P ++ (
  p20.map Part.P ++ (
  p21.map Part.P ++ (
  p22.map Part.P ++ (
  p23.map Part.P ++ (
  p24.map Part.P ++ (
  p25.map Part.P ++ (
  p26.map Part.P ++ (
  p27.map Part.P ++ (
  p28.map Part.P ++ (
  p29.map Part.P ++ (
  p30.map Part.P ++ (
  p31.map Part.P ++ (
  p32.map Part.P ++ (
  p33.map Part.P ++ (
  p34.map Part.P ++ (
  p35.map Part.P ++ (
  p36.map Part.P ++ (
  p37.map Part.P ++ (
  p38.map Part.P ++ (
  p39.map Part.P ++ (
  p40.map Part.P ++ (
  p41.map Part.P ++ (
  p42.map Part.P ++ (
  p43.map Part.P ++ (
  p44.map Part.P))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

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
  exact b44 P hP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_five : ∀ P ∈ nextKeys data4, P.length = 5 ∧ ((¬ [4480,4192,2368,2072,1284] ≤ P) → ([4480,4192,2320,2060,1160] ≤ P) → P ∈ data5.map Prod.fst) := by
  decide +kernel

theorem finish_up {l : List Nat} (hS : Shape 11 l) (g0 : ¬ [4480,4192,2368,2072,1284] ≤ l.take 5) (g1 : [4480,4192,2320,2060,1160] ≤ l.take 5) : Painted (quad :: l) := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H3 := by
  intro l h1 h2 h3 h4 h5 h6 g0 g1
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 11 l h1 h2 h3 h4 h5 h6) g0 g1)
