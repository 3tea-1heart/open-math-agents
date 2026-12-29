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

def part0 : List (List Nat × List Nat × List Nat) := [([4480,4192,2320,2060,1154],[0xcba9875642310,0xcb9a876543210,0xcba9876542310,0xcab9786532140,0xbc9a843276510,0xcab9786531042],[1033,641,584,578,577,530,529,522,521,515,328,322,321,266,265,259,208,200,193,152,145,137,88,82,81,74,73,67,26,25,19,11]),
  ([4480,4192,2320,2060,1096],[0xbca9843276501,0xcba9876543201,0xcb9a876543210,0xbac9438627510,0xbac9438627150,0xbac9328407165],[580,578,548,546,515,324,322,292,290,259,208,196,194,176,168,164,162,146,138,134,131,70,67,38,35]),
  ([4480,4192,2320,2060,1090],[0xcba9876542310,0xbc9a843276510,0xcb9a876543210,0xbca9843276501,0xbac9438621075],[1033,577,546,545,522,521,515,328,321,296,290,289,266,265,259,208,200,193,176,168,162,161,152,146,145,138,137,131,88,81,73,56,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,2060,1027],[0xcba9875642301,0xbca9843275610,0xcb9a876543210,0xcba9876543201,0xcba9876542310],[328,322,208,200,194,146,138,74]),
  ([4480,4192,2320,2060,328],[0xbca9843276501,0xcba9876543201],[292,290,259,208,196,194,176,168,164,162,146,138,134,131,70,67,38,35]),
  ([4480,4192,2320,2060,322],[0xcba9876542310,0xcba9875643210],[289,265,208,200,193,176,168,162,161,152,146,145,138,137,131,88,81,73,56,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,2060,259],[0xcba9875642301,0xbca9843275610,0xcba9876543201,0xcba9876542310],[208,200,194,146,138,74]),
  ([4480,4192,2320,2060,208],[0xcba9876542301,0xcba9876543201],[168,162,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,2060,200],[0xcba9876543201,0xcba9875643210,0xbca9842376510,0xbca9843275610],[164,162,146,134,131,84,82,70,67,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,2060,194],[0xcba9876542310,0xbca9843276510,0xcba9875643210],[161,145,137,81,73,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,2060,146],[0xbca9842376510,0xcba9876542310,0xcba9875643210],[137,74,73,67]),
  ([4480,4192,2320,2060,138],[0xcba9875643210,0xbca9843276510],[133,82,81,73,70,69,67,19,7]),
  ([4480,4192,2320,2060,131],[0xbca9843276510,0xcba9875643210,0xcba9876542310,0xcba9876543201],[74]),
  ([4480,4192,2320,2060,74],[0xbca9843276510],[69,38,37,35]),
  ([4480,4192,2320,2060,67],[0xbca9843276510,0xcba9875643210],[]),
  ([4480,4192,2320,1288,772],[0xc9ba876524301,0xcb9a875642310,0xcba9876543201,0xcb9a876542310],[208,194,152,146,131,88,82,67,28,26,19]),
  ([4480,4192,2320,1288,656],[0xcba9875643102,0xcba9876543120,0xcba9876543102,0xca9b786543210],[324,262,200,196,140,134,88,84,76,70,28,22,14,7]),
  ([4480,4192,2320,1288,644],[0xcab9875634201,0xcba9876543201,0xca9b786532410,0xcab9876534210],[324,322,262,259,208,194,152,146,131,88,84,82,70,67,28,26,22,19,7]),
  ([4480,4192,2320,1288,592],[0xcba9876543102,0xcba9876543120,0xca9b658742310],[324,292,262,200,196,176,168,164,152,148,140,134,76,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1288,580],[0xcab9876534201,0xca9b658723410,0xcba9876543201],[322,292,290,262,259,208,194,176,164,162,152,148,146,134,131,88,82,67,56,52,50,38,35,28,26,22,19,7]),
  ([4480,4192,2320,1288,536],[0xcba9875643102,0xcab9876534102,0xcba9876543120,0xcba9876543102],[518,324,262,208,196,148,134,84,70,22,7]),
  ([4480,4192,2320,1288,532],[0xcba9875643201,0xcba9876543201],[522,515,324,322,262,259,208,200,196,194,152,146,140,138,134,131,88,82,76,74,70,67,26,19,14,11,7]),
  ([4480,4192,2320,1288,518],[0xcab9875634120,0xcba9876543120,0xcab9876534210],[324,321,261,208,196,193,152,148,145,133,88,84,81,69,28,25,21]),
  ([4480,4192,2320,1288,324],[0xcab9876534201,0xcba9876543201],[208,194,176,164,162,152,148,146,134,131,88,82,67,56,52,50,38,35,28,26,22,19,7]),
  ([4480,4192,2320,1288,262],[0xcab9875634120,0xcba9876543120,0xcab9876534210],[208,196,193,152,148,145,133,88,84,81,69,28,25,21]),
  ([4480,4192,2320,1288,208],[0xcba9876543102,0xcba9876543120],[168,164,140,134,76,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1288,196],[0xcab9876534201,0xcba9876543201,0xcba9875643210],[162,152,146,131,88,82,67,56,52,50,38,35,28,26,22,19,7]),
  ([4480,4192,2320,1288,152],[0xcba9875643102,0xcab9876534102,0xcba9876543120,0xcba9876543102],[134,84,70,22,7]),
  ([4480,4192,2320,1288,148],[0xcba9875643201,0xcba9876543201],[138,131,88,82,76,74,70,67,26,19,14,11,7]),
  ([4480,4192,2320,1288,134],[0xcba9875643120,0xcab9876534120,0xcba9876543120],[88,84,81,69,28,25,21]),
  ([4480,4192,2320,1288,88],[0xcba9876543102,0xcab9876534210,0xcba9876543120],[70,52,38,22,7]),
  ([4480,4192,2320,1288,84],[0xcba9876543201,0xcba9875643210],[74,67,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,1288,70],[0xcba9875643210,0xcba9876543120,0xcab9876534210],[37,28,25,21]),
  ([4480,4192,2320,1288,28],[0xcab9876534201],[19,7]),
  ([4480,4192,2320,1288,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,1288,7],[],[]),
  ([4480,4192,2320,1168,592],[0xcba9876541023,0xcab9786542130,0xcba9876542310,0xca9b658742310,0xcba9876542130,0xcba9876542103],[328,296,268,76,56,44,28,14]),
  ([4480,4192,2320,1168,584],[0xcab9786543102,0xcba9876543120,0xca9b658724310,0xcba9876543102],[324,296,292,268,262,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1168,536],[0xcba9875643102,0xcab9786543102,0xcba9876543120,0x9bac432187650,0xcba9876543102],[328,324,268,262,84,76,70,22,14,7]),
  ([4480,4192,2320,1168,524],[0xcab9785642310,0xcba9876542301,0xcba9875643201,0xcba9876543201],[515,328,322,266,259,88,82,74,67,26,19,11]),
  ([4480,4192,2320,1168,328],[0xcba9876543102,0xcba9876543120],[292,262,196,168,164,140,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1168,268],[0xcba9875642310,0xcba9876543201,0xcab9786543210,0xcba9876542310],[259,138,131,88,82,74,67,26,19,11]),
  ([4480,4192,2320,1168,88],[0xcba9876543102,0xcba9876543120],[70,52,44,38,22,14,7]),
  ([4480,4192,2320,1168,76],[0xcba9876542301,0xcba9875643210,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,4192,2320,1168,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2320,1168,14],[],[]),
  ([4480,4192,2320,1160,592],[0xcba9876543102,0xcba9876543120,0xca9b658742310],[328,324,296,292,268,262,196,176,164,148,134,76,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1160,580],[0xcab9786534201,0xcba9876543201,0xca9b658723410],[328,322,296,292,290,268,266,262,259,88,82,67,56,52,50,38,35,28,26,22,19,7]),
  ([4480,4192,2320,1160,536],[0xcba9875643102,0xcab9786534102,0xcba9876543120,0xcba9876543102],[518,328,324,268,262,84,70,22,7]),
  ([4480,4192,2320,1160,532],[0xcba9875643201,0xcba9876543201],[522,515,328,324,322,268,266,262,259,208,196,194,146,134,131,88,82,76,74,70,67,26,19,14,11,7]),
  ([4480,4192,2320,1160,518],[0xcab9785634120,0xcba9876543120,0xcba9875643210,0xcab9786534210],[328,324,321,268,265,261,88,84,81,69,28,25,21]),
  ([4480,4192,2320,1160,328],[0xcba9876543102,0xcba9876543120],[292,262,208,196,176,164,148,134,84,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,1160,324],[0xcba9876543201,0xcba9875643210,0xcab9786534210,0xcab9785634210],[290,266,259,194,164,162,148,146,134,131,88,82,74,67,56,52,50,44,42,38,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,1160,268],[0xcba9875643201,0xcab9786534210,0xcba9876543201],[259,148,146,134,131,88,84,82,74,70,67,26,22,19,11,7]),
  ([4480,4192,2320,1160,262],[0xcba9875643120,0xcab9786534210,0xcba9876543120],[133,88,84,81,76,73,69,28,25,21,13]),
  ([4480,4192,2320,1160,88],[0xcba9876543102,0xcab9786534210,0xcba9876543120],[70,52,38,22,7]),
  ([4480,4192,2320,1160,84],[0xcba9876543201,0xcba9875643210],[74,67,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,1160,70],[0xcba9875643210,0xcba9876543120,0xcab9786534210],[37,28,25,21]),
  ([4480,4192,2320,1160,28],[0xcab9786534201],[19,7]),
  ([4480,4192,2320,1160,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,1160,7],[],[]),
  ([4480,4192,2320,1104,536],[0xcab9658743102,0xcba9876543120,0xcba9876543102,0x9bac423187650],[328,324,296,292,268,262,176,168,164,148,140,134,22,14,7]),
  ([4480,4192,2320,1104,524],[0xcab9658742301,0xcba9876542301,0xcba9876543201],[515,328,322,296,290,266,259,176,168,162,152,146,138,131,26,19,11]),
  ([4480,4192,2320,1104,328],[0xcab9658743102,0xcba9876543120,0xcba9876543102],[292,262,176,168,164,152,148,140,134,28,22,14,7]),
  ([4480,4192,2320,1104,296],[0xcba9876543102,0xcba9876543120],[262,200,196,176,164,152,148,140,134,76,70,52,38,28,22,14,7]),
  ([4480,4192,2320,1104,268],[0xcba9876542301,0xcba9876543201,0xcab9658743210],[259,176,168,162,152,146,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,1104,176],[0xcab9658742103,0xcba9876542130,0xcba9876542103],[140,28,14]),
  ([4480,4192,2320,1104,168],[0xcab9658743102,0xcba9876543120,0xcba9876543102],[148,134,28,22,14,7]),
  ([4480,4192,2320,1104,152],[0xcba9876543102,0xcab9658742130,0xcba9876543120],[134,52,44,38,22,14,7]),
  ([4480,4192,2320,1104,140],[0xcab9658741203,0xcba9876542310,0xcba9876543201],[131,42,35,26,19,11]),
  ([4480,4192,2320,1104,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2320,1104,14],[],[]),
  ([4480,4192,2320,1096,536],[0xcab9658734102,0xcba9876543102,0xcba9876543120,0x9bac423187650],[324,296,292,268,262,176,164,148,140,134,22,7]),
  ([4480,4192,2320,1096,532],[0xcba9876543201],[522,515,324,322,296,292,290,268,266,262,259,208,196,194,176,168,164,162,152,146,140,138,134,131,82,70,67,56,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,1096,518],[0xcab9658734120,0xcba9876543120],[324,321,296,292,289,268,265,261,176,164,161,152,148,145,140,137,133,28,25,21]),
  ([4480,4192,2320,1096,324],[0xcab9658734201,0xcba9876543201],[296,290,266,259,176,164,162,152,148,146,140,138,134,131,28,26,22,19,7]),
  ([4480,4192,2320,1096,296],[0xcba9876543102,0xcba9876543120],[262,208,196,176,164,152,148,140,134,84,70,52,38,28,22,14,7]),
  ([4480,4192,2320,1096,292],[0xcba9876543201,0xcab9658734210],[266,259,196,194,176,168,162,152,148,146,140,138,134,131,84,82,70,67,56,50,42,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,1096,268],[0xcba9876543201,0xcab9658734210],[259,176,168,164,162,152,148,146,138,134,131,84,82,70,67,56,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,1096,262],[0xcba9876543120,0xcab9658734210],[176,168,164,161,152,148,145,140,137,133,69,56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,1096,176],[0xcba9876543102,0xcba9876543120,0xcab9658734210],[140,134,44,38,28,22,14,7]),
  ([4480,4192,2320,1096,164],[0xcab9658734201,0xcba9876543201],[152,146,138,131,28,26,22,19,7]),
  ([4480,4192,2320,1096,152],[0xcba9876543102,0xcab9658734210,0xcba9876543120],[134,52,44,38,22,14,7]),
  ([4480,4192,2320,1096,148],[0xcba9876543201,0xcab9658734210],[138,131,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,1096,140],[0xcab9658734102,0xcba9876543201],[131,52,50,38,35,26,22,19,11,7]),
  ([4480,4192,2320,1096,134],[0xcab9658734210,0xcba9876543120],[37,28,25,21,13]),
  ([4480,4192,2320,1096,28],[0xcab9658734201],[19,7]),
  ([4480,4192,2320,1096,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,1096,7],[],[]),
  ([4480,4192,2320,1048,1030],[0xabc9431287650,0xcb9a876543210,0xcba9875643120,0xcba9876543120],[328,324,321,268,265,261,200,196,193,137,133,69]),
  ([4480,4192,2320,1048,532],[0xcb9a875642301,0xcba9876543201,0xcb9a876542310],[328,322,268,266,259,208,200,194,146,140,138,131,82,76,74,67,19,14,11]),
  ([4480,4192,2320,1048,524],[0xcba9875643201,0xcba9876543201],[515,328,324,322,266,262,259,208,200,196,194,148,146,138,134,131,84,82,74,70,67,22,19,11,7]),
  ([4480,4192,2320,1048,518],[0xcba9875643120,0xcba9876543120],[328,324,321,268,265,261,208,200,196,193,148,145,140,137,133,84,81,76,73,69,21,13]),
  ([4480,4192,2320,1048,328],[0xcba9876543102,0xcba9876543120],[292,262,208,196,176,168,164,148,140,134,84,70,52,44,38,22,14,7]),
  ([4480,4192,2320,1048,324],[0xcba9876543201,0xcba9875643210],[290,266,259,208,200,194,176,168,164,162,148,146,140,138,134,131,82,74,67,52,50,44,42,38,35,22,19,14,11,7]),
  ([4480,4192,2320,1048,268],[0xcba9875643201,0xcba9876543201],[259,208,200,196,194,148,146,138,134,131,84,82,74,70,67,22,19,11,7]),
  ([4480,4192,2320,1048,262],[0xcba9875643120,0xcba9876543120],[208,200,196,193,148,145,140,137,133,84,81,76,73,69,21,13]),
  ([4480,4192,2320,1048,208],[0xcba9876543102,0xcba9876543120],[168,164,140,134,76,70,52,44,38,22,14,7]),
  ([4480,4192,2320,1048,200],[0xcba9876543102,0xcba9876543120,0xcba9875643210],[164,148,134,84,70,52,44,38,22,14,7]),
  ([4480,4192,2320,1048,196],[0xcba9876543201,0xcba9875643210],[162,146,138,131,82,74,67,52,50,44,42,38,35,22,19,14,11,7]),
  ([4480,4192,2320,1048,148],[0xcba9875643201,0xcba9876543201],[138,131,82,76,74,70,67,19,14,11,7]),
  ([4480,4192,2320,1048,140],[0xcba9875643201,0xcba9876543201],[131,84,82,74,70,67,22,19,11,7]),
  ([4480,4192,2320,1048,134],[0xcba9875643120,0xcba9876543120],[84,81,76,73,69,21,13]),
  ([4480,4192,2320,1048,84],[0xcba9876543201],[74,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2320,1048,76],[0xcba9876543201,0xcba9875643210],[67,42,38,35,22,19,11,7]),
  ([4480,4192,2320,1048,70],[0xcba9875643210,0xcba9876543120],[37,21,13]),
  ([4480,4192,2320,1048,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,1048,14],[],[]),
  ([4480,4192,2320,1048,7],[],[]),
  ([4480,4192,2320,1036,1027],[0xcba9875642301,0xcba9876541023,0xcb9a876543210,0xcba9876542310,0xa9cb432108765],[328,266,208,200,152,138,88,74,26]),
  ([4480,4192,2320,1036,522],[0xcb9a875643120,0xcb9a876543120],[328,324,321,265,262,261,208,200,196,193,152,148,145,137,134,133,88,84,81,73,70,69,25,22,21,7]),
  ([4480,4192,2320,1036,515],[0xcba9875642301,0xcb9a876541023,0xcba9876542310],[328,266,208,200,152,138,88,74,26]),
  ([4480,4192,2320,1036,328],[0xcba9876543201],[292,290,262,259,208,196,194,176,168,164,162,152,148,146,138,134,131,84,82,70,67,56,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,1036,322],[0xcba9876542310,0xcba9875643210],[289,265,208,200,193,176,168,162,161,152,146,145,138,137,131,88,81,73,56,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,1036,266],[0xcba9875643210],[261,208,200,196,194,193,152,148,146,145,137,134,133,131,88,84,82,81,73,70,69,67,25,22,21,19,7]),
  ([4480,4192,2320,1036,259],[0xcba9875642301,0xcba9876543201,0xcba9876542310],[208,200,194,152,146,138,88,82,74,26]),
  ([4480,4192,2320,1036,208],[0xcba9876542301,0xcba9876543201],[168,162,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,1036,200],[0xcba9876543201,0xcba9875643210],[164,162,148,146,134,131,84,82,70,67,56,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,1036,194],[0xcba9876542310,0xcba9875643210],[161,152,145,137,88,81,73,56,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,1036,152],[0xcba9875643201,0xcba9876543201],[134,131,84,82,74,70,67,22,19,11,7]),
  ([4480,4192,2320,1036,146],[0xcba9875642310,0xcba9876542310],[137,88,81,74,73,67,25,11]),
  ([4480,4192,2320,1036,138],[0xcba9875643210],[133,88,84,82,81,73,70,69,67,25,22,21,19,7]),
  ([4480,4192,2320,1036,131],[0xcba9875642310,0xcba9876543201,0xcba9876542310],[88,82,74,26]),
  ([4480,4192,2320,1036,88],[0xcba9876543201],[70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,4192,2320,1036,82],[0xcba9876542310,0xcba9875643210],[73,49,42,41,35,25,11]),
  ([4480,4192,2320,1036,74],[0xcba9875643210],[69,41,38,37,35,25,22,21,19,7]),
  ([4480,4192,2320,1036,67],[0xcba9875643210,0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,2320,1036,26],[],[21,7]),
  ([4480,4192,2320,1036,19],[],[]),
  ([4480,4192,2320,1036,11],[],[]),
  ([4480,4192,2320,328,292],[0xcba9875642301,0xcba9876543201],[208,196,194,152,146,140,138,131,84,82,70,67,28,26,19,14,11]),
  ([4480,4192,2320,328,262],[0xcba9876543120],[208,196,193,176,168,164,161,152,148,145,140,137,133,84,81,69,56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,328,208],[0xcba9876543102,0xcba9876543120],[168,164,140,134,70,56,52,44,38,28,22,14,7]),
  ([4480,4192,2320,328,196],[0xcba9876543201],[176,168,162,152,146,138,131,82,67,56,52,50,44,42,38,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,328,176],[0xcba9876543102,0xcba9876543120],[140,134,84,70,44,38,28,22,14,7]),
  ([4480,4192,2320,328,168],[0xcba9876543102,0xcba9876543120],[148,134,84,70,52,38,28,22,14,7]),
  ([4480,4192,2320,328,164],[0xcba9876543201],[152,146,138,131,84,82,70,67,56,50,42,35,28,26,22,19,14,11,7]),
  ([4480,4192,2320,328,152],[0xcba9876543102,0xcba9876543120],[134,84,70,52,44,38,22,14,7]),
  ([4480,4192,2320,328,148],[0xcba9876543201],[138,131,82,70,67,56,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,328,140],[0xcba9876543201],[131,84,82,70,67,56,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,328,134],[0xcba9876543120],[84,81,69,56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,328,84],[0xcba9876543201],[67,56,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,328,70],[0xcba9876543120],[56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,328,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,4192,2320,328,52],[0xcba9876543201],[42,35,26,19,14,11,7]),
  ([4480,4192,2320,328,44],[0xcba9876543201],[35,26,22,19,11,7]),
  ([4480,4192,2320,328,38],[0xcba9876543120],[28,25,21,13]),
  ([4480,4192,2320,328,28],[],[19,11,7]),
  ([4480,4192,2320,328,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,328,14],[],[])]

theorem part0_ok : part0.all node = true := by decide +kernel

def part1 : List (List Nat × List Nat × List Nat) := [([4480,4192,2320,328,7],[],[]),
  ([4480,4192,2320,268,259],[0xcba9875642301,0xcba9876541023,0xcba9876542310],[208,200,152,138,88,74,26]),
  ([4480,4192,2320,268,208],[0xcba9876542301,0xcba9876543201],[168,162,138,131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,268,200],[0xcba9876543201,0xcba9875643210],[164,162,148,146,134,131,84,82,70,67,56,52,50,42,38,35,26,22,19,11,7]),
  ([4480,4192,2320,268,194],[0xcba9876542310,0xcba9875643210],[161,152,145,137,88,81,73,56,50,49,42,41,35,26,25,19,11]),
  ([4480,4192,2320,268,152],[0xcba9875643201,0xcba9876543201],[134,131,84,82,74,70,67,22,19,11,7]),
  ([4480,4192,2320,268,146],[0xcba9875642310,0xcba9876542310],[137,88,81,74,73,67,25,11]),
  ([4480,4192,2320,268,138],[0xcba9875643210],[133,88,84,82,81,73,70,69,67,25,22,21,19,7]),
  ([4480,4192,2320,268,131],[0xcba9875642310,0xcba9876543201,0xcba9876542310],[88,82,74,26]),
  ([4480,4192,2320,268,88],[0xcba9876543201],[70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,4192,2320,268,82],[0xcba9876542310,0xcba9875643210],[73,49,42,41,35,25,11]),
  ([4480,4192,2320,268,74],[0xcba9875643210],[69,41,38,37,35,25,22,21,19,7]),
  ([4480,4192,2320,268,67],[0xcba9875643210,0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,2320,268,26],[],[21,7]),
  ([4480,4192,2320,268,19],[],[]),
  ([4480,4192,2320,268,11],[],[]),
  ([4480,4192,2320,208,168],[0xcba9876543102,0xcba9876543120],[134,76,70,52,38,28,22,14,7]),
  ([4480,4192,2320,208,140],[0xcba9876542301,0xcba9876543201],[131,74,67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,208,76],[0xcba9876542301,0xcba9876543201],[67,56,50,42,35,26,19,11]),
  ([4480,4192,2320,208,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,4192,2320,208,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,4192,2320,208,28],[0xcba9876542301],[19,11]),
  ([4480,4192,2320,208,14],[],[]),
  ([4480,4192,2320,200,164],[0xcba9875642301,0xcba9876543201],[146,131,84,82,70,67,28,26,19,14,11]),
  ([4480,4192,2320,200,148],[0xcba9876543201],[131,82,70,67,56,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,200,134],[0xcba9876543120],[84,81,69,56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,200,84],[0xcba9876543201],[67,56,50,44,42,38,35,26,19,14,11,7]),
  ([4480,4192,2320,200,70],[0xcba9876543120],[56,52,49,44,41,37,28,25,21,13]),
  ([4480,4192,2320,200,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,4192,2320,200,52],[0xcba9876543201],[42,35,26,19,14,11,7]),
  ([4480,4192,2320,200,44],[0xcba9876543201],[35,26,22,19,11,7]),
  ([4480,4192,2320,200,38],[0xcba9876543120],[28,25,21,13]),
  ([4480,4192,2320,200,28],[],[19,11,7]),
  ([4480,4192,2320,200,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,200,14],[],[]),
  ([4480,4192,2320,200,7],[],[]),
  ([4480,4192,2320,152,134],[0xcba9875643120,0xcba9876543120],[84,81,76,73,69,21,13]),
  ([4480,4192,2320,152,84],[0xcba9876543201],[74,67,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2320,152,76],[0xcba9876543201,0xcba9875643210],[67,42,38,35,22,19,11,7]),
  ([4480,4192,2320,152,70],[0xcba9875643210,0xcba9876543120],[37,21,13]),
  ([4480,4192,2320,152,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,152,14],[],[]),
  ([4480,4192,2320,152,7],[],[]),
  ([4480,4192,2320,140,131],[0xcba9875642310,0xcba9876541023,0xcba9876542310],[88,74,26]),
  ([4480,4192,2320,140,88],[0xcba9876543201],[70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,4192,2320,140,82],[0xcba9876542310,0xcba9875643210],[73,49,42,41,35,25,11]),
  ([4480,4192,2320,140,74],[0xcba9875643210],[69,41,38,37,35,25,22,21,19,7]),
  ([4480,4192,2320,140,67],[0xcba9875643210,0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,2320,140,26],[],[21,7]),
  ([4480,4192,2320,140,19],[],[]),
  ([4480,4192,2320,140,11],[],[]),
  ([4480,4192,2320,88,70],[0xcba9876543120],[52,49,44,41,37,21,13]),
  ([4480,4192,2320,88,52],[0xcba9875642301],[19,14,11]),
  ([4480,4192,2320,88,44],[0xcba9876543201],[35,22,19,11,7]),
  ([4480,4192,2320,88,38],[0xcba9876543120],[21,13]),
  ([4480,4192,2320,88,22],[0xcba9876543120],[13]),
  ([4480,4192,2320,88,14],[],[]),
  ([4480,4192,2320,88,7],[],[]),
  ([4480,4192,2320,76,67],[0xcba9876542301,0xcba9875643210,0xcba9876543201],[42,26]),
  ([4480,4192,2320,76,42],[0xcba9875643120],[25,22,21,7]),
  ([4480,4192,2320,76,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,2320,76,26],[],[21,7]),
  ([4480,4192,2320,76,19],[],[]),
  ([4480,4192,2320,76,11],[],[]),
  ([4480,4192,2320,28,19],[],[]),
  ([4480,4192,2320,28,11],[],[]),
  ([4480,4192,2072,2054,336],[0xcba9658743120,0xcba9876543120,0xbca9342187650],[296,292,289,268,265,261,176,168,164,161,145,140,137,133,21,13]),
  ([4480,4192,2072,2054,321],[0xcba9876534120,0xcba9876521340,0xcba9658743210,0xbca9432187650,0xcba9875643210,0xcba9785643210],[161,145,21]),
  ([4480,4192,2072,2054,273],[0xbca9431287650,0xcba9786521340,0xcba9876543120,0xbca9432178650],[137,133,69]),
  ([4480,4192,2072,1044,530],[0xca9b785642130,0xcba9657843210,0xc9ba876541320,0xcb9a876543120],[336,328,321,273,268,265,14,13]),
  ([4480,4192,2072,1044,524],[0xcb9a785634210,0xc9ba657832410,0xcb9a876534201,0xc9ba876532410,0xcba9876543201],[336,322,274,259,19]),
  ([4480,4192,2072,1044,522],[0xcb9a785634120,0xcba9657843210,0xcb9a876534120],[336,324,321,274,273,262,261,19,7]),
  ([4480,4192,2072,1044,515],[0xcba9785643201,0xcba9657843210,0xcab9876542301,0xcba9876543201],[336,328,322,274,268,266,14]),
  ([4480,4192,2072,1044,336],[0xcab9658742301,0xcab9876542301,0xcba9876543201],[296,290,268,266,259,176,168,162,146,140,138,131,19,14,11]),
  ([4480,4192,2072,1044,328],[0xcba9658743201,0xcba9876543201,0xcba9875643210,0xcba9785643210],[292,290,274,262,259,168,164,162,146,140,138,134,131,19,14,11,7]),
  ([4480,4192,2072,1044,322],[0xcab9658742310,0xcab9876542310,0xcba9875643210,0xcba9785643210],[289,273,268,265,162,161,146,145,140,138,137,131,19,14,13,11]),
  ([4480,4192,2072,1044,274],[0xcab9875642310,0xcba9786543210,0xcab9876542310],[268,265,145,140,138,137,131,81,76,74,73,67,14,13,11]),
  ([4480,4192,2072,1044,268],[0xcab9875642301,0xcba9658743210,0xcba9876543201,0xcba9786543210,0xcab9876542310],[259,138,131,74,67,19,11]),
  ([4480,4192,2072,1044,266],[0xcba9786543210,0xcba9875643210,0xcba9658743210],[261,137,134,133,131,73,70,69,67,19,13,7]),
  ([4480,4192,2072,1044,259],[0xcba9786543210,0xcba9658743210,0xcba9657843210,0xcba9876543201],[14]),
  ([4480,4192,2072,1044,19],[0xcba9876543201],[14]),
  ([4480,4192,2072,1044,14],[],[]),
  ([4480,4192,2072,1044,11],[],[]),
  ([4480,4192,2072,1030,336],[0xcba9658743120,0xcba9876543120],[296,292,289,268,265,261,176,168,164,161,148,145,140,137,133,21,13]),
  ([4480,4192,2072,1030,321],[0xcba9876534120,0xcab9876521340,0xcba9658743210,0xcba9875643210,0xcba9785643210],[276,161,148,145,21]),
  ([4480,4192,2072,1030,276],[0xcab9875621430,0xcba9786543210,0xcab9876521430],[266,265,146,145,138,137,82,81,74,73,19,11]),
  ([4480,4192,2072,1030,273],[0xcba9875643120,0xcba9658743210,0xcba9658734210,0xcab9786521430,0xcba9876534210,0xcba9876543120],[137,133,73,69,13]),
  ([4480,4192,2072,1030,21],[],[11]),
  ([4480,4192,2072,336,296],[0xcba9875634102,0xcba9876543102,0xcba9876543120],[262,200,196,148,134,76,70,22,7]),
  ([4480,4192,2072,336,292],[0xcba9876543201,0xcba9658743210],[266,259,196,194,176,168,162,148,146,140,138,134,131,76,74,70,67,50,42,35,22,19,14,11,7]),
  ([4480,4192,2072,336,268],[0xcba9876543201,0xcba9658743210],[259,176,168,164,162,148,146,138,134,131,74,70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,4192,2072,336,262],[0xcba9876543120,0xcba9658743210],[176,168,164,161,148,145,140,137,133,69,52,49,44,41,37,21,13]),
  ([4480,4192,2072,336,176],[0xcba9785643102,0xcba9658743210],[22,14,7]),
  ([4480,4192,2072,336,168],[0xcba9658743102,0xcba9785634210],[22,7]),
  ([4480,4192,2072,336,164],[0xcba9658743201,0xcba9876543201],[146,138,131,22,19,14,11,7]),
  ([4480,4192,2072,336,148],[0xcba9876543201,0xcba9658743210],[138,131,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2072,336,140],[0xcba9658743102,0xcba9876543201],[131,42,38,35,22,19,11,7]),
  ([4480,4192,2072,336,134],[0xcba9658743210,0xcba9876543120],[37,21,13]),
  ([4480,4192,2072,336,22],[0xcba9876543120],[13]),
  ([4480,4192,2072,336,14],[],[]),
  ([4480,4192,2072,336,7],[],[]),
  ([4480,4192,2072,324,290],[0xcba9875634120,0xcba9876534210,0xcba9875643120,0xcba9786543210],[273,194,193,148,145,134,133,82,81,67,22,21,7]),
  ([4480,4192,2072,324,274],[0xcba9658743210,0xcba9785643210],[265,164,162,161,148,145,140,138,137,134,133,131,81,74,73,67,52,49,44,42,41,38,37,35,21,14,13,11,7]),
  ([4480,4192,2072,324,259],[0xcba9876534201,0xcba9658743210,0xcba9876543201,0xcba9785643210],[164,162,148,146,134,52,50,38,22]),
  ([4480,4192,2072,324,164],[0xcba9785634210,0xcba9658743201],[22,19,7]),
  ([4480,4192,2072,324,162],[0xcba9658734210,0xcba9785643120],[22,21,7]),
  ([4480,4192,2072,324,148],[0xcba9876543201,0xcba9658743210],[138,131,50,44,42,38,35,19,14,11,7]),
  ([4480,4192,2072,324,146],[0xcba9658743210,0xcba9876534210,0xcba9658734210],[137,133,49,42,41,38,37,35,21,14,13,11,7]),
  ([4480,4192,2072,324,134],[0xcba9658743210,0xcba9876534210],[37,35,21,19]),
  ([4480,4192,2072,324,131],[0xcba9658743210,0xcba9876534210,0xcba9876543201],[22]),
  ([4480,4192,2072,324,22],[],[13,11]),
  ([4480,4192,2072,324,19],[0xcba9876534210],[]),
  ([4480,4192,2072,324,7],[],[]),
  ([4480,4192,2072,276,266],[0xcba9875634120,0xcba9786543210,0xcba9876534120],[146,145,134,133,82,81,70,69,19,7]),
  ([4480,4192,2072,276,259],[0xcba9875643201,0xcba9786543210,0xcba9876543201],[146,140,138,134,82,76,74,70,14]),
  ([4480,4192,2072,276,146],[0xcba9785643120,0xcba9786543120],[81,76,73,70,69,14,13,7]),
  ([4480,4192,2072,276,140],[0xcba9785634210,0xcba9876543201,0xcba9786534210],[82,70,67,19,7]),
  ([4480,4192,2072,276,138],[0xcba9785634120,0xcba9786534120],[82,81,70,69,19,7]),
  ([4480,4192,2072,276,134],[0xcba9875643210],[82,81,76,74,73,69,67,19,13,11]),
  ([4480,4192,2072,276,131],[0xcba9875643201,0xcba9876543201],[82,76,74,70,14]),
  ([4480,4192,2072,276,82],[0xcba9658743120],[14,13,7]),
  ([4480,4192,2072,276,76],[0xcba9658734210],[19,7]),
  ([4480,4192,2072,276,74],[0xcba9658734120],[19,7]),
  ([4480,4192,2072,276,70],[0xcba9657834210,0xcba9657843120,0xcba9657834120,0xcba9657843012,0xcba9657834012],[37,35,19,13,11]),
  ([4480,4192,2072,276,67],[0xcba9875643210,0xcba9876543201],[14]),
  ([4480,4192,2072,276,19],[0xcba9876543201],[14]),
  ([4480,4192,2072,276,14],[],[]),
  ([4480,4192,2072,276,11],[],[]),
  ([4480,4192,2072,276,7],[],[]),
  ([4480,4192,2072,262,133],[0xcba9875643210,0xcba9658743210,0xcba9876534210],[67,19]),
  ([4480,4192,2072,262,69],[0xcba9658743102,0xcba9876534210],[19]),
  ([4480,4192,2072,262,21],[],[11]),
  ([4480,4192,2072,22,13],[],[]),
  ([4480,4192,336,296,262],[0xcba9875634120,0xcba9876543120],[200,196,193,152,148,145,133,76,73,69,28,25,21]),
  ([4480,4192,336,296,200],[0xcba9658743102,0xcba9876543120,0xcba9876543102],[176,164,148,134,28,22,14,7]),
  ([4480,4192,336,296,196],[0xcba9658742301,0xcba9876543201,0xcba9875634210],[162,152,146,138,131,28,26,19,14,11]),
  ([4480,4192,336,296,152],[0xcba9876543102,0xcba9875634210,0xcba9876543120],[134,76,70,22,7]),
  ([4480,4192,336,296,148],[0xcba9876543201],[138,131,76,74,70,67,50,38,35,26,19,14,11,7]),
  ([4480,4192,336,296,134],[0xcba9875634120,0xcba9876543120],[76,73,69,28,25,21]),
  ([4480,4192,336,296,76],[0xcba9876543201],[67,52,50,38,35,26,22,19,11,7]),
  ([4480,4192,336,296,70],[0xcba9876543120,0xcba9875634210],[37,28,25,21,13]),
  ([4480,4192,336,296,28],[0xcba9875634201],[19,7]),
  ([4480,4192,336,296,22],[0xcba9876543120],[13]),
  ([4480,4192,336,296,7],[],[]),
  ([4480,4192,336,268,259],[0xcba9876542301,0xcba9876541023,0xcba9658743210],[176,168,152,138,74,56,42,26]),
  ([4480,4192,336,268,176],[0xcba9876542310,0xcba9876543201],[138,131,74,67,42,35,26,19,11]),
  ([4480,4192,336,268,168],[0xcba9876543201],[148,146,134,131,74,70,67,52,50,38,35,26,22,19,11,7]),
  ([4480,4192,336,268,162],[0xcba9876542310,0xcba9658742130,0xcba9785632140,0xcba9567832140,0xcba9658741032,0xcba9785631042,0xcba9567831042],[137,73,41,26,25,19,11]),
  ([4480,4192,336,268,152],[0xcba9876543201],[134,131,74,70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,4192,336,268,146],[0xcba9876542310],[137,74,73,67,56,49,42,41,35,25,11])]

theorem part1_ok : part1.all node = true := by decide +kernel

def part2 : List (List Nat × List Nat × List Nat) := [([4480,4192,336,268,138],[],[133,73,70,69,67,56,52,50,49,41,38,37,35,25,22,21,19,7]),
  ([4480,4192,336,268,131],[0xcba9876542301,0xcba9876543201],[74,56,50,42,26]),
  ([4480,4192,336,268,74],[0xcba9658743120],[25,22,21,7]),
  ([4480,4192,336,268,67],[0xcba9658740132,0xcba9876543201],[26]),
  ([4480,4192,336,268,56],[0xcba9876543201],[38,35,22,19,11,7]),
  ([4480,4192,336,268,50],[0xcba9876542310],[41,25,11]),
  ([4480,4192,336,268,42],[],[37,25,22,21,19,7]),
  ([4480,4192,336,268,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,336,268,26],[],[21,7]),
  ([4480,4192,336,268,19],[],[]),
  ([4480,4192,336,268,11],[],[]),
  ([4480,4192,336,176,28],[0xcba9876542301],[19,11]),
  ([4480,4192,336,176,14],[],[]),
  ([4480,4192,336,168,28],[0xcba9785634201],[19,7]),
  ([4480,4192,336,168,22],[0xcba9876543120],[13]),
  ([4480,4192,336,168,7],[],[]),
  ([4480,4192,336,152,134],[0xcba9876543120,0xcba9658742310],[52,49,44,41,37,21,13]),
  ([4480,4192,336,152,52],[0xcba9658742301],[19,14,11]),
  ([4480,4192,336,152,44],[0xcba9876543201],[35,22,19,11,7]),
  ([4480,4192,336,152,38],[0xcba9876543120],[21,13]),
  ([4480,4192,336,152,22],[0xcba9876543120],[13]),
  ([4480,4192,336,152,14],[],[]),
  ([4480,4192,336,152,7],[],[]),
  ([4480,4192,336,140,131],[0xcba9658743210,0xcba9876542310,0xcba9876543201],[42,26]),
  ([4480,4192,336,140,42],[0xcba9658743120],[25,22,21,7]),
  ([4480,4192,336,140,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,4192,336,140,26],[],[21,7]),
  ([4480,4192,336,140,19],[],[]),
  ([4480,4192,336,140,11],[],[]),
  ([4480,4192,336,28,19],[],[]),
  ([4480,4192,336,28,11],[],[]),
  ([4480,4192,280,262,148],[0xcba9875621430,0xcba9876521430],[138,137,82,81,74,73,19,11]),
  ([4480,4192,280,262,145],[0xcba9875643120,0xcba9876543120,0xcba9876534210],[84,76,73,69,13]),
  ([4480,4192,280,262,84],[0xcba9876521430],[74,73,50,49,42,41,19,11]),
  ([4480,4192,280,262,81],[0xcba9876543120,0xcba9875643210,0xcba9876534210,0xcba9875634210],[41,37,13]),
  ([4480,4192,280,262,21],[],[11]),
  ([4480,4192,280,148,82],[0xcba9786542310,0xcba9658741230],[49,44,42,41,35,14,13,11]),
  ([4480,4192,280,148,76],[0xcba9786542301,0xcba9658714320,0xcba9875643210,0xcba9658714302],[35,19,11]),
  ([4480,4192,280,148,74],[0xcba9875643210,0xcba9658714032],[38,37,35,19,13,7]),
  ([4480,4192,280,148,67],[0xcba9875643210,0xcba9876543201],[14]),
  ([4480,4192,280,148,19],[0xcba9876543201],[14]),
  ([4480,4192,280,148,14],[],[]),
  ([4480,4192,280,148,11],[],[]),
  ([4480,4192,280,134,84],[0xcba9658732410,0xcba9786521430],[42,41,19,11]),
  ([4480,4192,280,134,81],[0xcba9658741203,0xcba9876543120],[13]),
  ([4480,4192,280,134,21],[],[11]),
  ([4480,4192,280,84,19],[0xcba9876543201],[14]),
  ([4480,4192,280,84,14],[],[]),
  ([4480,4192,280,84,11],[],[]),
  ([4480,4192,280,70,21],[],[11]),
  ([4480,4192,280,22,13],[],[]),
  ([4480,2368,1312,784,224],[0xbca9867542103,0xcba9876542130,0xbac9865743210,0xcba9876542103,0xcba9876542310],[152,140,28,14]),
  ([4480,2368,1312,784,200],[0xbca9867543102,0xcb9a876453120,0xcba9876543120,0xcba9876543102,0xc9ba874653210],[164,134,56,52,44,38,14,7]),
  ([4480,2368,1312,784,140],[0xca9b875462310,0xcab9875642301,0xacb9857643210,0xcba9876542310,0xcba9876543201],[131,74,67,11]),
  ([4480,2368,1312,784,14],[],[]),
  ([4480,2368,1312,704,280],[0xbca9867543102,0xcba9876534102,0xcba9876543120,0xcba9876543102],[176,164,148,134,52,38,22,7]),
  ([4480,2368,1312,704,176],[0xcba9876541023,0xcba9876542130,0xcba9876542310,0xcba9876542103],[140,104,88,76,44,28,14]),
  ([4480,2368,1312,704,152],[0xcba9876534102,0xcba9876543120,0xcba9876543102,0xbca9867543210],[134,84,70,52,38,22,7]),
  ([4480,2368,1312,704,56],[0xcba9876543102,0xcba9876534120],[38,22,7]),
  ([4480,2368,1312,704,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1312,656,280],[0xcab9875643102,0xcba9876543120,0xcba9876543102],[224,200,196,140,134,112,104,100,84,76,70,22,14,7]),
  ([4480,2368,1312,656,268],[0xcab9875642301,0xcba9876543201,0xcba9876542310],[224,200,194,138,131,112,104,98,88,82,74,67,26,19,11]),
  ([4480,2368,1312,656,224],[0xcab9875642103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[140,88,76,28,14]),
  ([4480,2368,1312,656,200],[0xcba9876543102,0xcba9876543120],[164,134,112,100,84,70,56,52,44,38,28,22,14,7]),
  ([4480,2368,1312,656,140],[0xcab9875642301,0xcba9876543201,0xcba9876542310],[131,112,104,98,88,82,74,67,26,19,11]),
  ([4480,2368,1312,656,112],[0xcba9876542103,0xcba9876542130,0xcab9875642310],[76,28,14]),
  ([4480,2368,1312,656,104],[0xcba9876543102,0xcab9875643120,0xcba9876543120],[84,70,28,22,14,7]),
  ([4480,2368,1312,656,88],[0xcba9876543102,0xcba9876543120],[70,52,44,38,22,14,7]),
  ([4480,2368,1312,656,76],[0xcba9876542301,0xcab9875643210,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,2368,1312,656,28],[0xcba9876542301],[19,11]),
  ([4480,2368,1312,656,14],[],[]),
  ([4480,2368,1312,536,276],[0xacb9857643201,0xcab9875643201,0xcba9876543201],[224,208,200,196,194,146,140,138,134,131,19,14,11,7]),
  ([4480,2368,1312,536,262],[0xacb9857634210,0xcab9875643120,0xcba9876534120],[224,208,196,193,148,145,133,21]),
  ([4480,2368,1312,536,224],[0xcba9876534102,0xbca9867543102,0xbac9865743210,0xcba9876543120,0xcba9876543102],[148,134,22,7]),
  ([4480,2368,1312,536,208],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[168,164,140,134,52,44,38,22,14,7]),
  ([4480,2368,1312,536,196],[0xbca9867534201,0xcba9876543201,0xcab9875643210,0xcba9876534210],[162,146,131,52,50,38,35,22,19,7]),
  ([4480,2368,1312,536,148],[0xcab9875643201,0xacb9857643210,0xcba9876543201],[138,131,82,76,74,70,67,19,14,11,7]),
  ([4480,2368,1312,536,134],[0xcba9876534120,0xbac9865743102,0xbca9867543210,0xcba9876543120],[69,21]),
  ([4480,2368,1312,536,22],[0xcba9876543120],[13]),
  ([4480,2368,1312,536,7],[],[]),
  ([4480,2368,1312,280,224],[0xcba9876534102,0xbca9867543102,0xbac9865743210,0xcba9876543120,0xcba9876543102],[148,134,22,7]),
  ([4480,2368,1312,280,208],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[168,164,140,134,52,44,38,22,14,7]),
  ([4480,2368,1312,280,196],[0xbca9867534201,0xcba9876543201,0xcab9875643210,0xcba9876534210],[162,146,131,52,50,38,35,22,19,7]),
  ([4480,2368,1312,280,148],[0xcab9875643201,0xacb9857643210,0xcba9876543201],[138,131,82,76,74,70,67,19,14,11,7]),
  ([4480,2368,1312,280,134],[0xcba9876534120,0xbac9865743102,0xbca9867543210,0xcba9876543120],[69,21]),
  ([4480,2368,1312,280,22],[0xcba9876543120],[13]),
  ([4480,2368,1312,280,7],[],[]),
  ([4480,2368,1312,224,152],[0xcab9875643102,0xcba9876534102,0xcba9876543120,0xcba9876543102],[134,84,70,22,7]),
  ([4480,2368,1312,224,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1312,208,168],[0xcba9876543102,0xcab9875634120,0xcba9876543120],[134,100,76,70,28,22,7]),
  ([4480,2368,1312,208,140],[0xcba9876542301,0xcba9876543201,0xbca9867543210],[131,74,67,56,50,42,35,26,19,11]),
  ([4480,2368,1312,208,56],[0xcba9876543102],[38,22,14,7]),
  ([4480,2368,1312,208,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1312,208,28],[0xcba9876542301],[19,11]),
  ([4480,2368,1312,208,14],[],[]),
  ([4480,2368,1312,152,134],[0xcba9876534120,0xcba9876521340,0xcab9875643210,0xacb9857643210],[84,81,21]),
  ([4480,2368,1312,152,84],[0xbca9867542301,0xcba9876543201],[50,44,42,35,19,14,11]),
  ([4480,2368,1312,152,70],[0xcab9875643210,0xcba9876543120,0xcba9876534210,0xacb9857610432],[21]),
  ([4480,2368,1312,152,22],[0xcba9876543120],[13]),
  ([4480,2368,1312,152,7],[],[]),
  ([4480,2368,1312,28,19],[],[]),
  ([4480,2368,1216,560,296],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[276,262,164,152,148,140,134,38,28,22,14,7]),
  ([4480,2368,1216,560,268],[0xbca9867542310,0xcba9876452310,0xcab9786543210,0xcba9876543201],[259,138,131,42,35,11]),
  ([4480,2368,1216,560,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1216,560,14],[],[]),
  ([4480,2368,1216,304,268],[0xbca9867452310,0xcba9876324510,0xcba9876453210,0xcba9876543201],[168,162,131,42,35]),
  ([4480,2368,1216,304,168],[0xcab9786534102,0xcba9876543120,0xcba9876543102],[100,88,84,70,38,28,22,7]),
  ([4480,2368,1216,304,140],[0xcab9786324501,0xbca9867543210,0xcba9876453210,0xcba9876543201],[67,42,35]),
  ([4480,2368,1216,304,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1216,304,14],[],[]),
  ([4480,2368,1216,56,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,1216,56,7],[],[]),
  ([4480,2368,1184,608,304],[0xbc9a867542103,0xcba9876542130,0xa9cb576842310,0xcba9876542103],[268,208,200,152,140,28,14]),
  ([4480,2368,1184,608,280],[0xcba9876534102,0xbc9a867543120,0xcba9876543102,0xcab9785643210,0xcba9876543120],[262,148,134,52,38,22,7]),
  ([4480,2368,1184,608,28],[0xcba9876534201,0xcba9876532401],[19]),
  ([4480,2368,1184,592,304],[0xbc9a867452103,0xcba9876542130,0xcba9876542103,0xcba9876542310],[268,200,152,140,44,14]),
  ([4480,2368,1184,592,296],[0xcba9876543102,0xcba9876543120],[276,262,200,196,152,148,140,134,100,76,70,52,38,28,22,14,7]),
  ([4480,2368,1184,592,268],[0xbc9a867452301,0xcba9876542301,0xcba9876543201],[259,200,194,152,146,138,131,56,50,42,35,11]),
  ([4480,2368,1184,592,200],[0xcba9876543102,0xbc9a867453120,0xcba9876543120],[148,134,56,52,44,38,14,7]),
  ([4480,2368,1184,592,152],[0xcba9876543102,0xcba9876543120],[134,104,100,76,70,52,44,38,22,14,7]),
  ([4480,2368,1184,592,140],[0xcba9876542301,0xcba9876543201,0xbc9a867453210],[131,74,67,56,50,42,35,26,19,11]),
  ([4480,2368,1184,592,56],[0xcba9876543102,0xbc9a867453120],[38,14,7]),
  ([4480,2368,1184,592,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1184,592,14],[],[]),
  ([4480,2368,1184,536,304],[0xcba9876543102,0xcba9876543120],[268,262,208,200,196,148,140,134,104,100,84,76,70,44,38,22,14,7]),
  ([4480,2368,1184,536,292],[0xcba9876534201,0xcba9876543201,0xcab9785643210],[274,259,196,194,148,146,134,131,112,98,84,82,70,67,50,35,22,19,7]),
  ([4480,2368,1184,536,276],[0xcba9876543201,0xcab9785643210],[266,259,146,140,138,134,131,112,104,100,98,82,76,74,70,67,50,44,42,38,35,19,14,11,7]),
  ([4480,2368,1184,536,262],[0xcba9876534120,0xcab9785643210,0xcba9876543120],[133,112,100,97,84,81,69,52,49,37,21]),
  ([4480,2368,1184,536,112],[0xcba9876543102,0xcab9785643210,0xcba9876543120],[76,70,22,14,7]),
  ([4480,2368,1184,536,100],[0xcab9785634210,0xcba9876543201,0xcba9876534210],[82,67,22,19,7]),
  ([4480,2368,1184,536,84],[0xcba9876543201],[74,67,50,44,42,38,35,19,14,11,7]),
  ([4480,2368,1184,536,70],[0xcab9785643210,0xcba9876543120,0xcba9876534210],[37,21]),
  ([4480,2368,1184,536,22],[0xcba9876543120],[13]),
  ([4480,2368,1184,536,7],[],[]),
  ([4480,2368,1184,304,268],[0xcba9876542301,0xcba9876543201],[208,200,194,152,146,138,131,104,98,88,82,74,67,42,35,26,19,11]),
  ([4480,2368,1184,304,208],[0xcab9785642103,0xcba9876542130,0xcba9876542310,0xcba9876542103],[104,76,28,14]),
  ([4480,2368,1184,304,200],[0xcab9785634120,0xcba9876543102,0xcba9876543120],[100,84,70,28,22,7]),
  ([4480,2368,1184,304,152],[0xcba9876543102,0xcba9876543120],[134,104,100,84,76,70,44,38,22,14,7]),
  ([4480,2368,1184,304,140],[0xcba9876542301,0xcba9876543201],[131,104,98,88,82,74,67,42,35,26,19,11]),
  ([4480,2368,1184,304,104],[0xcba9876543102,0xcba9876543120],[84,70,38,28,22,14,7]),
  ([4480,2368,1184,304,88],[0xcba9876543102,0xcba9876543120],[70,44,38,22,14,7]),
  ([4480,2368,1184,304,76],[0xcba9876542310,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,2368,1184,304,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1184,304,28],[0xcba9876542301],[19,11]),
  ([4480,2368,1184,304,14],[],[]),
  ([4480,2368,1184,280,262],[0xcba9876534120,0xcba9876521340,0xcab9785643210],[148,145,112,97,84,81,52,49,21]),
  ([4480,2368,1184,280,148],[0xcab9785642301,0xcba9876543201],[112,104,98,82,76,74,70,67,19,14,11]),
  ([4480,2368,1184,280,134],[0xcba9876534120,0xcab9785621340,0xcba9876543120],[112,97,84,81,69,21]),
  ([4480,2368,1184,280,112],[0xcba9876543102,0xcba9876543120],[76,70,44,38,22,14,7]),
  ([4480,2368,1184,280,100],[0xcba9876534210,0xcba9876543201],[82,67,50,35,22,19,7])]

theorem part2_ok : part2.all node = true := by decide +kernel

def part3 : List (List Nat × List Nat × List Nat) := [([4480,2368,1184,280,84],[0xcba9876543201],[74,67,50,44,42,38,35,19,14,11,7]),
  ([4480,2368,1184,280,70],[0xcba9876534120,0xcba9876543120],[52,49,37,21]),
  ([4480,2368,1184,280,52],[0xcba9876543201],[42,35,19,14,11,7]),
  ([4480,2368,1184,280,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,1184,280,22],[0xcba9876543120],[13]),
  ([4480,2368,1184,280,7],[],[]),
  ([4480,2368,1184,112,76],[0xcba9876542310,0xcba9876543201],[67,42,35,26,19,11]),
  ([4480,2368,1184,112,28],[0xcba9876542301],[19,11]),
  ([4480,2368,1184,112,14],[],[]),
  ([4480,2368,1184,88,70],[0xcba9876534120,0xcba9876521340],[52,49,21]),
  ([4480,2368,1184,88,52],[0xcab9785642301],[19,14,11]),
  ([4480,2368,1184,88,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,1184,88,22],[0xcba9876543120],[13]),
  ([4480,2368,1184,88,7],[],[]),
  ([4480,2368,1184,28,19],[],[]),
  ([4480,2368,1072,552,292],[0x9acb534876210,0xcb9a876534201,0xbca9867543201,0xcba9876543201],[280,274,259,208,196,194,148,146,134,131,7]),
  ([4480,2368,1072,552,280],[0xbca9867543102,0xcb9a876534120,0xcba9876543102,0xcba9876543120],[262,224,208,196,164,148,134,38,22,7]),
  ([4480,2368,1072,552,276],[0xbca9867543201,0xcba9876543201,0xa9cb543876210],[266,259,208,200,196,194,164,162,152,146,140,138,134,131,38,35,26,19,14,11,7]),
  ([4480,2368,1072,552,262],[0xbc9a867534120,0xcba9876543120,0xa9cb543876210,0xcb9a876534210],[208,196,193,152,148,145,133,37,28,25,21]),
  ([4480,2368,1072,552,208],[0xbca9867543102,0xa9cb543876210,0xcba9876543120,0xcba9876543102],[140,134,28,22,14,7]),
  ([4480,2368,1072,552,196],[0xbc9a867534201,0xa9cb543876210,0xcba9876543201,0xcb9a876534210],[146,131,28,26,22,19,7]),
  ([4480,2368,1072,552,148],[0xa9cb543876201,0xcba9876543201],[138,131,76,74,70,67,7]),
  ([4480,2368,1072,552,134],[0xa9cb543876210,0xcb9a876534120,0xcba9876543120],[69,21]),
  ([4480,2368,1072,552,7],[],[]),
  ([4480,2368,1072,524,296],[0xbc9a867325401,0xcba9876543201,0xcb9a876325410],[276,274,259,224,208,194,164,162,148,146,131,38,35,22,19]),
  ([4480,2368,1072,524,290],[0xbca9867542310,0xcba9876542310,0xcba9876453210],[273,265,224,208,200,194,193,168,161,152,146,145,138,137,131,41,26,25,19,11]),
  ([4480,2368,1072,524,259],[0xcba9876452301,0xcb9a876324510,0xbca9867543201,0xcba9876543201],[224,194,168,162,42]),
  ([4480,2368,1072,524,224],[0xbca9867542310,0xcba9876543201,0xcba9876542310],[152,146,138,131,42,35,26,19,11]),
  ([4480,2368,1072,524,194],[0xcba9876452310,0xcb9a876324510,0xbca9867543210],[168,161,42,41,35]),
  ([4480,2368,1072,524,168],[0xcb9a876325401,0xcba9876543201],[148,146,131,100,98,84,82,67,38,35,22,19]),
  ([4480,2368,1072,524,162],[0xcba9876542310,0xbca9867543210,0xcba9876453210,0xbca9867453210],[145,137,97,82,81,74,73,67,41,26,25,19,11]),
  ([4480,2368,1072,524,131],[0xbca9867543210,0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,1072,524,42],[0xcb9a876325410],[37,22,21,19]),
  ([4480,2368,1072,524,35],[0xcba9876453210],[]),
  ([4480,2368,1072,296,276],[0xbca9867452301,0xcba9876452310,0xcba9876543201],[224,200,194,164,162,140,138,131,38,35,14,11]),
  ([4480,2368,1072,296,262],[0xbca9867543120,0xcba9876543120],[224,208,200,196,193,164,161,152,148,145,140,137,133,37,28,25,21,13]),
  ([4480,2368,1072,296,224],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[152,148,140,134,38,28,22,14,7]),
  ([4480,2368,1072,296,208],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[164,140,134,38,28,22,14,7]),
  ([4480,2368,1072,296,200],[0xbca9867543102,0xcba9876543120,0xcba9876543102],[164,148,134,38,28,22,14,7]),
  ([4480,2368,1072,296,196],[0xbca9867543201,0xcba9876543201],[162,152,146,138,131,38,35,28,26,22,19,14,11,7]),
  ([4480,2368,1072,296,164],[0xcba9876543201],[152,146,138,131,98,88,84,82,76,74,70,67,35,28,26,22,19,14,11,7]),
  ([4480,2368,1072,296,152],[0xcba9876543102,0xcba9876543120,0xbca9867543210],[134,84,76,70,38,22,14,7]),
  ([4480,2368,1072,296,148],[0xcba9876543201,0xbca9867543210],[138,131,82,76,74,70,67,38,35,26,19,14,11,7]),
  ([4480,2368,1072,296,140],[0xbca9867543102,0xcba9876543201],[131,74,70,67,38,35,26,22,19,11,7]),
  ([4480,2368,1072,296,134],[0xbca9867543210,0xcba9876543120],[69,37,28,25,21,13]),
  ([4480,2368,1072,296,38],[0xcba9876543120],[28,25,21,13]),
  ([4480,2368,1072,296,28],[],[19,11,7]),
  ([4480,2368,1072,296,22],[0xcba9876543120],[13]),
  ([4480,2368,1072,296,14],[],[]),
  ([4480,2368,1072,296,7],[],[]),
  ([4480,2368,1072,268,259],[0xcba9876452301,0xcba9876541023,0xbca9867542310,0xcba9876542310],[224,200,168,138,42]),
  ([4480,2368,1072,268,224],[0xbca9867542310,0xcba9876543201,0xcba9876542310],[152,146,138,131,42,35,26,19,11]),
  ([4480,2368,1072,268,200],[0xbca9867453210,0xcba9876543201,0xcba9876453210],[164,162,134,131,42,38,35,11,7]),
  ([4480,2368,1072,268,194],[0xcba9876452310,0xbca9867542310,0xcba9876542310],[168,161,137,42,41,35,11]),
  ([4480,2368,1072,268,168],[0xcba9876543201],[148,146,134,131,100,98,88,84,82,74,70,67,38,35,26,22,19,11,7]),
  ([4480,2368,1072,268,162],[0xcba9876542310,0xbca9867543210,0xcba9876453210,0xbca9867453210],[145,137,97,82,81,74,73,67,41,26,25,19,11]),
  ([4480,2368,1072,268,138],[0xbca9867543210,0xcba9876453210],[133,73,70,69,67,41,38,37,35,7]),
  ([4480,2368,1072,268,131],[0xbca9867543210,0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,1072,268,42],[],[37,25,22,21,19,7]),
  ([4480,2368,1072,268,35],[0xcba9876453210],[]),
  ([4480,2368,1072,268,11],[],[]),
  ([4480,2368,1072,224,152],[0xcba9876543102,0xcba9876543120],[134,84,76,70,44,38,22,14,7]),
  ([4480,2368,1072,224,140],[0xcba9876542301,0xcba9876543201,0xbca9867543210],[131,74,67,42,35,26,19,11]),
  ([4480,2368,1072,224,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,1072,224,28],[0xcba9876542301],[19,11]),
  ([4480,2368,1072,224,14],[],[]),
  ([4480,2368,1072,200,164],[0xcba9876543201],[146,131,98,84,82,70,67,42,35,28,26,22,19,14,11,7]),
  ([4480,2368,1072,200,134],[0xcba9876453120,0xbca9867543210,0xcba9876543120],[69,44,41,37,13]),
  ([4480,2368,1072,200,44],[0xcba9876543201],[35,26,22,19,11,7]),
  ([4480,2368,1072,200,38],[0xcba9876453210,0xcba9876543120],[21,13]),
  ([4480,2368,1072,200,14],[],[]),
  ([4480,2368,1072,200,7],[],[]),
  ([4480,2368,1072,168,148],[0xcba9876452301,0xcba9876543201],[131,100,98,76,74,67,38,35,14,11]),
  ([4480,2368,1072,168,134],[0xcba9876543120],[100,97,88,84,81,76,73,69,37,28,25,21,13]),
  ([4480,2368,1072,168,100],[0xbca9867542301,0xcba9876543201],[35,28,26,19,14,11]),
  ([4480,2368,1072,168,88],[0xcba9876543102,0xbca9867453120],[38,14,7]),
  ([4480,2368,1072,168,84],[0xbca9867452301,0xcba9876543201],[38,35,14,11]),
  ([4480,2368,1072,168,76],[0xcba9876543201],[67,38,35,26,22,19,11,7]),
  ([4480,2368,1072,168,70],[0xcba9876543120],[37,28,25,21,13]),
  ([4480,2368,1072,168,38],[0xcba9876543120],[28,25,21,13]),
  ([4480,2368,1072,168,28],[],[19,11,7]),
  ([4480,2368,1072,168,22],[0xcba9876543120],[13]),
  ([4480,2368,1072,168,14],[],[]),
  ([4480,2368,1072,168,7],[],[]),
  ([4480,2368,1072,140,131],[0xcba9876452310,0xbca9867543210,0xcba9876543201,0xcba9876542310],[74,42]),
  ([4480,2368,1072,140,74],[0xbca9867453120,0xbca9867543120],[41,38,37,7]),
  ([4480,2368,1072,140,67],[0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,1072,140,42],[],[37,25,22,21,19,7]),
  ([4480,2368,1072,140,35],[0xcba9876453210],[]),
  ([4480,2368,1072,140,11],[],[]),
  ([4480,2368,1072,44,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,2368,1072,44,26],[0xcba9876453021],[7]),
  ([4480,2368,1072,44,19],[],[]),
  ([4480,2368,1072,44,11],[],[]),
  ([4480,2368,304,268,224],[0xbca9867542310,0xcba9876543201,0xcba9876542310],[152,146,138,131,42,35,26,19,11]),
  ([4480,2368,304,268,194],[0xcba9876452310,0xcba9876324510,0xbca9867543210],[168,161,42,41,35]),
  ([4480,2368,304,268,168],[0xcba9876325401,0xcba9876543201],[148,146,131,100,98,84,82,67,38,35,22,19]),
  ([4480,2368,304,268,162],[0xcba9876542310,0xbca9867543210,0xcba9876453210,0xbca9867453210],[145,137,97,82,81,74,73,67,41,26,25,19,11]),
  ([4480,2368,304,268,131],[0xbca9867543210,0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,304,268,42],[0xcba9876325410],[37,22,21,19]),
  ([4480,2368,304,268,35],[0xcba9876453210],[]),
  ([4480,2368,304,224,152],[0xcba9876543102,0xcba9876543120],[134,84,76,70,44,38,22,14,7]),
  ([4480,2368,304,224,140],[0xcba9876542301,0xcba9876543201,0xbca9867543210],[131,74,67,42,35,26,19,11]),
  ([4480,2368,304,224,44],[0xcba9876542310,0xcba9876543201],[35,26,19,11]),
  ([4480,2368,304,224,28],[0xcba9876542301],[19,11]),
  ([4480,2368,304,224,14],[],[]),
  ([4480,2368,304,200,164],[0xcba9876543201],[146,131,98,84,82,70,67,42,35,28,26,22,19,14,11,7]),
  ([4480,2368,304,200,134],[0xcba9876453120,0xbca9867543210,0xcba9876543120],[69,44,41,37,13]),
  ([4480,2368,304,200,44],[0xcba9876543201],[35,26,22,19,11,7]),
  ([4480,2368,304,200,38],[0xcba9876453210,0xcba9876543120],[21,13]),
  ([4480,2368,304,200,14],[],[]),
  ([4480,2368,304,200,7],[],[]),
  ([4480,2368,304,168,148],[0xcba9876452301,0xcba9876543201],[131,100,98,76,74,67,38,35,14,11]),
  ([4480,2368,304,168,134],[0xcba9876543120],[100,97,88,84,81,76,73,69,37,28,25,21,13]),
  ([4480,2368,304,168,100],[0xbca9867542301,0xcba9876543201],[35,28,26,19,14,11]),
  ([4480,2368,304,168,88],[0xcba9876543102,0xbca9867453120],[38,14,7]),
  ([4480,2368,304,168,84],[0xbca9867452301,0xcba9876543201],[38,35,14,11]),
  ([4480,2368,304,168,76],[0xcba9876543201],[67,38,35,26,22,19,11,7]),
  ([4480,2368,304,168,70],[0xcba9876543120],[37,28,25,21,13]),
  ([4480,2368,304,168,38],[0xcba9876543120],[28,25,21,13]),
  ([4480,2368,304,168,28],[],[19,11,7]),
  ([4480,2368,304,168,22],[0xcba9876543120],[13]),
  ([4480,2368,304,168,14],[],[]),
  ([4480,2368,304,168,7],[],[]),
  ([4480,2368,304,140,131],[0xcba9876452310,0xbca9867543210,0xcba9876543201,0xcba9876542310],[74,42]),
  ([4480,2368,304,140,74],[0xbca9867453120,0xbca9867543120],[41,38,37,7]),
  ([4480,2368,304,140,67],[0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,304,140,42],[],[37,25,22,21,19,7]),
  ([4480,2368,304,140,35],[0xcba9876453210],[]),
  ([4480,2368,304,140,11],[],[]),
  ([4480,2368,304,44,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,2368,304,44,26],[0xcba9876453021],[7]),
  ([4480,2368,304,44,19],[],[]),
  ([4480,2368,304,44,11],[],[]),
  ([4480,2368,224,152,134],[0xcba9876534120,0xcba9876521340],[84,81,52,49,21]),
  ([4480,2368,224,152,84],[0xbca9867542301,0xcba9876543201],[50,44,42,35,19,14,11]),
  ([4480,2368,224,152,70],[0xcba9876534120,0xbca9867521340],[52,49,21]),
  ([4480,2368,224,152,52],[0xcba9876543201],[42,35,19,14,11,7]),
  ([4480,2368,224,152,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,224,152,22],[0xcba9876543120],[13]),
  ([4480,2368,224,152,7],[],[]),
  ([4480,2368,224,56,38],[0xcba9876534210,0xcba9876543120],[21]),
  ([4480,2368,224,56,22],[0xcba9876543120],[13]),
  ([4480,2368,224,56,7],[],[]),
  ([4480,2368,224,28,19],[],[]),
  ([4480,2368,176,140,131],[0xcba9876452310,0xcba9876541023,0xcba9876542310,0xcba9876105432],[104,42]),
  ([4480,2368,176,140,104],[0xcba9876325401,0xcba9876543201],[84,82,67,38,35,22,19]),
  ([4480,2368,176,140,98],[0xcba9876542310,0xcba9876453210,0xbca9867531042],[73,41,26,25,19,11]),
  ([4480,2368,176,140,67],[0xcba9876453210,0xcba9876542310,0xcba9876543201],[42]),
  ([4480,2368,176,140,42],[0xcba9876325410],[37,22,21,19])]

theorem part3_ok : part3.all node = true := by decide +kernel

def part4 : List (List Nat × List Nat × List Nat) := [([4480,2368,176,140,35],[0xcba9876453210],[]),
  ([4480,2368,176,104,38],[0xcba9876543120,0xbca9867534210],[28,25,21]),
  ([4480,2368,176,104,28],[0xbca9867534201],[19,7]),
  ([4480,2368,176,104,22],[0xcba9876543120],[13]),
  ([4480,2368,176,104,7],[],[]),
  ([4480,2368,176,76,42],[0xbca9867325410],[37,22,21,19]),
  ([4480,2368,176,76,35],[0xcba9876453210],[]),
  ([4480,2368,176,44,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,2368,176,44,26],[0xcba9876453021],[7]),
  ([4480,2368,176,44,19],[],[]),
  ([4480,2368,176,44,11],[],[]),
  ([4480,2368,56,38,21],[],[11]),
  ([4480,2144,1048,518,336],[0xacb9438765210,0xcab9874365120,0xcba9876543120],[296,292,289,261,168,164,161,133]),
  ([4480,2144,1048,518,321],[0xcba9876534120,0xcb9a876521340,0xbca9658743210,0xc9ba872165430,0xc9ba782165430],[161,145,21]),
  ([4480,2144,1048,336,296],[0xcba9875634102,0xcab9873456120,0xcba9876543102,0xcba9876543120],[262,200,196,134,76,70,7]),
  ([4480,2144,1048,336,292],[0xcba9876543201,0xacb9438765210,0xbac9654387210,0xacb9438765120],[266,259,196,194,168,162,148,146,140,138,134,131,70,67,50,42,35,22,19,14,11,7]),
  ([4480,2144,1048,336,262],[0xcab9874365120,0xbca9658743210,0xcba9876543120],[168,164,161,133,69,44,41,37]),
  ([4480,2144,1048,336,168],[0xabc9436587102,0xcba9785634120,0xacb9438765210],[7]),
  ([4480,2144,1048,336,164],[0xbca9658743201,0xbac9654387120,0xcba9876543201],[138,131,14,11,7]),
  ([4480,2144,1048,336,134],[0xbac9654387102,0xcba9876543120,0xacb9438765210],[37]),
  ([4480,2144,1048,336,7],[],[]),
  ([4480,2144,1048,324,290],[0xcba9875634120,0xcba9876534210,0xcba9875643120,0xcba9786543210],[273,194,193,148,145,134,133,82,81,67,22,21,7]),
  ([4480,2144,1048,324,274],[0xcab9874365120,0xbca9658743210,0xcba9785643210],[164,162,161,134,133,81,74,73,67,44,41,38,37,35,7]),
  ([4480,2144,1048,324,259],[0xcba9876534201,0xbca9658743210,0xcba9876543201,0xcba9785643210],[164,162,148,146,134,52,50,38,22]),
  ([4480,2144,1048,324,164],[0xcba9785634210,0xbca9658743201],[22,19,7]),
  ([4480,2144,1048,324,162],[0xbca9658734210,0xcba9785643120],[22,21,7]),
  ([4480,2144,1048,324,148],[0xcab9784365201,0xbca9658743210,0xcba9876543201],[44,42,38,35,7]),
  ([4480,2144,1048,324,146],[0xcab9784365120,0xbca9658734210],[41,38,37,35,7]),
  ([4480,2144,1048,324,134],[0xbca9658743210,0xcba9876534210],[37,35,21,19]),
  ([4480,2144,1048,324,131],[0xbca9658743210,0xcba9876534210,0xcba9876543201],[22]),
  ([4480,2144,1048,324,22],[],[13,11]),
  ([4480,2144,1048,324,19],[0xcba9876534210],[]),
  ([4480,2144,1048,324,7],[],[]),
  ([4480,2144,1048,262,133],[0xcab9874356210,0xcba9875643210,0xacb9438765210],[67]),
  ([4480,2144,1048,262,69],[0xbca9658743102,0xcba9876534210],[19]),
  ([4480,2144,336,296,262],[0xcba9875634120,0xcba9876543120],[200,196,193,152,148,145,133,76,73,69,28,25,21]),
  ([4480,2144,336,296,200],[0xbca9658743102,0xcba9876543120,0xcba9876543102],[176,164,148,134,28,22,14,7]),
  ([4480,2144,336,296,196],[0xbca9658742301,0xcba9876543201,0xcba9875634210],[162,152,146,138,131,28,26,19,14,11]),
  ([4480,2144,336,296,152],[0xcba9876543102,0xcba9875634210,0xcba9876543120],[134,76,70,22,7]),
  ([4480,2144,336,296,148],[0xcba9876543201],[138,131,76,74,70,67,50,38,35,26,19,14,11,7]),
  ([4480,2144,336,296,134],[0xcba9875634120,0xcba9876543120],[76,73,69,28,25,21]),
  ([4480,2144,336,296,76],[0xcba9876543201],[67,52,50,38,35,26,22,19,11,7]),
  ([4480,2144,336,296,70],[0xcba9876543120,0xcba9875634210],[37,28,25,21,13]),
  ([4480,2144,336,296,28],[0xcba9875634201],[19,7]),
  ([4480,2144,336,296,22],[0xcba9876543120],[13]),
  ([4480,2144,336,296,7],[],[]),
  ([4480,2144,336,268,259],[0xcba9876542301,0xcba9876541023,0xbca9658743210],[176,168,152,138,74,56,42,26]),
  ([4480,2144,336,268,176],[0xcba9876542310,0xcba9876543201],[138,131,74,67,42,35,26,19,11]),
  ([4480,2144,336,268,168],[0xcba9876543201],[148,146,134,131,74,70,67,52,50,38,35,26,22,19,11,7]),
  ([4480,2144,336,268,162],[0xcba9876542310,0xbca9658742130,0xcba9785632140,0xbca9567832140,0xbca9658741032,0xcba9785631042,0xbca9567831042],[137,73,41,26,25,19,11]),
  ([4480,2144,336,268,152],[0xcba9876543201],[134,131,74,70,67,52,50,42,38,35,22,19,11,7]),
  ([4480,2144,336,268,146],[0xcba9876542310],[137,74,73,67,56,49,42,41,35,25,11]),
  ([4480,2144,336,268,138],[],[133,73,70,69,67,56,52,50,49,41,38,37,35,25,22,21,19,7]),
  ([4480,2144,336,268,131],[0xcba9876542301,0xcba9876543201],[74,56,50,42,26]),
  ([4480,2144,336,268,74],[0xbca9658743120],[25,22,21,7]),
  ([4480,2144,336,268,67],[0xbca9658740132,0xcba9876543201],[26]),
  ([4480,2144,336,268,56],[0xcba9876543201],[38,35,22,19,11,7]),
  ([4480,2144,336,268,50],[0xcba9876542310],[41,25,11]),
  ([4480,2144,336,268,42],[],[37,25,22,21,19,7]),
  ([4480,2144,336,268,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,2144,336,268,26],[],[21,7]),
  ([4480,2144,336,268,19],[],[]),
  ([4480,2144,336,268,11],[],[]),
  ([4480,2144,336,176,28],[0xcba9876542301],[19,11]),
  ([4480,2144,336,176,14],[],[]),
  ([4480,2144,336,168,28],[0xcba9785634201],[19,7]),
  ([4480,2144,336,168,22],[0xcba9876543120],[13]),
  ([4480,2144,336,168,7],[],[]),
  ([4480,2144,336,152,134],[0xcba9876543120,0xbca9658742310],[52,49,44,41,37,21,13]),
  ([4480,2144,336,152,52],[0xbca9658742301],[19,14,11]),
  ([4480,2144,336,152,44],[0xcba9876543201],[35,22,19,11,7]),
  ([4480,2144,336,152,38],[0xcba9876543120],[21,13]),
  ([4480,2144,336,152,22],[0xcba9876543120],[13]),
  ([4480,2144,336,152,14],[],[]),
  ([4480,2144,336,152,7],[],[]),
  ([4480,2144,336,140,131],[0xbca9658743210,0xcba9876542310,0xcba9876543201],[42,26]),
  ([4480,2144,336,140,42],[0xbca9658743120],[25,22,21,7]),
  ([4480,2144,336,140,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,2144,336,140,26],[],[21,7]),
  ([4480,2144,336,140,19],[],[]),
  ([4480,2144,336,140,11],[],[]),
  ([4480,2144,336,28,19],[],[]),
  ([4480,2144,336,28,11],[],[]),
  ([4480,2144,280,262,148],[0xcba9875621430,0xcba9876521430],[138,137,82,81,74,73,19,11]),
  ([4480,2144,280,262,145],[0xcba9875643120,0xcba9876543120,0xcba9876534210],[84,76,73,69,13]),
  ([4480,2144,280,262,84],[0xcba9876521430],[74,73,50,49,42,41,19,11]),
  ([4480,2144,280,262,81],[0xcba9876543120,0xcba9875643210,0xcba9876534210,0xcba9875634210],[41,37,13]),
  ([4480,2144,280,262,21],[],[11]),
  ([4480,2144,280,148,82],[0xcba9786542310,0xbca9658741230],[49,44,42,41,35,14,13,11]),
  ([4480,2144,280,148,76],[0xcba9786542301,0xbca9658714320,0xcba9875643210,0xbca9658714302],[35,19,11]),
  ([4480,2144,280,148,74],[0xcba9875643210,0xbca9658714032],[38,37,35,19,13,7]),
  ([4480,2144,280,148,67],[0xcba9875643210,0xcba9876543201],[14]),
  ([4480,2144,280,148,19],[0xcba9876543201],[14]),
  ([4480,2144,280,148,14],[],[]),
  ([4480,2144,280,148,11],[],[]),
  ([4480,2144,280,134,84],[0xbca9658732410,0xcba9786521430],[42,41,19,11]),
  ([4480,2144,280,134,81],[0xbca9658741203,0xcba9876543120],[13]),
  ([4480,2144,280,134,21],[],[11]),
  ([4480,2144,280,84,19],[0xcba9876543201],[14]),
  ([4480,2144,280,84,14],[],[]),
  ([4480,2144,280,84,11],[],[]),
  ([4480,2144,280,70,21],[],[11]),
  ([4480,2144,280,22,13],[],[]),
  ([4480,352,280,262,208],[0xcba9874365120,0xcba9876543120],[168,164,161,133,76,73,69,44,41,37]),
  ([4480,352,280,262,193],[0xcba9876534120,0xcba9876521340,0xcba9872165430],[84,52,49,21]),
  ([4480,352,280,262,84],[0xcba9872165430,0xcba9876521430],[74,73,42,41]),
  ([4480,352,280,262,81],[0xcba9876543120,0xcba9874365210,0xcba9876534210,0xcba9875634210],[41,37]),
  ([4480,352,280,208,168],[0xcba9785364120,0xcba9876543102,0xcba9875634210,0xcba9876543120],[76,70,7]),
  ([4480,352,280,208,164],[0xcba9786452301,0xcba9876543201],[76,74,67,50,42,35,14,11]),
  ([4480,352,280,208,134],[0xcba9874365120,0xcba9876543120],[76,73,69,44,41,37]),
  ([4480,352,280,208,76],[0xcba9876543201],[67,52,50,42,38,35,22,19,11,7]),
  ([4480,352,280,208,70],[0xcba9876543120,0xcba9874365210],[44,41,37,21,13]),
  ([4480,352,280,208,44],[0xcba9874365201],[35,7]),
  ([4480,352,280,208,38],[0xcba9876543120,0xcba9874365102],[13]),
  ([4480,352,280,208,7],[],[]),
  ([4480,352,280,196,146],[0xcba9874365120,0xcba9786241530],[81,74,73,44,41,37,35]),
  ([4480,352,280,196,131],[0xcba9876534201,0xcba9786210534,0xcba9876543201],[82,52,50]),
  ([4480,352,280,196,82],[],[73,52,49,44,42,41,38,37,35,21,14,13,11,7]),
  ([4480,352,280,196,67],[0xcba9876534201,0xcba9876543201],[52,50,38,22]),
  ([4480,352,280,196,52],[0xcba9876543201],[42,35,19,14,11,7]),
  ([4480,352,280,196,50],[0xcba9876534210],[41,37,21,14,13,11,7]),
  ([4480,352,280,196,38],[0xcba9876534210],[21,19]),
  ([4480,352,280,196,35],[0xcba9876534210,0xcba9876543201],[22]),
  ([4480,352,280,196,22],[],[13,11]),
  ([4480,352,280,196,19],[0xcba9876534210],[]),
  ([4480,352,280,196,7],[],[]),
  ([4480,352,280,134,84],[0xcba9874365210],[74,73,67,44,42,41,37,35]),
  ([4480,352,280,134,81],[0xcba9876543120,0xcba9874365210,0xcba9876534210,0xcba9875634210],[41,37]),
  ([4480,352,280,134,69],[0xcba9875643210,0xcba9876534210],[35,19]),
  ([4480,352,280,84,74],[0xcba9876534120],[50,49,38,37,19,7]),
  ([4480,352,280,84,67],[0xcba9876543201,0xcba9874365210],[44,42,38,14]),
  ([4480,352,280,84,44],[0xcba9875634201,0xcba9874365201],[7]),
  ([4480,352,280,84,42],[0xcba9874365201,0xcba9875634021,0xcba9873456021],[7]),
  ([4480,352,280,84,38],[0xcba9874365201],[13,11]),
  ([4480,352,280,84,35],[0xcba9874365210],[]),
  ([4480,352,280,84,7],[],[]),
  ([4480,352,280,70,37],[0xcba9876534210],[19]),
  ([4480,352,280,70,21],[0xcba9874365102],[]),
  ([4480,352,208,76,67],[0xcba9876542301,0xcba9876541023,0xcba9786453210],[56,42]),
  ([4480,352,208,76,56],[0xcba9786453210,0xcba9876543201],[38,35,11,7]),
  ([4480,352,208,76,50],[0xcba9876542310,0xcba9786453210],[41,11]),
  ([4480,352,208,76,42],[],[37,25,22,21,19,7]),
  ([4480,352,208,76,35],[0xcba9786453210],[]),
  ([4480,352,208,76,11],[],[]),
  ([4480,352,208,56,38],[0xcba9876543120],[21,13]),
  ([4480,352,208,56,14],[],[]),
  ([4480,352,208,56,7],[],[]),
  ([4480,352,208,44,35],[0xcba9876542310,0xcba9876543201],[26]),
  ([4480,352,208,44,26],[0xcba9786453021],[7]),
  ([4480,352,208,44,19],[],[])]

theorem part4_ok : part4.all node = true := by decide +kernel

def part5 : List (List Nat × List Nat × List Nat) := [([4480,352,208,44,11],[],[]),
  ([4480,352,152,84,74],[0xcba9876534120],[50,49,38,37,19,7]),
  ([4480,352,152,84,67],[0xcba9876543201,0xcba9784365210],[44,42,38,14]),
  ([4480,352,152,84,44],[0xcba9875634201,0xcba9784365201],[7]),
  ([4480,352,152,84,42],[0xcba9784365201,0xcba9875634021,0xcba9783456021],[7]),
  ([4480,352,152,84,38],[0xcba9784365201],[13,11]),
  ([4480,352,152,84,35],[0xcba9784365210],[]),
  ([4480,352,152,84,7],[],[]),
  ([4480,352,152,70,37],[0xcba9876534210],[19]),
  ([4480,352,152,70,21],[0xcba9784365102],[]),
  ([4480,352,88,70,52],[0xcba9876521430],[42,41,19,11]),
  ([4480,352,88,70,49],[0xcba9876534210,0xcba9876543120],[13]),
  ([4480,352,88,70,21],[],[11]),
  ([4480,352,88,52,19],[0xcba9876543201],[14]),
  ([4480,352,88,52,14],[],[]),
  ([4480,352,88,52,11],[],[]),
  ([4480,352,88,38,21],[],[11]),
  ([4480,352,88,22,13],[],[]),
  ([4480,112,76,67,42],[0xcba9876325410,0xcba9876321054],[37,21]),
  ([4480,112,76,42,22],[],[]),
  ([4480,112,76,42,21],[],[]),
  ([448,304,268,259,168],[0xcba9854327610,0xcba9876543201,0xcba9854763210,0xcba9876325410],[148,146,84,82]),
  ([448,304,268,168,148],[0xcba9786425310,0xcba9876452310,0xcba9876543201],[100,98,67,38,35]),
  ([448,304,268,168,146],[0xcba9786534120,0xcba9854763210,0xcba9854327610,0xcba9741865320,0xcba9741865302],[97,84,81,70,69,25,21,7]),
  ([448,304,268,168,131],[0xcba9876325401,0xcba9854763210,0xcba9876543201],[84,82,22]),
  ([448,304,268,168,84],[0xcba9832765410,0xcba9867452301],[]),
  ([448,304,268,168,82],[0xcba9854763210,0xcba9854327601],[69,7]),
  ([448,304,268,168,67],[0xcba9832765410],[]),
  ([448,304,268,162,137],[0xcba9876325401,0xcba9786513042,0xcba9867543210,0xcba9867453210],[82,81,37,22]),
  ([448,304,268,162,82],[0xcba9867452310,0xcba9854763210],[11]),
  ([448,304,268,162,81],[0xcba9854762310,0xcba9867453201],[11]),
  ([448,304,268,162,74],[0xcba9867325410,0xcba9854763210],[22,21,19]),
  ([448,304,268,162,73],[0xcba9867325401,0xcba9854762310],[19]),
  ([448,304,268,162,67],[0xcba9854763210],[]),
  ([448,304,268,162,11],[],[]),
  ([448,304,168,88,7],[],[]),
  ([448,304,168,84,14],[],[]),
  ([448,304,168,84,11],[],[]),
  ([448,304,168,70,21],[],[11]),
  ([448,304,140,67,42],[0xcba9105726384,0xcba9170528643],[21])]

theorem part5_ok : part5.all node = true := by decide +kernel

def data5 : List (List Nat × List Nat × List Nat) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))

theorem data5_ok : data5.all node = true := by
  simp only [data5, List.all_append, part0_ok, part1_ok, part2_ok, part3_ok, part4_ok, part5_ok, Bool.and_self]

/-- Children of `P`: next block, relabelings, number of labelings, labelings. -/
def kids (P : List Nat) (l : List (Nat × List Nat × Nat × Nat)) : List Part :=
  l.map fun x => ⟨P ++ [x.1], x.2.1, 8192, 0, 999, x.2.2.1, x.2.2.2⟩

/-- A child without completions. -/
def o (m : Nat) : Nat × List Nat × Nat × Nat := (m, [], 0, 0)

def p1 : List Part := kids [4480,4192,2320,2060,1154] [(1033,[0xcb9a876543210,0x9bca261038457,0xbc9a843276510,0xb9ca483216075,0x9cba631058724],114,0x141306c573354a18858e3ce7c7b1fc15398e000214a032d80cd05e8200d8b00864912a52b108cc4240544121b4c6b7d06e7c5dcd4ad2465d0bfb5f19e0f357a0fc6723b2211138fa014000010048648820208080100003af83dd88e9209cc4c30045914a1de2c598816a712200c58373ecc69a44870da5a127a2543a09118586786a9e18868032064a812519841c20aeac7477ad95cd1463b6e3f77680f0825d7304d1e01c3d936dde40493bae400bf00aa5e8d99fa034658ad014b86cc17bc71f209641c0ed7d625b597fe6346c78d06d37f44147d43fe4b3f6952c55fd5052c211cb16e052085c116417e8219cfccbb7127c00058000010a0008c8808820a000bd069ae42c392939c002d0b5d7b520340074230817280106633124c74897a0484f8940db485dd91109158a00201084005011210040920e0001283642c01d8b69173b0049605f470cfd90b2bd3a8605465302520647ef0917204b32e3d40b9ff958246b8846098831820041421180c00c2101200885030439878a031a48d850bf34ea094e5752e5001c07caba8db87a22543433b22074ab91443d00e8e),(641,[0xca9b786532104,0xac9b743286510,0xa9bc463271085,0xa9bc463217085,0xa9bc463210785],107,0x26b27b7343e58923d89f79e8c0207895b394294cd05cd335930349b0a508800ac260704101001984c9124f69306202aa845ad820dccd06008a87ff40cbc6ccdda070894408309904810c11218802a116773670e44e49ce38484e34a85902e301050881604faa39da213002205a30d3420182417ab14d2080a234b0c090a64c84002002532703cf8057e8359c57c939c1227ef0626769c414ed849a61077a85416c6213e36d56ed48158e39036f3233d0812db848290173b295d8f85bbeebacfdfdf7c1573268b34748d74c202ff5089ec115fcfcf22cd8f3ccebb4306af82b775d2a214100c00001001802400200080808dfe51a30454cac10930122c4f432f0882c9a18952233a6ce09480a400cfcbf16913a8b2a4f8a9290220c91448100d00888214800005b2409d32388c1dc8223422a206603c118e0a2b0a98c100a4528b217b5ea456802787a20d7f74245c4464701409206817238bed06bc1300417026d01279080a02172822000e21c5542bef05f02f6fa0733bec6bc50216c39f28e20179719),(584,[0xac9b524168730,0xba9c438627150,0xba9c438627105,0xba9c328407165],110,0x29cfd3e382e446e9fc3e545ecbe1805688890940878000c06832d00478a01841ca442036406c4c1422e16e7fee590832907d25554f8754403f8a1ad080cfb180f4ed1621b3a42001001001208004005840008022586060035a3cbfc69e8246e9e039e1ad34cd8476fb04e223a7844337203210c08c2a9011602708b0e0031116a80404109bb037618909e97b92f70771c73ddf1e11180d0dd179f60ef4bca003e58692decfdd118bb180508bf04e9ccc20ef542b98608e92012569c48c0d2e53a3597fbbd8fb9bdcc1325852759ee7d5458e1d263107790151392f405913ce021f882e7d4ecc69667fb9001084010200000000002004004769a98bda95201c4600a1544a4e8804163562593d9cf94498f4afb0bf581a2925407830da1ed4684746004ce12828043444800281002100420c6b0b468d2e607431e1c73a351220840873340b327392aab422a19846d0dc16919529a9374fb3f21803340560002031c1c012a0423712a00c60548a5508387c31347100190842c1a86b145873d880848a8b57d406b50380db1a0adc3ea535),(578,[0xac9b743286510,0xba9c436872150,0xba9c436827150,0xba9c436821750,0xba9c438621075,0xb9ac238461075,0xb9ac238416075,0xb9ac238410675],106,0x2d01f42fcbd2aaec32cd4b784fa20f8312040010c4d68a90d153660c1a38684be88cca5c0380a02267e716575b6460a95113fa236f77701d1dd9fc4e1ad7bb4a4e24948401024109948044040080a10406f31b651498dcee323194c2a013a9e2182104803a3d9045250f08c410030818584f2806ad058021ce59943591892825784096185100b074b3d36e7afa289597277f2e5d66b21f1b651a85280e284cc4b332804401c5a06210deec3cc5183a4b9a870e0057db611cdb93273ce1c53c9e8f54ce46291133b78262c2003e78e36f1803cccf4087cd5a893f120acb4648a5237000010000840001146008050028dd14bfed58c4d5a06629f88d84342d0554b22e4980806b3e0a984d1379b61dec0530aa568c89ca1100000584880000a8881942401b28d10a9e4d7165d15de9a44bd9488a5c01b5295b11556c62409a5a7d2128cf3b7e2f86e1025f43828506049034044a0341a0801001083c78121014812d07854e299898232c231ab6888540658d18958448c4af9007cd0ef8bac0b6411),(577,[0xbc9a843276510,0xba9c436827105,0xba9c436821705,0xba9c436821075],109,0x119d4a9d66f7c016110b2de64d4191091002b16154b88642aed306a255921d6a1034502a49c28807c0503d2abd103e71657459d4a4b9598e7ba9cb8c338fa0cc828dc8b4888918300c0342004000000081c23392367c94646109ba9d3668512505a9b3386c2f0fe10679b518022004d9182059186a0ac830900018699037047d000802a91c41765c0da3c4a25735c998f2d10dad8aee9608238507541a0c17820358c132837ee01ec08f284ad1d9d561b09ad586a70e9bf608d3630f0529880076fd493fae9e6dbea2f7a8ee137fcae35d010c031328b21b81df319ea52cd2ef33481ccb205e04e90004012000000408200411800011c2c76437b7288b28208253ec912f8623a68e973e0c6442a0933b526795751c3491926b34310c8f0810100402200090160401000000883c5658cc11d03d0097f28a6bf8aa303660713458ca4c4280f8bf98b0e6d0346036242563cae943f3078a53000801a4069704a244f920b3ac416b38528908034ae4d8244a2d2b999426141d6232008a5237f01aa2261a778a160542e2082b60a),(530,[0xac9b721086543],102,0x2272dd88432b7232125f42fe962090d94815011af21c02c2ba08341c8a9d8a22803284f4e104913979ea1083a2ecbb45156021f9532a72c22e704cd4c0d4670ba00c80128006870000204000017e8483a016212187a56c54c700d0012683680103acf0895a404349c171c98a260008270c6004d2007a3808c26150c4030c54c07fe42c4360475558f25e778db21db3f81e7085499b7045fc22bd60b013031aee8090fadb47044449997419f0a027c0c1b0dca046994b7ebd281a84fb252ed931cb4a2223379b03fe5f3398853f08e53efbbe179ca0c6aba3be20000008000000000200000000319b1483cb338b42f4370cc930d32e222f24997b684c68306ab101a218fd8fd20ad70b637c6112000060c4200a684080022198376ee430ce66840c2c2233708a091a79a188e6492b13ed0ce00684aaefe697f1fd1241e62f23a4e2020904d810c01834049c182055a149ec079c1f800ee1858015662d8b82b921ecb4be597b58a90f20c5106089c487721888),(529,[0xac9b721086534],99,0x2fdcd621e70e07e001d674c3f40049968163b207e840000a034102cd2340802602c72cfe9002af1b2bae6143af88c47f5dc0ceebe2031785ff011571a0fb0a10218208000040000402119624e9083ee933a329d90d3dc1028128768ecbb88a80050019d4881402a0f250051cd707c8052029138ae194f900400c007b1830b6e6b95f9eb2f99f0f0ea9c2e00c2a1ccb2b044f4c7363cb8be7f7f8cc39240073e917d432d30e0444934091e282d97b7498ad8135a6e96dd27b3a4c85737b23c6d3fb4efa113410f2f952af336de38dff8138551000804100000100000000000106e582131288c7b2b018b1809e903c086d46c3ae75825bb399e62a0f29e5424e057b0c827812082021001800312a092840280a5138c8c8b359401e521443069912687908e92a00830a9c1b24ce4c7a80c7e51baf78198202a04120001040d750104340ac89c6d15639270001e93492c791ed0693493b36a5368d36a3d306952aa18f8f381cd6514b),(522,[0xab9c432108675],107,0x413606a1c6635922739c55c6d20244802608190010009d4300030e062ef028809d9836804793af14022bf542096d923cd7c4697318b6d6531430ba45334b12fd9b93ee4a29140801804020301004040202905d0c9bc83050481d162271ac1612221341f0495c189b6b0ff6b00041039c2011005107470988015f718284409517e19910148c28a7562367de35069914b00548c82e5a19394f560a1a7da31293d92404070e0d932c2fd556e95c5d3c09ce8610cf20b7020d2184b0822ea0237dc93bc5c8eb347a9a0b675c488ded421e4f1b2003642bcd203b3017a395b30482ca569269c0a00008100020048802080100006132bed9f2fa1668819cef95a08d0c8456909e2e01ccd59e1395b32c251a277d6ecc20ac2053519200c3210a0088002020088404141b66131c052e5600d8006e535c2dfca011c3255bd25a5b5ded8888a2aea932279f817288bd1d3daef145041080044d2a042118a812010652000604665a1d5388483cb8aab07f37b377122ac290785cc784a1f48f0405d93a53894003d2c4),(521,[0xab9c432106875],99,0x69ff52cd7db22e3399a99094c8200e11028cd3abb420286e24c08a049824450089437280101db15e42b8cf7c47bf45eacec2596bbf08336dd233748acb9a0608010a0205208110047801013078cc280d50cd9ccb604b8985190101822100b1924215389be928015058a00310850892c000004581a0225281c600cc87a08d4dd8afa1510fc31d13d4c5e7220eb53d4db55844094dd25f1b92a13dcf9167edfcdf0444765a831002415818edc2031d09e375394dfd95db50d4834545d3c621edb0f02c83064b0e243ec995f4b6878464b82ca32000000102c29881211000008824bc36d9a18cef01ccfe1a0aae733481a0c08da81382723547d44c1d029e139702029c39b200028c8082808080401284141d7c2e4b2b00ed4130d482413604d089add024d18e4da1e82afffa1a9aac31ee9d977e2cb540d3000c82070a800223d65398408fca263c02a26fb2000004e823b1ab7d4212e654346a21ee479dab3a190b217c9a44cc21),(515,[],99,0x162328b6875d10d0e4dccac5e84a00c84003100940834118180010a432ef147281ec9090380431414e82b9e6bf93a572791250a062401a7dcefef0d877b008440e40102400002922010800e65e11adb33d8bc0d2875e5f46adc2b2936ec9e1514771da844482a8485206045090c25b42716aa270a5262b24ade6b4160a30a8f6955719cbdf3cb914350440a81492ff9131888705417834c20824a1044a060233126a6363ef438800f99da47bbeb39c92a72cb7d7f46a4bcb4dc39d6d3ddbafbd34f86711a206aab1f686b9364b25829118ca80000420004000101000001000d20f60a4257d9154b6e575d5f4b4425ad0050d29b295e823b6afb541f8931fc1c6e93ae5350023012600000020802000091cfa10883d292c4265eb1a68d9117262649b33106c1b1b46d24889d1a8a81dbea3f32ff568318408810028e40524904800900d1ca942e2e10f0864c0e308a90dc82180404dcb059116fdbab8601e98ca0d2159584b5230),(328,[],76,0x5bf51203209558273e87832090456428c8e47a0448029b01954310984c226bec6eeb5937162cf8d87dcc3811133c1553240400040140404220888b0268a6a11ab24d3413d102c00aa837a8cd58422fb4e94448610c5069550431438841cb18905a1d5f996fecd1b03bea36592fcc5974e9f41134508c2c1150e45d88f86af3481384b28403eb1129a535ae91b2789d00cc20b086aac9ad26a08d00dd36a1a01a9850201000004040c3000190789fb2e1ebf3ccc260836b1656be0c08dc4688e2467a32e342c38c40101044410008201916260a39838209488e4e06e80c8016b312112661107108a0d1010c89c5151602cb0124200682c00c98430c00a1e88793f842b0203259475b022407dea6b305160a93811),(322,[0xcba9875643210],62,0x34e2acf092a1b136010761264e5431141ae04260002d3303d4b58064202fb6f8a26721ba6ab7b74102000840000c22ca5113ce3ce581110b812840c34734d82004e4c00382038a20a8049ae017e07906a13e8c76552e88d4c5071cb90215e5aac0a795b96e901a2658cfa57d9e641d62601e4ca326ee67274bd2cc98e678c9d0a5245820200000040480020b64ab23c96d3d355ce12ace9db5220835f285b0d09993501201c9801008a8a30310985c998050069202226e9a316007d2cf058695a8a8b018505a2a800544061a3c130469aa84be9b9dee301848b599b341377d8cd2),(321,[0xcba9875643210],54,0x1288fb4d9e94911b00241731403c02c50ca23a890a9709fe407dfe5498fa01397a2d2040000040222a248b2f68807255db88436be95478fa1421004a2010038c3290932145c0cc7039048c08117401e39600c6c9326466e26442eb188b428567b74f7c9709358686055ceabe3324aaf26bc18c0000800010000be44424ad04a696f1b637b223cd1b08028cf8716903004900d060b0c33491c018510343e928d018e4181dbb30d261cd0c2441982298a98962399b319c05cd631356c945a8babebb65d9e0),(266,[],55,0x2d31c30cb5e02542688d0550a7f0022aa06548a01a4c7de548e46cd782cd80f31f8e8808000006000801e7bad082e74048d49206a706995f6f02129146804000c28a55326abf9d9ebc0b648e198630942102d000fabc16aabf9a39ad8ede61440b33a66f44e18aa3a129b50f21c23de003cc2f120c420010000000005bced4d164f37214489a6f0a754920674b0287b7b6401418006800113a4583ac050482ea0d1ede033ffd71ee49689e09300001440500a1820fc131a5a220074662454a95b7ff3f3cca49cc9),(265,[0xcba9876542310],49,0x1de1bd68d25142a23080045300a6c6a2c0c2391924610202211dca1f8420080e2c0428014178884da074442000b62019ac60a8081d32898f80a170428a2e8e43b70caa27753ec1013e0e8502111e7292a55a124d40141e564f1ffc07090acc4ff9f2e270184ff81e0404808080000db4b834a7b8ce781d0504a4eb652b8ce0b402ac060110009ea9a43a71720204b04bb276c0ec4aa64d9867c90760c21202132c4b8840ee8057919a04ce25920466293dd),(259,[],46,0x8b1ef27a59b14cb8a0310ae249141a320409a143d147531f64abc0262a52544f0800842022c01ac448caa304130540183a0015020594148f201f508e42f8bd24be1b006905c36ec57dc1ed065224e92eac60adc8e96b7d6f15fc9701a649839537d0080012003028193e143a1743056a0ab0e7a8ff706e7226002000184c645022b6808207cde65223189ae7cf60f8e8b00503910cc42f69b080cc47559ec0801051d7162b901),(208,[],21,0x1c0eb59060020c3149fe638f520b0a8725025114040e220e8a25aa965811d00e941b02d9bcfe227bc605649436012000c6823b1793410c0002044a4526413866e7a144213458d3b8f3ac0b8f),(200,[0xcba9875643210],21,0x8c0af63108c61111f7eac7fa5558c2103001004c211ad5c52901c535d7ab970298a7f608384f0c8819a25305c000031d6c85a231033d28415001f1714020d7231d95135650414a20ad5029d3),(193,[0xcba9875643210],11,0x3cc99c4c38321d000913f4d2c5a4625b7c34f148d54503704113f8d6dc00b2281d3b110d822b4e41)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : ∀ P ∈ p1.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p1 (by decide +kernel)

def p2 : List Part := kids [4480,4192,2320,2060,1154] [(152,[],8,0x808b04ece5418c32209ee4a1d27f5f473f0156a6b6118a62c0000e57c4),(145,[],4,0xf43b9098b0e8f714c4181836921e4),(137,[],5,0x86425b07ab342e6c132341051806893a2436),o 88,o 82,o 81,o 74,o 73,o 67,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,2060,1096] [(580,[0xac9b524167830,0xc9ab658701432],124,0xd34b3946742b472be9bd7a6eb3b47150944820483683106e20226a00300686d03a3dc970118c5111f1d95b3cd707989b919877114e751e37841ef4570798e4597eaecfe852269def946c11a443750004a01181480000020200000801030afc85a882285ee2630c4a328d786f0880b04b6e662014a830a1bc14f646800115010280026a049f461b04d6c020808aab8cd4fe904f9609944392837c04e39acb0cad423a25f5144d4e3efbabc4681181d0508441224e22ea1093c74114ce8762f5468273d220d554eba641869451cdf5afef18cf0c6b947564a87b2bbc79d491c850846235564a52221221a4710a1452e92813e7bef8580e5898a41b77a87db0fb53a33ae2bc23c2015000010102011408000812008600000425c06a4604401347d6261c7701af0488fbf0b040ee81e229b4084b58b26309920b012a5ac830183f48ca709e3a8a9a04014a48008090c08004e0823828425e9d691a4b72943177a411e0446002d012f88007482b4b0b6be010010142ad44be17766f19c38f9a6e71e526e7daa821234d0448d24a7210b036010e82ce64698a062a12c140d4c4cc814c038316ae1073292d3a04956fec072fdfff21a9d8110d9c0ac4b65905850d81014d6),(578,[0xc9ab658731042,0xac9b743286510,0xc9ab658701342,0xa9bc438216075],122,0x848764abde6285a61adf91397de84f27c0848aa1005a881250523302001cb00798d51292681d1368630018122851342234a8ca81676d16316dd6c32d5b094cebd10cb6debe498ed48e7a1cd1120020c60801100400c00922a280840062a3c610550bdc42813096420d84f60ca0f1002aa00532321344559080808c4e058044f66108c1440303084235d824128b6c82201488ae1b3821ef42b25c2a0e7d1d9733a83f00b190a0f526430d0612da5c36cc89e4188ac99a480222de0c08683224f4a6e064c9d73885396eb0048a350734b10ac08948714c276b01def89acabdc183814e2e4e26e998b2a01baf66311893c56ee6c9c57b4606948cb5117c98c5e4c142460b420012402280018900200005003d202241ab4b53171c009a75fc728310b00b8fc8ca84c0198264a5c1a12948056c0143a2d364f00102180dc500f4090081000010281010500000290b43130804aa9f30512851e314f705b5291b1d214297822c6010a894c8952840c44f61f89e54ccf09f089830ae06119a029a000089282884c10940000245044b0d83afd434051e088084b7a1448621140f83351c21a05619c4e8de5080115c2430c009d8c7aa8294ce79291b4abb4b),(548,[0xac9b521467830,0xc9ab657801432],116,0x32315f6753b376140b388ab8cdf394a44ae418b02a1a009985a85000229420403270e11200460301004c7418f6639699588806125ae59521ecea1cc69d9e4b124b07a1acc2d7decaa826004a3040000800200028400408558c8a4cabd1a861c8aa745bbd2076d96415c93bdd60e31a5a448bcb311c092c400312032125660143c00c342d2d23b106170988a1812a81cd14f94bdfe949a8470cdcc6b3b30d35972c08c104d917c194b9ec1da2e4810cfea5aed8129bc208e1315549308481900d4b0c1620f71263683a032df16534d96ab0eff6edbacebddfb2850ff6785927e22d03bca412636de207bd771aa7a2fe2f215e43ef3c90830000010810840020000009016240482236423075094543ae286408d2e06304b0028a501bd35c15929e8185c81d0f6a1a21a97151bd5d648010601008503221004f188045048480803cd73a8c4da91b0820c1ac302060a4a62528c182db10020630aa526c66ad2ce829964db9dd3ee01965c62dd002445610a5090052980c3029a8245780220a64276762c66a3c3c64543731cb06f91e98bcaad092fbc6c31d6d204712c02362b7941398a6a67cb),(546,[0xbc9a843276501,0xc9ab657801342,0x9cab601358724],109,0x913ce7a144ac665e9e2f623b87e2500002c379924580834014e0002d13b001440249d0e061b3583e24e43308242d3c0455e15ed7246928d2b6c0280e39f910a0e43b0d5780708080080114058018040000090c61a12315c158c2c50b5fcade87c19cd8801822a01a904c2080012008a253440800028008d06498043820a92182a78ae31fa964193c7130e349aae9faf5bf83709da7fb111d01baf44f29448c27d56ecf15e346840463e3978189f38402a7704c7882428410a163f4414144daa26d94246197973a1da1f77f4ef7cb5f443d29bada8b187baf0d1e4dc1c62c7cc1e74fec0cfebacc20181010125004000000214e51000f0420252c724476abba0100221e7071e9a10900e0a0ea160c0a1454819dd20a50c0fd255c15221dc208c801a64201ec08de400c0a3016b91f3209e370081904a40f866248044006221e00c5c00440d80192fc0a5cb695dca55d5fe7a58b99314bb0022c042520120021034d80502073889bc840a422d0a2448279642179b46cf31266ff428c245825f89bb9d41a2163891f389cf4bc),(515,[],103,0x74f2a40e54714f26050dd32f6d2052151d080489260900d443a08c0204c12152e1a184a8455804ea370488e8da480c274299d9a15856b530e3d80e35ef20d432a8a84424004001309600000003202b15010b69840600a8e3fa28994a2e6e62047320a6d63a91e24201868314d0c02a80c0191611696cc2f1d24838a85e578c01c5a42ef113e17d4a782156cf27d7f9cc4490a818eea9b808b865024c2d12449a092500af8d803d217f21c1da93ddc0632eedb16aa21f022e64159dcd497e0080d9b1c5bfb134353a99299108a08ac6cbc604e8031ab26a4d6b9c5300800000002000000000001001569d5d5f2ebdc9398d706ec02c78df96e12b44d61ecbc9d7bac200536b2658484d144d1e1214308000410228089670b25004880e8bb8402089ee01008804c6cacd1f46327517cc822512148cd17d62f8072d5ed24e321511e9324a301991802e881036a00012832a84c4082c806b45129628001ae16799013e30c3a58047a494d13d2cf95cd801c4bcc0a6136ef),(324,[],81,0xb9af3ed9ccd959f8d310c80d464e20148083a17592c01480004438bc2c050b9068964a59d60c1efc0c4c3ca71319fca17307049e03212108060000010590002e457a7cdde361001071060588a65046ee14d60f8582142434a6010494b8182af1e9c408066003ca06464e002822b52d4998281e11fc75171c1b42a449991140d077210d392140f905d5d5a84bd8082dd9a4d6766020bc55542ab031ad6d765f5721a58c5a601630bdfd3b3b1d14002c10500208040000940c089285925a49d8ebb022f4b1006f3dfc3484d9697a78004f08574c8ac540402088c2004301700456d041229a030a6e46c086e474880b140728022086dfceaa01d5a41dea020008aa90d401004110907e338822953f63cf67b4516ee36149be04521837caee2e8f6f6155b77bc9d),(322,[0xbca9843276510],77,0x256c512e808f28571c64500a00440004f810c3050482a047c9d81851c115173ad76c0469083e42c52cbeded701fb7dcf0208004c4401680104168233789c96b49830d8084dc0e422daa13a9888c0060526b020a0483bd8b64946883e586008213e81fbfdb00fe96b6162fd94431ccc24bd729c3943b5948cc70c016d6d207ac46a45d08a9400b48140f0ec6345a00a15c1a5b8ab156c63dcf71342c8f823233f8ee25330402010000004010030acac6c0654a586635e3aa747b84e88c69e2f501743ad1ff3824010dd041422142410841010c0035686184b305e4a489fd8577076381800c381c47e489d2ffa7ee145cb9000881f43032898ea80e5eba304c0a03b30a37ab694134006bddb9ac58d1856e4942931a008d9),(292,[0xbca9843276510],62,0x175dc9acd873351a06150804a4172047c48b93e46aa10ca87d087ee15130eaee0740f0b51500ac162080470800003326083603c51edf368820620769d040845008e6243d8440069f80662400628e000e8eaa9034681d9b56dc51c95c40c855f696e1fb02e8aa0817bc912168b74d3782677e2e4841b01ef68081512114a6c788dfe518b51000111042400000985301104281aa164860c65258d1b681728901af2733ed01000261511000807aaec062303df0c0875cc84a265337d344ce213b8ca7e50025d01000008801f808321dcc6948e7021897692ba50d18e416cbe321690a),(290,[0xbca9843276501],59,0x31361c1be52e4c85444ac4b3e2189f5176236080bc881078aafcc615ffe2b2afd9c0d20a93800000102115810a781e01591d49c4f5017f2f7a0901bc8b0432c80a0a100a0c3124583c289f749f38f00445304a02044448fae9fbaadd4f0688354a9c830a03c2cc4582864dabcda2d58c36e9f592c4e2ccf3cb6de0648be2223800001900003a907a60dc9541b2451bfa8d823a76682211d2623e360080a01030077919062000d04510c8042d3a2e112201808730973d6281060445150c1526810b27510e241a0d940c4c8248e8061d272f04fd159b29),(259,[],50,0xe2f96027d5d2122901801884b265899511d444a379e5182bf3a006cf6f5ca452a4308b94034146208400a3220008924028caa026140080a04386324dcd8562ed43b053d2590d020b60b1d1132c105012606a3ec60a58424f40e8dd1eb8494769683bd04b91a2577f03280800082000003194ddd7b9754846d811c8058a0451d27dae5e0583000001001c0b258acaa6f0218fbde84873ed6853391f3fc9f14a60212209808807f517301841d2ee88dc196e8a203153),(208,[],21,0x1ecd960692854809675a7c8d20e03004723f034390b7685140b0324a7add28075079a4c448a0745b341662089080000132e7502632ab5fc010830623a1fad20ca1fb6800041a784a6965a53cc),(196,[0xbca9843276510],23,0x118d9c4a004761c323ccbaa77e54a034430091713806000028042408f5073de9449d27e78b622de2117a592885a6d8d349040002f645c0a432f647e301a04a14a0605016c4576937ca4192624048e7c41011b60),(194,[0xbca9843276510],21,0x6499f8dc0481149099ee4247876280c86b71021c846b402080d25fb33844450d1804802fcb7760f9c59dab0a30c1202120e98280b47dbfa1410870900328a178a6b410095d3984bd4a97042f),(176,[0xbca9843276510],8,0x1533c41326268951801134638c64fee8db027ca0b000ae365512490edd),(168,[0xbca9843276510],7,0x2b08cf2d6a20002531181422b8c04d00280b7188204e100e9f2),(164,[0xbca9843276510],7,0x7188ab63da0a532505341389b501795114140002cdb7511d2d5),(162,[0xbca9843276510],0,0x0),(146,[0xbca9843276510],1,0x5723385),(138,[0xbca9843276510],1,0x1951468),(134,[0xbca9843276510],0,0x0),(131,[0xbca9843276510],0,0x0),o 70,o 67,o 38,o 35] ++ (
  kids [4480,4192,2320,2060,1090] [(1033,[0xcb9a876543210,0x9bca216038457,0xbc9a843276510,0xc9ba658713042,0x9cba613058724],99,0x466718860e3436db3c8478703188036494c60e0a24500108050aa8006c4500182a14a2901f38c66abbbbbd2a69b2f7f3778ef1e4b84322f6267762b7073d06a0848290e2702084c841849121ed2409a0b1d8822693866a8444247588703e2cec06512d85400b12a2010ba4d803a08500038a1d0a89c200242e02ca41cfef914ad179ae3fdb2d7cc7e841ad421066d9a3ec096006424e84bc5266470f60d0c7e0fa8e6c4a3526719860c0a228e4255823347f41cb0594f615ec6438b04f062426cc851ca5da45903bb1f006764f901b68f73a302000800081200831040028013bfe88fcc85ac8d1171b3294b920115044912e442a8694199faa68245810071ac419c72b35a08b2098500040000001042002e6904c54e23303e85a0173a030c2209cad182253de902f6220e57ea4da261e78b99dc220378880001249082007414000090ec069d4a29429ee11111ffe012ed40623f7109069d168e5a0c2b9cf728b7baf14581e7351)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : ∀ P ∈ p2.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p2 (by decide +kernel)

def p3 : List Part := kids [4480,4192,2320,2060,1090] [(577,[0xac9b743286510,0xba9c436872105,0xba9c436827105,0xba9c436821705,0xba9c436821075,0xa9bc436271085,0xa9bc436217085,0xa9bc436210785],114,0xf7973f3ec6b75a71bdec5e4d538525893148162dc8101a05468c17022089a0a918048d810106844470166ad5891b7c4601a7d24b8443bf5e427ac09258917164969bf3d114aece05024a050d01102404aa011008041eaa4948800d29e684c5690991c0cead431f86054439a01054cc6a16a195d382430090086c24c2640e1a26120915262410b044f60c20704014789e507de6523be6df5bb0c37d34d6c82ea4095604896286c1e4359015219223f740c5d1aec01e4b1913ea3284059d28c33ae55d914db521be83008d0d24b419a1a75d22130c44bced62741ced56de2b4a7b8b26d092139acb214a40bf3c4ecfd2eba4f10000800052020300090002080404236ec73bc86131274c8cff044c443f3863094253d94a2e63ac4b3f2b918765caf825b021ab980d058a29c4042d00020040a01a0082800e211a30449c0131c317d92c925cd4133879a903e09349103a0947c6e61dac02095042251df93a22deadf2263de32421da023037a0020b01a836a80e9674816522c21478681e84f2517c0921ccbac53314ee06f0f6c5817649f33c9547933b98bfc01156a0a169),(546,[0xac9b743286510,0xc9ab657831042,0xc9ab657813042,0xc9ab657810342],99,0xf4e2b72268a5daddb901cf4c68b8409030038400280c1464906052c0e02b81231af410510c480730c204f0aac570c8e6efdaff04d25806f012eb85429f42052100003008010022494100301a9dd250ce09150b14555eb448132cd03859001c32d0036793809150918048486404692c0d04c0c4a544a6c4421e2058419cb8806e54e09cbda0641ad27943b487544203837e32179c289020bb804124318ca8b8081a1b2241ee2c15083c0b1099dfae20af16fb9db0440abac58908b901b142271036273c5c3b83cf0d5eb3ec3b8b9ebafb8e630008009140a0008a84012810248c1781d2a195042f14922022bf098900a95d50c44b39153f465a93a4440716109c29288141404422800102008600890200d6e11a0b66d43a673b040b9df84ce4109c60c63403cc43a5ea6dd7ce45be161170626ba054612484806005281326042d09431a4903f15950a49a224058517588bff95d886f60212639681149b482402e62d22adda1e0b),(545,[0xac9b743286510,0xc9ab657821034,0xc9ab657812034,0xc9ab657810234],101,0xeab7c185f3eaa54706aaf2a84192ee8460a32400458845049863400b1832c256ecd389d70229ac9b40915c11dc7f4ef21b51c7ee3eee12936361d0ab4092fe020490b2840101140200008026ac522a61d177460cedc552ba1518818016bb103a452938c8140a09118817da4a0d423828845b8b94113c01210f940632901507b808ff87c00af986299b7f24e01510860518dad858a016193fa60c6abb450340113066888a84f7acba73e9053f121583a11a36fa049bd8eb70246974e8349c6abbf1291dbca70c3f0891e96ba9a7fc4bcb38a773043272d20000021000400000041010048e9ba0aa78a4160b861b4e2e1b27eabb10404d46136c62587e5000123a8aa1194102075608200106848704c8140392c301100574895a0611bd5ee329c6e3649d160e542c01b8691a07148afc6fa581ea074c596f9f362250c800031230b0a0e001340625888de2452e4058a830f40dca013021e17e643d40b251b4b4a50402abd506d40d022b309548968c),(522,[0xab9c432108675],108,0x4e9aecb6923662226a36216b252612c800114400ed07e2008809b006c1464ac0a7a00a804044022089998a7b20fc2cf259aee2a1eaac4ee96cadbbc27ec041aa1eefb2780c4b048d8100801044800040005d3b060506c16744d136101aee91c2804310100c202781254ca952201908200ab2a926800032010295302864ec049049125c1c5fe702ddc2b99429e623d16000671923c8b9845a14a05602ba54700e108c0045206a8473072e11bce63c5a01eb7aecf7ae0a2d028b85e5a9476085c0ee98d4eea7542c5dc58c55abebc682c151659ecf55e0e50430e857e89c51a373c4e882c65eb0080100000022c0004700260000970aa59609c4933a1b0d4d80339b56185989af4917f088ad09aec4b211ea25bd80425b9980bd810890034a4000010818000184036238a7ca5103dbc208202b453d00cc7bdc85bd72eab706fa5a695c89c1882b0af87e451bc1507e7faa58d100004a101210a0242400769290a8a7b8064c12a049883bf802d2f181053346dc60afb714bb4c8907a3d47b856e6415d99c81c287eaa),(521,[0xab9c432106875],99,0x13ed1c379bfea1881b1b7f3979054c4a804082d02840204002df5012a78425209a3000b68b3d4c5c568ad996a1c26b14514070449dca34fa18cd8772a2f563202011e0b24105104a50567312d2e083c892551100012522731c07880406e10090461c22190403546ccc9865c20022570cdc558460644c0102810331131e1416983794ecf646282940251128570369d4c5507943171791301415806634e647efc86c259994faa2e23062a71246f25ab93c7fb70374808ac971e89100cf529892d210e23c63fefe380b82cd05befaeadd5af0a1d000000008902500040e440009eaa0a9e6008846cd6a213a5c3e45a092559140afc7024941d36dda8152b4850609c015abe20015104043410000000108010f0040a020101629498a0653c9818aa0c4d0b9b4355eba11f355894c126f6bcfba77f6cffb39121322000065b50001011082d4bc899ea13009034759418b97d4bf32068184a0a3f6a92292369c0afe38c125f5692fb434),(515,[],101,0x7ec561c2a90d7e13a1bfcdb0c6b37b0424b340087b31c81871c04004c8c8054e8c00202918320798270f4a9e57e2826c64d5f2a0c17aca5c75fe1cdb0f38cb041404018800082228080040071d56c473af0bbeee959d75f37e60080c08aeac4404c044a4840e8848531004123d0626a023658995bd667f146617804ae644ffe066a012468c554284741d176eb23193431cd018402c4718a8d954a005c40265492aec1e86211468e2b1bd4c3cbb700e08defd244238ae2d8422716b9f59466d59d04ebb5164855e132908acf5478c8fa927515eb2e26a90400000000000088844040210192e6dc6bcdcacbb8d57d66c65284e2c69b9294d44a000e0707715dce27303420c4163022044446210400012006d4901c11020006d5ce5206ea80433e0422ae6a543e92ddb25c0859589a3c70c92cb3a9f137f306378a8763b62880400201a131435be0004248a9d4d327e2805561008a04d2e157c550dfc5f391a307038653d25cd190d855226805b1613),(328,[],86,0x32df6c55bb3e93ca65cd65d00558e9a31c1f9c180544922a8010410081899a28a1e91b065c14e64f151f3017773110db59350bfda52f58c22440e8c828202000000c5242905c1153674b14a02295123021347899cf445004cc3da00a0628c01581a56843090684e04c4581092ca2419a6fd9988fe347cbd843c9244235c7b60e34049914246d74a8201c06334e5b4d0680f4e56a0809249d1552c4503c4d64cba0ee8561e93d1368f1fa18023d564d13845f9009eea837201080000000000000c01662212152c038537be049a96ac2a5ac7dc6d42ea0dca529db54ca4caf829c07a0209010202083040035014a51373b744d222ff700481db078b181c14b92042248017881a5cc94f3703d90202d118309050081a08400190bb1b10b0340605829701dd6e299eaa99acdfe29090838871182099e0ac04382),(321,[],74,0x3329b119e3d98682ed048f09490380071842c4c400851c036c310b0610e92ee3317a8e4cd5e9c1de57d0f5c4c46f1a000850c940a08002a14c2da2010cc654844515da500142a0b7d75480d790151c7298a00906ca13eab82008c0fd87716fa5d48bfb93922384a5a7ae119a6ef5b90471c91d3ec902040429a729b5882abc12aed5fb891878e25c5696cb452334a7fcdcdc700942d130c1ba06ca7d4f160a50000004000000123d4858859cf2f6cf829b0848ef08187fc2ba65548b4509c5cbd058a8db0000091c40424611802bc54530aacd02593209a59d6600921b88edb8388acc91bf7969f5204c0910e0188530a83128c9884251941295ac64097aad5a4a8566caa0dad0d4b6f960845),(296,[],65,0x10c2efe06784be4ee79219404262206b40100311488ea542553475fcd4da65827692bd03f94ce1119320a88440810100006e89018e82516f20c71442e8432c34025237136ea0421cd0e64404480414a08307aa618a492aefebcf32e037e7e2a8e2a2a7014e4de2ea16228b25928c075a9697af6516701e34b862734228e22dd453b6d112b7aa06e187f1c000054c08000004245c8c19713f8c95a31bbe80ed96f1e6615cff542a1e10673148411810010000080a1531e47e68a2326c4e9879989a849807cd6178753282ff52600011120621820e0f3d9116ac631832af62b484570051291225a94969740613),(290,[],56,0xf9a839f715851ba06c540d043001499202a0a901724bc6c76792802c115a3887dcb16543c00002000800143dd8f8f7c48b28064954f6e5b4001a8e800294c3f505512ae9413cd10b1ffa7d988f1024a4e0c1984ee1174094b6e3af236288396d6140f15b2ba73280acf4db19cfd662ad29516a173def641400000400401800cd0559ef1ee1aa5792403a99c5c8675051b5142505150e6000a0887220001c3f15076848b003b10474822458c3dc40eba00900a0242c980956a0485942024f2b2587bd5e7c2266c9084bf0c1),(289,[],57,0x178a1e6af37a9e519d8580488150c23128055197538f44423f7b2fe8d1c76c6bf5a46ff504090a0400201025581ae1f56f06721da03a3840a9c2522a0b2909200e028a204359672d84788860247c7611c417640032401d5371e3106443881ea12cf6ef4e68c52428aee5bf2246139f0fb403949c43455673ba39000000004048004a5fb8075a5bf4a3714aade345b2423561575262e6a40240c0010460a914141720740982102c8ecf8ca0108ccb3a869dcdf416007b310d9b0d44d3822248205a232d61928808656448c426061941),(266,[],56,0x2aabe459b74f9020982561500848d04512122fe281474c3e2202202c3e423cc689f1d90000081000983420394160d346c964d35606bb40810024100300e0022a928b9c6f190917efdbbb43ecc28d3b480611323757c06e258d4545226c260148d0baa2556442bb1e38c0c105e9c3f00fdcfaa776fae8d20090040001040499245061cc28ca514c02d35008d85c4c61630259008900310020000054a9041d01c80846eec0935704fd721a4ab09ab69d068252a430003b08492951095044401b3cc65d4b88a8718629a832f5),(265,[0xcba9876542310],48,0xfcc89aa49bba861419ca107621a18004a580adc4e00e12fa8ce5153920bdbd084009282040530282429e0221191015018820108084013640222d3b3c9a684ec1831b4587d0a8d415b8dbc05a15f01d483c36812df68d8fbed3873b9ab9390544a68e19be4cca010148a3084072908258352092401454e6b5ca90244825a48a208028a600319c12511998400322c041c895a9fd12763c08144100816885e92a6f1690222388d0add2051cb73d261b),(259,[],48,0xe7da9e7807d224adc2d009814250002d826c44db3f9ae2a9651f3c025612140506043131689860aa0a04a80a38c0c0460440801324c039b17c88db2cf2491e50c833584b7520546c8f19134223c33006cc14ec345b94eab8be6c624174cf010419ad130005e14000081000808eff97e98e43277b634baa5d187ef16cc2405a10c202c288218a3d0d1934050f39440454e9d1b964bbb7123440580300c9c0ac878c3fa5733e24203c304d26e1d78f),(208,[],21,0xdd20c9a040222560d3595351ad4840a0b55a054f568c2a23042c54939022727e4b2504c500ee17b0063fb0c3e000002baa5abf5d4c54d0208802b0ab50489ee92bb015003311b920c4a70cfc),(200,[],26,0x1c81edb832a315035210d13d679194c72840485188e06b1059704a2909c8042985d25eb138242c4b4680cd01ad2c7c45a2e77cb392e95840008881bf44c38090164645c4d20006106b5e514b748c2d95c8c30112a63012166314572619757),(193,[],22,0x10835e52840231e4210d6172776720844401002db00120a434484907b1ae4664e0c3a73cf9e0c4eb9744b07b210d180010007e3234148be01bec0040806ecc0420a47272e228bc5709082d4ccf2a004b),(176,[],9,0x1bf67803060b458d2204a181db589880dc0fe2b002132a9000437c2bd09f23a945),(168,[],14,0x79510218223ac52d3501696a0ae0091888bae05d81c8103d1e119611a1540027560ca0d1f40e85402106bda80903592605848),(162,[],11,0x34618d4e45ad7b4447500c801e0148f282a9b75ef489ae822100e14e6d900cf58e0bd27380a082c0),(161,[],10,0xc74c6c68c2eb54e8c880c849cbfb1c5a8177be438d000fd2a8690844230a4c7a61600a77),(152,[],7,0x6244546e600855e203183ffd166947406471e80602bd11983fe),(146,[],5,0x14557dc68a00846025369211405047140003d),(145,[],7,0x11400a5720d408d04484920ce13524008a39e3190114014f52b),(138,[],3,0x109ea9183e034100817c4b),(137,[0xcba9876542310],1,0x70ed322)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : ∀ P ∈ p3.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p3 (by decide +kernel)

def p4 : List Part := kids [4480,4192,2320,2060,1090] [(131,[],2,0x39d00a2d78187c8),o 88,o 81,o 73,o 56,o 50,o 49,o 42,o 41,o 35,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,2060,1027] [(328,[],67,0x17ed08920592489d0e67190252696041480004c61000003604502a0912a8d85ab3dbcffa5532f5d494b6144600000c100820354201e3d81d68b1aa0ca282abcbb2d35f2130825400ac300101d827016d0078d9deef1f0ba45154261604f05ac6f989ac17426dd4eb00ca92fd157a27b0282d1ce0b3643370f25580ca474501237167d4f2ee5f241f06c6eab8ff53d0600041004080224112ff6699c7c0f9078870d881aca124565481a39351501fccd2000e1009014204815b103d36c6d7994b83e841b041d81285faa8a619ee6ef0c521684100050000080204879fb414a74ca0314a12360aa78a1fb8e30304b84b8c6fa4f8),(322,[0xcba9875643210],59,0x3ab9fa3a02293488f70eac88ac158400002a04083d01063558b6cd9cad0aaa440a1f36c6f20000800049000816ac678ee45e1eb1244daf9c430f1862025123103001608e10939591edc8eb3ec9bd398f3281b6208424a42d534055f40125649151c550b6dd1f29279afbdb411eaaa2556bdc4eda2e9e6a430563c17e140a0000010c010210b6d4989a3dde9a453c7472481030007e575b703a1c700032821482800969418c240683e0724901f32065af180801a036262b4014360288825803903128840620fe84a020f0d1d365b9e5a085a3811028f),(208,[],16,0xcb58e9d90422a353818b43400023048f850518e26cd056e3e8373e48a4c71af4779500047dcb6c4867581805825ae43000224900945d30da9866),(200,[0xcba9875643210,0xbca9843275610],17,0xb8ff8141201556d96d8bd1008a0b93b08810dad5003d87ebe24702c0629de0a5f6391483000105791445a6e4d240060e99284c6c54041b4c6047a4262ca),(194,[0xcba9875643210,0xbca9843276510,0xbca9843275610],4,0xea1350b878d01e05d0e871647056a),(146,[0xbca9843276510],3,0x6084020e8414504f06181f),(138,[0xbca9843276510],1,0x56a9404),o 74] ++ (
  kids [4480,4192,2320,2060,328] [(292,[],58,0x2d42fd2a1c4d9d22516081852453ec6b810714b6a00486023796a87e92f62c787cc831d2e0614000084de049a280c4a888002580a90c8b0000aa0192080b17886412810579181c620893ebd93a37223a61c5575fa6c44fa57fdea044ed2c2502a047460602a614501669c04bda83d7857be4e6ef7f9bf4bd7a0f03f000003200110003cea2925221169a0c3c2040b2a79e03342e066e985fd0001000200101022a3ae120411518d60099d063c0889b4bb2403816a380122b0a2094e18bf135185718c4112e1f8805805e395352010d5260305),(290,[],52,0x52391034da9260d452e8990195d0aa11462ec0a5ca4db189d11766826fbc2e9bc4d1c60981001390210d62c404430838240c3180342486022061440c2393141889eb2991b0c1af0d75b273e365282479a814f0c83e2029580849471cc48f3d1eb6acb29cb5bec793a81fe47b5e0dc0008a20000420c742556e2ca5c7f9005ea0d05e4502411c4fb03440046014800820e90838a6535b002b836b17a0745dcf5ba9c9030147049c00558dcb02201c102d1416eccb0809c6ea9704128d6),(259,[],49,0xc36226632502a900561008e5295c04f65b8d48afbeb6401f5f34675ef26d1310008108408227988453473d02409d35ad08c4180020004f0d4144edd35804293ff75b093212e250f4a283129c864d0eeb21d35fd3861a8b02fe1d39f99afbcae4751defea101834ab020021000200466f416d301ffc54d5083a196b24b3c7e10bd2802e017002060768af0754001e845e234e7e68e5384496cf040145a100c0e57c0c09139d8c8dc452a5a50e18c11fa4451),(208,[],23,0x6723c3812ba038a8158204b9f5173001149dcdc001028e6080831e8a70ae20a742945a36c742342adeee951a841a277d1008420e033942de914d31e9408640009240c124615e7ac53001a5922c01b63d543f82),(196,[0xbca9843276510],24,0x6d8005688088813042bfca2c4e7afb0081002e7673de3ee296590060a0a59fea170c20d8a5508b62b665e03e7e0d22e7716ca202480055226ae1918d60932b41190196c0d698a426979d5608008024a8695c0e9245cf59),(194,[0xbca9843276510],19,0x4ee324125b41b4b7cb1e4a0322381198c441069a0000120c62c93c417869ef8c4a01d94de611a4f4700009b07ed4f01610080021237383284062b7012b064813101106ea87),(176,[0xbca9843276510],7,0x482514d8990d0982bb39d81309d63c820951800ba19600fac93),(168,[0xbca9843276510],7,0x472601a230373c28092110c116a2e40540ce984012c78aa8e42),(164,[0xbca9843276510],6,0x3b889e7f89c23b10fbb764d9e70309cd000032801a5a),(162,[0xbca9843276510],0,0x0),(146,[0xbca9843276510],1,0x1a14c111),(138,[0xbca9843276510],1,0x1a900701),(134,[0xbca9843276510],0,0x0),(131,[0xbca9843276510],0,0x0),o 70,o 67,o 38,o 35] ++ (
  kids [4480,4192,2320,2060,322] [(289,[],44,0xe0867428e263001b0c111c4be401344227666f0d7ff0fe8a6df482223140008040d08a6d01602c46b20a662e02913421556900680960a04cabbfa54d72728864fb718bddc8d4d423c4571294b2b1b0e3581352d4f9ac423bb2d11ea5e972400480000090cc3763b6d8355201833e990536b75110240248021184b95333422b8aa4903d86fe807a185bf4804120286886b0e164091f354e758e542e1021912bf),(265,[],48,0x5aaf96bb10a102981d200172b567609d7480f3dfaabb19c411c43fa5fc7e024000f01c809826710cc04f4d8a7100c0586b3ada20092690400047a650c3a4ae97001eef84b898000e002a48c9c0bd7616f5513812c2116d6e313df7aba5cd2b37ac2784a7c93b4200408060041cdc815406100ccc2e759e89a0c38a258c49000a601684804a5000e128232a94990951452e4546b3fde8011f9180c018f460684c03c10e02e34304cf8f39345c1726),(208,[],21,0x1c729d5ebe910a083c9665aa33e00a110c2f41ad58805084053b94c4014e1379c4658d58d1aad003bc91fe9445020804081e190c08ca8f00a605120a0652442d8dc5c0882113ae084c07ab2b1),(200,[],27,0x2aee5c728347098a0102a41220b529c2574240248184792c563368700e4a21d8123bf427a0c7a9ee948300aa4a10613dde5475e400095664a020200420630432790a273b4be16b04d00ce3047820401208447e6f50223780d20803546b046e349c34),(193,[],20,0x2e1d0507e30501001832729340184008528684144500880e9ec82a653588b0007e0cf800c6eab1d2b55340001a58e2344203970e4805286a8995aa5cda976186408613190b666993),(176,[],11,0x6888ac201512090247a460c02532fe114b9c08ce90ebfdd02041544f88042500430502b9088130d9),(168,[],14,0x3ccec8208b438e8d580b5e90064004f00c28c225881f2a867e8199dca64c1001a7b6afc939b0181b848a261248068be48b842b),(162,[],12,0x19a144a31f512fc0221d888d90d290ad2503c85bccb8a6ea658000e115e1ad69246c00818048c363c582214),(161,[],10,0x12d2b452b58f74000ca1cc0c2e196dc96125ce270d1004f2b6100941254015301fd013379),(152,[],7,0x744c248b3c000faaa2256d3301a8d4210278661162e280d6d98),(146,[],5,0x1002b191e1060e8b9943a906d9a080053a35c),(145,[],7,0x94404e3800948282a4de1bce5f73c0173b060251e3b6403698),(138,[],4,0x5e13f180e06c25fc00ea301f14840),(137,[0xcba9876542310],1,0x414c842),(131,[],1,0x580e30a),o 88,o 81,o 73,o 56,o 50,o 49,o 42,o 41,o 35,o 26,o 25])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : ∀ P ∈ p4.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p4 (by decide +kernel)

def p5 : List Part := kids [4480,4192,2320,2060,322] [o 19,o 11] ++ (
  kids [4480,4192,2320,2060,259] [(208,[],17,0xfbd2a2160a74262e6b944121016371a3ae8450b05762da091c3a82c6b843fec396a198ad0440409f2c0f45758150055403022e88570039ada0370904533),(200,[0xcba9875643210,0xbca9843275610],16,0xcb971aa8a1168368ff87302480d909000413d0880ab36e4081be8ea9a8d89fe7ddf08000220e6e26726100101f27dd0feb1a80c0152f5fe9681f),(194,[0xcba9875643210,0xbca9843276510,0xbca9843275610],4,0x290338706800951bc07ec08a325f8),(146,[0xbca9843276510],3,0x5479a82a56b1b13115a047),(138,[0xbca9843276510],1,0xa09b221),o 74] ++ (
  kids [4480,4192,2320,2060,208] [(168,[],8,0x5b6380b891422c94e308243265d529eb6f04317be10310242f201e758c),(162,[],5,0x1b8b8764c0c829d1810dd4014024461fa2876),(138,[],3,0x7288380a646c8106a93891),o 131,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,2060,200] [(164,[],6,0xc40724816545e02aea57518c00284c04a72540d3e7),(162,[0xbca9843275610],6,0x3ea52a4a2230088fca068d97ca2b01712109460c087e),(146,[],4,0xe5a734b0823a6802c83520dcb6918),(134,[],2,0x3143884b01e603c),(131,[],2,0x1230c009902854c),o 84,o 82,o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,2060,194] [(161,[0xbca9843276510,0xbca9843275610],0,0x0),o 145,(137,[0xbca9843276510,0xbca9843275610],0,0x0),o 81,o 73,o 50,o 49,o 42,o 41,o 35,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,2060,146] [o 137,o 74,o 73,o 67] ++ (
  kids [4480,4192,2320,2060,138] [(133,[0xbca9843276510],0,0x0),o 82,o 81,o 73,o 70,o 69,o 67,o 19,o 7] ++ (
  kids [4480,4192,2320,2060,131] [o 74] ++ (
  kids [4480,4192,2320,2060,74] [o 69,o 38,o 37,o 35] ++ (
  kids [4480,4192,2320,1288,772] [(208,[],65,0x3ee5039eddc2aa2b5964b48009246748004c212bb90c844268766187a96308d02ef63079911782b41201101a81a0204000d4071025230b8d17111ad11982316549304024aca5506f1a044965282d064042dcf4810e5a46abc552ddd31054840f0b08fc0f7e29fae05ee3410a0b2b4421b82741aaa38e0a5e1d8544266ae08008ecbdb6b53cf2c83e0f5d2000000800e060010ba41c637e0a42e164664a0cb441a463a9c2932e64e211399414042104c0408505544da67494081136129814108e254c31200ec1ad5f123147214004c0004300000c579c83c0d86421967fe2421094a299b2d277fa6970228fc),(194,[0xcba9875643210],48,0x75018bce2720001f86e301243dc03010d4539286c7bef3c5a29a73f63ee72086221bec40d5508c2413320310d08412350501072061459090188c028a1c284230344cc72b7a71319019f240d886562a8139803088b860c57420a4aed399e95c3e4c58bba1f3ed0002800401002af974b02672eb34419a8475a3612939883d15021200204048bd00db051be014814302ab1013533f0a642208099080118de7026e0ae08b5cc20e692b2cd7d488ca92),(152,[],28,0x61f5a3e1c0e8a8a090005ccf56c8a661e1903a1000541c933a4500031c104608166b1289be593dc4532dc0327cb34194803fd2530a7b0ebbffe6dc20841040612ac32808458640bec39d3c0204203ac7b28059dbe6ac0ef0918002664122d0a5aa5841665c3),(146,[0xc9ba876524310],26,0x18a23681520a8e08590caffb60d9644f742000a2d5905720b0a1090860f510c7000494c6830175529a80f04794695d635afbb0b339d646c20000027f68505b3177503512e0b8000200a17f147afe299104e0031108f813205b1f4e361bb87),(131,[],15,0x5d8e49b8000ea97c61f400009fe08f59310980f2423908abf79b5b713f78d0bb02084b6eb24c0bb9e4442708621f1d00a010bec471b01),(88,[],4,0x761cb09a607985286409880560bf8),(82,[0xcba9875643210,0xc9ba876524310,0xc9ba875624310],2,0x921d90553f0422),o 67,o 28,o 26,o 19] ++ (
  kids [4480,4192,2320,1288,656] [(324,[],85,0x6c04018b047f10ec1df9d35a461024080e58222aa1610cce28070a092a8a28a78bd6c8123d571b5f77a39156151e8ef932266404ab49100090180006000010012435e932261686021503698a6a4128b8ec203fd1ac620c3c829040d21c0c403ce98c1aea78c900141d5e10274ea4d5b06ed7dd8a9488aac00d643a115887b08a6b25d74edc7ed60096b60cc2c819a1f44be1114b9ff239822137dc16f19e879623eab654c7bc9f079eadb8fc13775978c4e84bd1e012000808140004a00010514b8899154e451263064fbb0a08994ac81a828782afd06be7ea56ab641b611d00000038280066000400c6d99f0214b8984af401d85184656054034673e480c1c97e4559974eafba2c6eb00205804004018325a1444b264204d69282c4c011ca287859902d61598b44e954af70f02ee0a1629138b0),(262,[],75,0x18fbaee13d1aed09d861390480e180060c9d84885228a1c1f52c4848315a60ded40ea75f56198f826ecab2540953ee00245010083000030243b015d9d4b18f898c82ee0aba849e17aba13672350a501132b1209a503904b421c801d0ec209a7d8663cdd948826a2546204762291a00109343547804c0592715276632645860860888f21f42a2bb7463426f71e36bcd03f044751eeaf6da49ac41ffde6b7d37f002000000480010021036890c39627350163126760b75b4c2690193239a694d66d84b93fe43e8e0a41000020c048020e1a1054f7b10474b004c286d927040c6ac4d153bfac3306e36ac4f3001b020300400810280dc408019c55802532ab0a99bd9b30a3738fc4a7d8aeecc09dc312255),(200,[],41,0xb0e2466369ce90f6001900318444a26527bbf2c23b6546bd33200000000806ef45bb607c57fbd544613628332bc800a3004219ae3225980a02d7f4aacad876a4a35c45c283b1500a2286d1ac889ce2c26498b8b5b0000b048040000039084ba6b9700064285f986a924e16b000008c1104833d90b163129c9c9025d12c1dc9eec1b1614a091e024612600f247c90451940c0f0a53),(196,[0xcba9875643210],39,0x6b686afb4242641442b14006c4789a5998418a675c5d524ab150020280004f28188942b8a4e425082128446465310c2526a50a904088f322e94c23163ce4d924c122008d74d02bef42615bb93296d8e7928c9f400000000954eba88be6854ced865c289d203023590482081008d2a0c8020881114d6b5442c677000000e000e9ed2014ff0aa7a0d0e1bbf664ea7),(140,[],20,0x8bbcea1c1502108e414986322ac40c53ba3109f28d69112024921feb69329e0ec40f51256da4d91f21c51a04200015c16a54438d70e8009131d700e543e8520309d18a4212664a50c),(134,[],13,0x14fd009268274e9cb0a01a3b56a248a90b21b018572a5c16690f8a7c000592afe471720006be04361a02126d05fea04),(88,[],4,0xa0f888315275ea1dc1ccc4a138425),(84,[0xcba9875643210],2,0x2283db6de321196),(76,[0xcba9875643210],2,0x10e94238f683628),o 70,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1288,644] [(324,[],86,0x325ce849005a3ae73d81e2b814bb6c32c0689c21978d1a80120414585c8440004bb34dd3eb0f73c287b546af22e644e4d330942528d420c0100100d10046004dc010da2ca3b48812c31e80ecf04cd6c88061c20ff92338122101841446146821820ba223904924a5285d1170ef102cda31d67cf7a3fa4b01f90a219ce4b902f22c43a92654985ca93a94b4842dc909107209090898b0ae7d7a2e32c2148c28019b2bd9640d5d9bc4b4c14e987405581475c58ad405dd680000008100200000400000d7707dc3397fc226457b30c905f5636854835380d1b8755ac532c28f250306a280aa000484a200a04880299d466ded682438000d2d15c400c6b410c3b18161e40cbccbdb1575e47d15a5698609ec50d48440c31e128041880a048cac74d186b4c09605c9e095fd718b8d8d12858413c9be2b2cc0ab09)])))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : ∀ P ∈ p5.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p5 (by decide +kernel)

def p6 : List Part := kids [4480,4192,2320,1288,644] [(322,[],82,0x2b4b503eb28a55dad69c1ac18e82040a60a02604b04c8c5a38c526501006d15897eb367b0c1619c1c6e7d8b1a2b4d3272a7a66490800030941084200042521fa843d88042b1420910527b2c461c070cb9bb25ad6222409f58b01063209007566090291193e6267b621de7092ec94593b21492dd2a34d59b7954d010218b040a0d99c1255267e2df0eb06a2285c018294ef898b6b56214315640eda30acff9b5083bd48ab7a6e3b0836c9d89d22a6020000000088000000001811e37664005b9cb083eb8e850124c0180a200dec92b2c9eb619eba6c08024844510500c048040038280001042d0a28646171c85b9285a9337870166c12daf61988a8d392d48bcd80a002a04200b5e003008342b017805dd202ae3a10463c318897348a39a097951030ea6065345406e7),(262,[],79,0x70bb3adb529ecefd1f264a8d002751801a2c7020684480b0003fc0211613b878691b20cffb3514f61bafe637126b8ddf216180004000070402224104db937cfd21c1e33b1d79973cb38d23c8e652792e026a06de081a1c149421230110028c80458680744f5f2ab8e13e84e34496d0a9411b470d8433038740d99ba64172afd924e1b10a22117b104f5a92c435ced86dc9cd926bbbb2ad086d45ce4f614e718c23830a811bb740dd8804000600000500200041a73fa1eed61005a3ecc72f674064b200ec5993ab020a43d5a306ee77b002000a29004912040875d00b030d0b2058814030053d950a5008302d00302211569fa65a5dc2c78029c4437208e4204024130c56090902208a4704e96c83e0e77b6f6a78731e30e1f405a9d886630),(259,[],73,0x6e0bde3cca6e983849214209625502080d2b4708a3461112e9a86203ec83020dcc53dda0762d00cf93e4dd7910c200800cc6316eb26800d3183000e44004c0a00c13b446522451004812242d2000582084157685204b27928fbd5548174d548b79d67753e1346f200630212053408bdbff47e6837d94ca8ad622b8705081bd9ef460d42a8a32185727e36d977d1be6335dcec5824e7456a6d4ff5120800000000000000065bc521b5f1843ad8b729d4e6f2ebd571b89d2eb5b718b79fa92f9504f2aa100040005020200602e19bd84dc4e73681007b780cc10923ef8db6bcc46d0a717b3140352a2e80420a020b1ee040881f401258989034f5501b2d556edd4455c19b7de19e9b9c),(208,[],39,0x7d0693595f4286c21c5a2a806a8343df13582cb9867fb8fb822d40224408241b2b2791481a506582221d0521cbb20031a521d533bf14486c22018d374fd114ca910e6d08e36a244adaa62099bc46dc3011ece50000000104085149bd5246ec390285b072aeb21100000080c121efde960ac014cd2007b44378ecc400a1220830ac011b0442dc50c281a52446cb9),(194,[0xcba9875643210],36,0x17cfb59208066031803f082882a3f740a9b78d1f90312c0070a21117a805d221eb811882221e0108cc001d8a62ce7c9dcdd147a4b31763a82c08ea480f234934bc81902744a05f064dccd045b000208204d958445036b548098331f0c24133212300620d0044e9dc40987f191343d21750cca2260492319d161dddd21b4aa2331ddb7),(152,[],20,0x670d0ccc68013116ff67e4e6fa1a00405d35a140f6c2800313fc3ba1300069ac898b6d0ed5b9c367c9f69000005198a62228c1dd3620808c577082658257b82000182c51f4aa08ea8),(146,[],23,0x4e19271fa910c00d967cfb09d3ca088043a8253084e07149890124402e493a27c09d50bed738a00b41338e55440c2248b802280ac32394d20aa24ea700040997c3c54e4752be94d223244aa092004446bd3746),(131,[],14,0x141d3981185c54b4e622027681d310521c232fb2488417793313089345822011319cc85131000137fb47d8db0317c32bc6172b),(88,[],4,0x2c35103b34b48bbe1490806e40171),(84,[0xcba9875643210],2,0x1652071eb606a36),(82,[0xcba9875643210,0xcab9876534210,0xcab9875634210],2,0x2333e33172b3140),o 70,o 67,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1288,592] [(324,[],108,0x6216b7aa70bad38e331a48010bf82a98092ca18c22d6184064888e7d44194d2042201014126085571c89bf4b9e910242c1b60fa4cd1928feeaf67005b6fe02d8b9bba0608048ec0001a2002c0864002a48343b2115a784179d17519548124f53901190aa45674242838a91853203028c8210ee4caa1209197898cf42c416905111004e8e0c6854aad924e40e4378c6ab93290fcc284e04d3806b071295390221065618c56a541d39a2ee31a1f91d3c723291406984682d246601babca17177ba2a475bc334723c140299afeb3fb084a54b39e0054e17131680fabb3a463f1c77c0203e0400b000080100c0c04000004200080087a05086a082e8c7114a4b9b518854f128a1122a8975a02c11022bbe2854ce13a07b7d380a9f07517c40102043c023000000400a11e0314ef0c002748b588b1acc5241e18a48112012000711f884f56006cc806c1ce584415453698e99654454ad1a984201e121164010c800282502120b07014dc21b8801025eec13118ed9eb2a3a3d3c8c35b88183c68309c68540e023620319c),(292,[],87,0x62c4c6d49a866bb09a41adab4854a0641c5b06000208896c1295318209914a00a8f547dd8ee3e4990ec02886a045ef77d85c6d5fc7d0e500005270a10a826529221128c81b103cea8815a43ac180d0a62800c4c4424165f141900400222082464435156c4fa39620343a335594a44fc531398a4f91893d56ec620c827d48c00ecb92530580443062882173608354da18683122cfd2815860735094296e83772b276446aab3f1c67d543206e1b98d8efd4bc939c76db1c8189a00410001000002200010007e708a81c57b50b292cccb02335aeac62cf60d0c386cedb7ced28adb2071fe14e061300c00a2200c04501992000cc584089d40c609c86029384110662088e814818a7b927fed4b6212419f8bcd600800e8e22685223418010640cc021392a1a381020d4b112453c5d675f89c4065466839b8a65196aa1e3),(262,[],79,0x62030040eb9fa06d5e1edc240a2b8ecc10d04c20461683884006d2502704261c1e63aa34da7c4a565dac226100de1232b9d00a00002000385820405da8bf46097901499d38399008727e6d18154e02a40000062000207409ac81faf113251b32176ca0c72ffc798088dbf41d989038cd0eebc61a436dcdfd39201e00f080fba2f4a618084452274e12d0071bea568d9bf78c0c84c27115d912886452cdfe746598199fdac890c8f00010a8900200020008041d9e06c40b56f940221285254090305a511a9460f75a9a24412c600011094400014830024424002853a3382e84ab44312482ed75524902d6e04549055b6a468d7beb1398620144e411428a4508086b8876328c48e8306b2e20858d9e34d1b168d8b613c42c0207772030430a4),(200,[],46,0x2046e435e61206e028582903e40a189e0a74f5570f10167c8828de8bd56038090840202b15134a3b68545a4942e88821c0c06a5a8d50bc8042845a0692291324c0249c20d10c3e5bd368e3f6b724259ccc4a66c4e901072821d46edd8bef9a4b97140144048020063223cc5d54200088102d28200ada45041e04002031c0016cc357186a41a7e894417e1e51a1ba62b0883101820811873a7090d59d9deb2844d2503845c02177),(196,[],46,0x1af313e599701803c0879a8e8ab0dc0184876875792990b2252332ea06003028380a00980f02095306d481305112caa14204c923d450a2480b731145e11d5d73fa3df48a06219dc5b756f6d108c9973713cca0917138c2f580eb8e9f6a38096c09130a40104081925208a83c69ac51520323044c08184a0b0801a68084004b58045d2baa91449217112339fbf51e362340401ca3b68822860c30241d0d23780958ad0e20d79084),(176,[],20,0xa104b6174a1a0b005574a043f020a14d20e41452a1118060c0fa196aa8983ed670451f414e4c3ec7b130a000a04bb482a14244947a002a1ca444dc54665b1088010216437120b02a1),(168,[],25,0x189361049d6944910340d3901313280e202002296c7231814b11a650520c44d0d4bf036e4813ce4a012ca8007b262732b392efb57a60011284796489640b50d18dae210420206cee418244ce44ff92104000e00c9a4449611c1e5b),(164,[],25,0xe539600503a6f90c042e0fd14c36d60010900dd3800a5a0a80240600e0a822055850343580c585380fdc0e2415c0fface27b6283f5010885771a84419112351ace5044042f083ca9ccca613da06b993065106484767911ac89672),(152,[],16,0x56a1580202d54b6c87b1a61018a4016d61891c30e9afd920841e42049f122a431de51000eafc8958a548264410b1990aff0210102206f6ad6df5),(148,[],17,0x1bdbe00245788f318f3ced040144e4785a8640bcc9a4a8df46b44dd4a9501dde859d982fa28002a11a4ea104fc1085659c5b9631895037672442e842124e),(140,[],9,0x7829e10234c0479c29206914974f183d76dc6784880a83601b3109263d401009c),(134,[],7,0x62f209c0a0125511896a6343484e925006a5000c975b241254d),(76,[],2,0x2344a729a850486),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1288,580] [(322,[],107,0x3d7c1e30e5bc1dd626d3301b7b7251d8fc1a138d6ee0018a8a8c091184a03088021201974886822af35552c1c9fe0a2a0e1bbf319383255085f6da68c1b12271bd8e62041001048040012760100104201c41c6900603e90012f1a3df590b26801b21cc0a6820413dfbe522200766fac0c30080401140001e2a6200200384012710a55418843972c8a901a3e4814931a48552d37e6ae6984966d1a925edc986281f44a66710414d4ada5268e27269067c740813864239b4f2e3f611c55a31e1000dbc8358e296b6f28a68eaa090a9304eccd1f2be05fbca31e44d51f8cb1c3d2c73d49cb0b0000000280000c0004100000168fbf01b980cf54051840e1396582e186cd40a6c804d2200d8328e279b04b3836f2496a48c279dd8440511024521084004c0810c3cb1000c8a015216a510410dca084a42a812c008130ae1c849300c0418cc76e02c1010cf8bc80caaa6b20e88ae622628045d2308371483b22ce8029a323d0449004111063045431b97cd4c1ef4482b29718454d6104446acb4c01c39c4f035),(292,[],87,0x7fbf809a4359f5aa2fef780b20153788001870591ae0881e95806ff141080d8834a98010b01a8596d0b53cbfad57987b745b3be0fab1062048a9c2041504201001112c4e800ac040671a9369c4289958a32a88eb2b805aa7aa1e51e600b8417882041003431431e08a5800aaf238bac89acc9e271e37aee4321924cc042c4d143483871b436d7282864a832210250ce804989e0fc25088fe85e06a7a90b1b7860a4fba1c56a0f38905b3b8e190e4c6c9075700d344d58008eb0100010080e5200c0200804ccba0ba242517c4bb6688cba98249780a1a46130c9f46de82fbe8d47995452800804c210040040000802208ab46b5d21e909aa45720908c4b325c61651e50633149bc2ea844fc69b7ad3c92552d003803180208d208154121cd83b1cd1224480114d16042110c9e298a4aaa7c5817e7c6802ca4484a860),(290,[],84,0x99f1ca10277344ea88e1800a430c86a442922048084a5bc731059354853228041e3c1e20eeaf6aa8f097b1b3e00bac916248ac316a0108280100412500052008674d32ec3b28899fa5a06c2091ce839458e9388e0a00886d6900041cc801c6030609216aff1a034e814e23ac852735f15aed41f3834aec5d472493201b8046c4ba0b550dfe852c4444eeb00b081e016aef8b8875d955ef059037422fba51a89187eae1d23abfd6de53fc56f77c79b2ead5b9000001080000000001000051ef61423c8ba8108e07e9b578153902711e1244975ac0e07b448f9d788276a0080a12100210f20000a01956540cc4c830094ce09d87040080216b04958058d01afda9406f7ce4b90030298050432042108f56085c0040a989901687000f621c4d2d5df5e514720ec04750f4d149d9e2e9841f5),(262,[],85,0x13ae3c0f6ba9abb7af3bff40fd400a44a03e22ec112d1800b6a8d8d006a08834afee7610ea654f33b6eca767ef72f052ab9a53fecd700004400099008010580817ac0d893a13dacb2907bfb51e400bd19383ba89801e8171048b00c911b00c3102e405918780156075064373edba8acd1fb7cabfacda5ec9864a83acb589263a0411e96740a963aaedd4015f30a0adb22000159074c66a948ba260a50f14d1a894cca1b4832e3e66154d8b1addbc8a3998e310396e10000000800010000820120f6a9901830309ea3aac5341ca69134402ed55f011488a379cf4d8466b66bb550003021184000000044001fba124321ae3585b042004110b03961c0b23c245781f5992aba7966ceac3116012081400408c48850a04eb4c070c891a1ca38288e09ec5e8baae62b5dfb97aca8bb29bd888686ae6ee1),(259,[],83,0x4e740aafbfa40ae8cb4916502f0408abc51420a1030042017c20005c29214b2e9138121eba2afc7fed7f3a746879ad9af54895ae98401f07a51080080a060406201a0019efbe8ca211940c0200401de0885766819a094900a0c0084015284c361417222594c4554995e943d82502547a1d46ab9ce332c20c4309963b0b3db0cbc5cc21949e3952410cd196e6c6f999b284623af0cf76d3337e244f13feb9fa9905baa537b459d7578c57ddbd1b2449df80000000000000000009000e5cf0723ac036eed6d5ebdac85b799a5846fe0b13afa4b2f25f8bbf5728341582248a402d0120400055411a0a04e84303b27f25017301104f035248732e3588e53ace05cba7ab20810041c40022a2440400059b228662ab00804910917b80fac25e0610ce6dd9bf62c5ab3b7989425ffa4c),(208,[],47,0xa5686e1f6f01a8604ce80300802c6223b15e075ad198ee250081c6b78c324800008690800e854ed20014d983a00128d8291060241a4a8996132205e55302d4dc98260b8cf2225db8685874b688aeea432022a658eaa6bebc76e6833bd371dd43dfbfa6a008804001100c0ea1743145b3841477f193af0964f97757088010011004a6af170dcea2188c84e20d8c39b701424a9832040c28f002917224020810b17ea468838ce4858ebcb3)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : ∀ P ∈ p6.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p6 (by decide +kernel)

def p7 : List Part := kids [4480,4192,2320,1288,580] [(194,[],46,0x326f95644bf541925505481471008bc28303a4eb2264ad51676540f58f11410b20040580418379044c292e05cc89300b480410dc2b12c84cb88621a04c77a546e8a97221754003068702004b30a1392a9e2c32261cdb4c01ecfe37a52070f1fb1b0684840a010001ad2100b1697102300fac1044905828171908400022008054fe0552a4ac1084089f83b1d68964926ba20c2190819126cb6928489329b91cc37c713cd4156485),(176,[],27,0x37d5cc0823182020889b5509b83c866996008014818d6d4eaddf2141740e00d02a1849750e06182cdd568c2bc60d7c1680587b2e05f99a5c73b0100881c47a88e196c82cb0b1118005820a6a019c8280175d5d5bd1512800d412d7ab958bcf4261e4),(164,[],23,0x40a4c36d2ae120a21db2cd824ffd80082829c088ff564013032f1858a725b8e660e9717a966d4ad9cc1495d76ee228dbc0000006a3af95b5c63896190011049348f55f0a04db032880810ab658c088269b05a2),(162,[],28,0x2d70b8c92898a3645204c0015bc21deb7281030102004a61987cd64d340378440a08291a4f170b428052518a6ecad11e2e8230d7f6b2d0a60c6d66e02000a0119175179e7f153963b4c0400250484958a0022c0534e280c08480102586c0c632ac3fc614d04),(152,[],16,0x404ec902167dad8863495000ac31292cc00031b5e0c7d25071030cae2b89bf1e86c50800f2b5c01432b707883025e8628d0a3448000226bb8887),(148,[],17,0x11599c00d1e7976f115be0120612540a607001c62a1fc57f9219b4b93e3ae25e061cf8aac03805c25ff1c560e700005dd454abc2fbc8241984b347c41f68),(146,[0xcab9876534210],15,0x4feb520048b25a91f7e20200cb0121311d8c0416c25c3ddbb2c78d9b5862225b0041bb31a6017d100214f894f391a8588500639329713),(134,[],8,0xb44b8573a05daf8924ca6508f31504c44104ae52e00d28114408599c0),(131,[],5,0x8b81c83022c1e0af43aa320518107aea2767),(88,[],2,0x34c0c2b0662c291),(82,[],2,0x2611f06eb05211d),o 67,o 56,o 52,o 50,o 38,o 35,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1288,536] [(518,[],110,0x13a31fc7ccd4e407427f560125ec3f228187c89922c3001068160ddb03708920118354b2e2b652008880395902c14080c94a3063ebee0a0dbb94d5300c1460256cbbcf73f7421088818280c10090010005004a511cd43961a4fbe88359c5896ac91a2162421610a28222c3d98f4104839b0a0658000c400dc1c080848db0839246106b46fc8048a5e5492acb63ed5e8dcbf977310fbfa24c7db02a02ad0b028b648529234e2410fc35f05049a6bf31ec42229377b07b091d8989500a3f8235898fe04829e6742cec55da787394472e944ac85ea7319ed0962c4541239225341e939c763359f1eb10d89b286000000000040100108e00a0225647cd6e4a2869808784078c3a517032381e279ba6a428010e442cc581141dad755c0b0c0bd053406105000002104003050810109000068865fc4410baf221d8b9b93acc0b04565644fb77c405040c949e38111d938cdc925a7d9c7abf297c1a4280013ac90000b12020a04c0220516900049396042976192e04a140be7c9b94e95844efcc7d405c9cb5460531c5281994e6b351ccc74f),(324,[],85,0x1ce2bff229e2d2082a9c0e23c9a0c03d6e0912818c12c100e04e0483b142a20b2478247f7f0e28186ae263723e737729088568d75c212043010104181468800636bd2611c1551a58007307b325098a0a9112441dbc2c0017140240070a05c35899ef0512a5ecc48541002f2f043cf58948ceb315e428f8d6330e0d1b6a597515167c430a948646143d5491819bf0002071a82e831b2a6026aff093c8c963b7d4b32b2372e963b6b86bd58bdd43d7df8b6c9d6f38380e10a000510201224001010130b834516f72c9b7449418d708a99863206b930a635aaabf48aa843b289148000221204009200880020b1d0c0210d632848ac8a1f82344b50ce8933d04c93b27ca1b3520947d533e0528000920a8018651900004949e820039310d003e3da019eb08a5d044285142d59b2722340609db40532ab),(262,[],68,0xe39215c5f540f90ae200082c26008388068a2b5c000153876d9473fb693a402e811c225873f14c637109304011080834020021620cef60382bd66da913ece241cb74be0208e190910000b20c5e2026662b6b34c2202bac96b0fcb5152c8a09052481ced00105572bc9b78c068691bcd358b6590614ce10630e293469102db5c1cf5a4596184fd267d57fea77da29a40cf0600000000282a210982740e8d4c1515cb996c5464efd41450b509479788cc245068414c810001190000c9e2150de6826116a3b2a14ab3b284ad563bad8d55e94db1ec7a9c08fd6c0558140b261c20010ca274230178b03cafb296f9c0f44ad4351f28c2c0d4),(208,[],40,0x62e099a85092000902e2208134f515bab0d7f77fa82a65229384280107003a96da1058330290c87c01040020113472bd1f20c2e258cb53c92a80b828181b3f964d90e43304c0362042ab9eede9649197dbc231d16e0200000844212add67b0bdd5836528bd2609018a4018aaa2128a401145452081151ded09e6b4f4b10400025000808c4482066ef44b037282fea48a70),(196,[0xcba9875643210],28,0xf3238346410c0003030bd4fa87106a26694402c800a400541010077a6c204a4829815241b247402a1309e82036a9a06c65782680e349f6d0841e2f2000000041f8003fc920f243ea4658021000524ae78130a81f09b44590c47c4480a021acc812f5926c92a),(148,[],16,0x61abb7c80036f7fe006800007bf3a4bd8502380c75ea4028233d73c0d457fa3af03c02103dc0bdce2d43401037e323c13add024068b4a344dcb4),(134,[],5,0x53077220b36010e174606069da881c68213d),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2320,1288,532] [(522,[],115,0x5e3330d295d1de392379426f38dc0075fa6b28a490904783680420945ae000308a494104c308921a0b0002d810b52590cb8a07a54862ca29197a972b0a497e9b8b99175461c8fb780200700c203040207840201408808db7d18a607866c2a09083813e8783c5721f886404090e06a60c044428136f80514044180b41212b88145c04800c844310080a00409206d5001e3d7261ebeb12448ccc87b6928e317266b44a96032609076028e27050d8aef43aa5f588521c1f5b8513241e8820247c65f7b22c44068427b6fdc0766650ad2233b93f67eb8ccba0030f1d50253e2678ef3215ef0346763f674fe8f68fd98272d9053bcfec0000c84001400020008000c00840894842863a02445a5a409c8702032dd54c8cb95015747c3835003f84bc78bd0a921d1b480bcc877e8422d93080a084a200a82800228006101011abea2721152ad80d7809e429a91991583d0003e5455c57114563033bbb6d84e8aeddeacb3a93d0eec70c7c000020414af022100c0382009840335c2bd290a06290d84c0293a85280023394620468588639a1764858d858d30eef0ff714d130a33883c54e2),(515,[],108,0x1af3498b0a269a1b248520c7f8d0033312382180040248c182219fa10846c461022e90c052805d2401f144637c4637e4d0ea3e4d2bf113fed9e107163b19c4132d6a3c50e24090610020000005c1042000a113f028edd426d3ba01cb85fdf018386a8c80cf00b27002021af2a203202020406000620044818920444835a5d938cc614f2396e4483c39cb71227a13e07933cd1bf4d7364ca4181de90b84306ec2c03d842a0d1848086f0775fa0156d12238f62a4a441031c86500f4ba2859b015d70c3ef1ac106840f2f1416cf91a21bbb7e03aad14593103e0bfe27fbd4ee2915d64b3984f8010000004a20800000020000800f8c7fbebb1da568bbdb403137b19e26957a141326c869056c90201d63fcdb935d171dfb358e3760ea4803022122004000000a543480431e4055c85aabe973971a14b6f280d8f48048b5898937908988698c22e63c39ece9d4544545a53b9360553a230080800021000401c14088281d04b5c1a9fd8129bd0023dc206efd1648d912deb03f5816b3d5b855e27ab727b0458e0c6510),(324,[],89,0x5e9a51cd7a866d7955f791466c0904a10345025130125000a969a964044ed46514765a4f4d9a64d3a405884327c0853246cb6259448c1494c90420884000408048961d0b01452997e6d6909a1002c18a1410257bec15640010e11602c32ca841940228b00d200206692b540130ea83df8b8c6c167e18e4c8d788a3883909023a002794b7b87279c1bd92734b6a711a1b3088ce0db94004a6c2c023e1a6ff9c56581d89b7d5889301ef5e982cde91cb27e8b1c351a5c024570ae145c21088048002004100004083882b611a4872986fa81a0601cc86194c3c6e125166d21d44476780afa1881e512908e25683a580c038a100008c8404b6203f0c2101402a2835084404910b90520af5c41b704e2b3d54d2b57d6cdebb00804ca9a0a0114cc121453a2fd8a30ba057088d45495244c158773438690f65e3184e134ac8a8af042f120d3),(322,[],84,0xa2a4fa9e9a5f0b44d7b26aacc00726002215c2640a0400d1889ee0048191975e39579c11ee9acbe538438bbc81f9a2ae3e641a3d2408040b068c1000801000854407068112a3b76eb3e8f33bc0b831425270aacbc02465990a1348b4c52240a910046c108b10a02582e62d6ca98830ee1d78e83a94cb8e108a04479c39400c9a41186e23bdbe2b08aa6671e5a1445d3c5dc538527638b0de08c204fa0525e57109d9ac6fa058adbb5c9a17369ccad80578c3a010021244000000408000b8cd5e53321cc2d384390ceae88913a5cc14b40d22ac8bda439e392e02815ef043188080421201213011e9800483705c8fe12c5843a40469263884404009c20c2113e02f91f3961e044e100001c044e65a8000c41e4a5ea1eb019241c1f32c0a5e3109030c4f11447d28d6e708e79798598e9a0),(262,[],82,0x2419484940086b5cc0373316495c255702a31800f13228a864083e1500e002998330fbfac99b1dd9017f4ffb558e73f06ff2080560200048004480001108a165172ca8c04247999101b923ba3d82a3da9aeb0d44726542460dafc795e8068306840a6490020201158025b11b5b4218c0f300912206906b0ab18958418d65a46c535e165ee22058a2c01240045e0c697b5d3c7658d05335091a61f0efda99d5dec338469fb4b5ff5445fe582e99c3e0a8600001300a240100151401e815307d200c0f4825705569402054a0206a3d1452ed3b08d1247bef241414508020820000406262686893669e765bc32588880ae4950014251a1161cd31ffcbd1dd3c697d002084ab58222a4396848702cc950143002e185644b4a14206f4cada11d5b18db96d26168d5dd0afa6c),(259,[],71,0x77d3206b70b4d72c772e900ab77882601655a2dbc20000590181009b644ac5b52b0e0c0e3e5d43a7db4d67a3c00500034236801a0144813e6130024088e862a33ca2972506024a210100810a0084073409ccb6546bccf1b08565591650b9b064ce686a0530bbb0c162404202d65ac880b8bd773c58ca581926b4b44dbfad6cb4cde8d4c81974893bf46507bd2f5b03dabfb8df06feaeea020040280000000a0132283d294bfaae034b1762a541afd0ebd3a58e31de1dc377be8eb22801034020020c80190fc469190aa0422ea74b5802e95712c1bea2c35be02081aa83300800322050148280302ce112b10400ba3299d5761160b52735a4f428aac4ece2895fec7),(208,[],42,0x1bb73b15b06403abb0598ecc0013691c6d9f0fe8369a95381e091a04009001016edc5b3a82190c105c41e90781600c05b41ea4f8eb46d535b4cc3180a3a7aa31f1a5daa326a2700dc4520a4214024f038cb123b5aeeb853edf500400001000c2bc8b532ad7091fba4c8ccc8c8323710d100408033883e4c136cb2451303f11bf4531a4844080248116661190490a49b20b81440f1b6a0239e),(200,[0xcba9875643210],35,0x19c9bc6a00498052018646318b6e165c52574b11932d00804808004cc0bab721c499190c011900084040533f756f9a7931e64d41069452ef7109110ad9a52b3919942f058a635692728cc000000001ca68cd1b4a8a24d70105b22fb84020002492fb699160c67f99450ae86a054428090412029ed7208d95350cad66e86a14),(196,[0xcba9875643210],32,0x92dd79331a0e4614a0e0280b60cc93ece61fe1372654001849a9bce3d9203b835a94990b24636040b8d7591b485d25c34a5a927b8024399404a08224a2b9d17a5025aa5e000c0480e9321b2037e2624fd0f14a2700800016d54c5ea9ed58962970c4154e8d29150060d2283cb00217c03b7b2827),(194,[0xcba9875643210],26,0x2ff10955808816061d28e17f7bd745ebd3d830c201638c00185120000045cea36710549710c83c1523eb5262151ebd324139c69d1cb44ec185c051920b8104214058087e30000013293cc125f040d4b0c1b0020617846a0a22fca25133b4e)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : ∀ P ∈ p7.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p7 (by decide +kernel)

def p8 : List Part := kids [4480,4192,2320,1288,532] [(152,[],18,0xd78202860e0cadd8214632501368810016c4860e50797dbd8c0307c54913cc6eb33122ee5d90053282927ca407ab200c42a844272118fd906227a20255d336572),(146,[],15,0x334143b9580b7bec4c30125cc002129c0002329e5b18531e08c10a254dbec80f0000bc14b73318d1c02c3b386171460382284bc1ac684),(140,[],8,0x46128cfc343041c85aa16100acd6b969f101cc3af6065928ba50ac3d82),(138,[],10,0x2f0a284581cc0d00982c6e040eee4cd6a0269457c850416a6a14b06126f103000195b3617),(134,[],5,0x3515ddc0844c640bef0fe09b542230208a40),(131,[],4,0xc08c73c0303c3f1ee048334cc08f8),o 88,o 82,o 76,o 74,o 70,o 67,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1288,518] [(324,[],89,0x16b02c08b8777ea6591c68b28e4b64864a709a08a0404ca8984034d8068263a58301995e77084e85871566f78b1ba8054db8a08cce9e03cd82022880c08130458400002298200c0f1f44452d17ebdc76345e459a806e8606b5200a24a5a280863019b1480fc20004283a0cc6b0065307fecb83c8f024cc645036aa43b208c0a3da5496228066001e3bf37dd098840b054660239b82000b2b108850b0241137e128a6b64b0719727834bc687264e40c5b6470b8ccac3c34d298c2e99a37c80008000120000020100042c41887b5211bd6ad10089de75c865232b007763bff20c064629588614de9dd5b42300b9800c00c8246000c11472a00b61681b2588118e500ed00b88bc00e4a34342b9e7df56154fd3a789f190259418089b441a820a000201246172b200928ac85304090a7dbfb02631012ba4fc89186d1a8db6b63cde2af0a03),(321,[],79,0x691faac61a7fe794454e11c007324402180314404416f18b30914af8d33c37cdaf481372db8688458f66be563fda4b85523000010104004b02040557277da4e26841b805a15a7182294d52c3238f60bc100860a202a2b2040203d4891a2b783a9b64aa906e24f7c8de4ecf9984ea1d89c01fa44603c1b4aac40c4c00204190b74696f48afba7bcf370685e7a508198cd96643ad1243e0e064d49ae8fe9c37180ee07e4a9b7959f0000108c0020010040002102de60e08a708b0cb08a043143bc5e7952009b1a4e7106601fa011d8d2f098400d0011c0088108a08b4400fe147b2e15eead12fac346288f80985c3752a85438e86ebedcf77308a0003205300409a2116eb58b9b449546089a338ad8116d43974a4c335230993401ca2287839),(261,[],77,0x1353947b4c986e6d304a000840a4bf0045c40a1c699d2890065d9095082918b8cbf1a1e40b7167f9256898eb2d0ddefad464704400000215441044d8398d988823144b0ce6432229b27732ac7b00886b120702800129a2f308a34e83abf306a0e4db364719b5112948e058a900d948ea1325b5e33784b9aeec9a7410550b0520d3044d3a34fc146c2e1b14a22f49b12a814aca7271605e73ec21af16cf32e8332d8debf50004009081000308010289d61830b431400b05bdb2b9815f8c1d1100ab7513f0562dbac98dcc1090305d004826800444011a04002890c3b214d01270e08364e04d8ae05988abb836fa64b28f242c8104081025889910028a80da263490a0036f1ca407d85bf4b3ab57e5bed926a116b28c8d1d2),(208,[],38,0x3da22941f32f89a4ac1941c0444482f747476129daa9abbe08067004a2d0020c28500d880290a56546a1922840c51896f7633c04460d7944532384ab4f87e02171a226119b53fe7d77644acd45845770a10000000010f596c106387f6f30aaa755993f72400012140464b8b2a4e8c7b6c02b346df2df569a40080b48022ec242ce4f5de8cb8625e5187c),(196,[0xcba9875643210],35,0x5053ac18c01ac0125c24a7d5146db11a886ed4a98ad92c006100505c2297530c8e4a20c0401a0422f49cb7613574490b9db1a6953fc4162f5e81107a293b6c7c5291a4706645bfb3464c9010000101810aed12df968b6345113ddd520204240e0e1d694831c00629875678b1b7000c0069482a64e0d6b778a69b527968e6dd),(193,[0xcba9875643210],21,0x1ec0dc280e2a2d08348925110440020633a4027a22640848cbb8b38707e76682858d81d018709df1e48dacee881800003064f072f641b3bc2825163c1021c02f7e090002a156c07279877aa3c),(152,[],11,0x72245964582aa9810add09ac284a951c71364e36650911a001a0a522de0417546f670c982cfbb9a8),(148,[],16,0xe449f1580086e32b5f5e0000baaa796f0f04b0c884b6e934c4972860c08ccf8ff9aa002061c655d7b7130020728c1f0951844a01207cf43505d6),(145,[0xcab9876534210],6,0x2233367611b49188f3142bdecf00a6b36050e6540203),(133,[],6,0x3a1c8f1e48806004700aa40af803bb2c42f1868170fc),o 88,o 84,o 81,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1288,324] [(208,[],46,0x162edfcf7a6053806130493a20ce0a0ec8cd8d0e949c2262425b42219020e80110303c280d1b852074d110c204a490001110a0edb7561b98640af4ca35a888a62999e4f63c33e0e50e067300364300f61fbe3256ae10badd001642fb6bff100f5298080c0002000d54c7e9f6e04b172c6a9d39a858a45054220000009020302792858d0d4530d160893c2fbb8e5bf83c882a098008088d10d9abcc6ccfd1187b1e5db4cf9b98d),(194,[],43,0x35d5950f6af508d40e020054c15034bc44d0d23a7849e1ce1271304c810c850aa64950471480496881a2841c58ca61c20444c21284982554203f950d1808f3903d564a04c0e14200d050a8808143afa58704173f06820abf4f72d10d824000043e4632ae954841221691ce08168fcd5cc100e00478041f807020e3502c6a620ec0a5e6f4d0ff0003310a009be6880090c68c9c49cfb47ce85180e23),(176,[],24,0xe9fa981b07d06458052fe272106701282080450b7b81105a7052010d0554f5463f4585c2105e224148791228d81f18e40b0d148044101222ce4e8869051987148089897f52692042b4660aa008100e81611423a178a566),(164,[],18,0x3f66a64182688bd097ed7b8c043cbc50152c0015164a8a7fad080f185b0204081fb8e44b3c169000120b03d034ca8f10a80b540925006779a089791481dff1951a1),(162,[],24,0x3e8a3d358a444850285c037aba4f18a9120502a80a46811201558a70aa44c0c167e1b0cc0512030c0933d6a109baaf0f4c2569040000735f36a334e5004d267000a08f3c4c8f101e8d89912049b4c0244b051d8c85f410),(152,[],13,0x59512520d37bacd340d47001c881c8c11313c2c5788e64ce6e43739008f980b4c48c347a0c32e172c0520d0d388730),(148,[],15,0x681650234a30ea3814f0064c03134090689903df761f3a4d0042ce5c59847d080c206683477584900838898b9a7d98c34418022220a92),(146,[0xcab9876534210],12,0xb65074a8b98485e1044990d21046a8620c2cfc111036210b1c52048601a89f0a0056a543b318284970d0b64),(134,[],6,0x151220ad181c49c83432840a7581531e40f8df402625),(131,[],5,0x12a8a7012180af5e646327033f54044d011bc),(88,[],2,0x3900c66c08142c4),(82,[],1,0xa4b0184),o 67,o 56,o 52,o 50,o 38,o 35,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1288,262] [(208,[],33,0x1434147eb67098c10c81128c0a323907818f82450e000121a249cf602ced41a09766a40081cc04c692017933e99b6b654961d0cd1d021301c469038ad0a806051801a73c0403400000206028f5404a0c4ea2e29b9ddb131a20010010213b4219751997352e778c3618140440e1f12914add605492c65311a),(196,[0xcba9875643210],31,0x795e5283041e910bb540d5836ea61a5efa023a740000201777ca32c0d972113328df8f81ae40016c93ef028d0405330f03d0a0abee4c9706fe011c00990adfc3106e0200100309dc5803f66c0e27225349440a310073c381de2c8601b816cb55d680549a3648008b92673d4d312d5c280),(193,[0xcba9875643210],18,0x26b668006164a777be6023da4021627159456290a5510358c48ca87203451207a64c99cd0b78c006415c21c10984a0240516481a8c8493d1482008b3c0dcf1d1dec),(152,[],12,0x1e739a001f77fa20c0a23b13032f047419276d6990210a5d0de0087054b533082029418476b04012d93dbb8),(148,[],14,0x4188045f42372b37d54962d0a30080b8f01e8b318663f2533c8c5fc24d018010b445e11ea1003963888f45e4002dbb0f6be54),(145,[0xcab9876534210],4,0x25472d90256718ee07214a2e4329)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : ∀ P ∈ p8.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p8 (by decide +kernel)

def p9 : List Part := kids [4480,4192,2320,1288,262] [(133,[],4,0x58182d481850489c04471a8b48ac),o 88,o 84,o 81,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1288,208] [(168,[],13,0x11232108e226b252e80d13855018590817cca1a008c9068f3d7e6bad0052942c00e15224225c6459d021060565ae80b),(164,[],13,0x421efa0802ffcfd70004e5d0da4045f5e9ddc23dbb99339e2f6a4fa006324fca66a24b0027a91521d70b0387cbf180),(140,[],10,0x1ed8b900338d20a805054b102b34322d2481174414801089c04a332630cd1c3810f934367),(134,[],5,0x9a82f2112ad06025848561068c0301804b96),(76,[],2,0x326364378266129),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1288,196] [(162,[],14,0x2fd954f68c2a3d03bc0802c9643e468461adae9a32dea859c70e74e8f1d710121500eef0bbc410a38312b10d001573aa4855be),(152,[],10,0x2864884c3b960604480a8026659bc1d8c9e898153320804b2365b0026cb7764082956271e),(146,[],12,0x5641f380c8b80c942024bad55b024a8f7f0c7c1845ce6cdb2bb01478200826b10543ae4aac8044ab3e009e5),(131,[],6,0x2d0585c203d0a03aa03395afe0035c468112cd390721),(88,[],2,0x6f6240361d2466),(82,[],2,0x316a4a4a321598),o 67,o 56,o 52,o 50,o 38,o 35,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1288,152] [(134,[],5,0xf1a0e51401541455090584544607cec44945),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2320,1288,148] [(138,[],6,0x33625d6021efc0013146d31d8204020007fd1420523),(131,[],4,0x9500e872524b468422181a55624ad),o 88,o 82,o 76,o 74,o 70,o 67,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1288,134] [o 88,o 84,o 81,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1288,88] [o 70,o 52,o 38,o 22,o 7] ++ (
  kids [4480,4192,2320,1288,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1288,70] [o 37,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1288,28] [o 19,o 7] ++ (
  kids [4480,4192,2320,1288,22] [o 13] ++ (
  kids [4480,4192,2320,1168,592] [(328,[],91,0x24746a8166ac8553fc610af050002d286a86484ddd0887211d421080a316c00400843a918baf8d9c2bf799dfb27a1d16fc9ab0bd1ff3f20c2e120002c12024817e274c1819217a24d9f262c0230230b093b884885c202800020a8034826f5fa506b004709006780f1210091421f210a00f0124aed7e52aba6b38ce83ac3f3a050a0458253010080858662e7a5a2c02a741cdf573f334b81146456202891f0b045d67dd538916f09cd45e11193608f8311db9e8f674450746e59a17aefa1712409a40020140000010020d0008017fa0c1907e213122069cb62f869abd8248a30189a7da1e0e92009acca1a2e8501201140048901602154ca442a2f830a64d291c9152435208a1826690a0857202c16040503015bdc3375a4837d3f0f170192c022a20089011318101e482033a2086c4a400c6965a851c7cc004c874d492f1a086491a64558c45036692d0),(296,[0xcab9786543210],41,0x195f0c7f8ef88142009818931ac192935a67c45948ae91ee03a481840020400739e50a891a80d350639319799381902002020436263e3e366ac09a8178b695ba9170a506d1b4261f1c4284fc29502f22401146c798644561000043000f24ca4c28291921083cb04f7973825650d20484a0028691a187c10a70ded6a0c4f3c9d6548102902110a244b42f57914b46a2012b96299190),(268,[0xcab9786543210],20,0xee226301a046a5e723ad4dc1200004a621a503b28508058d1f38fd171310836ce744e38769bce80d00fef0204075b2940f82b5c1e818012003e1c0cea203e0a2c641820f653004aba),(76,[],2,0x2104a7d063b2990),o 56,o 44,o 28,o 14] ++ (
  kids [4480,4192,2320,1168,584] [(324,[],88,0xd20fd50ae1d151230cb82b7a05884082273e205abb3e0512050c284040498540407552b8cdbbe986c576f432cf5ac5b665248a521c78b404640854080240425c84d08102e72b61b19f0420530cdb1a53a2c7300cb1823a092b8220c948798001024191c0051824200045a84d98608b0fe76bdee981fb8d7dab0e985018e3a3bc83051a8a40007cc2ec4c101540074e5d66249c143c2fba3b99a4a19f07d8130a8bfa373851110aaaae89aa4ef12bb6ebe3798ccdd1d993385b956190002004008008000040004cee9508cf5d6418c136eb257cc658f36910d484037b2036124a6f37549c0036631004600924409e10100010afba9424822d61a14b352e48c2954611a46029a5304411644182a9f39d285011b708d02c3107bc0042d89c503622c18cc8035b35246281f23d54b1060aa14787434b1789a900d135f03c5c389e),(296,[0xcab9786543210],49,0x7fd93b8ba5e42d940053a46441113cd22dc54e2152185e1acbddb98765584f1250402c009064505ec03bb42a600c7012480858c008404c69831b520e11f1a2ce74017205ed929d697ee9496ad8b60a92971bda858a4444a53f6c3d963b727cef235c5d8618e257150000900d0020132711885caadfdc43340f33839ae54c554b4302841404422456118550902e3900101e4b254a6c3896dcc91d662900205060082a01e80005c34f5c58ee1d5e1207c0953),(292,[0xcab9786543210],48,0xb708fd14157322098466e0a01c0211901349606d9dac0dc01fbadefb362d460200261208291d9b5905e199d850d800902154081346c59ca0d548991aba5af46753dfd4010e6439342edf64b91ee361fa7140e314e4d8f31b8988ec60e3f1928b18146b7b0d97002330000000a1580b386143328c8b071bd9bbc482f79d7e2c0101000c024376522e10a012aeb425a16cbeddf75922dd4024062040772b4bc99f2980f8c45041389f33185a8e22a0),(268,[0xcab9786543210],26,0x261ef7f70a0288116350c1c8b207c2e8488380c19001440200408050480940ace2e1667b0e2ea1b05d4ca75c2922aa691d37fc58bb9dff708041090a808583e0c57090f140021081ae20406cc0b55f209984044102946a2298284744c609e),(262,[0xcab9786543210],12,0x4bd604109ef4e87019a40ee2b500a51b82401325a07fa0fa0ee4003a433f8c384060e12af50584231aeb225),(84,[],2,0x2632a5b77191f84),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1168,536] [(328,[],79,0x7fd051e1571a22b42e7402080a5e4464140a9f04380fa1006402922ac096889cc0a21353486139d171be05f2560cb3f4fce35c200501100c002800b0461ba0e90fe1d92c96b20e48220105071056f91e992c92272c0a280880828c26d10087430f08d4083ec48654b0faa179bc482c4d804a842ee2bd0ec716edc664cc861209cee28e05db0481343287c049ae0b8da57413b7c641b13d97bffded4891d1574b77262616569e2aa8089008a002080518800002cc6a0b73a1c1ce8bc855368d20018c8b9dc4a819311297e3a85331c00121423c400040110c0140805a8715a6558c8139136824085c02390143c06a1c51d1e85876ce471790030906caa0000414048aa128006a8c0802421260106f93d92a36b4c7d14789a1502994664b015),(324,[0xcab9786543210,0xcba9875643210,0xcab9785643210],60,0x29d5df4ef55f54f1b1a9a480b4b895c4a12024d03020ae151b513d9eab045ff4525f53571460010000002542402fe3b91299ab4a1468f2b1911aa48c904a115034000864685080acba726854a8f94c1ce0d320406222b0479d962bf2949960cad032a0dbe361e332c990990848f12681200e44865274264103c76909078345000400880c0001c0e819b5731251e382f16d41738f8c33bf90f43b2bc2826082c000008442080412d528b001d0024911a62d0a0142314575f954026c590302008f0240336ac91292081b7843c580fa40e6a77ec349fb8215c7300)])))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : ∀ P ∈ p9.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p9 (by decide +kernel)

def p10 : List Part := kids [4480,4192,2320,1168,536] [(268,[0xcab9786543210],24,0x618c9b660c5408f3a16d96b9cd49a6404d240e90183290935108002e717b09815dd8ef36a24ad875b1230557818e0cc61d3440000000edf6b3fb0509f8342d2a020095b08144a9f996483ec040051505829581254e12da),(262,[0xcab9786543210],12,0xe22185669246e344520a820020107901e5d82a3e75855e8594008f80873a74102298c64b3c00a2b1671adc),o 84,o 76,o 70,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1168,524] [(515,[],96,0x8e3319244c0093c2a347d2e31486687c106249010a00244581400501a30d9628717f5b084b434bdf044431a9a18519296b2f1db5b83f9e2aa75b42d3024020046011001a4090a00051be0e210b08a5a53127153f3c0fc40a028ac0459b2700bd031a70405402ce3161087118884408160a35204896d28a03e787cbc8c48111f729309d3e3507f495112f1801b8a05312a8fc4062ce58ea7e40379cef4518b6468c94c43e271e26285fd1bbbaefd0c46edcd2c14ecdca52697f495f95164dc432eee5754c8087172cbb746053100c00180460800540402204e7b02b60fb830f1005b3017b20b2c964a9136590319599f28423b5c509082650baad1523e04920208a401200a1082280142041183599edc104340c3f1384580e751ac16d0605d47f3bd4a2b49ad3ae917cdbe17c40a301050d011601811380669d506c0a120ec98606681098d25cc8bcd66c69a9744cc1c035cd336b9bbc89b0afe1681e),(328,[],76,0x95f5201c7dd17793c50da0539008e37038568e051a465a10088822011c27c2cb09243cb1e7a219afd5f89928b200f67a0810018f6b120900984608ba61084a990c4004d52a5830108c66d867b3419ca0514b1e3580104a0200fae304142128e1faa528805707fe10c1b41e43514ce40ce7d0507127905f9ca4d8c4949b0488621015421228b14c43a74741c202d35df267786cc566cbeeb5dc2b8a06ce381225a1d6800212100c02901084944a1840b91d86fe35b074e4606210c041c331832b44165516c0a8b7920a00040009188400c20056aa998420560bc10de0cfb092d68142200126e77a3b90ca51cb50144a40320a9240100026894b985e5000e0a2f4976891d56e3ea608e9701215889e4209298b618),(322,[0xcab9786543210,0xcba9875643210,0xcab9785643210],43,0x4cd8309b82420020191010bf12c80c64765ef04c810d8c0f98c1a910504000080cf4f0a472922e98f93156a0384e605488785011152d5ef6e2e71bc68805f528e93aad801d7481e6420254662b8928d38fc4a1d8a1471d26d25c4b981004010040fd583e5db40d03c4429a5982fd191c5410000021121524aed944b7a3ffba1a0442e044806d980188105002d1ca65d4471585ab78e892ca20b17075),(266,[0xcab9786543210],20,0x92d4c0199140021c758c675468148064b392a97c002416a02459ff5334a894e2c2e8134ed2fe8291509400480be909961584eb6e85800303010876fabdf25000481041c243107131),(259,[0xcab9786543210],5,0x57808a209682c802c36294568345a6c50793),o 88,o 82,o 74,o 67,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1168,328] [(292,[],48,0xa53e2b2f7138288d1315ac180130e0081207e1a6de20c6384175dc2a183b20ae5280282459512d3711d0c441800951c30e8443c20619d100b42da1e4ab6efbf3cf56a5a829368084ed4ee8c8e03f1086c10347e9df7aba0fbfa94312823379a2f5a37b175bf40010800c0001f2cb15b3455e474924704ab84fc90c317cc8800140000c4443a21370c28269068410c2820716e3ff05e5230504064400805829c8182b5de85c70fe200083a97a228c),(262,[],47,0x21e3533f5876229828c42238228228671a0591807b9be6e37fa0dbc9ff59c090122800083a16c10559083525a50d0d060e1c87f2828060c4d000f01950ce3aff3e4a134656e1604d55962c582813d2f283354b0363034ace5b847f2fd0d42e32ae13073980510000000071543d40e73de0106db20490f934999373348000470100362c2071cd6fada4ae2212c43d84b40a1696192510040229c41504260aa9b70083778739068877caa33),(196,[0xcab9786542310],8,0xda807d0c2a0162e0b10881cc341b2e7353006722f7244358f10a95af14),(168,[0xcab9785643120],6,0x34a1375b0074e2325843c2cc2403b9a805e33831241c),(164,[0xcab9785641320],6,0x205a0a832a15681e093a0fe6d9038b5b13a0fc22184d),(140,[],10,0x1b900128d237a834520caa911b0ea61a7c95c39e066001eb7f4a41618529d33c80978f599),(134,[],5,0x122033d04b5025aa44a1b68b9408018f165c9),(84,[],2,0x1c494b34d6007c8),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1168,268] [(259,[0xcab9786543210],16,0x95da4609b114d4e116880010c565fa0222018c2049c90544a32886b860d444c76e09000009e3da1f5c9a2086d711c571b3c780187501276114ce),(138,[0xcab9786543021],5,0x1d03cdf026b20cd26bc72406e1b80cb6173b7),(131,[],4,0x30ac50b5248ca3785090c1ae82db1),o 88,o 82,o 74,o 67,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1168,88] [o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1168,76] [o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1168,28] [o 19,o 11] ++ (
  kids [4480,4192,2320,1160,592] [(328,[],85,0xbd4b0a54ca9d924b7f4e7545419040e522010215b005407218c8106a5703527b0eb975c4e727b4a59a175d99cc8aaf404fcd9a0f850000080c120026a10007523bfa2d950e5ac8047140b2a2e840222476421224382404c043038071001116161241e90222f873ec200ebeaa496ab875d0da605765165477b614a6133e4d89fd41c4001e1a0f4e95d2b08e7122b57073a419185113678ab227c5452277abca5adfeae3c9200325a3abe183b68947df02bd3c500e0a00012200001200400006a959928050386241440ff12007364022a25a6d0bc90326fd0326308ab76a5640058802084060084001004d102ac1a830099d2461f6c0117b048807c4e9be208226bfa048aa8bd22ef73d9508e004030d628180b0410410220140948293aa0c35298c8b0d1351b80e246483d01e92bde5405320937),(324,[],83,0x7e876e94e7b0368bf29c620a41a60d8c40b2960310b4348a164841410d2580bc2c63754cd63592ab5fba063b84aea903de06e85003441004222020900380151569ec2300a20c570cc8a28b12a034525c8321d2f0a2cc4d0aa066d45402112a86145202f10171291d1b724c0eec547a9c404744cc9048d38286d3b4840725ee9840128c70da8822ff8180ee85aed16523e8c3a861b17ad72368e88425459df2d4cc50e18822545fe7d822a8fecf4bcaef80404002102109000440902001a78909c2428453a1e8587a55a748820b8459394a8efe17e32a5c58c7a00001088c6000200481088275ccae13cafb834e48450e32040e04e43ce182c4058d9de0be35f8ebb187b00e40c50414611944a0104827a0445473d00500d0d824c1722038e485c2b174faa249c2ec61014c05e3),(296,[],65,0x4de4132040a007324a5035336ed2b9084211c5020002a011392e626e1253de5244c9a71a7676cc4794000d00b50c000024d0502ea4093d41e830580442b08de6441ecb51b9650232b1d0021621491e24867af2ea866d9201886a86140ebc587882a1c3749b8066e827fb103c624f8828b8567e203d8a44d41f7dcccb363fc5ec44992e1458ff65d99b1e40400320002080005cd4d62d856286596d299635ca008e540784d4004941aea4d809c0002a40000409a812d528894d5829098b4fd1443d86bd3e8080ec0c2ab3be18012e550768420a005f08d004488658698fca7accfd098901898a119d11f614c),(292,[],64,0x704d9aba2bb4db2b86a415bbab0bc152080920040084308dc0ccbe7c083deb16a9ab0ca50a180f66000d405210054400b5f2b5a5e3f021f8da0202a56920881149e28632c83a10c33011190827c4cc18cabe6d47ec33bde562adea4c2698a424003501c2917e9d903d90e49aabe4184afe432885079938ed302bcf658e9da9eea3eace62030ecf610000218001400010c3cf8e2c582c34ac2b648c2c7e0a334f57714829d288afc0030815c000240610f894a0163800c0078001e216488b480d79377d841d48fba7140c1212010202824b82c4e9b8000901c1f8605450011d4a1aa7b32e62b71b59),(268,[],55,0x6707da439836b44130022c70529a5819810114028bf37563fbe3e515f91c2bab7134d24410281013091a35820c1a802422693a190ab25b730822ac0e240010c8b084e29280d81834626fab310421e0a580500b39baa61c86698849d2122b0c8545c1ba5a4ed82a1c72ff5a0195a8e2ae2556a467f10016da4040000066d00b0b3d72b71304106a431bb95b000149ce7711605000d681008820018a0229a0b25687eca0b931a8fa66eeb6a7b20c0206008c6a2c212a23d2c029a0a0c0be979a2448ae634cf2c6bc8),(262,[],48,0xb16428f935212c0108064066036ed0881d1163b0ca200185892162aeed08c040884004103d164225e107251352bdab0840c888202e328717219d1105516001a260dcc129b1eeb89aef30428c6f660cca4312d3817c5ea72b04397edfd3a56d04044527ed8f80050300080006b8806ae4e35c8858a800c03c1ad40d91b694a020000001815bcc74d396394212f9e808343cfbb7ef2ab30980d000121c646200c08cc493a55ee76686d21523d7215),(196,[],28,0x1fa0180f1c80db0625a0f9bc79db37ff8f02106193deb886fc0e980881d8824660569f06a91e00118177dd63a0f98fa0ef0522d14dc832d54ac5131400000eb154e749989520182ecf00950114a687eaf8605245e043580400698c01f1060047e31592f907),(176,[],11,0x5afd2810142f85091ec3d084f2204fb9c9149ce4ed67edc00115381d3f009a29dd85301090850354),(164,[],15,0x4068104adc42f0e8fc80207ca7085414419724f779c6d36a1848521e1b6cb7ae0a0100c317eeaa8d40411c42c259ea033941894984825),(148,[],9,0x5503b8399b5003f2943d0042c44784422968dd006821da05041a8a0988184dd5b),(134,[],6,0xa07ab6401da006245d2905d8501dd380b437ba14f93)])))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : ∀ P ∈ p10.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p10 (by decide +kernel)

def p11 : List Part := kids [4480,4192,2320,1160,592] [(76,[],2,0x19524f1221b932e),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1160,580] [(328,[],88,0xaf8adfd8dbe5fb89718d940b003a57250c2140a006623427c4089a0202254279012c344729a027c9040aa5d7727de6cdf6a425f76246563814d80026040985408a2181092798c982f622876052c620267e4878200a16404201109fa821102a83282012ee0a40140e24511cc1c9a5984aa58b828de66b2852368de5ebde084066217b52011840163253ce0bc0602d0a331ea5a00d94555d97218605a285670c31d6bd647708675dfc717b574d7f74a8b5cf55a2e4f9417c6eb7930b2000045080010208512200dc70400676aa9c128a951958ebeb2c567ca803a4c5f39c7fbb084f466155a21ddf00c400084090841092109039329ef3bc25636561a82ed42b9be007417b0f280940409929616299029c24d700031f1005f89049408011043c206d60020486940c0af1f0d4180b762025032c939bf308c996017e347874a48a),(322,[0xcab9786534210],84,0xafbbe8009d926c5385b6bc9a0cf899c022405a40f23054204000a418a20ac00ad42eef64f937370fcbc33740881ff77b74d6b92150840c8400448000508826772c26855b31c67a23689110130b3e21178d0a6090298056015c134dc311b4b063ba010828012248a4a41afe96dbf5da01feb280caf33a70ea12d08ad0490c601447088aa229508a8e3d30de0a508c48488ef6524d5749646e394838018804e19eaf2dd42b511830fc9c895ee3f5da29d1d6acc0407030820620c000500269c8b073c80420deb80b1b17018460c1021246ac94f208d0910695e1be207284000a809062090210000919ad0424b09a27d60ac74b07c517079d4229260144f1b6ce29af41c01ba6a6a112008208402090c10011660946192900a0000cbe2e9a524262303cbbe85f7410cddb1713dd4693fbe00),(296,[0xcab9786534210],54,0x68517571b5db773441001db00c030e0ad5891881883ec04c369db8b587f12e9fc18024400c0906119d22c3c99a6529a8097a20438cc0399b006290805219920014bdf2952fbe75fb2935985650a836a961565211e40318e2f039c55361d09892c1e5d746d8431981a074194ca8a47981c37090000008020015310861416094aa06ff9440ddf00a1b4325e80a189c0141095300c003922a52b3d0152cc8680a82017212da0d746d18a41421001000006c2e0896a48250b60f4f62418e18bd8010d33a30f),(292,[0xcab9786534210],40,0x238ec0cdff49e9855001820232a3764b7d4f85580a41cd4fc300822108411f3102d3ae90651a11b85c2480009aa391603261418648efcee600e0421016aae39a1bb0370d75028713792033f9609cf03a89d4ace0850a00100010b4cb09858d155f00e768e41868f820252004c820da88c023018a903116dd32f960b732b080e280210f00150840c1b010a080016bc83c4a),(290,[0xcab9786534210],44,0x578e8c0ba379e214082e0e019a1310080554237591203ebd812cfcd01030e0c0633ea49120014f2ec50301048424e00d484709a10a214acca0d02e3ad009a4b6e69cf0ec8cd3963eb3041850f5eac2630135ce6437704b94db1260a7da802480009200e4833a0452628a473261b28017c28689a2040210044091308a63200d83394e9b171d26e607062a103340000902e883d362040af02d0a007e38b32a5b4),(268,[0xcab9786534210],29,0xd6bcbbe20e41c0cc85e03b95392f15ba18d280c00000d0bed1148072c0f1b02808503c891c2f39540a7250cf481c7961d418282958c2cae661d2ebde3ef00110001644123c7131aab3019ded083800042e08cfc160f3de6e735af08104000262129e56b9edcdca8273),(266,[0xcab9786534210],25,0xa40a344c320508e0e5566064bf3ac1080146829d48b4430646b0924006824139fd167fadf400548ce2c0199d82b53d44961b8a591d0010006af102615ba0905134f0010027b370cf5e2d253f56d4081a02f122cc11bdf4d5c4163),(262,[0xcab9786534210],17,0x897b38e8600352a134ce3048001198c99a740a44908082205a2d83839320c9048b86e0ab5880433cc01ca0ae9480809482835c42d080a2b82088a18fe91),(259,[0xcab9786534210],6,0xb423f83024590a2b117826f90b9d7c050b2942e901),(88,[],2,0x3c824b8b3423737),(82,[],2,0x2491198c346833),o 67,o 56,o 52,o 50,o 38,o 35,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1160,536] [(518,[],98,0x1531688559758fcdffacd805d20dc20921c7b0303442521470380b69a40c102012ea0210a09529c053118975c18f0beab6743520d2e7e2cfe77f0c4a15ee04030080a2005022260000883e7701ca8411884032533888073806a340134015880666e54c2001213402ca5100d8090338409132a2cc4d401b08ec03226eb44a214fb8b494e8d54b6c960887048d8d1a0062a9c236792023108f18515e6790e8a3e40123819a0004789bd0e5df0551d6465d1317be226f7195eb2bfd97b0d82ba6b23973adaec78c01e900a22c290392b07bf5801510000a000400000088029ee2ab9e592c045e22dd8dc4a3600e38c65dfb99b31b2245a13388ae781296849f01099d81220c38021004300600002814b510707d78be41140279f198241d2464d22aac671b3315560b649d77e531f2c89268805e0d011093c0c8240a416108220032a112018dd27805838521280a3e25befbeecaa321a36de0e582e4b0e9d24c020083bcb06),(328,[],83,0x60a0ac8406bbf5399eb84eb66191a02040850ca1820113c98223d06c0a02ca815a4e53861b5f80ea85b583b3ecf4a322bef6181089590c1434102a0682208e00cc2021303a1327a925401800a22d1510019561920011f1704100c94b1ea42d9581018757e4c68428ae9793598d67a2b0611a9ebac02ec81a31121415882a4ab0f5e9745dccb24475b233a09b007e136b1499808de5616643868ed88aeed8b8dc5fecc510cda3acde19580faf95e20fed54008080040000048009025e0bcb583b9965234a168c0438d5cb41e1a4975bb461bda3f81ce6e01b0312820081402408804115480e330595f156495040462c93a580e22e1568b0a0c9db4720136ab4097d82c5a8d8c4004020810215481044652ce1a2cc06210054907f46ef240d8e0698ae258006e6c2c112430df299),(324,[0xcba9875643210,0xcab9786534210,0xcab9785634210],61,0x14d2985b36bbd8ac2347489e8809f0cc41003801a18061382e9e5a604d4c6165a2776e5a193fc4088400624209015eba9d1489c4a0048192052407501700299038610dce5026826a24d111844ac46d86959eafca002383399002093a0fb76c239a972b089754b1184545009cb2e5ca036223c7aaed770e779cd7bc54b53ce05ee8f600180000000002279b05e9b313ae6cbaa07a75d106a07272c2fbbf0eadb9a43d090201800310c010a2a8b16cc640309d8e548045015d50f4cb486cab0a20005217b208388e5ee86100210a122924f7044c1b2c50054816d90f08129),(268,[0xcab9786534210],27,0x5947cec918000a5055e6027794f88ec4b20b00361087190d82660742650881910640b01939c04a4112eee1985685dd5e88ed5e9afb6cd95226040000013de7bb6dc3324586b247302005c1829903144ec02b6350b0108000c9a0944f375a0fa6bc4e),(262,[0xcab9786534210],13,0x12b314ae50b17ff08180001e0841284010d12de606f806309b37593040245c83f24d9100f41a27cc8d42006eb1d17b2),o 84,o 70,o 22,o 7] ++ (
  kids [4480,4192,2320,1160,532] [(522,[],104,0x4b2d5423fb4a0160b5499e1d1c520422b8912460044481401000819b04426c998e30a8160860df24ed8b6271249234216c664cc5c8701a2d7fa642f69d24a1f28149ac00000c02034040c41456000052b8a6a28c9c9f9a09ab29710250d88cc2f810252c2b6928a890c5a4082112101c064100a0a7672009938aa1ea83f9b8c9185080b1ad32025840d94694b6d33a010c4cc9d2390c88c022b94f9919c222f42bdae07d10a90d90c478e87325802405c6e81ef4ad7fad0d9415563650f15c784a2714dc7944894e6e5e8544d9a976bcc63474a4866cb521fe9e69f1be200040813100000420020001000d2eb1484030c09b1e20a6988b8765136482bfd1590b842124f700ae951cca0e1333019d34245c9002001420015085081006020a095c974aceba8100c56ef8a8f02d9428038dc02b527481b1c5c4631cf6bc657ad6b4bcc467207f40a006001c800c6a31608098403d46a1d0415a63848c1a4664a631c3413cb6a1130ce429051c86850f90fa811249b399909542c8),(515,[],99,0x2df94afa2e684b2198d5cd83c29135ad1d6c19390042cb01052490084c4054c09df5240e9f3ff47a8d85018b649b5f43fc477f1c4eb6bfa2667baad48dc6900c03001b6100104211010a05fe348598924df84208df58a01e4933a48033593ab02a1ad18f95ac40155cc910414048141a080a167014008577c326e1790abc9ccb38961815b2f4df254145430be144120c7b4194d512476608c39729b2d89f7d5d4d715a475689209068401064ef044668caf5dc5d7bd84ccaca8fd37cf43df7449590d3662ebe9c7602c95388a9eb669dd25421210400401104000120001141da9044f0c5905ee641874c042342a356d7bb4021d151762adc4478f2dcb65db3c46d77901e41000141040e0400027541201113a3d0c62a0d0cc5314108740a4aa0aaae0640779602db1a1724dd3030d49195194b6c16b8c420610cf01d13500925220ea478819241e40481b413403e1485082b3145a7a1a93552fc1fb4ca58b186132bd7f95da62c),(328,[],74,0x35b95f890abbbbf6430a02100266550061d108790188440a09a2098886fd435145f8972ee5a3a074e360688805eb60081280060001520045159914924cbda912a2462205408bc6c896a8a44409886c2c03444e266e601944748400ac13d75d8b7faab98147c0599a65f9dc4d024e330417f0768ccdd62ad41a0249605e852c181c34c4986080f113da7d518521d2434a169a4defa220b678f164cd577eb4480000000026000012c8797e8a7776543b73b3219d2c412d0237e4069aef8579d3636f6d24008898018014208480bb9488a81fbaa05cd20061742867fc3080363bdc17ab2f3899a95388b40021802a002801210279c20b514b45e106352c165e76c0b745834b31c819371a9a43bf1),(324,[0xcba9875643210],72,0x330fe2fa8faab763cd6c01c05aacb8d11c8480bc048013040a4251b2d4f50f03b3e0f793ea19061fd35e1cb8ee8170408a0101800409528b801054987bda307a890051343c2b40823082a99ea89174a26dc50d0421130202548064f69d6f9f53ad1527b8197895bf63cd48e100200e5c74e67830654c2c6108400432e684a3409249853b4409994b805c16a75820af53fa901203b69abedf08040000000210288010e9561a3a454ed647ce6bcdcc2979ebc2088be2be79b4a9c3c52f4d000a00005054050c00c5e5b529a0008210d42a64d10029220823c13fd8f59b253b8c9b441020a52723006716a228920290488098c9448511c0c56ec68a57535ca46b1a05bc64487d),(322,[0xcba9875643210],64,0x853700543cffdf93c2a85634006340071013a8c00a849c2846ac6608b566a6078667730d072ec5a60340149160020064b810cb028ce19689f0bc030c1ddc4313080cd4981c041d5c7260204061c14022d479e33824c2bfead48ff0aeb206f5901934c4655f0b13100343354bc1c48621034e11d981716ec7c771dd0179dc3c435052216320304663042008820802001088da147cd09de9690ac9337c079dd8ead9443168c735f8ad4c400b462288408130b030094d0289209338000985042130cbd4ef151e4461196b252600008004140012d1a3b30ce181a69424295349eb04d8834ace27152e08),(268,[],54,0x3d35717bda1913e90e1a80c058ac5303053832140c6ba268013df28c98f8463d57511000003181682b33bdb3399a5b4c30597ce36114187246240700460a00c64c810c2441a7b5e8e17d2776b09aa264ab7c841376438e7589006012781768852782b5005bb01d35b9729870905c6b64692e8000000000805102831104346888d052d67d13ca4ce25d6a8a4160080a40802000008450002d06bc68c10bd300802d44a56482be5f87694042904c880042d20534449010f6908198c526b92bf6839ca4c080),(266,[],56,0x13db92d08faa3bfac2ab044c2828041404f9a35642e062b6e781e9675a21ebb6f98343160a60c0a08098888012175c0107a881990c5511008062799c89a0004004806240586a38a4dd17441f2aa6c849298d181a007610126fa909af9451d392c0a31b27a603aa578a8a17a66ae854af1e5fb4fe002f9e01800000220000b0391a11844675c270f8de1c577242353e3bd09e5c4480000a002082a02ccc30f052709858b590d11c3d4f4ba47ea8176f08040d00420075b6894071b05c8204cac218934cb4deaf4464810a49),(262,[],49,0x488ecba4566ab2a85a8b032b80ab908056282f6cdab1d3a087e1c83b206d821c1010120804201694f622bb30e028da49e78458864051ce00512c101400cd17b729a0b2cef4c0588042a804398e820b6e026a31f0711ba33fe46730a3b2546a597a739b80cd78c28b018000420100450c6a10605622146c6a069000c059a4075b100981c818d315232612121605ac8088b1000037d875ed7ba488002020200011072e8846b45fe7ed16b12f3a6eda2cbb411),(259,[],41,0xf2450b5d5a00b823444a45a2c400dbe02614fcc1cbd7180323742b664010040000dac0a08124000128602800300888a08e64b8a3457dc9db006067c4649e0dcc3fc517af5faae917ec3125394a5ee3042a943842f312300001000045454d2423009ec3b0432d3227113e63009000104019b0d6a605d5d2b54984b822d93057a4c000411008114842778a8fdf018599e19b4ffc31)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : ∀ P ∈ p11.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p11 (by decide +kernel)

def p12 : List Part := kids [4480,4192,2320,1160,532] [(208,[],23,0x7673d4a0c5342a0104a18dbfdb141c828004924185d0b45573515508019d1fd5510108e9f0cc9e0b445483a40e18a315ae000001c38e6720cb8b6f246804120296d80def11407243f18200087348b4014c66c7f),(196,[0xcba9875643210],23,0x3e493d87c814500603acd324a45c242008053947a90f4f5f0e4a010249d6bf7048c8640ff15358d37969ff6e3855e6fcb2000000cd8ed22339a17d59f1209945164832100acc02ea138082c8ba410ed10ba21ca),(194,[0xcba9875643210],15,0x53a160913a8f4eb717d0502f08308920a2161b111494b15e7d891b9313c8d7da0089184809925b00221cb2ed607a761686929000d7f6c),(146,[],11,0x5f81194ce3fe054083a2345350040359848e7731d8771eb5044508c11d24996d0d08501009f40e14),(134,[],6,0x3b6230d001978489c2739b2aa201c39d0a8820dc8852),(131,[],5,0x169312f8a1506f499155c801c634142f28b70),o 88,o 82,o 76,o 74,o 70,o 67,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1160,518] [(328,[],71,0x2ce553f01edf3cce152828d47854080291cd8e08570345ead0c067ee0c1ee02e61dbb7c6219c21856969d4ef26884044800080280840ab75365102d50122010c68c9a5409600966c5c008b3e42904615030026880218da435135dea135d34cb6d4de06893691ea9e02effa8344d037f2c767b18e99184c2045b5c4d434860c3b0a911b0bd1b62ea486ed3a94783548009f465a3729250a202040120000100400359a1742ae2fc3f0485b686e02aac7294b2e68111526c340209560a1008301100004c20aac16f0fcc7aff478d4325d53613c8b0833311de2968e66f2f242284cc0002110180410080255250d468490578b95e421a27c369b3a11d12f8ee36502dab),(324,[0xcba9875643210,0xcab9786534210,0xcab9785634210],65,0x4f1a8833dc6fc33700701e02dc9604351b42302690a490c57d489fea87f0a1e3dff3fbd03beb2fcbe00057101105824100eb8453163514da285f600ac90a09000a28000000300700026a86fde180fc3fcad190eefa377bdeec5accfdba1947f88b617f00127078c30604409bd520a48f4d5b7fd416a18f28e2761c2055f84bdd713a5fced00d1021eafb024001120000410038cae822915c037e502d191b3544ac3f7c32ec1ca3cc815158040005036001a10185aac42645a32d01a020f09c0127023bf175e4cc20aef24500207000500967604f28c67ed0ca440030f5e671cbea76414e6b9442e79c8314e),(321,[0xcba9875643210,0xcab9786534210,0xcab9785634210],37,0xa2f8ecc312302a03a0643c0402287146a406533dd21d324400420105430ca9c18035491fb0486c50a44d949978c80f127c6056806aeb18823430013173272da5d07440851c7359df1949fb8ac940010002440014f1a5160409d70e58682cf1102f082004221b26de48aa3513c4a561bcb2619794012c274dca848484103ab70c342de127150c),(268,[0xcab9786534210],28,0x713bdb802920067469d24462e4002ceaff0162882b89d130289040160088f90df44008ac871d8ac1092f5417256d1251c72b4ee5c31eab1faa476008000001787beee1c5010f480bf800801d0036e4083b0a20fca9302744010401aaeb24028babb791cc35),(265,[0xcab9786534210],16,0xd4aa0dc61031dd090dbe04009375abb820da10202bdec8203ac076b4371c99bae06c00003ad9eac451b1308848024024cb1116e0891406c1300a),(261,[0xcab9786534210],8,0x190461e71140b325007e8c720b750ceda4005f047b22d89df04a308468),o 88,o 84,o 81,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1160,328] [(292,[],51,0x594eabb5738f2e4e4181282f2230160480080a0c7b207a6b5a4dfc2a45b13dc200000c0e0800196502041a3b3a7d974880c9d89a0e92410659100a00944e0094db10db86c424055f30f891430916286f0b871da03998111ae4947ecc450bbcd6687d54923e98c179c5ee7e5ac0008a04090404a586b12000645104010fcb602545183d53644803a000810542068b820b98132e9165292260240c423d458af8b7610135a300810211514a0c65491922c7d207a61590232b5399),(262,[],49,0xacefbe37ed130006d0c18e317e8c138630c4424419ee909695885fcc24906540002400040506e8e147292a88d324cc7405584a2424400353d0c14c539843fd377223e0c9403847342b726e0501a9b05ce041910244b068562c331424c74be6360aaa0f83d1533122080010050080493537012e2d6ce158089a96faf7f10d41ae7493102002899132478bdc0b02990946dd580ae9abe0d6afb108a00490c102232555018b447086fa3a59f7255e89e5420e5),(208,[0xcab9786534210],7,0x33ea28aa7006494603954c61ec980200948fb808849c88a75a6),(196,[0xcab9785634210],23,0xdee782ca89500a493c0435464259110803d1ef93a9dc11180004c65b099f420a23783fb9d894d216519f0c9709dc223632004803e625225809a9b1ad15420814522c820759365af00c0efb664034f30a178843),(176,[0xcab9785634120],7,0x6d222970b0d64c81c8c51c688f286100cb54ec01868a0804b2a),(164,[],14,0x2fda38f9141c245f42485c0008422a80445d7cb0da0d1d78420bc77cb551081314ae4a6cd974020130854c418151f0822c4ec1),(148,[],11,0x6343c78131072249041e4a1424514886d124197ff72f8d9001e1e2df25041615a8ac4000329cb000),(134,[],5,0x442590d2008d43c5130541037d80970692b),(84,[],2,0x2d11a78f800a2d),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1160,324] [(290,[0xcab9786534210,0xcab9785634210],41,0x1916a1f63d004711e09d3a0437021156b386a8795bac414ec610002004000f2243e006f09507fa28e8020a0208a2185a06a8a0efbc4c94d4c25164284ba94be024d3b968a41d6f14fdecaebf9720ef9f11ba5e99aeee070000500011201752f8043fcb2089f915dfe19849c309c80c28442b08f8cb4f018c60a12d6c396ffbf2052143dc00410e4010e2b0cc57e3478a40c6063b3),(266,[0xcab9786534210,0xcab9785634210],41,0x1f099d0002115080129130422d641365b04fafca51eb06268bdb800101003633803961409fcf819f72006411a5ff3f0c97040062526eccfed94012c864599102430574a81dcdf16566f303d0128d564552a145e339b1ea400080010101df13230a2a849c30311387af599510640850100444e3c2301964d48b6bbc3f8437755130c0022560268d5cc805ce4a20c309a5ddbb0431dd),(259,[0xcab9786534210,0xcab9785634210],40,0xa355c122018400280342406f048889278a29d867e67a1b380260082410010cc188817e081459efea611041a9050666b640f8b69855509e914e54818d6b907208527ee725e4b2386f33a521ff75891c0a4165d40fc3004080000002b500f6c8df151b8151d43e3ed6e306009006c439b226980069546a892bbe99749c8082788004400d8772903a18860a629c69e0a9f9db),(194,[0xcab9786534120],8,0x289865c05e12e8205920482a2903d45f7e00923c9d64821afb00e90969),(164,[0xcab9785634210],6,0x2b2765c302cc49983b38444c6a101ec90024ec168b89),(162,[0xcab9785634120],7,0x7c653448c0d00001b0f486e6c193600074c6490803f5e20bd00),(148,[],11,0x78db06091acd080812ff4ce1231be21c39d8080293cce874000443bc092101c921295684015d58d1),(146,[],9,0x8801441576100d41980019ba4085bfffabff4da02c9500b101399a8a00e49bc1c),(134,[],7,0x1584c607123b135750510c0dd49f5c8208e3c00b90944102446),(131,[],5,0x1831260345367d0b31bf526e0b07c7801ce0),(88,[],2,0x36f28743c841843),(82,[],2,0x2390f4570c2a14),o 74,o 67,o 56,o 52,o 50,o 44,o 42,o 38,o 35,o 28,o 26,o 22,o 19,o 14,o 11])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : ∀ P ∈ p12.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p12 (by decide +kernel)

def p13 : List Part := kids [4480,4192,2320,1160,324] [o 7] ++ (
  kids [4480,4192,2320,1160,268] [(259,[0xcab9786534210],20,0x438b1c151a22281b6fbdbdcd50408a89c14b3e15009120968dc63f1f5b5468d08914a81e615546c96bdea08000833f0336245599f001003923a2f4fd77edb08a50200a8e73078d55c),(148,[0xcab9786534201],6,0x1768150403aad11b0c4af9cb1a80520f04c596448746),(146,[0xcab9786534021],5,0xa263311d00aa8b0824c72062d3030da6800c),(134,[],5,0x1a680728a84c896913bd04019ff05ff2ba01d),(131,[],4,0x807a5015614943e41042b019e0c61),o 88,o 84,o 82,o 74,o 70,o 67,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1160,262] [(133,[],5,0x17821002a243603740116883ce309303642b0),o 88,o 84,o 81,o 76,o 73,o 69,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,1160,88] [o 70,o 52,o 38,o 22,o 7] ++ (
  kids [4480,4192,2320,1160,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1160,70] [o 37,o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1160,28] [o 19,o 7] ++ (
  kids [4480,4192,2320,1160,22] [o 13] ++ (
  kids [4480,4192,2320,1104,536] [(328,[],84,0x42c1766172acf22f9d1d2f44996e2a58f88528803001304918103040286418c4c81af33a14ead6f1509d39b47578e1da51cf5089900a802040521410010090460091c2ba90a265a98670557359bda48a0bac016751881e3e6205bc80aa080026061800908017904a6d0b9d8845080a88d0e825643a888e1201af7ac00c0e168505aab4e9fc0689c887c34df0d9dd7009071144acd576051d6293deb4b00a05af244c89d0a1f94116e849b14e5b44c743e19784080822126046001040008549284a88b90f4c4265a356b5d00196911a0faa2e870b3990d13389522bf41012444001224814806002fc90a25fc18a1283f93946c5312b4e1504ea280769a8bfd2402d6134e1da3ba0208404882a1100009020d5d68b355110442e6259d94594019ba12e15a30618fa56991018b8f62fd93fe),(324,[],87,0x283b0da19417e2f9e9229512683009fdb62029d1242f910581800012b92049b7a1adf3b71071c9accdfe0fa6303a55a5f16fdde555817400402810800007820822024742004cf04ff0986d3303002b4699006560161f60ea3ea3655c8a000898aa040a82210406a884408629219cc8ec19739a0c24018c7d32035eb95bae28b97c61484bf443089ccbc96f8ce94a1821441c116e1c1888550a7ce6f3ae4808563349ce3c303d581c84c9dbe1be147b980a2cad7e17dcf105b100000002010460082001051d9d6ac9b5f432a1255087f2be68b1e88657c97de22e796100ea365c1d0c9c0683110111018c8461200040188870d410828714a05201d39bb213c8884e431bf49ac2997830bef5912c726caeda400108844188a11088a400207c06b01c4ea9dca030306cb6602080ce5133156bb002602e8f74ea64bbf19),(296,[],68,0x6440ac5cd19b66b1006a2204200b6078a7f8111fa91001c0415f328a2710f5b38faf2c6da3e1824ee902408000800056108a0a933924970208e15c010cc14bc8018804b8039310259418200025c60a2d0282455e8590ecf6667418ff600bd60ca7eb0bd80cf374431141c7836762b81b3b6b25608328893c05de7eff388679840105275c9f9261da106dcf79b6c6f1de00002820a41008200abf8870642e09655a9256168c1362a4029e6a0134559e731931b0c400800100090a30d3b6a6d3a79308584d29421a02f6c615c047148fa9228ed9e8a20a11088020020180c440a510b9d70c22eeae3252e024ecd2209e06162225a85f5e),(292,[0xcab9658743210],61,0x18254132604960d156c46c1086512d71010c896a88429022b374015965c75f1782b8b37f60756008000004411424598f2a8a8182442718550120051054098a624ec8986223932cac09b910080e717e1776b2277a2141f153481cacac408951748973e27e1e20a77540248562f0defdd1052ad4b7a882d6020963f619ec5a7dd570004000200000201c414380c542742f182f4a41bed62138e65d8136938a1e471002110001200081000105a404c032b9e5593e69809552abaf1b931739b83045058b00940902210541a0a01d350886759a241a1c4dff10c7aff715bc48),(268,[0xcab9658743210],42,0x16a4110f48dd5ba9b6802ca9011254143dd346f4f64f91a8629c22082000a5230016b144271f21be6105b316104020413272c660a108753cde50438b6048b03fd3d09296804401e032b510d8a6dc4a00c4fc76758ee773a390500080100181159ae1f29546644e846567619c0cc8902400200803307e74151d2484303977219ffcd3de728e012020c2440e80c5cd4c9819705b441e3a0bd92),(262,[0xcab9658743210],21,0x8a75b402e095a0a3435d605ed22084946241631c5800120490228ea42c77b1fcd7b7e852c26cc84cce804fbdc02220742a18f011a5332f5008157e3a08d8016c8580204880142a39818f11cc),(176,[0xcab9658743210],0,0x0),(168,[0xcab9658743210],3,0x732c701c51add0afc07526),(164,[0xcab9658743210],4,0x9185a0382951ba2ab08b785635221),(148,[0xcab9658743210],0,0x0),(140,[0xcab9658743210],0,0x0),(134,[0xcab9658743210],0,0x0),o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1104,524] [(515,[],101,0x1a5c2d0146c17994c239d23ee230e030a0ba663607d3f584835010b430c82c8200402052dac1771693dd8ced0eae0cd2c7acb029ea2a76134f9584a6d960b0400200445514950142401d8608632bd41c44001680e4e91183366d00eea22a920f0c2ff0064800081102020110a04006806000278a17446cd22a4dacc2a4d65ddc8a9fddfca3915d7d77b587112121936f401caf2599408c59d7d8d361333702084923e99d3bc187a58644f8c132000552b57e303b0579898388c57f0b5018e7e603f6c5af6223d5fdd57cf4f3c2e3ef3e1b068e60bb29c98000001c290000800221000080b4a4d60c35c6016e44f754610cba346811a12849ca30a6af1e177ba2c50882be167aa576c0200014021e0408000a20055400399f41e6018024c70cd49412c52c8213107a69e62d735e22fab081f123b3faee8fb2899eff4ac420204c2040c0088e40002000542a059ed5e99d1084696aad6d99754de9d049e48f26bf5962679d2aa6026904af6045d502a),(328,[],87,0x408f2ff638eeccb06f5c8e01f0d40438010006182630dc0c547684a52c53ccb001ba509eb88d33e53d17499ae4260fe22bb1787ae3109410482008002108044720041049004b0320216311b74594094090af6809e80019a8a400e95864d60d0488488c076a2100364120c0ef05782adae922305cb1d0c029314ee401d674098d482a2b94624291c05d54b93824321cc606888d484642955182dcfdef0b12b42298d600e4a4051eb9cd63fcc5adc7cca6ed387ac0cc4e0e407d00000008006040010040423f9f718835200f157257193509ce01da66135bd8c2f304c2650264d191013590c000d2188089a0488910c09c2618421c202242ed024a49542185fd98580c923824537479a871740835be383c600244a50005780080b0010378503404210b521687ae34ea3c04fa27830199f8f53dcf8410bf94007cd80ab),(322,[],78,0x3b69d4c751bfeb93c53e628dc02520fe30422a0e55c823007c03027347876c97c38d286dfb7113deea75784f684b2972e0044000b0482680005018889f452e5205bf3e090a99a1845079944572ce51411b10b12704a9240832c803ac28030d510a9221ea3f358b6c01b76982537c762534545b12393051c69e0032edc167ce0aa81d93ef0aaac2542a19db05b96e4641bc40684ced10f20aa52783d3b51ddd21e1bfbf4a585b1088101000100a080201844ca0376011d28393a2036404f52e1d09514808c4635936b14c10c91321a81e8041002108105271190570b89c0882989c000000438295293652c025fd29dbe8a5d3321d010e8000400900ad61033a84c144da50dc4031668e0beacbff0003240d50cdd8e6ea34a0364c2e),(296,[],63,0x79919a9cae4786bc9007241412485e0c818037c6890e41e1ad10bf91112cc3c1449facbbc4e6bba600a85410501178817c05055458450ec230108d260d0811281a2702483870498783b0d142001f098aa99a72f94b0d3ece07cc652341118c6027c41c11b41cf378805c6abcfa8d410621117ef705b582e9c8a3ba1c1560d8b5ee55638898370000000010080400e2bf37764dc80282754cbfe69d1fe9448c0520b67d3d082206001882c1001148b329848048c54841618581b0d1d808044474b4f77ddf54c0813180580840206c3918460a8c732840f674c0dd089142b162060120e28dc),(290,[0xcab9658743210],51,0x47d27bc5222851473136a5991fc001812b4c4c3ef3fef8352c14a347123f204181220a06d2248610ac39002360333781e4b565c0185200006822e044857c60136e41ed765fc1084062a001e00ddd5622a446b0c42f2903cf1310c3e2ab0dcb06257e5dc0332e087ee0a73de6e00000150a8210fe3f655c8c05cfd9d50081d71b0d58901084370b20289002c006004229440718437c09982499d8160d1415449a410000221064a0cf4a3890f356a01b20e1a84025ab6648b796),(266,[0xcab9658743210],38,0x17d27985dc097241c06c0806a88a40e2146e24546f96927d24226048352a201a000490c0d90c80d18026217428db40421d7d25299528c06616af3bb82825025258851ea42e6679a0f253d4aeea1a47929800000010023985ccb2a4182baaf56faa37837c3b88053263009eab042801722408071237d1e5244242043300a664e60501813e78a7fa34242f),(259,[0xcab9658743210],14,0x2537054260485fa8b4c84052e01120a018552941c1b0dabd334ee16d36de0108a941eb378d04236003b8f63e0884194041f53e),(176,[0xcab9658743210],4,0xb786805bc1a0a075c2d849205602d),(168,[0xcab9658743210],4,0xfc1c42c8c1997421420106919b044),(162,[0xcab9658743210],3,0x48d9330c86ed81eb81016c),(152,[0xcab9658743210],0,0x0),(146,[0xcab9658743210],0,0x0),(138,[0xcab9658743210],0,0x0),o 131,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1104,328] [(292,[],57,0x22111ff05f4ca7a63d9801cb10200c0030d30a06e1cb9d13ba32572e5da720bdc0cad7519a42a542000a06009c2056d6f2538047540124fd3b0030cf400040d02522004fd20883aa19ce32d1102e50b984921311a1e1577d6651082d2694da527d0bca401cf3c49f2390b3d2d137483a2e46502ea762d2d497040481080091001435be38540476984415800741a10f5b26508da853d040a0c010a0048b9d279b5008bcb1000483a384fe043f13354ad7e0990180a119950012c00423503478f213692a98f1a9550247685c0f6e7d2),(262,[0xcab9658743210],39,0x3b3c4952b18b5599008629140d6e901e4a2583cd8bfa7d2f76300a882b8319606b20c50b1501009b700a4173c8114139187c812526edb21819348768fa0d7c781a01652a42428a100020b4b412c52c65075eb000122000a1590220ea36f8822a0525136c17e24800000800006911604604d216803091c291e8f6fa2052011008a05991014e30919b41099c2a8f6)]))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : ∀ P ∈ p13.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p13 (by decide +kernel)

def p14 : List Part := kids [4480,4192,2320,1104,328] [(176,[0xcab9658743120],6,0x1b1b87f82e0005e37500304ea2029418508ae885a4ec),(168,[0xcab9658743120],6,0xe40a152b90449c093914efe981098b0422212819f1c),(164,[0xcab9658743120],6,0x94245ff010fa07fd3e4a186d7030a2b4463a381d583),(152,[0xcab9658743120],3,0x6112152850f7009750a870),(148,[0xcab9658743210],2,0x34b008a00841d42),(140,[0xcab9658743210],2,0x153e79b9053c63),o 134,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1104,296] [(262,[],47,0xf13755e549f84a861b1401ae6ac2c8579429cc11dcfeda39c3869fa50300001a002080c486c2413a6a063787f9352c0462d43241128712438a25c3bfbb9c79a17d44395f230111d32c7b2d19c262b601f7b8f5e69aa399aaa729522cb2226f7022177af00000005100041018131dbd635db004aad359a9e6d4447512246912804408b00c58220691464814b828c101ccf7c6f42c2c1801a002a2000e601c6d154f57f17d25d146667db0),(200,[0xcab9658743120],14,0x2d6680d074105f9c408101f1c5204a16410033e84aa0cf019148a15e0fb8200a66dc3d52c98254140300344185a0c1250ffa11),(196,[0xcab9658741320],13,0x24aba8009dcb817704a75004063288291862ca51224aa47759bc4c7000e21969405e000436cadccdb04968b0c31d64),(176,[],13,0xc5492d8692cb55655a050b881810110a6e575a26bfa945d7b4e1a5e502c38006106a160b459011c0a22120614e3d1c),(164,[],15,0x63630a0703b0f1a12da40300d08653ea082a29e23af408f5280e46284ed3d4240002a709993338e81042401900533f100808a3a75e765),(152,[],5,0x1ad055501845426d01087a02680c0ce7260c3),(148,[],8,0x66204cdec101eccc20c681eb5590d9faec0288d5ad00368f073ec16408),(140,[],3,0x5109058f4b95a852090a91),(134,[],1,0x1412b504),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1104,268] [(259,[0xcab9658743210],30,0x23c1734e07971424e08022237c53211fc619d3400112aa1e5190189228d5784e900610851f8561df2595f0a696e9b892846091301b4b9334cabe9f3c4c18e6aa42808008710557d393b5aa6d5881b80440000302eafac18bbf758ee591f9c052a848b2a058c14ef663404373bb),(176,[],8,0xee30844228a9000214e2fb0ad341d98e8ba01a5e4e001a47b291244620),(168,[],13,0x174205a313f7056c02518d0c01d7000625a225add7d3d6e9eb215102000e5a6f6a67b0520d4063acb000345eea303f),(162,[0xcab9658742130,0xcab9658741230,0xcab9658741032],5,0x1347a5a283402d112e4a524e620f1140811e),(152,[],7,0x26035b1a30062180022a5b6b077517014a3f3010bb39010984d),(146,[],5,0x781ca5402a30540702f7b05f990010bba114),(138,[],4,0x9026a691e101819a90b1514298672),o 131,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1104,176] [(140,[0xcab9658742130],2,0x471481942601c2),o 28,o 14] ++ (
  kids [4480,4192,2320,1104,168] [(148,[0xcab9658742310],2,0x16d08626a396008),(134,[0xcab9658743210],0,0x0),o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1104,152] [(134,[0xcab9658742310],0,0x0),o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1104,140] [o 131,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1104,28] [o 19,o 11] ++ (
  kids [4480,4192,2320,1096,536] [(324,[],92,0x9a1685d46785264123ef731787191460112a520960121c02824c81aaa9108d099ac82846ff3d3d9437102f96a650d229146b23bc9f4d89e04fa10c22284140486842300442450101186ae85171185e284c318c0306a1241139c089009a98492501101529594050521202448ec2102d484238fadae51905833b8cf8bc01c3321f990d675aee0dc60e99bfae0860a9802022214815a104f16c83fd5541baf275e387b33b0d04187e2256be778615ab51431e3deeb8641db658db5d8b4c8649c40716b645782080000488040002208a0645e6face277a351e84d40a91da4010ca22882d110b4430585694c8344c98b750834889316050ca0920030422c30c608990c30d68140284418b20ce11803004c3e4f9452071cc2f1df8494d32ae5a21bb28038044700026204072410466435238c7ec084080532380471f74752be32c00a4860e360690b069e098ad0d6abc9),(296,[],70,0x2bbb6f2d47db7f662558192f234780f500a28b020140810422318ca51d4591682f1ae15f3886b49e03bf4d61204009483240b6831172e8180526bc000345932740640340114492872914881c02000ca0e01b24c70971815a907a77ae78663e187a0a5a1c3de030c7c7d6ce0a0709aed8a2200494117d8154c6c10a932a54407bbea0155fe130bd9c62b19d405c9251265ee8840db400000020008000000dd2815a0d85d55ff4a6e34c318422ef9318272ce65120d7bae41d03c049140404404a0050700aac20e0ac510542220a00891009587f92f1d5bf04894704420310843080448024c432a521059e8d3e7018504d2b04b5f0fe45efa5c432cee4ab8),(292,[0xcab9658734210],61,0x8d9c538234a6d2d74ae40b3886425981a0112429052103e9e2eae9eb1404ceb09779bb9928a80043033108c01156c1c3245500b575070902001c84d3802020d2a05511080a3c38605d0230188def90651f4687e0ad0c149cc22a986b92472885eb2d5d020dfe9b4b93ccc01b36f1e2e8b78523d3f88ce5f2fff59729abdcb3d6bb20040010000200002a5ecd253ba1fb36b4b153a13c3d3ea3340b53e9196559a48011000040012088b94334789ae6005180acd905e596e2593fac379e46450041701102840844d44047606ac71c8a5fdab4036b08b37c103a4d468205),(268,[0xcab9658734210],44,0xd01bc42ef71c804124e20c21e8cc008a1706b1a7f0edbc9b373759c008000032008c4da998428bc06e6bc1b253094820c4e24f614521b0b2251ab6c21b43013418945c024ef1efbaa66dc9670d2d6b5488a819143087be28a510d1e70eb00041280000cae124340fce589247a1429161415be92202400030148393f744e8308102b8c7c2314dd8dddc0a208648d04140f08320e202ca9f22655d04e29feb0a4),(262,[0xcab9658734210],23,0x3c3f7465781401084367e82c13fb310090147c13e2288b377200011808e07a4e4c25179996440f20c124449271d2f712b8009024ec4a36dc12611202019d000c0092988389c9cdec26342483800307724c0b5f3),(176,[0xcab9658734210],4,0x306b803051dc027b0fb40cc9b00b),(164,[0xcab9658734210],3,0x880544108ffe1643a30aa),(148,[0xcab9658734120],0,0x0),(140,[0xcab9658734210],0,0x0),(134,[0xcab9658734210],0,0x0),o 22,o 7]))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : ∀ P ∈ p14.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p14 (by decide +kernel)

def p15 : List Part := kids [4480,4192,2320,1096,532] [(522,[],108,0x377eb92d1aeed94a91bc6dc2c130102180a0c080231841c67380c88a5d61c0d254790a42e218870000b45dea504eddef78d75bde3d0d69a90514c8f892041b2c295951d1838024494214a09000402100024685043909821046aa50a02f2822104140821c0b1d617b8c565114c086240d22a32282c4102a0309809605160000c59443aae951836367f75c7485ec84d377991486906613000e8223ab0d5e0e42ad65d832d6b843b0497a6a16811f16c911328739b96f3018aec0b402006780af5b4a0fc335c6c08a9c19ded3467e118af034b668c0ae16d45e3af5521aedd3900ae4f7b8659d408010180100800043040000000330467c2fa890a051018db9eabcbc01cd2724ca363fa4a1a98ce69b43a0320be277ed90441a141fd10808a00248824128c821090058091c5050513380615134c60e8a4502021ae5006d90d220d2b4af05c2e7359cfdf127aee097a437784a2649c882808028312c0460809a040a03468431597cc9022927304ac013574c042ff1b474a11402c7570a280d0b2ab0dc4c9c9d54425d),(515,[],97,0x120124b123860b8a00c9db8438e8c956601222a1359400856b8018040a02228e04108c80414c69a3b28e380bb45b005113a669b447a64c6484bca72e17440882c0001400064062410a4dba2e07cfb479a002c64e304e6d50485780e3220aa048a16810448240832300ab000048ea21d9aa5abc226a8272f6c88da09992da3bb6077a6c70bbacb8106ad4819801985eb0c02007a83aa20b22700bd30d838d58986060fa4c87606e001ffcdc169c75883a4658cfb665b7abe109bf2669dc0891618ffa41ef6e87cee06acafe60fcf0f0400000008100002001100207849afe091a739b8b0727a0d3ade87b5a829df2a53a3a0b7fe06bc2a00d1d0f703f8dbd340080048000200021824401054db4a0149860fb401a98f0244a990c9b6b74f210976ef20a8695f62725edf3da54b0fedc5c0832301000327050cc1021210146e0311f46459411c70841391133427b1221d82a69e5b2189a5a89b2a9afb4e64dc14a),(324,[],86,0xfdc165e9b87a175c4ea518f807431044c466250404dc0e40e0a88cc6402248c44e426d4fffad73b8c43203dbd2dc53814acb728fc3c00020042090a80414814126583c6949311a640d4a61861980850024459e24882913096e883ced808622a259a108055000408c65752216255de94023794cca48e615430905b3b825844c45a0c3406334cd56451936cadc1b94608000c18f122ad55f06dd263f980592b2a1bbc02ca702da92716978ef01642890bbb11967a9637d0000080000040040008210376ed09abd23d4d3e1e4a3de144b68ea257054154a4219d051eaa05b0e600d30902100a0410000060000043650551c010877a3cc256fe40410b9a684c11db77a1f87efc720dea5b1b38bb68252180da00460820025c11297978122a2009073687b0afdc383d602ce02fd69923261a502f921926be049a),(322,[],87,0x7e30b986bb9789d9f8744100640151c12f6108c000026401bc407c2004a6653be8d7bbd80ce347c693ec988c4fda2b7e6f74ca46b3dc1800004000028288080a40812168691e9868c1258a46de1e2ae3003474cc98c089c61330c9a882099098820050401a24205800ca0e50551a49a7ac2e01e363b5084923f942603d83b0dfcc9e17b34cce334cc4986d2dc242594cf0eb49d71481adee01b8208a6516e112cc3747345a13237803a8d9b1e2a36335ef4cb868586162d84a1000140004840000080009c6af1647d490ed396536c3a27428cf0581612ad29bdb0e0900ab504832109b3c298004008080502a4882000c83308a06da16022ed094510028a9c0f486040071a5158790a4dad1c113aca17c951a326064080400044010c4880b3714e1b016413a900d8c8e4a107d8338a1d502c0ea4ebd04b3016ba9132),(296,[],62,0x39ac7bc5eac6b905fd8208b44c82cef800059c0489a040185188e436774a6d6f7ad11d375bdc704681001030300112412244b60f0c8aa102add6685c9f46cc9800154a8933a18412728a9599114bc79c6a7a3ed0abc0104b9209d473e249184fb8a94161b05f93848b5030b882edb044cd49961454b4c943103b3c9fe1eb8113d12954df0200434002000000f024b0e8e19572565e9249f1150a8e56072909d450f47f1292000ac004045a9405f554a821049400c46841d621181a0b5661b0f1284720ce4428c403220a68826018e4f347ce732160b22a5d6800532440d5548922),(292,[],68,0x54f8aad683da4610012001c757104ba500ad7f410800104408a68e85c6101ef0583f001a233b61cd06cb52000244031a0201200a674ba7cc4c8ce8f02230a1842568860a0ca40281480803206a31b1c6880c6684489daeb78a4a263d2c4e0425b1e8e03e65e0b9a7c8d436b63a505063c90a3a0f048a89da241809f5185edcf87dadfae2a654f82a203fc00ea2274bc3b08403201082080000e01bc15401cd298cbf53e444ac0052e45b01330546f1d562bc70a8280d10206000940140012c2048e92023104782c05489714a82d29eefd17441e6a0c000408b1d5a75199192d0f44e20108047853ce12ce6bd3af0962a181600a63c1a6),(290,[],66,0x2cb4e9a72eca76fec7c0406932188688620460e4a210c65c02a0e79a3ba34288f949fba267d3ac51d394160412010002401a6a3e717425cc6870969f86416254000a000308c9932ae068128e2c8c09050620c845716b84a6213a11a6e2c3542d09fc02007758421008aab77d137ac2938ab419331a6557f7e20e6429f9a6d7bfb18cb168936a5bedf4f6d726d000000000014041022a816cd65a02c22d8a12dd5e3f29c3ede69ff5446c1090b97001000040000008833e35f441e121194462013d88f53caa62f896b79201c491338814124120103e401942c32c26780002997560b8ae66afc4626e0b470e4c1808a67),(268,[],57,0x1e1af578d220ebb34858902a8380ca51d2112a2e2d83b9faaeb3ac94bbee467c3432bcb240888050d5080051228b478433d565c416e840ad4082a44811014034088882f3710481f9e27208d1014e98d1d09baffee5aaa2c215c43cd8846798000c8184bce99de7013889601b4ef9961067c14a26a2930a9e577000000004240003f13fa281202d94e4e6a7eec6fd7ccca979bd40277902408700800040760c0c318fbe45f1279224c99e033e28017646ff08e08832001206301f38a246025c26930a84205328c30fbce45e0b6e1a2c),(266,[],55,0x2d2d83ee960d530110567127b5adc018030c8084a5e36b99a1dbdd79962f5dc2d6e07808c0a00004860b4a5e879fb0804984303261e5e1145a020124134282481870b6004b40846733113ff9644145dc8851453c0c9050f7e3ef07e8280ad68a3d49fe5263bac4ed03c1d1cf2ba0ee0784a2666f7310400800010085dd322cb0404637ac57476881946809e88b64f5e08282500014222c88b31dfc8039a430c4858e2407452521583f8e030e88924a24030c40ca8a6b9539273955823c61809f7d530b01a424040),(262,[],52,0xb89544fec8df23504501c549440a3804a2a14b2dc34760e170e09727ddc10fb3a16001044a040c0993eb2818b0041fa69311c1d3468c9202c0040991364d90512b96392a78f5941643524e42a483cf2f524a76ab3aa58198948704fe733d95f4dde1a7c85250b9babe2dd4d50605c0000080011400f9aa95792c81c585cd7de061ec401fb354c2bb80444a0845550cf0bb156b08a802b385951202318ae6ecb95bd8e4001801002001250e2103541927644ea2dbf67226a118de19a46),(259,[],49,0x4747128eadf435288488583a6442acb2d3204d7b56dcd73aa13b7c39093458c4518200893a0d5008e0284002e18d440890624100112478cc1f785020c3fdc1606766e204bc88d5081b65810b145bd6c59cdc656ed09244d1ac177803ded97958e78c22bf96b2685400200000014022e1e851be420d25cd2973293f699df6ca9441208888c810000d20898343948459c18cf008405c29b7b97300010200448a1b2f5e51c428b1ef1bfccc503067480fa5d22),(208,[],29,0x4b890864401d9f85551101f576e07f5707e8821a0002c10329c3110a82210a914ed2a8345a08a00d127621474cbc20ebb06c0ee10e59b8ceea39576a91d08804607b9a840754f460522ee42607850106828595fa1c0b926212ed7806230106800327ac20912789216b),(196,[],25,0xc927d5a27bb40a40243faec7cde6ed508000472fd1170eb42a880c80b20937bbb47a28e61d61a2232e08ca4a748e942a8f6a5e63200010005462f6e50065e684b399202001400140308299ccdff140580a4d023ab0e113f10edc1),(194,[],22,0x36e0062290c71559c374c416000248b75214d00951001ce94b0825879ba87872b15c14686e3b450fe1ae734cc8d00400316757ca0b732086b04000b068d5200d80aba20110012284b9b52bc3b2091),(176,[],13,0x192a2456811fd25ada08018158bb91024148e6301f087650977af5e50284833115cad30026cd21467620821b2b899e0),(168,[],12,0xfd22209c133ecd1042425f398095500b95a4e6c118c32266c25400b2e12028d0b29019080fc099a422628ad),(164,[],15,0x17b9a2c49027c27b8eb0801665ad65c05452172519c094491cf8a5e70fd6ff3400905412a40773511094ca53a1e52c00258900d5e5fc3),(162,[],11,0x370471204ded5c01089230cb401013d040df5c5524a9aad1201b531a6728082657e80a4425514e97),(152,[],9,0x7584096d025a3064311d302c11b60b548c836a00da3fcc2d28688117811548386),(146,[],5,0x1926fa0800e82d20ad95e20473408009642d8),(140,[],5,0x1c190360abd40a844ab82d17511414324c24a),(138,[],4,0xc189f0410382cfbb30e4008d6528e),(134,[],2,0x416a68841d6a2e),o 131,o 82,o 70,o 67,o 56,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1096,518] [(324,[],89,0x14ee1c811a0fd71ab205da02dcc2009c1b83808b105a0001161281101a05887550dbc3aa246e903f67ce309a6c38a012ac75bdbd4bf2749b00500042022002404989d142d3468410e346839b1305314a22445c046809ac0d039d0c4c00239203a42c46818120c88aa0041a0420c018326b63d1a956c1088f3293217f21d45c16eed63454f4770ca00a698cb3381bf92b8c981cca422a646902ab02b830ac0f1a28afe15249384ac504c80cb5f4a8d94c416028c27358f2fbc6fcf1406452580200880028010a00000441046b1805eb0c72891c7b211c2d1177a033a029d04ba03aaba2487a0f9a97e8de114004108444001e853008125ca0360d954920a104b2008e24a28eaa667040323962e5539d78fdaf79c8be875986ca4013bc414081ca20802080ce24008856bd18208c884571fc3e7d5790bde7654bff70c4a0c48258e7ab6c),(321,[],81,0x10d0092f2fcc370ca5f3ad0a4289c6a42936128a4052c6b8048d8a606022df39e11a37e182772ce237bb16e6139b0d55b79190081c0602068d10c04140b01068fadc11271f441b310844310e5033ca6f040e18640f08081d044318c0238c906042212046638c31cbc2fc348f0e7c83afc4cd82343f1694cb09bc030c766598269853540a3415d6e9e0962b156c8830dba5ecd8a34bff6d116f5c31a8ca6a7d4c647eb40e1e655ebc740ee4395005010068212010400013553b67486644d4d98cc2c89e3580c214d8a301e9dc5715008112fd572048c440802100a00250230005d58fec4f08c694c073c68a442600d2b30af1325b13a8e87cf6b85c8fcc4003325c40a22000d051728e6281422689a4841202a6a93ce17dee93cb8c076da954a041a87861ddfc),(296,[],58,0x2211b5dea7c025b20048ee60c408417c85c44402742d29a6a16a5b93a3e546419c51cd56f80403a22380312986eb1153048285293b0081442c2142093350444016340d932188c4f81253320200d4a791aa2820ab85479b7171dc1c82a23973c9f1e9897537824cefdc122aaa94e47a1b89889c3016012d13a231665000100000000212c5584bda3f6969da0ca7515ad1522f092403854ae720b00018c2488007121181c54dd54e244ca0121b248dafcebc537e591ca891062030480001c9b43031c19d034f7af62675e2dc6099263d2c9f859),(292,[0xcab9658734210],65,0x1fc1c2b413e2b6ddb0100289d10b291045210e20007a4027849fffac6808e5d6988735d280a0f844400825000c2120008333642248c621d5b6102627885494a64c2813455c8061200208424941b74e075654eaad57abeaf5818484d4113ec0e3bb3514c13c419f2a1a400a9dd1207306438362a22880c360efe416a0825f848f056c5afade1a62b8f23fa0000000201000020655ef77a2d1106018298125a453243416960468b3f962eebc00e22b4048800200158aca1a82bf9a401e026521049157226ca4116714a4f6ee380b8c080004c228c22018e0f765086281d094214ffafc7557a69e0563d2071324),(289,[0xcab9658734210],49,0x9cd2ecb63a635202ad800408c478210d3c092b90292b0eb2715c28af4bf93300e0002321002b00484c05010d86e6150033c08503bc2214108c2e0186302361745699d242038b570c885489a101091b3ad609601aaceb594b2edb3576e24213738a357de2e2eca5478004006a808087d92848242e0f5035054d4482c16f42a8aec5525c0901434c1441285c4400294864a421252086a5ba79e0130068c0086872024001c84af83fe08bd5c189895ef204048)])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : ∀ P ∈ p15.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p15 (by decide +kernel)

def p16 : List Part := kids [4480,4192,2320,1096,518] [(268,[0xcab9658734210],43,0x7cec3f7776360880f0941d28ebe1c1780e9a72c69541187da45d3a0a014201120497503a510f92e07102131e923451203c0401519309320c0f514fa658ba00941988b02ca5a4289cf0ab24e447db890151eda4a124841a85277402b08383000c004b898586448901d3e00a11043818a0b702000002108b09cc1090a817c319401c655d8922b4994b4024a208d200c103a4f24cf72d67bbce337f070a),(265,[0xcab9658734210],31,0x184b8794442040111413671491c5d71183f8d010451400c85093b8bec0229410c09e22484e021d417a36ee840de68533a0b194076031cdc41912d09730fb58bc46640400c003632c1301a974ab98c5111c90000900916be11db65d83c42d399270880d4422c40134853978025fa11d29),(261,[0xcab9658734210],22,0x172c6828b32009033798f186bc123cc0180cd590008002418462898609d8439987123e1573042a1ddda486109b1d5402080034988a51261e646e001321ed9018eec96d1e806081227c9b2892c01bc8d5),(176,[0xcab9658734210],4,0xba4264a92cb0f8f17090b5a00342c),(164,[0xcab9658734210],3,0x32104490f0e99128091815),(161,[0xcab9658734210],3,0x555e6245ef52d881194044),(152,[0xcab9658734210],0,0x0),(148,[0xcab9658734210],0,0x0),(145,[0xcab9658734210],0,0x0),(140,[0xcab9658734210],0,0x0),(137,[0xcab9658734210],0,0x0),(133,[0xcab9658734210],0,0x0),o 28,o 25,o 21] ++ (
  kids [4480,4192,2320,1096,324] [(296,[],58,0x27c0b630beeddcd0a54b6f9015cd0150a40412c208a3978e1734cf52ffa20bf538f6b826162004060428063420f0be28a09242880c9a98850184a16d240028627e0600a67b60a10026c4f6955a0463f0b0d1194a0f562e4d622ccada36c0acf31ce219028ad830aa48d24a5b47b68f102fd097507fb453aae5acc8f80404300044866180e8716948c2222bb224b1eb14918687e91cbcac26181080804d24003122d34e08205d013606a3120420c86c157e5c59913b402940b29900091cd5279040b5b198e193d6960d022f4f93c8772904a42),(290,[0xcab9658734210],52,0xf62b91c28d58b040dffb97098c18f00006822013e04827906c5c48e42d116e7b48aa29e0c82410610960637dbef7454006265b8d222c013350048cd41704c8df353e8b56ac50929dfdad5040397870b2f3071f8c3a54108704000a2c94014081032ae4421e14d54cdf00af6c7faef0280000004000f45f82c149814fc3d0401005cd157facea9385c1010202080022092944103c65c606c95c93950c4221cfddfb48255000201206000a412ca2dc1a7070fc9b47fa9a48e42cc00e1cf),(266,[0xcab9658734210],45,0x1ef45a08b5c410e0804d221570303d82cf3dd4889405134092521dee480085008002018a17aa6564e8183909315951a67c2630057288008203a4fdec82ac1fce2e3cb0ab548c0ff1f3990242f0c27042d287400f9a9fc4d93094a86b6675e3e4c00400002000a8462c5e8ac864c1fa644a252324d2a2820130846800a15039c092911b91d465100b6609793dcfe0824a790c000941a01204e0de957ab60068d83704e60),(259,[0xcab9658734210],27,0x60b6e394789ae1202082f2188588e2600008a040220b95938534a912069000b30c8a65dd23a4596817915854605c44c23064c8e1f378e84f9c1000100001d5f8d6313c4caab0d89048010404da08a2c4218b2d3e5230102ca955b077172c275dc2c2),(176,[0xcab9658734210],6,0x15c0815f044820472227ff48713320c208ca6e323fd1),(164,[0xcab9658734210],6,0x1a8c880809902c41c0a80cc205037fb780051306685a),(162,[0xcab9658734210],5,0x1ab031c828344d5f556b24444711801506459),(152,[0xcab9658734210],3,0x7416000ddc56f8da0e2129),(148,[0xcab9658734210],3,0x11c0c10ec6a211da06882),(146,[0xcab9658734210],2,0x26290d1b5370032),(140,[0xcab9658734210],0,0x0),(138,[0xcab9658734210],0,0x0),(134,[0xcab9658734210],0,0x0),o 131,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1096,296] [(262,[],44,0x2b1d1f7cf6be002254010109009899030210a9af6cb9e706ffd5fe302189408200fc672964c32296502a5013102410b250281c0a2000f948aace6fd532901020ed81b00ae0fe128d663c52003d8636a8d9c0a4de4222d95f3bc42d779fd000c00000000953cfaa8be5eb236f464c2f42698640b024815102257827c2e88caa5b4400418a649cc15f5f78a0862a0a4004d0081348dab845a1e57e059585669a2),(208,[0xcab9658734120],12,0xaa1390821ed21132c0d029304d0a2e3a31ad99783294065c26000112e28e6000405a843e9b9a025c90a722c),(196,[],25,0xbb3c841548461413c4d6fa4e4266698116248630c12798600a0605aa4cd52a6947e38b282e181fa8c025c245ef5943b6097517b35c04840845a8a0460eec0b613ac100c105039c4cae02ba18b56e018100be1d078e65f0da04d6d),(176,[],15,0x4e4622b32883861f74b201821462d0c7012038a01a1535bcb18d1772f8656f64000b80a88b456780001493a448c9c2c40056226ff0239),(164,[],15,0x20559050525a6df404221002c082880ab40016d121b559236083852562ecebbc0000abdc27a9d3d0001fc648a7767f01c1f4548bfee8d),(152,[],9,0x10f2aedc7052166050823fc43fc62f67951c005f2fbc46286251d4404aec4fb),(148,[],7,0x4c80e31b520ba2819d96624e33dd4e0087ea5319e28a64124cd),(140,[],5,0x90172106d72272e49aba3051423c20c555c4),(134,[],4,0xca4a00ce94c183d96074b08328192),(84,[],1,0x2166302),o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1096,292] [(266,[0xcab9658734210],50,0x2bf956b2f6f1ba5004542d10812a9602700114351d1c246610514b49df1d811120010402200092bdb41c56ebe4fbea35c1ce808105fa01695a13148045a1a868b815551df1502283a34b018e63be7ce71854ca1041451e612baa935fc442dd6524dc148560595b2704a3600800a0008002fdf0843185d1e70bc5d5028f9607484768fe19c008000186018fa15c018e5e00453fd7c1122244aefc194f649e0720c40b009076138a0c084a894fcec0ac69d02c702f95e),(259,[0xcab9658734210],43,0x25724e6a8d56464c4586612106610b3345e9fe07e413635bd548bd0a1f00080a920c063e260690006010c4e0442866110231688035c74c8daf37890d6e4af42938112621719809d4132190727239cc880c41199f1b7b6b9b5b29eff0800202000080c39c255ea9eda7578848a16e36acb4880004210028ffed339318d30205723345f28da9941a040122f400877e92804417596c7467932cba3ad293),(196,[0xcab9658734210],14,0xbe6bcc50080115ac64442ac4119769c0407e59b9678801b1077fc336a5f0090d001560509002b820e8964f10402cb7102aa91),(194,[0xcab9658734120],15,0x5fa308a4eab003a6bec8092fc98b9342003b01a1bc8254a037c2382c8d9ca2fa0480e442644a03200215fa51a78c0e20a19098dec8e26),(176,[],16,0x250041a28e45d1961e180d80705f026f0c50712d3a2121551c470f08cfccd9f810ab2001dcfe18be8e928280503158310bef82220490b50b51f4),(168,[],12,0xc415b8202ce408a34ec310b1e0107c7fdcac21d5e271ad04f9241432986a3c01a8c40e112bf8013ba7de6c4),(162,[],15,0x2bff2392a0507c600e512145b96950a0822c7905cc21e5f03b78d20c92ac35b6008124b7759c536244107126ea1e60020b39622219f86),(152,[],7,0x385401ad088844130100b6e308015f119d954612847232810da),(148,[],8,0xe429d73a00cd271045bbd14695087167020da9008812a1620902dcd27)])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ p16.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p16 (by decide +kernel)

def p17 : List Part := kids [4480,4192,2320,1096,292] [(146,[],8,0xc1c83108bd0aa5511089f1c23f39d8255802ec25b004f168ce540acd8a),(140,[],3,0x21ed0b40206270dd0890ce),(138,[],4,0x9e174380d0260074100d016e31cf8),(134,[],2,0x2962e044a2c9608),(131,[],2,0x23f3318e6942f08),o 84,o 82,o 70,o 67,o 56,o 50,o 42,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1096,268] [(259,[0xcab9658734210],32,0xc19e484236a60410c9080aeae6a05afe1f8f780906810291f822510e48128446891060020087917d35fb2af31260218873399624e59c8fdba04ef79b1ddf48a7be933f080300210020368a77b4eb4282c8ca987b002014304bd88080b1d1abcab256764f012890421e840a042c464c12545c29b4),(176,[],12,0x5cc012cec6ae7cb10005d0136091c2b8d8eee124306044979d0020e1679589d00095b45fe05006070424a0b),(168,[0xcab9658734210,0xcab9658734120,0xcab9658734102],7,0x7f6a0095c339b316d370de822c8f3201d73caa4a44ea119c940),(164,[],16,0x636ae00e1af15370dbf4280a916583005420a053562008913f45f626e29244461df60000132c11e4ab52c0003f15247056dd0248d9b3cf1d50a7),(162,[0xcab9658734120],10,0x56efc002ce876022c89c0048e4f77a254869d73ace000b876bc00072a750898050c8582e),(152,[],8,0xb554883c8e403a0004291dce1df3e81680007b002fa3404844087687bc),(148,[],9,0x1f9821a0e9e0296274ba00ae54d0310e30edcbc424ee9051001a156a21dc028480),(146,[],7,0x5d9c46d4e002240329082b8dbd79a115512d105f3a2d905a83a),(138,[],5,0xa812d520c207120665c75448a62c343c0ee6),(134,[],3,0x72170c0d656ff00f1c2a1c),(131,[],2,0x1653866c92d3480),o 84,o 82,o 70,o 67,o 56,o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1096,262] [(176,[0xcab9658734210],6,0x167029df1f0209d8a384cb50fd12306801248b091594),(168,[0xcab9658734201,0xcab9658734021],3,0x173e1802a81390fa105523),(164,[0xcab9658734210],7,0x3e27911c001edb8168362fd701b9da00f323b01a6529941400c),(161,[0xcab9658734102,0xcab9658734012],3,0x58a281284f9b40d8327042),(152,[0xcab9658734210],0,0x0),(148,[0xcab9658734120],4,0xd811e00901a4ac04d025d43330bf7),(145,[0xcab9658734210],2,0x210480a50151009),(140,[0xcab9658734210],1,0x126d4216),(137,[0xcab9658734210],0,0x0),(133,[0xcab9658734210],0,0x0),o 69,o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,1096,176] [(140,[0xcab9658734210],2,0x8834e8ddc0130c),(134,[0xcab9658734210],0,0x0),o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1096,164] [(152,[0xcab9658734210],2,0x14921800b1e1896),(146,[0xcab9658734210],1,0x194a7325),(138,[0xcab9658734210],0,0x0),(131,[0xcab9658734210],0,0x0),o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,4192,2320,1096,152] [(134,[0xcab9658734210],0,0x0),o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1096,148] [(138,[0xcab9658734210],0,0x0),o 131,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1096,140] [(131,[0xcab9658734210],0,0x0),o 52,o 50,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1096,134] [o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,1096,28] [o 19,o 7] ++ (
  kids [4480,4192,2320,1096,22] [o 13] ++ (
  kids [4480,4192,2320,1048,1030] [(328,[],66,0x293d57bb86cf522e123eb4260748e8811a6042d25e28044c31f05041bc0b95d1e2a25185568eab44f06240000202084018012a6ca011502a8063888672d3dc63704081c3cbd44400118404000d00eeedb21e551573873f522b27099d9195695a61392e9c13961c68d6a0dab20374318f1a62c9408a1431700b6011e0964095040be2bc691410573a84f8f165c00101812000000000522603076d6d026ed5a26244e78f00f058e349c032e6dc7c104000006a003500210238a0e5470220f6aa25f4810d1426795b0d3727a1686516d480c01801020c506a470821378d708be07eb8bdef4f093bb901217f8ed2e3d336f),(324,[0xcba9875643210,0xabc9432187650,0xabc9432187560],62,0x230c9123c36269274a1c348708e0402697020942d0080742f6726eb3ce97266b376998572d7cd6060920620101c08783ca6e14007839669c4da9c1e2e2f008a00142960087d1cd13f01501a520a2181416f9b3eccc2545ca093ff3a18880e1c60454067905a2781cc408a54b716cfdc32fa69265cb42b6788900d20025875f196ce31941001402800004090075a5651942478b7bdc3f85e38b8e26fca2964368ca749660003020c001008014bf0c1cc12b8151d07c28a32a48c7c98e0e4c51f12895aaa6ef5e0422780001000083ef220cef91a511b3aac8c291e7013004653c8c)])))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : ∀ P ∈ p17.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p17 (by decide +kernel)

def p18 : List Part := kids [4480,4192,2320,1048,1030] [(321,[0xcba9875643210,0xabc9432187650,0xabc9432187560],33,0x1e14da9e94255a0460c5501443f45fa2bcb5b8b2a3401000005c07fe878cfaa3546842465019928c153143e280ce1482ecd0641563b1d79100ac150c8168fc38ae99cd2965ec7008209040b884104284a580051470c4b02d540220c1540204b02ab04540379ba9ecc9b023110921a6220e8a1636ecf0bb05),(268,[0xabc9432187650],23,0x31d3d32ec8632244184c3cc0a8c4c4018343dc18654830462693309298daca9486ca96826e1ff9e69dd32453051053742d0008005081146582791e113038261d0ca034056613eb9b130290809adcaa77a16dbba),(265,[0xabc9432187650],15,0xbe278d00e5e1770b0784901018c8ad8550845f304c166252ba232cef1935cc20631619766258a640114a9efabe89e4423708b1fc09c2),(261,[0xabc9432187650],14,0x333b84086546fdd0ee018ab15c464148b08e62250f308b83c1fdf515b73e20631c0ce1c6861b018174444dcd5280a5005c87d8),(200,[0xabc9432187650],0,0x0),(196,[0xabc9432187560,0xcba9875643210],0,0x0),(193,[0xabc9432187650,0xcba9875643210,0xabc9432187560],0,0x0),o 137,o 133,o 69] ++ (
  kids [4480,4192,2320,1048,532] [(328,[],77,0xb7ca834eccb7f20206804421390dba25a16a3ecd106205102ad090a40a6853edf9d05dbade80c60e9d95888dd788b4466002d084c0400d40a0048ce16ad0c8b981200cc5004b5881800400054218622728708034ef0506280842884220188643a3593c701b6cbbb92e5595f129b4a9fe86b0ced1c025b28f19224477806a4a47aa54160e97c926a10581303454403413cac522daa90513e24096100b3e7eea4c92014231a05024800840001000e0a4469a0818998a0ea394aaa0dc844f5d7b46d8b010b63a0a113a544a20f01000081188028822887c53ef142380618a92c0823ad5690105110795fcc480bb1a418fde0208404111e0a212250221213dd30020852a8762f5010c5206e10857b5035a59c5e0f4cc85611c),(322,[0xcba9875643210],69,0xc70f557b00e632564a81d213803703a09328114f616406c2f062ab2ec4d28975e48abb6b22f78755f8844c002440000800202b151618e6aaa82e22065654c82ae47a25c410629821c5014842cc40aa10b1402199080485d098e34bf7dc7225a46c051891908190fec36c5fca0ae3091808c42b2912234a3d726821082d20620c8f791db063029e07d5bd439ec27ab4c22a5f70800602005005000032facb4dad458409db1f5c2b2ce076b41ed81b419b1250d4b122020c090020000801424386956cb61695a5d954bd8b86f5c08103e498455bb063d3e2ca44c0414e9204e0020d49b525016790ad24ea3d800a9eeac0602a3e355162c01a25da),(268,[],50,0x147506d38348a215a708d410305a16398a4bc0fc950f82c6259546b270fdb5c68420082400001ea1dc5267da8714102c174194f0243e8200a0c306b0575f47c96570a380af802f3f1de1ef67eb6394807920d028144d61b1eeca0a96fed59900c2a1de2116de7a3a7752f4000010a02000265131d6345e84f2e8807d504cd41d317e755085a604202953409250f76523f520010839628db1b4914ed2944018109105928031d2d3921ab3504172663cf2c8beb87180d),(266,[],53,0x19dd94612c6787075473082e5a13c55c609288040231ab6ddf484b6073a1461849fa5484004884600513d0d539d8ad201c67a880e4c94405124fb03281da5225807c4176399f78f88e09a860482b9bdfbb1266ab23e0a9372a823019824a03b1a400816b517b55ae4ee996b15e98542da600800008020047a870759e8824c254a795fd3dec2233cd07989301014645008021219005021282513f06620ac3d717c5eb57f5f863d009615141025110a061154661267620d41893d8d7e349113ff31),(259,[],49,0x1dc9b456ca5d93e8882f4d0a66088340091a8a685d6e39f5b4b0857ed569432200b40044c4e0c385d219191139d071ec8c837080b021200001b704ef45d169df5f54431e21391197648d9662012ccc7913f2b1020bc2e2c081ebe49aa52eade854dabbfea33bc9d6f1120400d4020506949890aca50974e5c27915cd831c40513104205a004028780ac00990caea97295d26702cbcf019b692309780c2040002201e8ebd44e29e91cd7ad964ad03940e3fa6),(208,[],17,0x15974c588051933c9dad04180172fe7925816c5140d07f7694216afb0006dd598fcbf9037000015d348ca3df450200127bea07a84016105063d16c205d08),(200,[0xcba9875643210],19,0x5c551d80844f0520a96871e90096420d178da45d94004955b24a2140a046a26a843e781c4ab96f85c048814442f0c5e39a2d2010b06dc31a012876b4ca6462000286508228),(194,[0xcba9875643210],9,0x19900803622520eea750008469c15800ca41abc206723ab1c0170c389484843e66),(146,[],4,0x818ef1c82c4cf37cb3ccc0f34a115),(140,[],6,0xb94872d80804204740fde2f8140d9ea7008c102c59a),(138,[],4,0x9438a846b4a49ca0d023008ca0591),o 131,o 82,o 76,o 74,o 67,o 19,o 14,o 11] ++ (
  kids [4480,4192,2320,1048,524] [(515,[],97,0x6c992a708e3dcebc5f12e2d48fc8ca8bc22003e002085064801880280a4d60045a4b46850e3238b1ee9a475b47f0cc2d7ab9c8d143b081153f8a3acc4064500088200004042000e545c0c07a286d27f04d8a278c53a2092649f2db1ef8a77b42a40021100258930d1010800489034227ee438230773585cdab2c708a9f13aead2b985de83dfc9124460ccc9d0da7cb318880546b1040221b1a041a4109f5cf3e79144e32fa8012ef7f883966818daeeae7b4da7ea69cd6ceff3e1647523dd5179871dd2ee51843addc1b9ed6064a00000800000800000001004009c4d13f06ebc76080d7719241e1b1f784e03cd20cfd20a2ac2e6a95fe2465ad5f080f43d62401420e128560c2102c2c042c820298469c4602412988ee66c1065c1a1283416ad070d31797c995ad64d30b22b1491200014020001000400001080ae05c1bcf90a61bd6b9e6617890d98e86c562871e50ebc40c6451900d31975a844d288d9d6),(328,[],86,0x7e6e5b3e3b6567e9eab3c0a52312044d855847680071611295ae49088ae056829ac3aca0d0120f08a4b38e4250daad6bafe4ed1db1f00990a00381c10004020a2511bd0c50205a7d248245652415fcc5c347022d514d50b000e8000a00000a0128bd298c49c98362c944283fb20963bc86e1ab6043ff3b402771dc380b409fbcb478d930e689d044d486c8204bbab0c02041002dc4687e3ab0f9b5dd339e56a06f8dc7f72b5f68fa480cd1b7a56acfe7642e8fae14cc80000200a0404000c00050a546d2504656da7c19428cb1b80ad5d38942919b68c10f9d53d7c90eff8b910b10e000a4405042000c8e0b3c0c8562309c82f68dc611911f743a889182e031184504c1f7fc40661a3e338a218630030010820702908539631343dbbc25e1a434a03a706d3ca8d1da83dcbe171e5ca6324c6019d65192b),(324,[0xcba9875643210],75,0x25b3ac116392c9121da6ecd888602a2e1314922060e0e05a9204084cbf11bfc683f0144d2d37c7a2eb2249cd188a5403100103190e002402349d5305000e3782398043a471a09202c069d6080d1000600906940418ae48f11158c8293544aa0a8ed9063d5938fce43a0014630035cdd4a58961855019fa8ae7196b85067fe3732e69310ff373c701f16b2dfb71d33e59723332353b62804cef324610f42bd80001800010020020100127449dc1cf9fd0c1a75ee9cec11d34f67b9fdff31b792494866cb5a200c0808020010a008010424b6949ab9618048fa859c13411f1951041c40582e68e4947679ec1225344401410006209d1a082349d71cb500a22960e12a61f2eab4525ed865d230cb749ce5a),(322,[0xcba9875643210],64,0x40e6f1c9675a63df3b80faa0b0c8613040650508001210c970ed027bdfc8476e7337a4e86b6fb88770141300840120008a83848e22be86c18621a4c35ab808c24111803981011011b40c4e40446c4302561ed65f057b81911dc07c765c22ad4db4d682cec340565c61098d30937eca31b6d3d317631722eba984e2149c41af838ae26efeed69b125081000820000408840ad5f4cce0c3e0096e3905003530033f50aae78545d204600254330100e02206110080d46b0cc4b5b0894078c419d9990113a9ff397d1b705a92d0432484281d844d0b304a22d345864fcd920870b65d88dc3b847d001d4),(266,[],61,0x1982e47c13741b2a0276002700598241a8056ac775104171202e16213cd390435238c6e08e1a8140180442400f2000e80c41808f04600a59166b0d3c36e006442311a0a4f6d9c846a020b0d04f86a8d34d7a6d625152801190e25208a3aa2f7fd5c04750087c1f99d367a82147711c86f6776e38dc93cb5c4a6366fcdcb5d1b8939700001000000042079c02377606f884d882c2e3a6ea253f5a53522de7f64340001010cdc80881d221104181b4a0f15012538085391d8f179ec7050cc64300980b21024084139903a0d6e1808b5a183307dc01442915bb6d2956f8b14),(262,[],45,0x10dc4529d3a81a01890908f90bb321a5a024223f24abdff88aa3223d938130843000a06423cc2a011c2318f12a012040200031902122a8e864d1dda7c8ac640458b1841245e8607c520234216a0fed06e32cb0ae6df6b466c78059f0d96461a9000083414407ede004240de39b1e020c3b05f2284d35c5010047530650f6954164862fb7242a3c6949ad502a8c1004709c000d56981316f2b981dfe6750683020a0863e),(259,[],44,0xc6b348fb60b2830116216a96c8441d080460549d94e8d53243faac344003180a1c2911400a461027c44674e024460620120c1b1e997ed95f403c9581308e31284034d708c464f6b2b218f983571f01dab33131bf667ede0c80b3e45cc7500010080000932e0d6b403f8fe94685026b7c7f3685928820804002d66813e86289069c159535a319c792cb02032080ac020045a764080034022910edd9d8ba433db),(208,[],25,0x81643414001611b934af516ebb624a7881418138093cd90090230612c86cc658ee3e802615d9c7341c3c30192a86409a27e07107768c010031ec6bc07fa84a120920423100d265042803a669167a006912098a74f1a3cbbee0443),(200,[0xcba9875643210],24,0xf879b68114897c426fa72f8cc41700c6028c39d453098d56c01209048c0b7553c292c1df3f785da98e2b298d847e7e5392363040040606c2a6b1302ebd5a288091826c4a34084c24522238020b4340443441298f57908),(196,[0xcba9875643210],17,0xae56140114487c0a24a231020b2e1025088084202151fceb0420a44414078a712ae78283608007ac844670a761200663e1a6dd825924142d340368311ac),(194,[0xcba9875643210],9,0x7b059c3a4f40049a841216253b20067c395655404e2251441496433e00e60a95d),(148,[],8,0x730ca046a508c0010492171c232b42a8a9082451b38221616c3986544a),(146,[],8,0x825025d1b2006b02140863057d489a5bdb4833a7360076fb5ba0045002),(138,[],4,0x8a4a9842251b3861305bd8668f000),(134,[],2,0x362952e2b0b0a86),o 131,o 84,o 82,o 74,o 70,o 67,o 22,o 19,o 11,o 7]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18 : ∀ P ∈ p18.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p18 (by decide +kernel)

def p19 : List Part := kids [4480,4192,2320,1048,518] [(328,[],73,0x41ab396fa149bfe07823888010311ca5a418020801b3a051a92db0f50adf06a7c6f57614ca573c4b7b18993c225010300114584150108257e2c54452c644f18ca9a0163068272a0b0c253601584000c318810c20cc019b8c1a431b29d9d6251e9433b24c7ef56b14784622983c50010eab111150810811e1518047d4755fb18e09e621f825e1faa59c6d94e84e217096b1ce2065a5061ba0f39c530008200004000100006e8862f834b9c66d2420353110523e4e82093a8639e0993a168ef461024a0012b0400064007a5abe2024cdb345f42b0c25e00185c8a031b7ab449d658c4d67fa008801585004008020112b3111d3a1152724ad101112613dde83db6d27c2b68d160787f2c),(324,[0xcba9875643210],70,0x1f44f480341583c9f2294d1402004e283380004a2201be071731d29551dfdce86b1b66dc4134c8527d4e3759620082168000145e0e345933a50aeea681000564961621aa881c1e101140141d58304a85b308d58a809f361076f946280333bdc1400e49030eb4c282585ad0b0400a04a1484e168a515687fd535c3af866142e59177c206d59799ad7f6f1e4fbe50a2b0b4e30aba42b040002000208020003809d242bf78b636f4f0d7cc9af0c4a52ea3ab07b1bc3756f42f180604418102200108134506498b462150173c0fab45644472822401242753ebdce12d510800014203010144201eff909692ea5262fd62ac6673a9ffcf833ff726085a1611acf),(321,[0xcba9875643210],60,0x1991fc5eff554112833023500bd608c4802582fb421b64027a3b2a2c4f0f0a743aa3b82b26c200306208202000c8342850692c1d5d06038de75f8ada8e30a893a1380721187414816c008c36af9a7ca19e2ab528c168c0d05aca2b44cb7982c1665817b889467fe80ef0e5cfbfa18a3db1ea4b6e04a607a09c1579914d678890403200600000005b7c5f719a9ebae9bf40ce0d1ae4a3aabc5fe98ba35072101124434808011c08c0108b2f3e6c23661abc2535f685274337c7bfd36020050081000126058b8b124c4acd04dfb498366fe5c0dfaf2e106d7a03b),(268,[],56,0x3daa4c4089f0860013a0213ca56531ec0c1e81500019078b166b905621225594d4d2d5200090dc5c061055d1632021b18b00434220a2c1643900ac0021241182130348cc0ac84f400d37244a49c45a43805b51a20d091ee6760fba5a633d07218c5cdb23fd25c0a09c52af2d52e886450c77b5c76fdd8940409002000001ae8046c52ad0221f844fdc254b441e2c2cb1264cbc8200509085092208b1014e42300578000d6542e084eebaec9539118a8180720100a122165e8d8cd842811e69803ea4c491d231f3b9061cf7),(265,[],48,0x3e32d6f8e93626281402a021c055481c08126f9434035ac2dc5915101c270001b8000208ba7046dcdd233d02043260b0752c80040294880234cba40885c240d56ca02780f2b9687acc8adbaf9e830864080292c03d3b9c5aa7b4c633ad937dac87389f8989e4000080002300d90f38535848e1010d4d549c886c66bdd4c8040a20004d30a0c58cc912cd68a442db0004391312e9435289091270b00410b2a4860b6ab846a9c4e58953643b2805a4),(261,[],49,0xda79e5fcb41b0020f0d3ab4c85e9050400002264dbbd65e479edf4b59051502800800000370b850b3f2140a163d1db43f22c228db60a8a290899002a9a4ce5539361e4c2ba68985002e91aa90b829d85112498e61c2554e6602c2d4749a753adf68f5815b87a59ae002080240004ddec1a6dc2f028229ea4d8e21e0bc2d13f8b04c2465885414008c88015430c840001922c8c04f0ff958d86c79a1810000218303381b7dcc20b35f24f22674e11e4ab654),(208,[],24,0x6e3af004800d682662c279df27e8578c3002328f6d504de000d8b1c3260e3b69e99f11c876c292a00078b9c0450b7f94f07df6280000459a6707e52d5254979400002a41b7286ad218cab7c021130494a0476f4f20948c),(200,[0xcba9875643210],19,0x14493e91060cdf1273f3f4de02111d8c9d323b08180e4834c6a73b897213c7a00c01bdd86fa1967350a00589a45c1585a77500112fb8d001207c152000110fe13efcd560c2),(196,[0xcba9875643210],13,0x5371490585ceab90f8181301b130366e6341c28047d1cd5920d043e54450c02c4417600cc2a1ec9790182c0175aa08),(193,[0xcba9875643210],10,0x890c24a536f726006d15458a0163ef14e13c50b241408c8806348410e2baf50030c8f0ed),(148,[],9,0x853822fd37d007eea8023676cc94199a6b99ed1032fba5f00c93adb7414c4234c),(145,[],8,0x4a5924301348b6033689a79cfe223345150092523d20ddd177b14cd66f),(140,[],4,0x818d51a8800402f8b18420b1f162b),o 137,o 133,o 84,o 81,o 76,o 73,o 69,o 21,o 13] ++ (
  kids [4480,4192,2320,1048,328] [(292,[],54,0x1625f12176f6370c20180a5828e5cd4389d09d1c4a4a11549ce565f618717ca827c460020b01602ca2426101da704010284242486824846178f7106bb5e2121822260100350d9138ab90bc9351c02bf81faa12123260d93d5295619d08d604700f1e6b8135ac4a1ca293a0011511aec17b879a942004000800892828e77001d98028d6a1ae720440d450590d0384d4080001804800a388f9512ecf209b7d8824e03cc935558cbff4430c6168472100e4063246027b8427b9601854005831a14e3201e19e),(262,[],46,0x1a360d8de9e010898982c2afa9d111a47596a4b0899aadb1faef3f00b02021840084182f6042398fa0202630449832e100ec40803000784e44a79ca135c00ab5057e11305008bd0491093c5e29f02b52dc48b425e2cdbb0295351583dc21cfdf30e0108000000168046a7389987a22fa17fb61cb0a0a5242200000212d8f27d457580982bdb201282501eeef18a5e19518058062254311212475602008b49031cbdb8317f60ad),(208,[],26,0x200db72800a3083c1024ff3b877e54b4f0c280234e4511a2033c8123479d952619be73939648f1987662845b32c9bcc897a751da1148b170800843469deca67f6849adc8168240905a2151934342bd7e1ec1810400811a1d5830e229236ed),(196,[],23,0xbadc97c14b40612133fa4806cbc0c2024262323844a0363c002185f49ee96f45e3048d09a6814dc2846f050b9f539cd3c000808444701b51dcf86273a08000a0f3a134603cc72a64044647a11153c5f70829d5),(176,[],14,0x2700bce000193f0894960027f299fd90012a52a00ac50fb08159eda570340088bd0be660d0024272c452b77d4866982990203c),(168,[],12,0xf18030d8d56cc1654009fa958003cfc1c7886b807427c1f86fc000ae6aed18f003cb4584ea7042f15e43594),(164,[],10,0x17a480138c436442e703026c24e9af423128c5e1b4e0085ca26a0891c866b1b0092d28a78),(148,[],9,0x20808eae56751c02b1923679fde40de140342480131d654107450f4f10322f681),(140,[],5,0x1181ddc026409bc3e98af607bdd02fba0042a),(134,[],1,0x4658607),o 84,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1048,324] [(290,[],48,0x3b77d483f5373c1d030901e2c362440212111b02b724091750310799ac43020401014001adcbc4b297a2001360c28a44808014411b05181ba03c049878c9e49e9b7f41b601c42cea6522f0e2c9fa2404d601860418a4ce08bc825ebb61cb1511bd5c7e155b770c0810080400e3f24f17c3156245c9c2b8175147a785fa63320124000000cd405aa6fbf0855c13f84a0a6f9f5441ca8201c4608c8443a023981108b45648e73e86acd6b708136999),(266,[],48,0xceb26fc814dca5cc712ae6014211065001de54688bdcc70ce9e6a091a7a748080a50420005632185107c95c555a4a1e62010242002b1100e89d4894aa7110866a9f576e0e80161b108102c980809ee2195207d40df5816a926c6c7cadb37171933ec4d7f433400802e2000009e2cc141372ccd0a501fe19ec819d099b21559604002020180888460fd2a809ba830c9ce4b4e9f87ded320108b0000d257ee5421c0200788e05286ae551a3244d345),(259,[],42,0x280032cd48fc010e06a0804d284202978bd0e0da20dddf1cb46d7248d10044000d09b0ac29c0520e980fc0620090206cc229111747e44c6d672c8413c00bb3067a00f3136bd389a928ce3e768fc0dc21613a22d91fd03a9af370200021000005d371a403002d8d24bf063db4527296100020380a41d65430f018604cdc1367ea21de91c9012413747004b6a000e060d5ee41181e28a44aa10),(208,[],24,0x533088b0402c4c9403a2961b19c1888260295488004417d0923101248ecc661db9655dda98ae00e053bde23f352d09f61818aec100802cac711aee010ea163d200122167a42504641b26960d803af0640053d016e87ce0),(200,[],30,0x3c562f18902f5504a700abe3b9a1142a6277f200181027529c00da0806d804058c9d8b48c54414d3b003b08605504bc30572e0cb81e84e8bd895597254031f002002108b36b1268c47ce4525183b8854520958ae27116812025b3022ce594a90308215962888d62b50805461),(194,[],20,0xda674e24930112c2d3352722782089057700c8267e01c01a02b72ae02cc26fa113d1299bfafc44ac8d65080000628755d24a4ce1022890412680c167d2edf1200065f2045172c7630),(176,[],13,0x1a65c240cd9060d8200621caae29a282209f40412cf015d814a02417100349c9b595b8020405486b06106d24ab59072),(168,[],16,0x2dfb220ac9a44d94907c290206dc00005db100420edb30a93f1246225864591b27c41000c276237b60fa2a0010c600ad70a880001c1820fe5885),(164,[],13,0x5b4200694e28a975311277612a0115067321c083a44dcd1eb47ce858002fd9f3cc5a1784407013e352006a61b8ab0d),(162,[],10,0x4c09ad964b6f120b04c2616239f4b092759c0938892022f5ed23700120944a80874a2dbc),(148,[],8,0x5e6b905414055a78250a521a447aeac6b808b122a500cc3577c13a9134)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19 : ∀ P ∈ p19.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p19 (by decide +kernel)

def p20 : List Part := kids [4480,4192,2320,1048,324] [(146,[],6,0x241114ef0ad45003ee23629bcd034d0c07a88e1882c5),(140,[],4,0xa828d0482d382bd321a6c2c9d9043),(138,[],4,0x2430d14e4060b2e6e0c9c011a52e9),(134,[],2,0x3290b3669380e03),o 131,o 82,o 74,o 67,o 52,o 50,o 44,o 42,o 38,o 35,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,268] [(259,[],43,0x1a15bb67c583886200404002b309650725450e5dc9641a79fb932d809c3c0800ace4706034e071830bc5a01ab10062c2a801c900a58a17910f50d443ac440ce4566a7c240a1c5160e64e8a3ee321456b97921eeb40d98b59a33a75040000040001629fcc0dd384589fce67459de8586e765000010300003cefd90304064dfb81793bed615ad6488300184008069d2496f295e183967c91eefca1cdd0),(208,[],22,0x1abee424606f265e4a4671a3aaba080220d6f379240c47401e00ae012e8d06d34afc2a5a064a02e8b87915f884a79205000e4ba484ae722833a4408802090440c43adea1cc28068311854edc30e09533),(200,[0xcba9875643210],23,0x1b7d7bfd443200520245cd32de1ff4044502947001aa2289d212ac40102e650b13ac779c8201e1ede442912c424c58d8ba1001009255a819e8ed5957504002ea454a06ee0013d14609947900d50610158d1f1c9),(196,[0xcba9875643210],17,0x17c303532a0401284f33e21c2090cc8816501881c2a7ae92f4808ca2b2d1dbd5e655b65df0002ab9c3db316ce000402059ce841eab46931486170c175db4),(194,[0xcba9875643210],9,0x730401eb1a140526e3300502db6cf82104015b003724c981734582bb5016017f6),(148,[],9,0x19b75c022e729cb080c00bafc133521508379aa20e982c0202009a517c411a50a3),(146,[],7,0x398c04b7b2088120b268710e37814701175db01ad84582ebb98),(138,[],5,0x5081301e084c0c3c9fd3f0789d0819004a77),(134,[],2,0x36fc318f438264c),o 131,o 84,o 82,o 74,o 70,o 67,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,262] [(208,[],18,0x1bc57018e719c6d3c621e23350820a84886680490b4da89d5c023027902a9eca6dec692f308c7000038e33b1f295e8d83141a22f00a34cb909a001045dc183d932a),(200,[0xcba9875643210],18,0x23c53c644040e9145fcc808044096c8751085202026439ec03a4e77da1e09118d54362e6d0d64004807ec924b667090011044a1d320bce2c854e122c039bacf917),(196,[0xcba9875643210],16,0xec7d56522820e9d662355802a469073418740202b4480101834ec47c5882815b809c0800e53f1459238993842c2260023e05e0141f680282c9fe),(193,[0xcba9875643210],10,0x14b2a117e0311003a84c5192914e1402b20fdc1bcec00222c5c434080124023000acd545d),(148,[],8,0x8834430df42a1140005b2f4883ad3f9dd5008198d3054822a201586cff),(145,[],7,0x250f2167a01f986010d4d59898947b017c8d65210323211d1db),(140,[],5,0x1e3810e2e914178824284b0e8cc041aa40d56),o 137,o 133,o 84,o 81,o 76,o 73,o 69,o 21,o 13] ++ (
  kids [4480,4192,2320,1048,208] [(168,[],6,0x2d13114644c2216878e42682bc02a1d7a100074c4994),(164,[],6,0x2804ce696c483d0170b3868458000ff03324970e444e),(140,[],4,0xcd05209280d83d20b084905bcb45a),(134,[],1,0x44e502),o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1048,200] [(164,[],7,0xc05d35d10280e086514f0b8a45dbc00b065e05c18f10b09c56),(148,[],5,0x1d0171607ef26439116ed400ba28b051a8b4c),(134,[],2,0x3d3e1d2939324b),o 84,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,1048,196] [(162,[],4,0xa208a2c11c050d14d0adb02710884),(146,[],3,0x18d70035380019e0b71e3),(138,[],1,0x17654692),o 131,o 82,o 74,o 67,o 52,o 50,o 44,o 42,o 38,o 35,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,148] [(138,[],2,0x652d2e0038840a),o 131,o 82,o 76,o 74,o 70,o 67,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,140] [o 131,o 84,o 82,o 74,o 70,o 67,o 22])))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : ∀ P ∈ p20.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p20 (by decide +kernel)

def p21 : List Part := kids [4480,4192,2320,1048,140] [o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,134] [o 84,o 81,o 76,o 73,o 69,o 21,o 13] ++ (
  kids [4480,4192,2320,1048,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,76] [o 67,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1048,70] [o 37,o 21,o 13] ++ (
  kids [4480,4192,2320,1048,22] [o 13] ++ (
  kids [4480,4192,2320,1036,1027] [(328,[],68,0x739de74f800da404474eb6a41962260b000914142e41908307aa72310aa05b459849091055784f4bf2ac1001c0041e1002830ce1a0628a1c8714cf126003a0a1067d08130006002c0164e0060dc703fd052110ff899cece90f6ecfbc549fa013826eae522b70a15967181052d5535436c5b0b2d9abd4c4258f39152d292c2138c01b4cd6d5acb890b8d06a5adf367cd764000000800048000021f1fbf1d1001c2e339a40401a3517b0f78d7814b5cfb30ad8903040109088020054e0411e56462596b016811d432f62f9eb29392a26e07c5d4c8aaa1c401860680089c010335618a013870070d29d62179059eead6c36f66a53e6d5022),(266,[],54,0x2d7c2fdef76a36214e226684c89062857224685d88081132371ec07a07c33aceae7c1802000404054b99f06b8a07688c49d530889e835cb431355448100c060022208cbd2d487a82127d38d960b2ce857cf41e3204c78b8c4ae2462403a9013147580aaf002716f6871f802947583bdb738fe0002005000020018f0980eed45e1571de295500552600e21ec567da23a0500840226130469456600630041a957188d1f0819069a0eefc4580821190a8022015b580a842da017512e4cc9babd406b167dd72),(208,[],18,0x31e194d9c00085f721fbb4d0095295080e60c02247d72f418946111e27298866e51ab00a1009602103f33c81a7b86bc84505a8822b23a544a4422e8f60fad48dc31),(200,[0xcba9875643210],19,0x72852345e386000a278269080410191ce8ef32415004d073731aac4040706ccfa2a20e083274a5aa203001a075ef2cdac42240202062022c660644e4701051fc2e60aa823f),(152,[],7,0x7490d1a4c864544747cd12d837e8900975db01e3b3701d6fc9),(138,[],4,0x91aa2044483858151520009f990f2),o 88,o 74,o 26] ++ (
  kids [4480,4192,2320,1036,522] [(328,[],91,0x5f8810aa09aba67b723c656b88100332016608bc184c4a8ee5cb8903422c400032329e35084e2b2e4a2d3add942bc8845766e663bd5617b93f025000390a10b18000c0001924ee408eaca141d4258b3df6281a19d53118c5d042d82e70108ce60100000040024200ad2e423acfefce118131476d14e6b16ce510b7fbda3bd4710a084859e1e0fd7581b904294ced00f400a04d0508f13041901a287ec7da3176aab082b431409b8769caaa9b74bf63ed1df3c4f5e9c4f2873bea3ff202df0f2217984002000180008062000030254b85100fc84bb2acab90c2d923a590b480844578033098b2b13d1c9a34083cb6a3004040560028a00030008d42b4d0c10e08c2c209db420070589682074906591b05c02795154dfb5ab624e258887124428230a2d88001120f470170ad89c0a44bb194a4163750a57e54293c9dd232b6231d66a022ae5b81d6dd0019),(324,[0xcba9875643210],71,0x70f5ad106ca38a8560323c220b810ce1090c9801b0e0792434a1e55735871ce0a20f10d67bb09760ee54f5ea01808a85503020400454e680d0571c9010a318cd45808527460f088834013102dbdf0210a114a591ca48007011070092c1caa25bfe735ce95464ef90a323342f9f3bf501ade2b85380538260b19071fe70429cd8179f26991376fd1de3902ceee1d2340dd4e4cc8aacd581100000200100902045db15b38639029aa151b420ab22c2609d588461491875e75b38d1d0508803c100090820ae46a2805df525433880bc07f01b639bd62900f13b87521ec87add246a02004604012201a42be32b0326e5a8c8314d0415c86a1c52870c4f91e080349728b),(321,[0xcba9875643210],56,0x17ab0d3106c1d822534482e31b0d18a0ba301800a07ac147dd3591fc1dc25755e175eb2e0fa8080a0f008120468460a00ac140126234a02e0694186504226190404318d8849816a6c14584c0f7781977370c37907fc8272473e06d80b08848ba5cb71f220a8c2b6dc110f91875d3bd4c5d8e6f749d6b6514008201280e0043bd51be0540cb09fc1c6805715b8a64113ad5c1a3a0030a0312005a42d4a43404cb241d0ca45489ac201ef839520142da0701114e04009260102490d38b644c3cbdd048a52f2b6d0484dc817d),(265,[],58,0x2a53aa522c04fb2c61164804158024803825cab01064c81432e4a34a6b1223e1c5a463df880008010202023052d5d893672720025e53a18b4d440934065a1716580480bc49780069791cc9ba9d535a54cdd70d0045060613520c2eb424489a0897933aed8955d63927fc075069631fe7c924af2e2d50f2128cbbc1a000021001000000dc2a5a17bbd6710f818a106d92c26a53a18a200c7592890812121020070408603911304003093a4e4eb0f99e1ba244ab69cc35042101480244a61cb3b2217a0a008c1e13ea12cbdfc4bb2971f4560d4),(262,[],48,0x19d33ef7ed8d024548209913d41a865a00ece8236d688f0c772d41bfc49a02412c1f0012cd2682a01f24258601a0c50d25009910442082e260eb1bde70b53e7c487e9a182a4cf8de605501deb497662711300461b4231fc903c86d780717eb0d5a3b3b2defc70080100002809d558ddfd52e6a00e8f3d944fd4ce4117c6388000414400036549a009b907737b9e21ba4544a07aa37bf008814d233285927480d48c25a4a4eb2e5f0f840b1409485),(261,[],52,0x8262324e7f06612c098e04ce018c31461e83128ee041e9b613d65a32c315d677244028043210003b7d410c4a16628c0050c52056400000071ccc0a7d42340e1121c06e139a7c099603cc01203ac667729d4f1f319070b4920549c8f59926d82202fd4befec74a428c02567227e2cd120a2000140004560dcf3ab4a104a58d76e8955e5f50814a2a20008d60081300859601542603706c1299d1605775b96eba12c8198000605c8810359430fa132eb84aeb570af2ac269e9037415101),(208,[],18,0xa3286480261c2fc3f06536208086dbcc6273408b0d900fee750950592d8752a1f04a9b043b6c100008e6cac3632d9204801089a3273dfaadc00d0b0ca95401d08a),(200,[0xcba9875643210],26,0x3d83a81a1232402a7365fdbd4de6fd8f16182b0a6190000e150d4006398b42301ff13ab18184948b8cd62c1e348063ba9983ff7738cf28900001001fdc21a5e14603fd9210001042a0724d6666c346946ea8364094722ccab160200181cc3),(196,[0xcba9875643210],19,0x4712a644f705012cd8fe393400203eab51ff3f1592540d30c04ec31144207779d926b36fca2e1328610003855ea03475382a90300d80e03518b84a20380030a42d0d037a8c),(193,[0xcba9875643210],10,0x2af10a31e352a009d1a3000cce9ee702374e1bc1221002321463d208109672dc0076392dc),(152,[],8,0x49008741cb439c1c0ad0894cd1b4e10d6120155b4492054db0609e177e),(148,[],8,0x702846a6b601962c609e2c19d46ce8026b82112c70080726ec0050292b),(145,[],4,0x978d8289c08d03dbf072a12e2c22d),(137,[],4,0x868e31c449618c2fa43911e470689),(134,[],3,0xe2f818d814e71ee0ab8f8),(133,[],2,0x223323670193400),o 88,o 84,o 81,o 73,o 70,o 69,o 25,o 22,o 21,o 7] ++ (
  kids [4480,4192,2320,1036,515] [(328,[],74,0x3307da5fb61431df4a304c1502499e1146d900c4081d45180a88412cbae5f840887000d7be3de0a7c229bc6815af114648200149c3080023006db43984070daba00a8b38a4c063443e7500046262884100011d03de276759eeb5758816d7c1b0050ae37f95376735655d330a14a643e010ef28fa8f16d7c31828ad3e694730aa13606e85978f0f84ac44b42b1491541a0ec8a6e9316ead572254a23725000480000000c4001007f61ed35d22c28eebe0deb41965fb43a36ed58e8903c3b5746a8f9fe2e0101202000180884a4433f05d0f0a824c4d81e0c8d459a5a382036fce2f1577eae0bffa900e228d0e8c201b4800f83500a848c6080c54c45416df042d440171a2c93fc3d1f60fcd066),(266,[],56,0x5d58a7187388042884c3c9018c11924b1034b40266e7d9c175eb21f9e2c8112973c6c820070048040400c0f8ed33d9637d934801a3f28aec7788e54000e88088031027770568e98b9925290c0e5830cb23c3978cf348341c3c79000a1fd85d18c0c79fcd594151e8ab799d2d32f276f138f3f3b7fab66d40010012004020b660dacd103e55b12a12218b8c0e3e0041ed6daed6242000200001285189820f916cc719949b8edcaa95560ca5c502e04c60081018dcb32305f3e5252148d8bbc9c8db22ecccc5023c43ee5043),(208,[],17,0x5b91536346066748f9a4300834c0a39d923180c21a6fdff2220c62425669234de6a12e2928000161943ab2ac9024a0edaf7492dab92b8a2a3af02d544a2),(200,[0xcba9875643210],22,0x3935a706829201901f11a6da56d500c1002c30f6436f011096daa9a5f1526122e9b156014c339f5d66355a5a82e7809004010c69b4e11018f871000001daa80e5b7bc48c5700400126dc55b4a04b683e),(152,[],6,0x2e762d4b110481394939092413029deb0b95601b9768),(138,[],3,0x56108d88d3931063283c09),o 88,o 74,o 26] ++ (
  kids [4480,4192,2320,1036,328] [(292,[],56,0x9d57db3a4c5dd373002ac04d06510c39c4231000ae87bcd9e7e78ea1a9a0b7d38d6f09205000884a01004b83c55480988394a014021068248109b26b2261010a26410481821ce68b691f20c79c8cf0b1c2c297a86e5d76a05c74402021842190e0756ce1993376fc62f906e3ca418d00f972fc17a98e5300a00844808804b84e42b26f05c92208f4b11403c9121ca79b0414e915080140500140488674b82a269480d1de13039011428643485ec87d0240a4240149154492429a9010628d1461503290ee9bcd194a5d6aa1)])))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : ∀ P ∈ p21.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p21 (by decide +kernel)

def p22 : List Part := kids [4480,4192,2320,1036,328] [(290,[],51,0x2896415056a33c360e0006fa06413a1e7020a712d904556fb46cc19bd313c3dd2004812060011b49038b922446694d816c3c78b85ac0045002b86004ab049129c1e1a455688519fd1a42d6ae0a6c6e0bb3ad34a86b308c871048e20f4b32db462d33c92e7a706b7f9d2902dec4c0002804804100522aa165b64c2bab02c9cee991decacdb8d10000120111900d678c028545b178a4015810938d0af8a9ee824008690454104506c0ca3571e21443de2c2887b430036bc68759),(262,[],51,0x1d4c7f841eb05a14bb22478018ad281bb00344986ec0c953cc69cb71045462f940848a10083211ad669526e1a460800521021789ec9002d413a480005ea4010b90980b42c357cf60a42c9b126482e5fc15a02bca7f4910900cd0262a0532608a7249e11f01506ba27f1180db400a00080004003416d6f1bf48d8553e473e4c5c38cc4a715d310c90001900481800d6c496b45185b3b01838518f626da5d97be1436044226810d013217b9025ed32650d705c2715dadb9bff4d),(259,[],46,0x1a2271e5b6901504a2048611006d606145b891b2a31b6d74429deec4cb73024c99038800c448880140480136094352c918688d3404489a0dc905f1bdd1424c6b807766054920f63a2b0e7319d3905bab59a3c87511592c22ea2d738e6db5852e943508040082000201a024f6e5b9268a04d46e5072678d3fa2001e8004200544040e4438674e13b2bdbc9f776d82b6b8241042c08a004524d43886f9abd390a514cf72a32d011e),(208,[],26,0x25ebb72280e47349c0e4f24ce890c5ac0008006d547c05d41598a84e6595e406af7f6d34ac8a410cee19194752483e0bf34c3ffce38a6d0008001a7c06f18b311b08cd73012ac01e144d836441fecfdf6f520a00ab285a84324e34626086),(196,[],26,0x2ba393223209aa703890ddc7b7a726af20040d31087091b70c28124c5039448a227850302c8191e15a4b6997e1055268b23887bacea55c40408182071c15c2b4003c74798002c612ce4608f3d2088d0362f21c202370a6a0a421bc470d500),(194,[],26,0x3293c981024822826012139b22ab6594e50073c0b98203023003a0800093467e88887fa35472837248db418403c21bb9f5ed64930b8f470000004112430b90d290bc2b0e01002901b7818425002c4a70aa80c015e10f888723028d2fd13c2),(176,[],12,0xc9e8be20166055d98022e038a81022ef0328ae4596a6e98db395008512e283b82268d4cdca304a7342396b0),(168,[],13,0x4d6156d442b34fe510a6428240280c9dfef48c7fa78e602c7f70189204454436b3d30047b99eea49550251aea4033b),(164,[],14,0x74d84596c09a0171922f250110070f81c09f4a8d41ac8e656cb467ff5d30400409b37ee7190909c8640043748225639399aa0),(162,[],12,0x2fd1346c0c7fd12300c170a2019524da99b894702fbea2243eb000ad96942f5002e5d6c9f4ac4920435e115),(152,[],9,0x5be1057ac870823744a0afeaa5887901236b7c00fd9f5480568063f103406f091),(148,[],9,0x85024e7e28a42464c443984cae95a17d7c4aee0060a2fc604619c46a029093f52),(146,[],6,0x19a54bce0ad8540741a00b3eaa02e37140e9cc988152),(138,[],6,0x1829548240b802c05195298b390ad74c000ca304439a),(134,[],2,0x2862405a920831f),(131,[],1,0x188c5893),o 84,o 82,o 70,o 67,o 56,o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1036,322] [(289,[],46,0x1d9f0b30da5a0738b2042945e010214a022a6235bef17c25b6c5fcd398082000003003c80e7b24343d0c33529cb750282a22c084270d0300f909dc3b943377626972928e05a1bcfec2d069d9608607313b8c14f2408dc85ebe123704f9075e39908e0021028003415859f4e2a0d5d085d0a7028b47824fca28a98820218890411a61208534273d1d0230bf2d56b746c8490b58580cf2da00081448072c393ace48e0d922e4e440),(265,[],47,0x1287d531840a088000020445ea0c183a3265125e37e215fa61db6fc4f2a60c4010005031a16c46b94181c636b1c4861d511a6100094115802dfb21a77c4945b00bbd40a080716c0a1ea61e411020ae5f7d2d91a25ac60085e91a9a35a350c25bbd4b3db60000000010402d9ebf4b550a3cbb724b92aaba9017454452801030405848275f86574301179016d208dbe22ab13675040040495860c5e511200034c774e7f34673f46b051427a),(208,[],22,0xa159542ac8050058e8e3fedeaf80a10a21324581674d2a2402106cfacf2c553a4b8dd11a08d268d92c0ee15530a5dc800a04189633ac505c00508001a179791696229ad4102964064a0c8c249edf299),(200,[],28,0x679ebe9201513804028829d428061cf42ce081410154e1e1801494b2a62c0205953190f31c588678c80a28d2d674f2d2d43be2b900f7a9e2adc130e00400807c1b44390b6019afb4752400060013ed946393c09d2a7eb48480641da4908603e267417210a48),(193,[],19,0x7990028d628442d81fe61ca02170c010485206000a02128539e03922aa444c0d00b565e770655c1cc408074c20c9c610c3e214b8b0408281042e6f5c21803008e8e230820),(176,[],11,0x6ca0d00553364e001585394ff400173cf1814a644907a53a0017d170dd004880c279ccd864cda652),(168,[],15,0x1a224450674e3b07b6511101dde8a9852c30038b72502410e6d02cc2be24176c0003ee4983442bc880e45009b47196005579534de4013),(162,[],10,0x34804aadf4fc600f18981002f968d0ab13a9a6a9b1b004f2c7bf43710180a130684518fad),(161,[],10,0x17610317428e8002974a8056a06baf7ed140576ea58001f6f34df04f4c8b13dc78010b743),(152,[],6,0x29ac01570e8106c4ed6a0716c723705301b0e78171f1),(146,[],3,0x70e51a237d5ff1ff122282),(145,[],5,0x1d40d2844c760c58abde9e00b82059b907e4c),(138,[],3,0x371f118bd4c981e1128ab0),(137,[0xcba9876542310],1,0x14643028),(131,[],2,0x20d25b8ea334208),o 88,o 81,o 73,o 56,o 50,o 49,o 42,o 41,o 35,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,1036,266] [(261,[],44,0xac840cd4a439d34458de0122ca38121e877cb56699b8612af903ca88002484a1520f00b69562864152191c2d835908416022c84b706858f8f095511d1cc4fe49164184800be55e201e89904b9ba38765daa75a58b6dcad409d08acd63286000801000898df15acf879861576dc300e71110cc066002c4b708117441b00a0690bd3900e7e7b7943289a8046900004000a002408b93a082a15639dc60a1ae745d),(208,[],15,0x263c06035339b98a63b0109d5843bd5d4e456353fa040ab0e5dac284278b5eba0001969e2012375422048024763710d08058c4860459c),(200,[0xcba9875643210],25,0x202d9003aa4a120a105e046247296610000082a17ca1f0851c080510010861d2a120c6699d84c2d6e968181187b7cefc31342fa8e400100122c1c36108070e188edc2600200c7288f24c57ef5729432010d02e0215033103884a7)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : ∀ P ∈ p22.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p22 (by decide +kernel)

def p23 : List Part := kids [4480,4192,2320,1036,266] [(196,[0xcba9875643210],18,0x39cc7243024a0b39c5eef67104012a6647bc400426aab551daeb2a03344b4c95fd94c202e5738800182d79695642a0008a00c41b635c9127483045c20622e038557),(194,[0xcba9875643210],15,0x511501401c0bab0c9164393309a011009062d1d724836ca22a9805be63e8415c200b25a8659013a422130822275c832220b9822721a4e),(193,[0xcba9875643210],8,0x2b820d41f842811c29162bd83ea2443e2a00455ac100d1fdcf4498f711),(152,[],7,0x3c807653d282450056fd7601d1588b114e043c01c955433260d),(148,[],7,0x747805c5b5d448404401c901c1834dc004b1f0053733194d511),(146,[],5,0xc055d16001f4c2216e39811e045ed14102f),(145,[],4,0x340c0a82566e073b10840aa01648),(137,[],4,0x714a13c8076354bfe845605560804),(134,[],4,0x778ea0fe409fa049002004810e12d),(133,[],2,0x96831f2f806398),(131,[],2,0x3973474b51c0f0b),o 88,o 84,o 82,o 81,o 73,o 70,o 69,o 67,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,1036,259] [(208,[],18,0x3a7600104272c27b234b9302045038834a8880042de4c37f7477862000881c0645504a222f30c002035a48444e8f70880b20250636496d074290c74142e3c1f3bfc),(200,[0xcba9875643210],19,0x711f2060209018ace713625815a67009008122610b1196909ad0b1baa9c04e44330cc208f7bfe0e6100040b6b02a6add67db325100040726a9c27552614db082227501fb41),(194,[0xcba9875643210],14,0x2e8d240323e0561e290061a00698d8848cc9972525ad74a72d26d8cee28120804cbc11a5470cd2043d0242f9370202c402fdca),(152,[],8,0x208821b43f00d1f23649f42d515ace533b00c4bc074384bc75228d2dd7),(146,[],6,0x2bb907ec330c605610bd8433b0029ff881e31100ab8a),(138,[],4,0xe52063c0421900e9a017c01682c8d),o 88,o 82,o 74,o 26] ++ (
  kids [4480,4192,2320,1036,208] [(168,[],7,0x7a25028f28ac9c04d294149e1c9a1e4514ac00410ad48cc0cee),(162,[],5,0xfba0e7048c644bec0d1998044c6464f883c3),(138,[],3,0x253f8da854f5b0bd857338),o 131,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,1036,200] [(164,[],6,0xe00cd56094c580447635bd7870118a912b682801632),(162,[],8,0xe401f213b940950a4285586b88731e2c0d00fe02e10eb1805644881298),(148,[],4,0x468b760038f0d8f1a079149206095),(146,[],5,0x7933fc41a3414e3d61e87045c53451b80d26),(134,[],2,0x3ca38991d183f3f),(131,[],2,0x13569a089341369),o 84,o 82,o 70,o 67,o 56,o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1036,194] [(161,[],3,0x387344e201b3c13e0112a6),(152,[],3,0x7009c019bc2ea171816546),o 145,(137,[],1,0x46e523a),o 88,o 81,o 73,o 56,o 50,o 49,o 42,o 41,o 35,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,1036,152] [(134,[],1,0x19763671),o 131,o 84,o 82,o 74,o 70,o 67,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1036,146] [o 137,o 88,o 81,o 74,o 73,o 67,o 25,o 11] ++ (
  kids [4480,4192,2320,1036,138] [(133,[],2,0x32a21093b400ac0),o 88,o 84,o 82,o 81,o 73,o 70,o 69,o 67,o 25,o 22])))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23 : ∀ P ∈ p23.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p23 (by decide +kernel)

def p24 : List Part := kids [4480,4192,2320,1036,138] [o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,1036,131] [o 88,o 82,o 74,o 26] ++ (
  kids [4480,4192,2320,1036,88] [o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,1036,82] [o 73,o 49,o 42,o 41,o 35,o 25,o 11] ++ (
  kids [4480,4192,2320,1036,74] [o 69,o 41,o 38,o 37,o 35,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,1036,67] [o 26] ++ (
  kids [4480,4192,2320,1036,26] [o 21,o 7] ++ (
  kids [4480,4192,2320,328,292] [(208,[],21,0x46f33515c252504cfa959408e910288562a222a58039121213461a69080e004228ab88d9409d0f6a1a1d7b2b60000061dc5b582365791c0e22058e200022457544404122a504c18f150f9ea2),(196,[0xcba9875642310],23,0x4faead00e0a0f03e29527541d56f79810344989859b8a248400c6e0d27b506b34de820621ca20896708278e7853bb5575e3100011d5589004db22275a44140063c2fc62a3f771ee5091531c545015d0f7184f35),(194,[0xcba9875642310],17,0x1f83b44090d5b52e2a670c5a1150402050949ce18007e73744545dd76e7e5c198c7c661f804086d4bdc69197a9010046255400136b5880e084040d04fea3),(152,[],6,0x3bc881e968087d034e089be9df03567140b0c22012a2),(146,[],10,0x1f511a8057f9a6007d052fc402ea23562e22d57ef8e00a012871db412b00571508b9920b6),(140,[],2,0x9d30c5a30b1d10),(138,[],4,0xe50328603c9342041403a00eb4948),(131,[],2,0x28e2ccb7604820f),o 84,o 82,o 70,o 67,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,4192,2320,328,262] [(208,[],21,0xf206c42c021c99c12608920dd89802813a4b1963170bc89700bb389e1c7514e7018ac5388e08888bd65133c6a400804229c2695ac7b2ddb010025520926b01d80140003066320d0ad724418d),(196,[],24,0x1fc6a16251ab9000449e74d970fe91100900aa025e08742908191466e4ebf52f74212f005d59b576628fc745a567876851dfc9000080eb1b2957b0456a7433000082908c1948e66d78c71e21b00016450a84eefdda4ca3),(193,[],22,0x3fc8e4a507014b208f8cf3304ac600a10fd95bc001a614816da0e002f65c5dc5c5d434e806af39ef89e866a5d4ccfa041a024f12afa0195af04b000011fc6f1f54860f6f1c8b1a019085df7cc39d3480),(176,[],11,0x3efa80852924fa00055d13a4037c927c001e9716c598b7a166d32a27080864f1901d44006a0eeb61),(168,[],11,0x7318e6601c4315081c5c5a058d44ffb08279a1047db080c2001333d8241a1c199505b044f317e982),(164,[],14,0x3db91b0000e508d4d000090a58c2129020a4cf00b88b7ff2155545a9c4cf000294d56f17348c0889521a64d9a0000aa707875c),(161,[],12,0x5e410b221e18f74a0b111094c0131ac6cb41e234288cad11048106e718170b116c496e0966000daba38dc2),(152,[],4,0x6a00725034f2f90998513040508ad),(148,[],7,0xbc02279006400404668537cb064f00190ea68040e8a404a2e8),(145,[],5,0x314196934804832a911e71063d01762143d5),(140,[],3,0x27191cd4e18dc13519d395),(137,[],1,0x192ec407),(133,[],1,0x7974466),o 84,o 81,o 69,o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,328,208] [(168,[],7,0x68e23a36641161180c0252a4a000ed00974ba486241f1d07480),(164,[],10,0x382242435ddb30c0c0b3833f0327018e1d67703ca9e030e00017304e645312832732ed86e),(140,[],5,0xcc02c11461177245274dd0cb463020308282),o 134,o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,328,196] [(176,[],7,0x6704a19361bc802803a966b874cf3800fd394003055380e89ed),(168,[],6,0x2281cb4911aa03326012bfcbbc02755980959b40f9cb),(162,[],9,0x1723e2025d7e08fb39c18c3498c0064478f4b40004c424e5332220096ec010c5a8),(152,[],5,0x33819b06ec702603c295b10681025f1458fd),(146,[],4,0x3709824d25c5a9b4d090e0d02183e),(138,[],2,0x1013e4c00073d92),o 131,o 82,o 67,o 56,o 52,o 50,o 44,o 42,o 38,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7]))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24 : ∀ P ∈ p24.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p24 (by decide +kernel)

def p25 : List Part := kids [4480,4192,2320,328,176] [(140,[],5,0x1a116542451832191bf33b00cfc163ad07c09),(134,[],1,0x9484206),o 84,o 70,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,328,168] [(148,[],6,0x30ec0e05e050b810648344a84544c22240a273a13509),(134,[],4,0xf485f0ec28a64a5cf4213a14a2035),(84,[],2,0xa186927201c44),o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,328,164] [(152,[],6,0x9085e5713b204046d6b431e190383830a8473a141f1),(146,[],6,0x1dc08f03c0321427885eb935f313081100fb6ab4005a),(138,[],2,0x2463ca48d220200),(131,[],2,0x3040324ad002083),o 84,o 82,o 70,o 67,o 56,o 50,o 42,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,328,152] [(134,[],1,0x34b2398),o 84,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,328,148] [(138,[],2,0x6934a3ea0b9148),o 131,o 82,o 70,o 67,o 56,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,328,140] [(131,[],1,0x1180f530),o 84,o 82,o 70,o 67,o 56,o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,328,134] [o 84,o 81,o 69,o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,328,84] [o 67,o 56,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,328,70] [o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,328,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,328,52] [o 42,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,328,44] [o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,328,38] [o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,328,28] [o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,328,22] [o 13] ++ (
  kids [4480,4192,2320,268,259] [(208,[],16,0x31af9810412231e0143056528881202095cd201227930f496184d0419d8860665a620000afcb2dac5ff780106603292e9570850410405fdf12b9),(200,[0xcba9875643210],17,0x263fa243aad60a46c7f822c6120050004b80a3178e267aca4b026055e008398ae294319900606944e1c799d1840009e2f83ed9a7e2029a868215da961c9),(152,[],6,0x7160ddc22550015178c8044d1025ca430146e809324),(138,[],2,0x290830c201c8181),o 88,o 74,o 26] ++ (
  kids [4480,4192,2320,268,208] [(168,[],9,0x1a7c40588980030a5c11f37949988996e050a700455e9f4006845be0a5a402b76),(162,[],5,0x2707db2442c9d25b0310e046850f856055ed),(138,[],3,0x52b41a600893a1d388742d),o 131,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,268,200] [(164,[],6,0x2e08d11aa104ea16ff806d3e9b160aa2128e7c0919b9),(162,[],7,0x34d4133d74016494c19211e3b67401411690a64002b837914f0),(148,[],5,0x78ab2f044e5d24b85a48207b0941efb17282),(146,[],6,0x2853c80107405e81c263b9be036c0fa90138262904),(134,[],2,0x23d4999011c8000),(131,[],2,0x187200803623b),o 84,o 82,o 70,o 67,o 56])))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : ∀ P ∈ p25.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p25 (by decide +kernel)

def p26 : List Part := kids [4480,4192,2320,268,200] [o 52,o 50,o 42,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,268,194] [(161,[],4,0xc82d8026f0d08e47a0f291227180b),(152,[],3,0x6420010b29093e000d5a16),o 145,(137,[],2,0x6c3c90da603330),o 88,o 81,o 73,o 56,o 50,o 49,o 42,o 41,o 35,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,2320,268,152] [(134,[],1,0x810611),o 131,o 84,o 82,o 74,o 70,o 67,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,268,146] [o 137,o 88,o 81,o 74,o 73,o 67,o 25,o 11] ++ (
  kids [4480,4192,2320,268,138] [(133,[],2,0x62c63b31f171c),o 88,o 84,o 82,o 81,o 73,o 70,o 69,o 67,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,268,131] [o 88,o 82,o 74,o 26] ++ (
  kids [4480,4192,2320,268,88] [o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,268,82] [o 73,o 49,o 42,o 41,o 35,o 25,o 11] ++ (
  kids [4480,4192,2320,268,74] [o 69,o 41,o 38,o 37,o 35,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,268,67] [o 26] ++ (
  kids [4480,4192,2320,268,26] [o 21,o 7] ++ (
  kids [4480,4192,2320,208,168] [(134,[],1,0xb06b859),o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,208,140] [o 131,o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,208,76] [o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,208,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,208,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,2320,208,28] [o 19,o 11] ++ (
  kids [4480,4192,2320,200,164] [(146,[],2,0x34419334111306c),(131,[],1,0x24ab574),o 84,o 82,o 70,o 67,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,4192,2320,200,148] [o 131,o 82,o 70,o 67,o 56,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,200,134] [o 84,o 81,o 69,o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,200,84] [o 67,o 56,o 50,o 44,o 42,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,200,70] [o 56,o 52,o 49,o 44,o 41,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,200,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,4192,2320,200,52] [o 42,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,200,44] [o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,200,38] [o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,2320,200,28] [o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,200,22] [o 13] ++ (
  kids [4480,4192,2320,152,134] [o 84,o 81,o 76,o 73,o 69,o 21,o 13] ++ (
  kids [4480,4192,2320,152,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2320,152,76] [o 67,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,152,70] [o 37,o 21,o 13] ++ (
  kids [4480,4192,2320,152,22] [o 13] ++ (
  kids [4480,4192,2320,140,131] [o 88,o 74,o 26] ++ (
  kids [4480,4192,2320,140,88] [o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,140,82] [o 73,o 49,o 42,o 41,o 35,o 25,o 11] ++ (
  kids [4480,4192,2320,140,74] [o 69,o 41,o 38,o 37,o 35,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,2320,140,67] [o 26] ++ (
  kids [4480,4192,2320,140,26] [o 21,o 7] ++ (
  kids [4480,4192,2320,88,70] [o 52,o 49,o 44,o 41,o 37,o 21,o 13] ++ (
  kids [4480,4192,2320,88,52] [o 19,o 14,o 11] ++ (
  kids [4480,4192,2320,88,44] [o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2320,88,38] [o 21,o 13] ++ (
  kids [4480,4192,2320,88,22] [o 13] ++ (
  kids [4480,4192,2320,76,67] [o 42,o 26] ++ (
  kids [4480,4192,2320,76,42] [o 25,o 22,o 21,o 7] ++ (
  kids [4480,4192,2320,76,35] [o 26] ++ (
  kids [4480,4192,2320,76,26] [o 21,o 7] ++ (
  kids [4480,4192,2072,2054,336] [(296,[],36,0xa3069f35511485d00fecb282fb0cb0e4f8c78bb4b446621088806444837718240c627902c202041a11c997045ac132892d402ce008c3aa33a0f21cd411051c9f9371c0e54405d6158ff8b1493004000080bb8f0826c5d34d071fed867392d100409100a06004a98a1eba2a5f3b2763f953e4511244c08840093e9ab6019b90e64b868)]))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : ∀ P ∈ p26.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p26 (by decide +kernel)

def p27 : List Part := kids [4480,4192,2072,2054,336] [(292,[0xcba9658743210,0xcba9657821430],37,0xf02d3a9b13b1653411421456583644d0faaa06ef42ed26108801062172b6c14a7104ad260454100984051329334d0037a72ae505f7f4efc231191cd2e42617d069507467b6bbb40993905ce01c178800000000203815cf499b322c4b4e52753121010428201a21ca90412ea87181a9d419fb9aec95200e521a168b88285bddde8c455416ead1),(289,[0xcba9658743210],30,0x1b5b6464a9a56900114a42a07cdf516bd945d05804202207a60b5a7901c1030120fce092440793c2d9cac310a40546424bfae0470e93a7978414db7c658b1b4e02001083d45f201c5c1cd34006685390000159bb656812230f0a741ee2cd0031006a8a2094091eabf95090a981),(268,[0xcba9658743210,0xbca9432178650,0xbca9432156870],5,0xd0da3e492c12578503eb10422bc88174087d),(265,[0xcba9658743210,0xbca9342187650,0xbca9213487650,0xbca9342187560,0xbca9213487560],6,0xa24677111ae0e43ee7308abdd80c2930221ee128689),(261,[0xcba9658743210,0xbca9342187650,0xbca9213487650,0xbca9342187560,0xbca9213487560,0xbca9342156870],2,0x26504544d311d37),(176,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(168,[0xcba9658743210,0xcba9785634210,0xcba9567834210],0,0x0),(164,[0xcba9658743210,0xcba9785621430,0xcba9567821430],0,0x0),(161,[0xcba9658743210,0xbca9342187650,0xbca9213487650,0xbca9342187560,0xbca9213487560],0,0x0),(145,[0xcba9658743210],0,0x0),(140,[0xbca9342156870,0xcba9658743210,0xbca9342178650],0,0x0),o 137,o 133,o 21,o 13] ++ (
  kids [4480,4192,2072,2054,321] [o 161,(145,[0xbca9342178650,0xbca9342178560,0xbca9214387650,0xbca9214387560],0,0x0),o 21] ++ (
  kids [4480,4192,2072,2054,273] [o 137,o 133,o 69] ++ (
  kids [4480,4192,2072,1044,530] [(336,[],87,0x5ad285b395047ec60f23148a04445a6852bb5a204596285102430f5a080b903451f5b4a184fe1be6baaf18cf67347fc49f9338ca59cd2b3481240080d02d028330011621a36ab6462438d00c530cd342451c84423421358c9398c01b20c0b21824208600040dc03252884a02180a90eddd0f0032a4fa9d3591f809213eb26455848046457073419ab4e75de1037aa01ad201050004e10581eeff0db7d9bd1e9d9c5170bc44dc34ba6e97efb54324267919b896061d1f28dd1a0000841022001100400400f6f6625e29df9cca6476966554eebf21d313de3bed3cb3f04b4ee8917055d60b55a09000490003a425219c148e46db00003881b11cc5495920c002669063406087536f85a95d4ddba6b8b5f50234a94951089800190021a014840c442c4b4b412725e318b18f91d8e48ba06564238a21a1a8990d2e2a7be),(328,[0xcba9786543210,0xcba9875643210,0xcba9785643210],55,0x71df36c980b6e4840c0f04c4090c22a5c04436ad41d6d1454c0bd583c59fa63ad72d00000c001108030c55456cc8cef1c5c90964298af2092448f030812344876e028a0828a591539baa9f9ce44400b2b64688514cc59003c26b2fc19ddc66d0154b3b321e110a2b05a82c95dce372ffa0c1ddbb5500008000020001a82065dff9ad41288df8d896767769419bc0efc8f410000200001086565919899d94e5b3e5404028958325c6bac1584802a830c24820d17aab927060bc17335fa4c4dc66829374e2083bdb0),(321,[0xcba9786543210,0xcba9875643210,0xcba9785643210],14,0x1999303235360b0352012d7b4e801e00840bf229164baaa98ea839d823b800065fcea7bd4a4020b12224e7bc001d1d889c3490),(273,[0xcba9786543210],14,0xd4709700821efe1a1132a32404544c1800ac6e513f3508e64eb4e694ea70880803b54a00f400a56c3c66ea03648004890dc95),(268,[0xcba9786543210,0xcba9658743210,0xcba9657843210],7,0x69082901f0092b18060ce6027d7398219d1ad00b29adc040251),(265,[0xcba9786543210,0xcba9658743210,0xcba9657843210,0xcab9786542310,0xc9ba876541320,0xc9ba658741320,0xc9ba657841320],0,0x0),o 14,o 13] ++ (
  kids [4480,4192,2072,1044,524] [(336,[],72,0xeb4ab20e7735682a2df4a8008d3088040b800a5379428d507ba073321482e091a4479ae2f566dca2cfaba4c14802000f11818680ad02148c406236597f0079b802e04052190752f10168400c22510110c4c2153a30c808008d18f135d07c4b708c7626916426d1085e74427ec003482a528dd101c140dc6135b86106211ba296fcb47baa19f1f8f372d6fbdd2adbe165b29e5c51544729c73500c101000584400000f8106430007ab55230783e2282da092e1e14da002afb902995c79080aa183601012040083414a0014802d89e43024144807476d8b36360fe97244298b581f9810180080001f8025026f60f46f4a603150a042a57433b89481922cd983d1c61f8267934),(322,[0xcba9786543210,0xcba9875643210,0xcba9785643210],21,0xfadd3855812952c616939342540100045628701587826480c89b7469f6aa080aaf5fabc8df6020a55e7a97cef010003b250fa3b2f55ed7614084b192e50415a5b8501005cb3ad1782421d81e),(274,[0xcba9786543210],14,0x2457232e300dfd1e3d4022996180c002fe007fc881752878ec3088d32f0a0003efb97ccb968009b516f618cf0f12c3b54ebe1c),(259,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),o 19] ++ (
  kids [4480,4192,2072,1044,522] [(336,[],75,0x2dd306ab293337a22a5a422951358c0126931c078ad5d044110b25980a3a04f502f3b544c4a0b29856a1bf5cf3e6f62120440001000007740883765d01507e25016719368b31f3f00b600b58808461202c82e58c00a0a513483061210c5d7d2e1a5f27c272e51d981d93003b15ae7a6132688de14e5941848b4a2f65e25f04120438283c1b5a4576e08506a33daa0919ab9e689261ee7482385555ab37715c100000012500008010000d88c89159c1441d447e9e7ca82126c4f11e823181dd401a0fa932825000a100009419c00210a3428d7ac114419496acbd59aefd2a80b7e3a9ad87f9ee8f6986b280312a024a2c80244225698a9fb008240146ab77310dd3fd44a25b4e60c464db88ec08d0561d),(324,[0xcba9786543210,0xcba9875643210,0xcba9785643210],41,0x158b1a22531b00720840102c0480d091dda3acedaf296d91fe92c0116000020c200fb4390ca106c9a23101d10206a35c1066bc7c451997e4d182a8cd909230062205fc5ffdc4085e87c4a844ed1fe027b7d1ef9e54e207001200000c37208345d0000a145fb0ede928c3e050004305400669000c5062296c082d302e9f1acff7c46026210408440887708318e779673c620501000),(321,[0xcba9786543210,0xcba9875643210,0xcba9785643210],17,0x362e8524152518684dc755142114a0226111343205c361c89c5b302d8506485f45416cc500002c6697a8fbd724009103b0db5814fe143055e499523377d),(274,[0xcba9786543210],13,0x31f01b4b23c77f18030064f81b918213d4f8727004a4e00d6f3bd110024f42f207394c019ea4e96e3c3092520acbab),(273,[0xcba9786543210,0xcba9658743210,0xcba9657843210,0xcb9a876534120,0xcb9a786534120,0xcb9a658734120,0xcb9a657834120],0,0x0),(262,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),(261,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),o 19,o 7] ++ (
  kids [4480,4192,2072,1044,515] [(336,[],73,0x169b3b4b633f00e64faa0b0c401500406004881838c1f02d42cd9591b1433fc2209951769af0e18be1187f2008ce10028604029061600055a6a4ac7223404fb3a3665e5c610923830f11251542320002493006607414863e660003be370450822f387db4a61a14b40c10c5e4929e22198404d78109b323ad2299008f9ffa461a3df83a6469657e220e5d898ee8d25fa0a4dd249fad43c1e70537314000000000001100000877cca7f76a044d33132ff399e0ecf20428349bfd8621796cc28eb42804269000084100006969e42564a89c434c45a602025ef8c53cbdbef929643545ad66cc6208202a10008102ac40f309c8e60fa078a1090c3140374d10b452e046db8fe824c6e1e618),(328,[0xcba9786543210,0xcba9875643210,0xcba9785643210],51,0x6876c58c0c38dab82f761891ba20ea110465c0bd7f29fe0644f9eacf1b85d8930a000e844000169348265671180675c18862c0808430a40627872268a972310f99ab1935fdd81c4991880e65d26ce8469f537c8eabf508c038942ec373c49d7a1b3815931e4f6f86f73c6cd940084000882001d89779a2e2746d06d26c9c6a6ab09fee38efd28215082200220c8514d39fd12023ab05436d406962832d4e69201d218818c4d3c05244a045602e88fa579c9c11c801b00f7812),(322,[0xcba9786543210,0xcba9875643210,0xcba9785643210],29,0x16a7fd2658e0745c00381814bd00e0216897d0040084f71520c044cd000f060396838643062b8be51d620b1914fb393ed41f3972fc410fbd474b3d58bf61000010006cfe6f38a440f9277b9e7308a0200322e44e010706f4e296b4c151004834359ca03128acfb4cea8),(274,[0xcba9786543210],16,0x97a84082225c164f10658083172c6a40985c23a1f1d39037170444e837f92a479b4b002093484185cd4d989443220128ec219081097a0d2a7325),(268,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),(266,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),o 14] ++ (
  kids [4480,4192,2072,1044,336] [(296,[],44,0x3e2a415220d046494150505a09014ad0b78bf9ed6ae85a9f12e4345000a9a04746f3f501c883883a5011100880007082a98238b0301060636a4c9081f0c91e762c80b74552c13d1f1d8113a868683641a9503a46d222ee0bc1c592f53a4031094020012c6009ec0386846489460c0445229864000009400204e444698f80962f601e98a0f5f80e247d209622084008848d16490165f49a506c17d40b035357b),(290,[0xcba9658743210],38,0x31e0911fae128228418381a04ec02e0b21fa6c8ec53e9490d0900102143895abe232462143403a0c14018b07c400e0b68f3333487c7028070c821b1500645862f28915e4d14055e296c2456e91bd76eb82220600703002e5503151041cf84424001b2074804090006c28741940a77b947e195ffab59a2c426a00408a9612c620f2984a4b806b8bcb5d8),(268,[0xcba9658743210],23,0x409d300b092000ac81bd88b33b30e044020d745aaa0b4004011612a0d240094904971e5ad58240e40529065567426b224c4384204024aa60204423cadd090424c09581c86833a7642f6101013956c7ffd664107),(266,[0xcba9658743210],25,0xd0de2f22381c4a6001d957050fab05c006100614d4795c4240e01048817489732311c155429915116b9e3242d975c0040e0676838500100556c2f10763ea0f81c9508000012eb88c118bb476ad780081445a3100fd13cce22c532),(259,[0xcba9658743210],4,0xb221e203c005b8904312450075e),(176,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(168,[0xcba9658743210],2,0xc294023c2f314b),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11] ++ (
  kids [4480,4192,2072,1044,328] [(292,[0xcba9786543210,0xcba9785643210],36,0x9cfaf02970434200072b48d5c40306c7b3ce339fd98bd4200010823c64ae65485e6aa84804001882162856270a64d164ded330394e12f5b839267cecce5cd91d0405395f090fa57d7e3f59b6f010000000ca8ad898c908e05dd9babe6774c08804d441f428809aed53f121989024fc15924622231609101400988a480c30bd5b9a700),(290,[0xcba9658743210,0xcba9785643210],27,0x6d347c10480c491290360d56221a8be9782900103ad63d5b416b2c44800eb60ad6219bcd5ce96d16965e1e826e55a2355946a0be14d4be518da0040001537c0695ca0761e5e9cf01210234d255b9a960045d3a1ff2404248209500d3e39391821d55),(274,[0xcba9658743210,0xcba9785643210],24,0xc610abe109631aa00899130ff8998ac0010030ceea018454856343581cb8c06b123052691e625061acae351ed4d2bed7662bcb038030680308f82505b83dc8022030a5180bd11d0c6dc26c940e2601d1116add0cd10108),(262,[0xcba9658743210,0xcba9785643210],12,0x452068f161529ba42034a9112061d9b1970a1e66303a05e290a0a8d00710c12083414a58d5b009d943f0945)]))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27 : ∀ P ∈ p27.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p27 (by decide +kernel)

def p28 : List Part := kids [4480,4192,2072,1044,328] [(259,[0xcba9658743210,0xcba9785643210],4,0x7817c5020fae06cf80b0d16282d51),(168,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(164,[0xcba9658743210,0xcab9785642310,0xcab9567842310],0,0x0),(162,[0xcba9658743210],0,0x0),(146,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),(134,[0xcba9658743210],0,0x0),o 131,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2072,1044,322] [(289,[0xcba9786543210,0xcba9785643210],14,0xd3c553cab0ec3478c25d208252200128c00f24ba371d528eb268800a8fa020243885268495c0087e837d029871402a859580a),(273,[0xcba9658743210,0xcba9785643210],13,0x1beb249ec811fa84c0283a3025992820169bc9629b78237eb90b620990034dd090db12084e3d61ebf1952b04a6fe4d0),(268,[0xcba9658743210,0xcba9785643210],6,0x32f4076601b2809681d847de192034c5012b89529225),(265,[0xcba9658743210,0xcba9785643210],3,0x18138d84c695b1190088aa),o 162,(161,[0xcba9658743210,0xcba9785643201,0xcba9567843201],0,0x0),(146,[0xcba9658743210],0,0x0),(145,[0xcba9658743210],0,0x0),o 140,(138,[0xcba9658743210],0,0x0),(137,[0xcba9658743210,0xcab9876542310,0xcab9658742310],0,0x0),o 131,o 19,o 14,o 13,o 11] ++ (
  kids [4480,4192,2072,1044,274] [(268,[0xcba9786543210],8,0x8a42b479fe001284408fb1905da23028d20073caf5402abbfead528904),(265,[0xcba9786543210],9,0x16f0829b37dd20cb821a1012ab8a6fc43287741002e8873dc11a041de200e13243),(145,[0xcba9786543201],0,0x0),(140,[],2,0x36242085424076c),(138,[],2,0x1441932143f3725),(137,[0xcab9876542310],0,0x0),o 131,o 81,o 76,o 74,o 73,o 67,o 14,o 13,o 11] ++ (
  kids [4480,4192,2072,1044,268] [(259,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),(138,[0xcba9658743210,0xcba9657843210],0,0x0),o 131,o 74,o 67,o 19,o 11] ++ (
  kids [4480,4192,2072,1044,266] [(261,[0xcba9786543210,0xcba9658743210,0xcba9657843210],0,0x0),(137,[0xcba9658743210,0xcba9657843210,0xcba9786543201],0,0x0),o 134,o 133,o 131,o 73,o 70,o 69,o 67,o 19,o 13,o 7] ++ (
  kids [4480,4192,2072,1044,259] [o 14] ++ (
  kids [4480,4192,2072,1044,19] [o 14] ++ (
  kids [4480,4192,2072,1030,336] [(296,[],34,0x3ba8f7f1f00720e01a64338531286c71e231a130d3f908102160a51944a04524a08064083000264ce20065e1a82f080e6884efb8a58260861df0d15e41326a4f42065e78095c315aa0000423122fe070335b2cb5ced02eeb51100800000d110efba84a798a670801ba46d02982009a418c40499a8bb97b1841b77d0),(292,[0xcba9658743210,0xcab9657821430],36,0xa3e2f94fb228441941dc12a063c5092be31d69cca581a23280d010145470f2a401392f4b128d080444942e1303d95e6c4fe8a2b27a07a9c3dae4236e03c46d0be692ee3a7cb8490472e2f482b100000400ea0641bb607c216838a8c4c09cf8023180426494a428d5d0c81d80c91f3e0f4b27003883040fb8318add33f7bd1b86f8a0c),(289,[0xcba9658743210],28,0x7ce0a0b9040c2e4100351cd532195827bdc880420064535e54610d732a100a2500c15d091a01c4c102e1a6a0b1e3b701ceb630a5e9930864e6d179d0000880681405b8f78474c269115512d440a0c0b832652ba51528a592001935dd586803edaaac44c4043),(268,[0xcba9658743210],23,0x69dc294343db48404aed545e273f48b1882294a5100946033031f1088d2cc630821dbe3b0b064609a8f144204c005f437f408210424190f120049a8f00b8009e0b82e11a4c3e371d6a8105203c310fdc40e8f72),(265,[0xcba9658743210],15,0x3ae74030590b08bed320220d136455942f0081d7a44624f2d08a2f6ad1eb8705000096d8199fe7a0000f2096cec95825462461b106906),(261,[0xcba9658743210],8,0x868850c0f688406712802db288622cc16e2648c998201892ff05429740),(176,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(168,[0xcba9658743210,0xcba9785634210,0xcba9567834210],0,0x0),(164,[0xcba9658743210,0xcab9785621430,0xcab9567821430],0,0x0),(161,[0xcba9658743210],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210],0,0x0),(140,[0xcba9658743210],0,0x0),o 137,o 133,o 21,o 13] ++ (
  kids [4480,4192,2072,1030,321] [(276,[0xcba9786543210,0xcba9785643210],11,0x2daadc046d93ba051140020037f819f85202ac964f7187a010a03f8cf6400048e418cd88041d4929),o 161,(148,[0xcba9658734210],0,0x0),(145,[0xcba9658743210,0xcba9876534210,0xcba9658734210],0,0x0),o 21] ++ (
  kids [4480,4192,2072,1030,276] [(266,[0xcba9786543210],7,0x4aa8a29386a20551590f89c10949ca20294250104ce6110daa7),(265,[0xcba9786543210],10,0x1f61cd088aef70c086d0932a27526f6d4c8869031a91220360e3302321fc0742c1075301c),(146,[0xcba9786543120],0,0x0),(145,[0xcba9786534210,0xcba9786534120],0,0x0),(138,[0xcab9786512340],0,0x0),o 137,o 82,o 81,o 74,o 73,o 19,o 11] ++ (
  kids [4480,4192,2072,1030,273] [o 137,o 133,o 73,o 69,o 13] ++ (
  kids [4480,4192,2072,1030,21] [o 11] ++ (
  kids [4480,4192,2072,336,296] [(262,[],27,0xb631df32406011a7510790e5bced12bfd0000c011dbe3aa76f48cc7d045430113563469435d587d3ce02897a3bece071a428fe8d3cd13975dc00480009d23e465811a56e81dda0c103e0654500b471804130fc3f2142316847294018bfb814706fc),(200,[0xcba9658743120],7,0x448e4139001c9402d13eb7905f7fea00f704000a56e48001228),(196,[0xcba9875634210],12,0x7d4ecc023238f95100e4ac76240402b7516dc8050829fefc65400097e294641000ffc92cad611ae818ed484),(148,[],4,0xb405d2d1347e41b0a2d194a1b906c),o 134,o 76,o 70,o 22,o 7] ++ (
  kids [4480,4192,2072,336,292] [(266,[0xcba9658743210],28,0x4696699dda8c420054398b7afcbad842d1cc80280326e129402486dc548401a0039b21793e0167230aaaa9cf80cc1536159f964f4a9e817919f8115880081051714ed66eb481409e7e34060880b11255bbe9b7194b6d200021e021bd81a0afe34dd5fd88dd2),(259,[0xcba9658743210],25,0xd87f5c1413c254b0103184c331a9ecabf3a282060a2d000102b0090e22626015f74b2b02e4c9eaac00098463c6c7400a9af3908aae0000001c060a5f1381a8c67b08408822c228650cdda2f1843c8884400bad900d566fff01d1a),(196,[0xcba9658743210],5,0x10019b90681248c1456dc581d8d02c2745be5),(194,[0xcba9658743120],4,0x208ce832e1ec1787f0f10d22100b5),(176,[0xcba9567843210],3,0x7573002bca55f8830a8878),(168,[0xcba9567834210],0,0x0),(162,[],6,0x18540b59021262019e0253730701fbb4202d9d423e60),(148,[],3,0xe2a895403531c490f4011)])))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : ∀ P ∈ p28.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p28 (by decide +kernel)

def p29 : List Part := kids [4480,4192,2072,336,292] [(146,[],3,0x21f889140bc29c08114475),(140,[],3,0x57021946898b61785068b9),(138,[],1,0x6658593),(134,[],1,0xb2c445a),o 131,o 76,o 74,o 70,o 67,o 50,o 42,o 35,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2072,336,268] [(259,[0xcba9658743210],19,0x61eba22b019086161754886d010818d22629041a0214b2b018252d0c596c5c5b5e541560d83eafa28400060dac2c362555f0000029f953f3db7126b48df90640884c8da26b),(176,[],7,0x15413d33f26a12001e08a8675a5675004f5ee00ccc7d003c9af),(168,[],8,0x5430c67bb520ca840473190844252872fe00ce53aa0492d1e010636ab3),(164,[],7,0x4c34850972137490c006afb04a913905570ed909424f5242527),(162,[0xcba9658743120],1,0x5881406),(148,[],3,0x5840620033a4812d42d1b9),(146,[],2,0x14e80c66a1f0111),(138,[],1,0x1a756117),(134,[],1,0x586b59a),o 131,o 74,o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2072,336,262] [(176,[0xcba9785643210,0xcba9658743210,0xcba9567843210],0,0x0),(168,[0xcba9658743210,0xcba9785634210,0xcba9567834210],0,0x0),(164,[0xcba9658743210],2,0x3ca208b5c394366),(161,[0xcba9658743102,0xcba9658743012],0,0x0),(148,[0xcba9658743210],0,0x0),(145,[0xcba9658743210],0,0x0),(140,[0xcba9658743120],0,0x0),o 137,o 133,o 69,o 52,o 49,o 44,o 41,o 37,o 21,o 13] ++ (
  kids [4480,4192,2072,336,176] [o 22,o 14,o 7] ++ (
  kids [4480,4192,2072,336,168] [o 22,o 7] ++ (
  kids [4480,4192,2072,336,164] [(146,[0xcba9658743210],0,0x0),(138,[0xcba9658743210],0,0x0),o 131,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2072,336,148] [o 138,o 131,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2072,336,140] [o 131,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,2072,336,134] [o 37,o 21,o 13] ++ (
  kids [4480,4192,2072,336,22] [o 13] ++ (
  kids [4480,4192,2072,324,290] [(273,[0xcba9786543210,0xcba9785643210],18,0x235be80210ce11933fc5df2300000fa78313ec8a604c054f8ea104488f241580eb5353468d5ea00010cb98baac6f00b3881904008478774dac8624847614c047220),(194,[0xcba9785643210,0xcba9658743210],3,0x16a1a8e291791d93140c8),(193,[0xcba9875643120,0xcba9658743201],2,0x207941623209384),(148,[],3,0x4729130cdcba0801123178),(145,[0xcba9876534210],0,0x0),o 134,o 133,o 82,o 81,o 67,o 22,o 21,o 7] ++ (
  kids [4480,4192,2072,324,274] [(265,[0xcba9658743210,0xcba9785643210],12,0x29c2a0855325b3f0002f5960808355f9868cb83968de2f296b6510ae1a822c50009d4413721018b65a54349),o 164,(162,[],6,0x22720734330c450bb414a60ace80105e020c4105a764),(161,[0xcba9658743201,0xcba9658734201,0xcba9785643102,0xcba9567843102,0xcba9785634102,0xcba9567834102],0,0x0),(148,[],4,0x3612e16a0f11da97f284c017a4ac0),(145,[],2,0x3d1e786f2c2a0a),(140,[],1,0xa96d055),o 138,(137,[],1,0x14842315),(134,[],1,0x1131843),o 133,o 131,o 81,o 74,o 73,o 67,o 52,o 49,o 44,o 42,o 41,o 38,o 37,o 35,o 21,o 14,o 13,o 11,o 7] ++ (
  kids [4480,4192,2072,324,259] [o 164,(162,[0xcba9658743210,0xcba9785643120,0xcba9567843120],0,0x0),(148,[0xcba9658743210],0,0x0),(146,[0xcba9658734210,0xcba9876534210],0,0x0),o 134,o 52,o 50,o 38,o 22] ++ (
  kids [4480,4192,2072,324,164] [o 22,o 19,o 7] ++ (
  kids [4480,4192,2072,324,162] [o 22,o 21,o 7] ++ (
  kids [4480,4192,2072,324,148] [(138,[0xcba9658743210],0,0x0),o 131,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,2072,324,146] [o 137,o 133,o 49,o 42,o 41,o 38,o 37,o 35,o 21,o 14,o 13]))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29 : ∀ P ∈ p29.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p29 (by decide +kernel)

def p30 : List Part := kids [4480,4192,2072,324,146] [o 11,o 7] ++ (
  kids [4480,4192,2072,324,134] [o 37,o 35,o 21,o 19] ++ (
  kids [4480,4192,2072,324,131] [o 22] ++ (
  kids [4480,4192,2072,324,22] [o 13,o 11] ++ (
  kids [4480,4192,2072,276,266] [(146,[],2,0x34121da836349c),(145,[0xcba9876534120],2,0x24ac271b5090746),o 134,o 133,o 82,o 81,o 70,o 69,o 19,o 7] ++ (
  kids [4480,4192,2072,276,259] [(146,[0xcba9786543120],2,0x4d30872e1a1794),o 140,(138,[],3,0x5440a8628e4a91f8197142),o 134,o 82,o 76,o 74,o 70,o 14] ++ (
  kids [4480,4192,2072,276,146] [o 81,o 76,o 73,o 70,o 69,o 14,o 13,o 7] ++ (
  kids [4480,4192,2072,276,140] [o 82,o 70,o 67,o 19,o 7] ++ (
  kids [4480,4192,2072,276,138] [o 82,o 81,o 70,o 69,o 19,o 7] ++ (
  kids [4480,4192,2072,276,134] [o 82,o 81,o 76,o 74,o 73,o 69,o 67,o 19,o 13,o 11] ++ (
  kids [4480,4192,2072,276,131] [o 82,o 76,o 74,o 70,o 14] ++ (
  kids [4480,4192,2072,276,82] [o 14,o 13,o 7] ++ (
  kids [4480,4192,2072,276,76] [o 19,o 7] ++ (
  kids [4480,4192,2072,276,74] [o 19,o 7] ++ (
  kids [4480,4192,2072,276,70] [o 37,o 35,o 19,o 13,o 11] ++ (
  kids [4480,4192,2072,276,67] [o 14] ++ (
  kids [4480,4192,2072,276,19] [o 14] ++ (
  kids [4480,4192,2072,262,133] [o 67,o 19] ++ (
  kids [4480,4192,2072,262,69] [o 19] ++ (
  kids [4480,4192,2072,262,21] [o 11] ++ (
  kids [4480,4192,336,296,262] [(200,[],10,0x2512124bc1ae1e50690a05809ccf316369a8eab5a36001d04d09b4406f3b07c090501d259),(196,[0xcba9875634210],12,0xd2a89516ac1c64a8003ff546e481330249d873460a24f5c41cd080456f11945c2018339b6386c403846a9ae),(193,[0xcba9875634210,0xcba9658742103,0xcba9658742013],2,0x33c407832858522),o 152,(148,[],3,0x43af0cc7d07f828003318a),(145,[0xcba9875634210],0,0x0),o 133,o 76,o 73,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,336,296,200] [o 176,(164,[0xcba9658743120,0xcba9786514320,0xcba9657814320],0,0x0),(148,[0xcba9658743120],2,0xf90f712918424),o 134,o 28,o 22,o 14,o 7] ++ (
  kids [4480,4192,336,296,196] [(162,[0xcba9658741320,0xcba9657814230,0xcba9786512430],0,0x0),(152,[0xcba9658741320],0,0x0),(146,[0xcba9658742310],0,0x0),o 138,o 131,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,4192,336,296,152] [o 134,o 76,o 70,o 22,o 7] ++ (
  kids [4480,4192,336,296,148] [(138,[],1,0x964c278),o 131,o 76,o 74,o 70,o 67,o 50,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,4192,336,296,134] [o 76,o 73,o 69,o 28,o 25,o 21] ++ (
  kids [4480,4192,336,296,76] [o 67,o 52,o 50,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,336,296,70] [o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,4192,336,296,28] [o 19,o 7] ++ (
  kids [4480,4192,336,296,22] [o 13] ++ (
  kids [4480,4192,336,268,259] [o 176,(168,[],7,0xa803c01c1807808418eb017b1f6f100e817e802cfc30a89145),(152,[],2,0x19a3a1a57243b97),o 138,o 74,o 56,o 42,o 26] ++ (
  kids [4480,4192,336,268,176] [o 138,o 131,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,4192,336,268,168] [(148,[0xcba9785634201],0,0x0),(146,[0xcba9785634021],1,0x40d7081),(134,[],1,0x16020133),o 131,o 74,o 70,o 67,o 52,o 50,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,336,268,162] [o 137,o 73,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,4192,336,268,152] [(134,[],1,0x86d1004),o 131,o 74,o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,336,268,146] [o 137,o 74,o 73,o 67,o 56,o 49,o 42,o 41,o 35,o 25,o 11] ++ (
  kids [4480,4192,336,268,138] [o 133,o 73,o 70,o 69,o 67,o 56,o 52,o 50,o 49,o 41,o 38,o 37,o 35,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,336,268,131] [o 74,o 56,o 50,o 42,o 26] ++ (
  kids [4480,4192,336,268,74] [o 25,o 22,o 21,o 7] ++ (
  kids [4480,4192,336,268,67] [o 26] ++ (
  kids [4480,4192,336,268,56] [o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,336,268,50] [o 41,o 25,o 11] ++ (
  kids [4480,4192,336,268,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,4192,336,268,35] [o 26])))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30 : ∀ P ∈ p30.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p30 (by decide +kernel)

def p31 : List Part := kids [4480,4192,336,268,26] [o 21,o 7] ++ (
  kids [4480,4192,336,176,28] [o 19,o 11] ++ (
  kids [4480,4192,336,168,28] [o 19,o 7] ++ (
  kids [4480,4192,336,168,22] [o 13] ++ (
  kids [4480,4192,336,152,134] [o 52,o 49,o 44,o 41,o 37,o 21,o 13] ++ (
  kids [4480,4192,336,152,52] [o 19,o 14,o 11] ++ (
  kids [4480,4192,336,152,44] [o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,4192,336,152,38] [o 21,o 13] ++ (
  kids [4480,4192,336,152,22] [o 13] ++ (
  kids [4480,4192,336,140,131] [o 42,o 26] ++ (
  kids [4480,4192,336,140,42] [o 25,o 22,o 21,o 7] ++ (
  kids [4480,4192,336,140,35] [o 26] ++ (
  kids [4480,4192,336,140,26] [o 21,o 7] ++ (
  kids [4480,4192,280,262,148] [o 138,o 137,o 82,o 81,o 74,o 73,o 19,o 11] ++ (
  kids [4480,4192,280,262,145] [o 84,o 76,o 73,o 69,o 13] ++ (
  kids [4480,4192,280,262,84] [o 74,o 73,o 50,o 49,o 42,o 41,o 19,o 11] ++ (
  kids [4480,4192,280,262,81] [o 41,o 37,o 13] ++ (
  kids [4480,4192,280,262,21] [o 11] ++ (
  kids [4480,4192,280,148,82] [o 49,o 44,o 42,o 41,o 35,o 14,o 13,o 11] ++ (
  kids [4480,4192,280,148,76] [o 35,o 19,o 11] ++ (
  kids [4480,4192,280,148,74] [o 38,o 37,o 35,o 19,o 13,o 7] ++ (
  kids [4480,4192,280,148,67] [o 14] ++ (
  kids [4480,4192,280,148,19] [o 14] ++ (
  kids [4480,4192,280,134,84] [o 42,o 41,o 19,o 11] ++ (
  kids [4480,4192,280,134,81] [o 13] ++ (
  kids [4480,4192,280,134,21] [o 11] ++ (
  kids [4480,4192,280,84,19] [o 14] ++ (
  kids [4480,4192,280,70,21] [o 11] ++ (
  kids [4480,2368,1312,784,224] [(152,[],29,0x1b14229660d4c7d4c801c170849cb24352bef8568101994072914855b21026ca005a81a8d5bb1bcd03520640b1a458ae73ee40e218694c6116eebb324db300040201854c0b17484e48013108a29180626b73cccd4385861daf5e983007c00650019f402a243f205afaa),(140,[0xbca9867543210,0xbac9865743210],6,0x1e13b856027e4700be01b67e8a03a3060247bd085bf8),o 28,o 14] ++ (
  kids [4480,2368,1312,784,200] [(164,[0x9cba847653210],22,0xb07e0052491c1643e18f10a831804182563160d9c6815c2c028e0abe8d4268129a079d05d0c623fb1920198593f550a022356a0200b05ed0d67d080800411d0572052e53100544b5a8ad98b66b65249),(134,[0xbca9867543210],0,0x0),o 56,o 52,o 44,o 38,o 14,o 7] ++ (
  kids [4480,2368,1312,784,140] [(131,[0xacb9857643210,0xa9cb854763210],0,0x0),o 74,o 67,o 11] ++ (
  kids [4480,2368,1312,704,280] [(176,[],41,0x8024641d426c5731241280c42025a490b552a0b543d15fbb52c1091c25090b23718d0b79b01814a19cdb7e118c10824036392151a5eff677b85876b7ccb3033b2c8f67bc001b000f9b7f7f09065ca4422caace774547cc40000120041019170ae863c967b77c10f1d2c972602c05240022a8c10c022b20bca0dae3c98ec9a5308e0423098e80fcc0132820ad418ad4418e5c9a802),(164,[0xbca9867543210],27,0x2475c1c2a200a90082a2a0aac8a51cae32000009ae06200032f440406c1e00906c03b460f8ec90821c796fe41c7b71a9d4a13da7aac996145cf0040000f628f61165c46478112c8228a40690405102546eb5559624a0e16f41a2001102f53d96a858),(148,[0xbca9867543210],17,0x31f5ac0d00f92e1d8e693841509c0543a201f2bd0066d5ca6b68424798c343fa3e42bc7100804d221719c7c9900056100690c80075602849836e90095a9),(134,[0xbca9867543210],0,0x0),o 52,o 38,o 22,o 7] ++ (
  kids [4480,2368,1312,704,176] [(140,[],15,0x5d788c38440a043e1b921419c616079d0581208372436ddc60320297910f4639804089447a8924d40200d140600dc49110989832051ac),(104,[0xbca9867524310],0,0x0),o 88,(76,[],2,0x19c284d3810943b),o 44,o 28,o 14] ++ (
  kids [4480,2368,1312,704,152] [(134,[0xbca9867543210],6,0x1909522106a0085e5ced1003c440eb202365168132ba),o 84,o 70,o 52,o 38,o 22,o 7] ++ (
  kids [4480,2368,1312,704,56] [o 38,o 22,o 7] ++ (
  kids [4480,2368,1312,704,28] [o 19] ++ (
  kids [4480,2368,1312,656,280] [(224,[],36,0xf128c6cf21237640640948926982258e59836b7cde71dca80020000048d9c101106957e75de78012f2000298c0b4e178409a02504666f982cbf985a24871950f821b8dbc6c8e35f942f73fdde202001022d75e5234c81c8e61d85b8186640100008000045fc44274200267a17e1afa0f0a414043020062a14183407b591811e11b0e2),(200,[],40,0x42bf2836e064104a66009acf3018f83078c64ab765bc0b509fb0c2180030023c007f4d451103524c70c4d204088f012c93860db5e04c5119d276c0586d1ba818ee0044c01e303109387da82c2b63ec54506848cd711000402a0044ce99c14ced8ea440f82a80b5119980001804001cce4520e2155405c8eb0f02ea0a24a920700a0a120980c4819ab46aada5471d0361e2),(196,[0xcab9875643210],32,0x3acfd6ad00000b080e1b30d2536fa47c77d31a8e082020414149ccb0d7990e38ca80400d012094a0084550b7c0ab4b4b5716985c0b215017dc7014f36cdf3b0b7807afff8404840020d8680849a93b6f3adb1353d42020800bd78805084ad3004623efb939006096c6109f4096c001a265353b65),(140,[],22,0xeff5270c0003c6e253134d1231220088070cc0812108a799400010b71f969608193cde48967842f69414c267b7459a0000045e4108ec103aa63070ce3c14c6e8031208854fc912409b9205008168f6b),(134,[],15,0x4c18620320f739b3dd840e7780438208528b036e4682303601e7d6e6649ef300811e5071407356040381f88ca627f0e14e087864dce4),(112,[],3,0xa1105c5703270ca8ca016),(104,[],4,0x743290180b138e8bb85370e2c2d69),(100,[],4,0x7c12e2800ef167c9f04f83ccd34fc),o 84,o 76,o 70,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,656,268] [(224,[],34,0x1e5d8a7fc224080b2732454024c3bc15f08b8abbfdd20b28f1a3342583868009608108958d482cc804850429de73e3e0615f8bb1c1d0e6e015e18341c6db12d7a7bd40847ad389e5a0050002489220096c612988885a8ad1a2d90000800089c3c4c1082c1217ea46338ba108e000b68503d09037990416da94aa344),(200,[],42,0x2c5e4ae6f40459c2cd0ea028880c88529acefd0fbc7390adc7736e1451a0061400a893ea4a0688249e089aeea4030c294000033034e581623ca2868d38d5adb429c6f297f12022026407be9315d8bff61cb3a2c61ab3a3fb923030204000a0c2c06de7c7ac0d521560ef1f46e5b800a120c00c41829543dc25f061e32a0b45d68e3d3638011000603009930262411568ddc4a6d01a0400213),(194,[0xcab9875643210],27,0x6f47be960850163a74cc158fd825cd0f0500206531dbb252686c6841d214e78508033aa51093b5b64200b855210165bfbe59aa2f6744cb1e6d21442110d509c9f0a25095004b720a00609207d02187a6040566798c189988202802c2159180d6f3c1),(138,[],20,0xe6f121a980c50226b00768a8ad40480ae3522c842018913c042d0510a62c2315401d88199faf7259cf67f100884d14460a22489611a09021b2321a4aaa531380098283664dd097325),(131,[],15,0x6a3a68810e6d8214c934211508200c01a4a82b2b6184e4b65231701d7d520450000289b29531b82b2289ba13723e248402320b2fd9d5),(112,[],4,0xf211625c69ba950aa0bbb08d730b0),(104,[],4,0x487eb01f24738f5680e1b25cc484a),(98,[],3,0x440d101438bfd19b52b186),o 88,o 82,o 74,o 67,o 26,o 19,o 11])))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31 : ∀ P ∈ p31.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p31 (by decide +kernel)

def p32 : List Part := kids [4480,2368,1312,656,224] [(140,[],14,0xfa6644a680ff2f1e01a1210241050e4280ea2922017469376bfc8d6454840005680502ca08005032299bdf60951d01d8e7564),(88,[],4,0xae0d10b80453ce93e84530e130ae8),(76,[0xcab9875643210],2,0x2219b3f023600a),o 28,o 14] ++ (
  kids [4480,2368,1312,656,200] [(164,[],14,0x196ba8654e069b0e3905608a230804b36c13d3200a5860c469934c443f1d0124e22609888000017f843476e5004feac30198bd),(134,[],15,0x4f4d8812888a0ea38022c15a6544d8ccc96000714e1d73c10845498a4fd20c2c0023a992a011f8c40823c30e5a716480a2261133a9122),(112,[],3,0x11d70d550a73b02300d44a),(100,[],4,0xa487a10408d536eec8544488c0907),(84,[],2,0x3123058c5082019),o 70,o 56,o 52,o 44,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,656,140] [(131,[],14,0x3e8cc0a0801db73cf70a82c5ab14d10032e11d9a07123207132b7b2073b000812c34b16f4e0a2040624c995e1821016245506a),(112,[],3,0x21cc0560408ed05f40da07),(104,[],3,0x753138018d8910690ca890),(98,[],3,0x2abe0720099af320702107),o 88,o 82,o 74,o 67,o 26,o 19,o 11] ++ (
  kids [4480,2368,1312,656,112] [(76,[],2,0x29e1189d8161885),o 28,o 14] ++ (
  kids [4480,2368,1312,656,104] [(84,[],2,0x36a0a75042519c3),o 70,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,656,88] [o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,656,76] [o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1312,656,28] [o 19,o 11] ++ (
  kids [4480,2368,1312,536,276] [(224,[],30,0x196652e13068f08316103cb48767f057df9c990021000fc572050538cad8321616ec362424077ad3dc416142c8323239a91bb950042d57fbf5d9dbb4ac75517400016010d610033fcb29967e53a58a0802808059d1c4d83255c1e1eea80a8cd81001089f03c74cf1f34849b3a4),(208,[],43,0x149b38f6b92391309c4240050940640660fe77a81c184faa7ed13f80405010000694b175b314e256b5a498823058092a5099f0a04aa44b51b7704ff1508881082070f3e99459c1d94cbce9308d58d11b05104180d6a17b0b24b954e05000020000545d729adf609689f377bd506d643318080433a026408b4902282492610148020122c34a9650004c121882f5c409b4690bcc12dafc176f504613a8),(200,[0xcab9875643210,0xacb9857643210],30,0xfbf50400331c90a323892c71147dd7e7803b12003854340f0c895f704219ae02269941b76011953ec5e788d15e23d21885a004550896c685ac9c0925a1b3a9aa011152022922b2450602587a2029301048222d1212116699441e42248290a8b141204c28685a306a950222253),(196,[0xcab9875643210,0xacb9857643210],21,0x10758f1014661600032e664fb59001213682110596204a61a1acd6b20263a3083a86d73a11fcba8154bae2fc180410460d51b0502a81402d0003131c60289102dd0568081429a22a43212c6da),(194,[0xcab9875643210,0xacb9857643210],11,0x1fa5471714384b020422b5500599828499d4cd200b39bda08140b91918540558201860d7e12d0215),(146,[0xacb9857643210],9,0x740471d4f0484b41c41e20c420ed88d241d92a00e9af83a0a600019586a8b62fe),(140,[0xbca9867543210,0xbac9865743210],2,0x104411e741cc284),(138,[0xbca9867543210,0xbac9865743210],0,0x0),(134,[0xbca9867543210,0xbac9865743210],0,0x0),(131,[0xbca9867543210,0xbac9865743210],0,0x0),o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1312,536,262] [(224,[],25,0x11e258e08c088618898ac1ba6c83cf090da150b804168c1121005c400511dcbcd0986601c1a2f0bd6702041a2696820ec8db4b5c35e200120e46c41247b81018b5aa24188561a0b96038069fda7430100823d0200290cc7e41afc1),(208,[],32,0x3089cacc6e10050080033a9eb2da6b708a848412000008805833562de700e57d6c209ca89009611389518cb4a21ab087d92d538404474b0940f0a936add2cdc409af37c100000008ade9c0d63483c2f1400ba1750004010207128a514e1882509f2e8d990004314080b00c30cffbf347386a801f),(196,[0xcab9875643210,0xacb9857643210],21,0xedafb802e59b4883a7639c9dd3044846dd0864248b2229448a80f0da9008084b9468f8455f5fe71719e7f01bb83900300184c0140b0cff5464b94018024281f748506c580c19194aa9ad2673),(193,[0xcab9875643210,0xacb9857643210],12,0xe692214daf10bb6508a320c12858281448484a4dff64807746500af713459f51416a0a082d7420a41a2bb93),(148,[0xacb9857643210],10,0x2d69610433f7b003a29858091d650135ddc9c29090f871e140d42003c1bb5f9b702110d83),(145,[0xbca9867543210,0xbac9865743210,0xcba9876534210,0xbca9867534210,0xbac9865734210],0,0x0),(133,[0xbca9867543210,0xbac9865743210],0,0x0),o 21] ++ (
  kids [4480,2368,1312,536,224] [(148,[],17,0x11b2db71c00517c42c61efa0402c8a4705e152cc128c47f298805b830841aa32f2b0db897600042c8001f531a78a041a00002e89575053018278ab380942),(134,[0xbca9867543210,0xbac9865743210],0,0x0),o 22,o 7] ++ (
  kids [4480,2368,1312,536,208] [(168,[],15,0x583707120019f3016620040c07ca014b48006f2a86321233883ac7f9cd646ded02015043a00c6b3d9824458802137f024c7b230556a15),(164,[0xbca9867543210],12,0x62d15028dbef08200048383152da12503d220d21281e9b0ad2f000bd38690ff106248230b6541c160ca78f2),(140,[0xbca9867543210],6,0x19442a2103cd040df8357835ab20744500af058992ed),(134,[0xbca9867543210],0,0x0),o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,536,196] [(162,[0xacb9857643210],8,0x7604087a51601b19c50a20e3172044b9ab00e882bf0076875c00f548dd),(146,[0xbca9867543210],3,0x5880088570c3ea00032605),(131,[0xbca9867543210],0,0x0),o 52,o 50,o 38,o 35,o 22,o 19,o 7]))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ p32.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p32 (by decide +kernel)

def p33 : List Part := kids [4480,2368,1312,536,148] [(138,[0xacb9857643210],2,0x450c285d1e1904),(131,[0xacb9857643210],0,0x0),o 82,o 76,o 74,o 70,o 67,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1312,536,134] [o 69,o 21] ++ (
  kids [4480,2368,1312,536,22] [o 13] ++ (
  kids [4480,2368,1312,280,224] [(148,[],12,0xdf9b49006fa46b44041da1b000113a586c2469a9cd669243aa18001c67330ef30bca04d00c16891109a9c22),(134,[0xbca9867543210,0xbac9865743210],0,0x0),o 22,o 7] ++ (
  kids [4480,2368,1312,280,208] [(168,[],15,0x1a6ae292185a2d5e13d8048d80c6884538050e143300ec65d4881a34d5682c9800874a2345a081000a1ccbe6c2e56e62413010f6be9a4),(164,[0xbca9867543210],10,0x156830030537d122368490436954e357f88b33b84f42026905677063a4c9522038306e100),(140,[0xbca9867543210],4,0x24a201c420d43fb990e4e3c052110),(134,[0xbca9867543210],0,0x0),o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,280,196] [(162,[0xacb9857643210],8,0x1fc2347d24038c4c2896d49efd01734c0a00ff905d2156ca3e04120cd9),(146,[0xbca9867543210],3,0x5011423071cfb7048411dd),(131,[0xbca9867543210],0,0x0),o 52,o 50,o 38,o 35,o 22,o 19,o 7] ++ (
  kids [4480,2368,1312,280,148] [(138,[0xacb9857643210],2,0x162246c91253827),(131,[0xacb9857643210],0,0x0),o 82,o 76,o 74,o 70,o 67,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1312,280,134] [o 69,o 21] ++ (
  kids [4480,2368,1312,280,22] [o 13] ++ (
  kids [4480,2368,1312,224,152] [(134,[],5,0xe1624b3623f07920493f8226580643013698),o 84,o 70,o 22,o 7] ++ (
  kids [4480,2368,1312,224,28] [o 19] ++ (
  kids [4480,2368,1312,208,168] [(134,[],5,0x18e022326c2c152038693a26f082aa17b207d),o 100,o 76,o 70,o 28,o 22,o 7] ++ (
  kids [4480,2368,1312,208,140] [(131,[0xbca9867543210],0,0x0),o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1312,208,56] [o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1312,208,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1312,208,28] [o 19,o 11] ++ (
  kids [4480,2368,1312,152,134] [o 84,o 81,o 21] ++ (
  kids [4480,2368,1312,152,84] [o 50,o 44,o 42,o 35,o 19,o 14,o 11] ++ (
  kids [4480,2368,1312,152,70] [o 21] ++ (
  kids [4480,2368,1312,152,22] [o 13] ++ (
  kids [4480,2368,1216,560,296] [(276,[],50,0x2f901d6283f76400a00246c0109100a92a4a48bcc843a53b37680151a6ce5f1083a0a09128028106d74020bf418504220d7129200526d9114133fe06009aab76b55030e052cb144ec504018938fd23ce8ddf5e3890ab3665022648462665405f8b6f46fd591238c11bf591041300002081008831a8e3c583360ab8a4a33a2aa23a3b14d1080200408009a99667c194344e39411933680096679b8dd9f222eca02c59493040d5b4e08d31907236950362c1471e5c8a3),(262,[],46,0xf1d643d94907764001d30e4026bc001304dcbc2314fa03faae728d07a0450e0000003443038f4eee1b2b1748972c012391001821ea609ad80a2d663e91ebc5128a0e84a3169c4e24942380c7582fbcb78b84803bd129d4122e7bf40ad9270ebfb0e400000032080231187902d9180e5ce04418c21ba49010e04244840041f4f4e4c18e50a34a3108a9024656550972b6820a843220045510c1315fcd9b3199dcf04a4b2b735f5),(164,[0xcab9786542310],9,0x1920ac001a3904180ad4852eb9be64c8e691e9182229e0a90853a8dfec50140212),(152,[0xbac9687453210,0xbca9867543210],0,0x0),(148,[0xbac9687452310,0xbca9867543210],0,0x0),(140,[0xbca9867543210],4,0x25086c0361e24c0f40a1cb00807f5),(134,[0xbca9867543210],0,0x0),o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1216,560,268] [(259,[0xcab9786543210,0xacb9768543210],0,0x0),(138,[0xacb9768543210,0xcab9786543021],0,0x0),(131,[0xbca9867543210],0,0x0),o 42,o 35,o 11] ++ (
  kids [4480,2368,1216,560,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1216,304,268] [(168,[],22,0x1f36eaa88a0540c649e3de3cea3a808c848d4503d723a233ac330142ee020626c512e5851d73a22421cae934ac3c4000404570b68093a0840ca62413022831fc0ac6e7d566408a8274016a8348c55292),(162,[0xbca9867543210,0xcba9876453210,0xbca9867453210,0xcab9786531042],3,0x1847a82b4607519910aa05),(131,[0xbca9867543210],0,0x0),o 42,o 35] ++ (
  kids [4480,2368,1216,304,168] [(100,[0xacb9768523410],0,0x0),o 88,o 84,o 70,o 38,o 28,o 22,o 7] ++ (
  kids [4480,2368,1216,304,140] [o 67,o 42,o 35] ++ (
  kids [4480,2368,1216,304,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1216,56,38] [o 21] ++ (
  kids [4480,2368,1184,608,304] [(268,[],55,0x1a72006670e9d62642040e22d490b33176001244434b0b9573353aea1fa6e07fa06fc21608064298001b5145c25844a970004420a51c7890413400b90320567d13800ce196b90f8f87370ad923245e9b6ce65408b49a1ac9a10daa7e830004ce341a6f95e203229a87ab0bdd0a4cc426dace1397be00090420c0904ab48534200243684fd1a358519a415c958e58da5c024800004010681b285c4974c021620a5b227124055680a3236039c70ac413880080104264486c3ce75f3f057471806210a93902922e170),(208,[0xcab9785642310,0xac9b758642310,0xa9cb576842310],0,0x0),(200,[0xa9cb576842310,0xcab9785624310,0xac9b758624310],0,0x0),(152,[0xa9cb576842310],4,0xf300e18c80c59a6b706e687136039),(140,[0xa9cb576842130,0xbc9a867543210],2,0x1172273bc331c4a),o 28,o 14] ++ (
  kids [4480,2368,1184,608,280] [(262,[0xcab9785643210],31,0x3c2d0a509188435e90a418413e662b6072cf8ca0019082010c100210681425a089b2963c280050be98fd259ebb4ad173d172e085598a0292f5224f606400095ef9ae01030000e8e99c45021008854722369080864a142c1228397ca491530b27430046c0108d402cdf0c6e9bf9da4b687),(148,[0xcab9785641320],7,0x7f1181cce822807412fe11670bc5f301201d5a401052a827e21),(134,[0xbc9a867543210,0xb9ca685721430],0,0x0),o 52,o 38,o 22,o 7] ++ (
  kids [4480,2368,1184,608,28] [o 19] ++ (
  kids [4480,2368,1184,592,304] [(268,[],49,0x2b6a5bcf107486c2064a19002096381af329a230959d0e531e0bdbc2df3db2100812740804d6da12c5a0cc51490940cc28642c18204131c4e9e1c19a464149be8b34d4a3e8c77ad0f7002b16d651cda52eb01016c3182b83c3cf618d1076644bdf924b72b81176270c2800000080794000178432e0912c3c8291b0488eae780ec4424614950805944001312a18000622803163b93c822ba71518020081000072264f27325f7ae0554f0689d2f3ffe87cd5f),(200,[],24,0xb0329460a8421f14a1c80340e5fd96070181700c625880081937214408cad946f022e9850a03e378ec1c5b5132821ba8a818970000105c8f6f385883d2c0cbe642d800052108a422bf6c8304400aaa06518282f408d646),(152,[],15,0x58100931ed8bc96dd4020082a453758142bd587d3b30f84001080b22a11d14650000bf793be85575089466a109a31980200208940f2fe),(140,[0xbc9a867453210],5,0x91b3f96c01c09628d5e930059c4402601a9b),o 44,o 14])))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : ∀ P ∈ p33.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p33 (by decide +kernel)

def p34 : List Part := kids [4480,2368,1184,592,296] [(276,[],50,0x3247401b8f3e51468420051500a6527264389c555b415b238ac3a35b9912628090000200021c99aff0664120a2392194d500105820820f5940e835d03c212ae700739c4905fda39dc080ac605750c107ed86212a844bf1af546288b521cbe0da6b968f43522f040c6eb3b808810800200084131016f41753056b48d1dd058409d1b25eb90002c1380804af6642206c6c4aff900c0415aead0671e28bf1415502068002a60085405f35a148c1485232b36e060cedb62),(262,[],45,0x1d9b8c9cfddf7a092e08cd3c27828d9110028df23ee0a4ef6ffdd64140420240440861a88d35180de37e2a2c9cf1120020c62e556788d90e89192f42477f4f237f69c28b6705c7132ab805a0e0ecba4c66167fa02be9fe71c008daab592dd50204000300800fcc1880e1320a25d80895f494f080f02ea853000a000439412502b641e907c4751c841ad28215908c85944130a9191348762a3c56ec9ef3142aa4974c181),(200,[],25,0x1a2a7680c448090dda8b9f721a1c4982381294c0a41080304a9412a264b68e079d0231ecbcb810b9838232a3f00781a3980dab4a5e44822011bcc4725e2119602af4408744da1009ae0a08883ca4b2c80088021820070809c2d412),(196,[],22,0x2516af0b650a82435239bbb70c830447204c632422002424406808e04c259550cb1181a73b3b2dcb4e7a57b6cc1305820401752e2492990b3604801091aa95110646889e0500f94dc812c2599090d83c),(152,[],15,0x7fc5012ac020c2c0c2140007238a674408272d1cbc8e11eb89e913b8adb9f2c41044c50116c66954081760a38e17402403a2190e729a3),(148,[],15,0x2cf70111341bc5f0b56549242c6888edc8246bfe15ccb2892aa0b25a0a63ef4900052f024cb456100392e9203696660b33a82959688a),(140,[],10,0x34000a0860dbf42085118b10081f7083d71d225bcac000cc5d99100aa99d4481470211288),(134,[],5,0x1a41a658282064bd54a246004d38a14501dd2),o 100,o 76,o 70,o 52,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,592,268] [(259,[],40,0xbea5bbcc9289e0020c14721600f2ea93e33ed1857f2379267102a82157ea3142028004905756881580054020143e32a59ee362819c68470e550ab63d80315e618578c684d9fa780c16046e261a93edf50faae31b0e0414000000cba8edfaa4616a90c9405b09ec04d6c30160880204701516300cf49c343d8490cae39e28102e201297820045c18da8d12f5e674dcecee0),(200,[],26,0x2a2253daa8bb8810c01f266e7c813268444210a4a5381882c0929812d851f3482885af0ebc84d0b240c1566775145099a0de081253aa1d2000002713ca59cc6300649cba0000886e74102cd9a622130d0d42b7084600110ec286421262f3),(194,[],20,0x3cb50288639228e2ff9c2e5400001f492a867646ac76942084f6b7b36ee8535860505d57e9e3684070b40a03120c063024611f8840008a181524cb3434ef080d082a0e17c3ff3129),(152,[],18,0x1f01d080164060f7181c337e412004b5018d50493888a10f928c45215aa21aa69ac26aa3c6299000104030a0f212f70450006a43209b98a8700493e459e5806739e),(146,[0xbc9a867453210],9,0xe950811272b408088c09b90bc91d25284f818a00618947925cc2419f043cc0fcc),(138,[0xbc9a867453210],3,0x563d1cc3d48c902d00f8dc),(131,[0xbc9a867453210],0,0x0),o 56,o 50,o 42,o 35,o 11] ++ (
  kids [4480,2368,1184,592,200] [(148,[],7,0x2010792c496e909612ac2377ba15119cd122ca0004e05c0d78),(134,[0xbc9a867453210],0,0x0),o 56,o 52,o 44,o 38,o 14,o 7] ++ (
  kids [4480,2368,1184,592,152] [(134,[],5,0x11c1589205302fd14cb0550eb8a1243703872),o 104,(100,[0xbc9a867451320],0,0x0),o 76,o 70,o 52,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,592,140] [(131,[0xbc9a867453210],0,0x0),o 74,o 67,o 56,o 50,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,592,56] [o 38,o 14,o 7] ++ (
  kids [4480,2368,1184,592,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,536,304] [(268,[],54,0x28edefbf1dc6158604562cb442d1e0e20248280422157702ac7cbedfd10eb8c97c829083836200c2202090702364c6202505819cc0ccaa04080414012c01a1caac0f430425f42088f5af75ef84e5ca89f1f768c2488a017e220ba212d4a0004d740801deb18b5d5be41fcd1278a87ab9750613082880900062054318001600212078151086111c057000109a61228020084800c8c1265ece8fc0d0f6b837515822214909ef6f9a4c25542840020f590481567097409066102395d670002b9ef05e6e2c60),(262,[],49,0x1b7e1fe51e53785b30a6753a02c24288446294e2e4d65c926b3cd22f8299530022000208040d063e7859a94de1047808404420198a041a008c8238192053dabfe6c05a9e208d1bd474455299211c50d6443c0c4917d823bc03e0b91913dfbed33c22fb7f3b5c1f2490800013023807b1f4d04401b247834334109eec9ac98b988812a000209000160ab424144731134664ca011323f4d77502e8a2423222b4900296e0eaa52042313477678b76410961ac53),(208,[0xcab9785643210],7,0x674d47917000f50159dd56639c589901fa9e401a22d8480d011),(200,[0xcab9785634210],7,0x2e84042fdc038e203982fa5450424e014a65cc84c41e09004d9),(196,[],20,0x181ce284d18282897de17205c02a8470400c01622a0009446b887d9bb58766700c02f3c60dd4a96fef70712282c4c54ac875609154543028ac8880817a2710132cf0481bc29e1f9a2),(148,[],18,0x1dd56016232075e6af2cf38080281b15106130c3a04302b6e2f119f8b120efd1c086104b267b7109839982a661e9d98047008600d881f867108045d58692760e90c),(140,[],9,0x1dc282a8c389ca124920555617c4009fefdf8128035ca440005415661043595a05),(134,[],6,0x616a42a0404940b972663a7880a477c0236fb080962),o 104,(100,[],1,0x1a8f1631),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,536,292] [(274,[0xcab9785643210],43,0x19378530818649ca85072026c0ae5e0be2d1adb0deb6328e9b7a2954082108601156a01af2e40d5953d235030320c6126b1a82a63db0472e0f4caa50264a30464f72e115c45c83045a75f4d81ae735659035832d81a632ea7ce51e6c20900040006988f83111c55ca18a1f81c0a4db1c6e20800100003225adc42003256658589d31ec13417040885000000064b53de82fc2df66c33d32ab55733597),(259,[0xcab9785643210],39,0x15aeedfdcf02cacdd18b5208644061f262d66f339f4d77e098f1a484d8621090e60e0c306120040240548090d96f44d0cf9eb465af7b0b3521d42045a180170b613d16a126f63a27c57591ab142c50d419f5c5040000100004fc750de3a4b27ba0e9073b442113ca090022080825400a404699aa476f7c553e4a0120c20880789872c4ddd1389e90ce1c17418aa),(196,[0xcab9785643210],6,0x19276c865292188985662136c9019669e0419e03c112),(194,[0xcab9785643120],5,0xd829c2830713183b82acf0655293410244b9),(148,[],17,0xfbe8d1121750b4b33193a40189b41ab10c0190c234161b852395c7fb9015998a80e718540a0432b4e46e282c080002e278c76c577100d222107d255b855),(146,[0xcba9876534210],13,0x5ad29a81095226530452883e801402165a8423520088b28f34ba8750001113a1eee7801bd10971a760b8303b5022bf),(134,[],5,0x1ca800e1262320ace8dc3308012c1486c1d54)]))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34 : ∀ P ∈ p34.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p34 (by decide +kernel)

def p35 : List Part := kids [4480,2368,1184,536,292] [(131,[],5,0x1a081fc0f38220ee5465842034a44c3b03007),o 112,o 98,o 84,o 82,o 70,o 67,o 50,o 35,o 22,o 19,o 7] ++ (
  kids [4480,2368,1184,536,276] [(266,[0xcab9785643210],34,0x2f1c8e939068800cc681d6344245bcf75cd34bd4208c01104000c89308e93b447042c76668903a2064835231281bc440688fe81af7f04da058654c69e3893c093209a26bcb381eabe000001001b5934010bd27ee5dd5dda1a0202050140266ea0a1c8528f8806bf4fb0706010042724310ee00412f70a48794e6764),(259,[0xcab9785643210],32,0xc8c6bfe00cb04965530e901893cc118ff967ed1f004001080a3d56a56c297067894408123683c14c26e69f8dc885b090553e466381309bfe53af82bcfe3c2b16941b158b80100000748216eb5c82ccfc2f8917490000042078f6394818e9609aefbac22025040a1812ab95a5813c56e3b8a9352a),(146,[0xcab9785643120],8,0x68200db2e348a70329d4de8c571ab36677001a6d9a80102d988c30ff31),(140,[0xcab9785634201],6,0x3368549b42aa110bca4470cbde026047152299023c9b),(138,[0xcab9785634021],7,0x7744636c5c03810c4208979151242001e016b00c4b2b5208344),(134,[],8,0xcf038cc91404139930c84842ef3c38c71901020896288591350688f308),(131,[],5,0x1c837d600bd820cd1fe4310b30802672035e4),(112,[],2,0x14e02188711603d),(104,[],1,0x14021807),(100,[],2,0x38e60543f0392c9),o 98,o 82,o 76,o 74,o 70,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1184,536,262] [(133,[],5,0xf0c850224008f955cc83a0627941cd641afd),o 112,o 100,o 97,o 84,o 81,o 69,o 52,o 49,o 37,o 21] ++ (
  kids [4480,2368,1184,536,112] [o 76,o 70,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,536,100] [o 82,o 67,o 22,o 19,o 7] ++ (
  kids [4480,2368,1184,536,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1184,536,70] [o 37,o 21] ++ (
  kids [4480,2368,1184,536,22] [o 13] ++ (
  kids [4480,2368,1184,304,268] [(208,[],16,0x40b3013e7080c0756f3904a1c306c14e20025efcf0e6007d0b91a8a85b1548635e70d0002b6e08c82ad127859808d85200195022214c142def94),(200,[],21,0x1de72713294722a5e6626ed092521713a103613833145450080d35e4d12418d7da98f0d8e861597716858169e42084847b830614df92722c00800efb2038828ca28f25242e0492854ce3203fe),(194,[0xcab9785632140,0xcab9785631240,0xcab9785631042],12,0x8f4460b968fba960002650d17088b38e68f534e73a3eefd7b5e80038000c252000f95854cf70103e1c43429),(152,[],15,0x795f406149378d3c62b01082445c810294c085fd46528a5084022158cce0deda8800a0905089b1840e066306819d08445b7400aa36b18),(146,[],8,0x5c802d814311e264d621bb01d2821d0b74080633c110472aa4882735a2),(138,[],9,0x98404ec9dea50530074053feb042c0a18634a0001164b35400340f23240c304c3),(131,[],4,0x1490b0c0e1d0f70a8096e8300835d),o 104,o 98,o 88,o 82,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,304,208] [o 104,(76,[],2,0x29d1227ab0b9346),o 28,o 14] ++ (
  kids [4480,2368,1184,304,200] [o 100,o 84,o 70,o 28,o 22,o 7] ++ (
  kids [4480,2368,1184,304,152] [(134,[],6,0x1613a8826221039093a4e470330983710ac85c03cfe9),o 104,(100,[],2,0x20e2233ff1b6922),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,304,140] [(131,[],5,0x1fa0f7d60c06c1e125bdeb031e3d048941354),o 104,o 98,o 88,o 82,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,304,104] [o 84,o 70,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,304,88] [o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,304,76] [o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,304,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,304,28] [o 19,o 11] ++ (
  kids [4480,2368,1184,280,262] [(148,[],16,0x66254606b8500d7915a4a2c651294400548ca14058f50158d7d4920cfd3825900e930000a617c18deed60063411030087e960a0c940287f23845),(145,[0xcba9876534210],5,0x19492bf04f00c3f193da460008b9208e45264),o 112,o 97,o 84,o 81,o 52,o 49,o 21] ++ (
  kids [4480,2368,1184,280,148] [(112,[],1,0x1b32b310)])))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : ∀ P ∈ p35.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p35 (by decide +kernel)

def p36 : List Part := kids [4480,2368,1184,280,148] [(104,[],1,0x6924742),o 98,o 82,o 76,o 74,o 70,o 67,o 19,o 14,o 11] ++ (
  kids [4480,2368,1184,280,134] [o 112,o 97,o 84,o 81,o 69,o 21] ++ (
  kids [4480,2368,1184,280,112] [o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1184,280,100] [o 82,o 67,o 50,o 35,o 22,o 19,o 7] ++ (
  kids [4480,2368,1184,280,84] [o 74,o 67,o 50,o 44,o 42,o 38,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1184,280,70] [o 52,o 49,o 37,o 21] ++ (
  kids [4480,2368,1184,280,52] [o 42,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1184,280,38] [o 21] ++ (
  kids [4480,2368,1184,280,22] [o 13] ++ (
  kids [4480,2368,1184,112,76] [o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1184,112,28] [o 19,o 11] ++ (
  kids [4480,2368,1184,88,70] [o 52,o 49,o 21] ++ (
  kids [4480,2368,1184,88,52] [o 19,o 14,o 11] ++ (
  kids [4480,2368,1184,88,38] [o 21] ++ (
  kids [4480,2368,1184,88,22] [o 13] ++ (
  kids [4480,2368,1072,552,292] [(280,[],58,0x3f63b41eb3a731150a00b21929000625565019953470bcba5a4c58e1413dcb13ada74a881110800160468202829ed72200120582f207c02b804fa59260820018000081031d7a39b9a1200bd8d64a64956328c2c3293dd402ac4b65553845d5cc104429ecae2ca14a5eaed36093baa2b6f288b1413e5cc6c9b3293230080000020950025c0b7eae4c0aff0839c9b45a083f5a19fc0e235a0ecf0022004061291028a15e498725bb0d1814d8f8286ad58347afbdabbad40001002b04892e25b028913a59344862e1321ff98342cb04c5796cc76),(274,[0xa9cb543876210],56,0xca373001094380625221e0025001918012103c8510a924db97d2244751dbee0b5edf9c040c00504444199be1ea2db10aa428128707a883a6028140df41a6021d54a2003a19ac6fbc9283249ea928323b2a9e80d08c6f6860e45485b20c14915ada733ba2aca6e7d497fe05325b5e60d498942f604f131a0000500000400879b429972c9286c7e2295a4c9a12265e88a031bf44000183c500010865f808204c3ef783ca3c004ada95922321d684a1451442401812010c8828b4c5ad48013ea9ed496624ec6318bf50c85ca0),(259,[0xa9cb543876210],28,0xdfc1f6f22360420581b387108f667dcd462d00b12620100082a9009808010a2b7ec25cc370b12a0f19c450062085608b599ae3aeb05a15f8bed23cd8400a0042e74e330635453ade5030600002608996c81a52809ad95a58c0860042a41b55b401d9c555472),(208,[0xa9cb543876210],6,0x1a5429ef010a119a032246e5104201c7207991589a67),(196,[0xa9cb543876210],4,0x25a1d42329b50475c872109050532),(194,[0xa9cb543876210],5,0xa2c12960a3a2a18787ca620063065338982c),(148,[0xa9cb543876210],0,0x0),(146,[0x9acb534876210,0xcb9a876534210,0xbc9a867534210],0,0x0),(134,[0xa9cb543876210,0xbca9867543210],0,0x0),o 131,o 7] ++ (
  kids [4480,2368,1072,552,280] [(262,[],46,0x14157a3d1fc568866110151801a0102823040bed0abe5f31c7912ff3cf41991f082d829998819b41e2a60603392655490a000640a098d60e0249b892b96b73087d697c942160f163e006301c13480eea758834908378b277f42a4173dad5756f1fd9102900041002280868428c70dc4abb9a3aeaf12b8293d128151092200144a81c9626c96c8870188878e1c1dd4bac388a004206d004911661a01d9885cb7ce22815defd005a),(224,[0xa9cb543876120],13,0xacf0cb41062bde7444248ea62607abc0952c07b6d22911b275f2c94510052c22f1cb2226842412bf48841187a90611),(208,[],24,0xe29026d5094a0a04847c6667994dce81100874efa02a0915478258982585bb0d400309741a6aa355f2d55befdfb41f1fa70aa70294025d0825442988a4089c0010a051ee1797e90533f4aa782481005b5053f7abaa8034),(196,[],17,0x7c4a1a5100c3178f60861a8012100444f902520c06b7ff7c0d47ad3010c61887d74c67a388401a1d4503e4754c20090f00a231971d42d05e031b2d22058),(164,[],14,0x1d7e0d104383bc53f31221834c1cc0b305335885de06856786e3e58e1ae2ca0811c05748790225e04145a94d2483248204600e),(148,[0xbca9867543210],3,0x52a618033c6671261cc1d2),(134,[0xbca9867543210],0,0x0),o 38,o 22,o 7] ++ (
  kids [4480,2368,1072,552,276] [(266,[0xa9cb543876210],51,0x7ed1550060ecb54a158424d9410224035860c33d13acb2f7bc613adfe608ce7f8d022405222986431b4d1b8088c9554489414024c040426b410b65158320904d643957f4b43d02343c50280936cf859c1609106626468c07000884f79af206c604a05c91366d7330eb5d86ab71001290c040415940802503a5629ca50c0a148901200419424000801b08c2109c8a34904420c7d52a0380e79c86b02e15ec1f4c00318a5442865a89801146ac0c1c941a53f44f0c467e344b3a),(259,[0xa9cb543876210],45,0x1642c473165a22402fb10e3448fe80438a609a5e98e906925f1a14bdd60100301248c0943678209802a472902104a8090252400235b7ac09cc0a58d078a1429aa30184e27e48ee9230e25d409e9e5059896f9ff03ab07b028849bf1c8fa5d7ba080000000011b5dbb1fa972528768886da402563db0c8002c0000402e9005aae14ab3949063edf4d09ddc978f6200040020122d7a5b96cb24a7caaa2e5428d24fae984e),(208,[],24,0xcb26b53f1ba4406002daaf7d3167718708486844951003230edc00f10194004d1ce21a2a222b5c1091b68ac54408db042af37e404008a43ef0a30934990ad30004844a312b248b0087ee49a211580d848505f20d4f2454),(200,[],23,0x6a1156612105059901338c883a36504300c928c24813d4505401075390be0241100c6c56852ee358e35761b3e68bc34419100000ca3bc225035f0498e4c800020fc3408075b25dfa828088da38c1117d087e847),(196,[],20,0xb88e6332808c82c9568b5027c4404132d9c0a9320061a538652f62c3f2c1048bda34389e72aceb335f45b20010957aa4a76757a06b08800b0700830f16934c18082a3d6d34b634109),(194,[],15,0x69480b01c04ccb4a3070001576478308cb0041fffa3ae51243576600b4b8db9120080f2a21c86c01470c10c8c02c02380407c31064568),(164,[0xa9cb543876210],2,0x2211a30113c4a33),(162,[0xa9cb543876120],1,0xb514004),(152,[0x9acb534876210,0x9acb534876120,0x9acb534876102],4,0xea471876c3c0784401e4a050ca410),(146,[0xbca9867543210],3,0x64682007aaa4515b46f808),(140,[0xbca9867543210],1,0x15888508),(138,[0xbca9867543210],0,0x0),(134,[0xbca9867543210],0,0x0),(131,[0xbca9867543210],0,0x0),o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1072,552,262] [(208,[0xa9cb543876210],5,0x19a89d041048978029c820032a51379d07ae6),(196,[0xa9cb543876120],8,0x3f0842a986e80005e9160013e0742fab9f40aba80700a37d69a15e0e57),(193,[0xa9cb543876210],7,0x5319010268ce1cd0011304961eaf5203c0d40015447f8848db0),(152,[0xa9cb543876201,0xa9cb543876021],0,0x0),(148,[0xbca9867543210],2,0x26f30c07538020d),(145,[0xbca9867543210,0xcb9a876534210,0xbc9a867534210,0xa9cb543876102,0xa9cb543876012],0,0x0),(133,[0xbca9867543210],0,0x0),o 37,o 28,o 25,o 21]))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36 : ∀ P ∈ p36.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p36 (by decide +kernel)

def p37 : List Part := kids [4480,2368,1072,552,208] [(140,[0x9acb534876210],2,0x2189519001f0468),(134,[0xbca9867543210,0x9acb534876210],0,0x0),o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,552,196] [(146,[0x9acb534876210],1,0x1a465389),o 131,o 28,o 26,o 22,o 19,o 7] ++ (
  kids [4480,2368,1072,552,148] [(138,[0x9acb534876210],0,0x0),(131,[0xa9cb543876210],0,0x0),o 76,o 74,o 70,o 67,o 7] ++ (
  kids [4480,2368,1072,552,134] [o 69,o 21] ++ (
  kids [4480,2368,1072,524,296] [(276,[],58,0x2a3cfa5b2aed9d1886805811254585d247086a90020e3da9e0f6948704fef5054dd2a11d5000098210200301f4d48a617189108f8e05824cc44c200465ae0004d787aae2144c584802c96f8a3c0cd92a4504fe9cb3d2c0d8cc6c0653fa6e82234078768395a08e8d8d5a6b97142da299fe3071dc75328918195dcb20000602400000030c564f4c04dc8c29fe14da0f5e71973e04d42af59934206c1068a080a066c410a492965288e8148861569059281a953406f8d104010588a042b3b4048495058b10c2ee0403108984fe87a1cddaf468d),(274,[],53,0xc1272e96c918252331000d4b05d4c42799018310140dbd3100b3d4be77578e93f3068c114000a6160a83319c32c2725411275cc23239080416470e6014ae1200428017e2a60c8220053da917c13a82744a29d1e47d5eb89d285c914b2071614063064d03ebd787ab30432e7f6a49e003a0c90200120088482520942093838c847a6a53c48608c181c928c99112614040a4214320e51c2a9202b12505068634fdf480234638de2449333c14170244b040060a066f868f0c5fc80604608882522f),(259,[],48,0xa47f791d01730101e511750208e60a640acdfb399567e3b197ee15573d64054321040808aa1cce40d79570b8969bb233c6c440a8c1f6292238160600c1b997524829dac110ba6f5800ae2c1c036a657ae523849621046de58225c22b4820c74e10f5717aa2fba008400000004f2626ae4eab0430a388bcc41565892d53332c00000082f0801ace623d08419bf1df500811cfbf29363e6d429a5194401231000a030f12912cb603bebeedc585ef8e),(224,[],28,0x83ffb13431056034ec29f826a84513aa4d80c00508032e2a73045a7610d8314040046a4b3d4ff653e1029a752e8b8c3a42ee623338fe6303e92fd9300010007706864a58ac6c77ca97300008849bf455bb5b0611210db834101003b8d8280dd445e18cbcf98),(208,[],22,0x1dfdd6828fd0f540388e967d52118102001355e0c501422050a07423ac3392784fb58f6f684b021412445b6fff261600002a41ec0d18ac1e78e4110003ab8c28e627350e2301404058b6fc4a9996583b),(194,[],17,0x13f2b23dc600032fb6ded201209604b2a5406e2ac8acf83d8eba48e9d8487f7b026d273dc0042665caf815f152024802d92c20622a5189203b45b910c75c),(164,[],17,0x7920049079324736fdbeb210c4d01463068800abc006dae166ed6cca610bb232bf7240b8200288241212088f00281d83208179121520014ca032d6bcb86),(162,[0xbca9867543210,0xcb9a876325410,0xbc9a867325410],6,0x321038c45032812264370dd88800ff00390c394014e5),(148,[0xbca9867543210,0xcb9a876325410,0xbc9a867325410],2,0x28b32073002144a),(146,[0xbca9867543210,0xbc9a867325410,0xcb9a876325401],0,0x0),(131,[0xbca9867543210],0,0x0),o 38,o 35,o 22,o 19] ++ (
  kids [4480,2368,1072,524,290] [(273,[],48,0xbdf2c2d807e1c32d255602480442d800f436327c2d5e53e11b25ff9d9bb40841020026148298e1d8c1634138d86698e069dd00c96d059400220212f0783a7ac59221948f0aa3ca99cd40151e2de673190a5d7437513075d791a42d32f5d6a8b1939c4bd03d7b100008001040286c44c1c609692f72edc8296186d7958033100404b48710e3a9c1412024c28289084829f3e21994ed75a0a6920020280f4945c9c51016a82250a6c95111fdab9b30),(265,[],49,0x1e51328e485ad0493818841c121923c130a1967389f8268d7245fae7eeead200000810003023690ad79d81d608fde13fd2d5e40808a44f24080a7a08d8086d5f377e1982282282216890201f1503a3d3da4236492c0256d14772d3af52eec069d79702b8e762b718648400000000141497f48ca242508bef7814126b4b18f813210c1848120000780058e20e7ee0d1e9e814f1fabd81872ffb6018123688900390d0041a33b09ee4108c346e20885a23e04a),(224,[],21,0xa20af0b9270006c492c33a77fd1828071e961145e6664a08080c64f8bcf22c162a0ec34f5516ae1c840b36c9150c04d2991a888294800001225200ed738009e0eb947820180e950b98e18131),(208,[],20,0x5c40e02a816d114cc8c7eb16804100a96f1a2a9f0152230859423f850094e107004a0e58307183d13af99a00004461f57a171e482040081881218b9111ad32042c183d2b63499e890),(200,[],18,0xf142a0c9034df2d64fccd503009d3d85c2ea5205201943e9839c2f3ad4842e8a55cd9374b5f0000173b6b368aa397ac1200393120dbbc5c3c1850d8a618e863c2),(194,[],20,0x64b480a844c061396ce03fc5d0a049f4bb4d142400801421c23c036fec58198a2017aeb202f89a13db2ce00408c10607ca5689ab200209d40e2a95825c0f22436c83880281049723b),(193,[],19,0x760713220980acc6850c825000003443a2a9813900488db355b9e9d7143d12385b8832489880cedbf140abd140a0511202a00800004fa3025c5e5960100ab8deaa918c28d6),(168,[],15,0x514660dc3c063a776b5400167e8fe99804cfe3701c4c09a16cc49108e67991510000c0c3c18b85241385c08b01e21b1500012c08753d3),(161,[0xbca9867543210],6,0x3317a03302942503f54c4b8c0a04a3a24260f62a503c),(152,[0xbca9867543210],3,0x38110ab8510d1500041300),(146,[0xbca9867543210],0,0x0),(145,[0xbca9867543210],0,0x0),(138,[0xbca9867543210],0,0x0),(137,[0xbca9867543210,0xcba9876542310,0xbca9867542310],0,0x0),(131,[0xbca9867543210],0,0x0),o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2368,1072,524,259] [(224,[],19,0x212a14b1c109070020d1615b83108180c93085a1048a5f66694e1438a539cb461ba2e3eea3ed38fca004006061488af72cb72000033ae423f1a77a38080a30b414d9c1c3a0),(194,[],17,0x1044d895f8250288665a30528842a86008a461084679537828599f291488bf0d4a7711078804489c087c084c00000067d78c88bd2f80144ee5d2324b0b2e),(168,[],11,0x722a90a88aeff359449280927420f837930f332c5ff7ec904134d00c9d804931c232d41924812059),(162,[0xbca9867543210,0xcba9876453210,0xbca9867453210],4,0x368f50940aff0aeaf003d21de7806),o 42] ++ (
  kids [4480,2368,1072,524,224] [(152,[],8,0x3e2a418f941a20c5fc030edcb3639f25d00154b892c011380f2403d944),(146,[0xbca9867543210],2,0xcd0b23552f8134),(138,[0xbca9867543210],0,0x0),o 131,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1072,524,194] [(168,[],8,0xb1048907a7c009019c602fb90ea2e48b91241080c80055e034c03e6c0f),(161,[0xbca9867543210,0xcba9876453210,0xbca9867453210],0,0x0),o 42,o 41,o 35] ++ (
  kids [4480,2368,1072,524,168] [(148,[],2,0x18538b06b942d18),(146,[],4,0x6608c219e0a50ce13020c0d82483b),(131,[],2,0x122319246032a3a),o 100,o 98,o 84,o 82,o 67,o 38,o 35,o 22,o 19] ++ (
  kids [4480,2368,1072,524,162] [(145,[0xbca9867543210,0xbca9867453210],0,0x0),(137,[0xbca9867543210,0xbca9867453210],0,0x0),o 97,o 82,o 81,o 74,o 73,o 67,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2368,1072,524,131] [o 42])))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37 : ∀ P ∈ p37.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p37 (by decide +kernel)

def p38 : List Part := kids [4480,2368,1072,524,42] [o 37,o 22,o 21,o 19] ++ (
  kids [4480,2368,1072,296,276] [(224,[],22,0xe9e0d08368a1425caaea18a06d100b2090037d7340521c80038834273b68c00b04b7d1d2f8adace7af93d5da0206e4952025811e1080d0929350c050a096add0d0000d72a24084229122ca3f34938aa),(200,[],20,0x2982910fc32a028d8049c81dc00821481400470a42c35203006162d996806e876032005103e28b121aeb60000059e896508d5e4dad13902a44d24446fc3b90885a4472524a8940355),(194,[],15,0x42e79a5ccb0057601990609e0e4e400544152043dd402da78add4ff5c6a17e400204c214b5cfabda20018dc518127808416f51e410916),(164,[],15,0x59c900ad6c02745189c0119e109a2108d4e2168e89ab56328140675b4b86ba011401150b0b994fd492020aa816eaf9508418e652a65a8),(162,[0xbca9867543210,0xcba9876452310,0xbca9867452310],8,0xac1423166f4230850128a4d52433a0a5f1824455601269e47bc031c321),(140,[0xbca9867543210],1,0x8544060),(138,[0xbca9867543210],0,0x0),(131,[0xbca9867543210],0,0x0),o 38,o 35,o 14,o 11] ++ (
  kids [4480,2368,1072,296,262] [(224,[],20,0x285190c3d4e1c23778f3981d53040045ad7838f936190c880da8a9d0272595d805225045e7ab0a2d77d6a20500070409caeb082b881080023122cf2a29fd0c24800d238867697cb86),(208,[],17,0x10107148340166f952a59c100b56f250c417008460a17c66c1b4c63c85912cf3ea89783970001738d1a3b16288010114553322981552824a82c091e036a7),(200,[],19,0x57eb08e084a062416683f7264c0816443445c3053d5710540798c8e403e22414e9dcf8ecdbcdfb533013004009a0339c726100000be5383bb62a0f383080096cdc3d3f6256),(196,[],12,0xc8a3c8c13ee5822046929d286c000ff149e220f1e968c9baab701482a0a8623009dd463012b0022052fcd23),(193,[],18,0x24d07008a5ad569a31f00030841002e16708c4004a720113a387c04b4b9b8fe223c1ad49bfb3e800202ac406508a9b2050cba98d80b17f9bd1e02487b2c5e4ae75f),(164,[],16,0xa554692296dd91487e4b0020c61d70c0880711008076980432d36afa5efa6452bf8e00039da0499821341800238ec11967790040b980bab13f8a),(161,[0xbca9867543210],4,0x85a294b2000b56057290148ab070c),(152,[0xbca9867543210],0,0x0),(148,[0xbca9867543210],3,0x5a148c84300af40546e50c),(145,[0xbca9867543210],0,0x0),(140,[0xbca9867543210],0,0x0),(137,[0xbca9867543210],0,0x0),(133,[0xbca9867543210],0,0x0),o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,296,224] [(152,[],6,0x196c45e13000a159702cd1095903646e5e0215c893f9),(148,[0xbca9867543210],6,0x2a4641a710a40802dc3f22cb3f00123b027e77c42178),(140,[0xbca9867543210],3,0x72a484a945ed803307f30c),o 134,o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,296,208] [(164,[],9,0x6b4848c6a0b054114a206af41af2a9496ab2ea04f9a09f0105430c7d4448d603a),(140,[0xbca9867543210],3,0x7c060471f449b09c56d303),(134,[0xbca9867543210],0,0x0),o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,296,200] [(164,[],9,0x1e18a10bc3ea12547338c08f6d940921abce2dd0b08503082003e6c5b8694b3870),(148,[0xbca9867543210],2,0x1c00f03c113c210),(134,[0xbca9867543210],0,0x0),o 38,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,296,196] [(162,[],8,0x28215499b1a8155604b2862160c13b9ed4815e606202c0b0831a84556b),(152,[0xbca9867543210],3,0x6a2c05d4c24bf89818644c),(146,[0xbca9867543210],2,0x234373825062328),(138,[0xbca9867543210],0,0x0),o 131,o 38,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1072,296,164] [(152,[],5,0x1222b81554a0db8329ac5440a613201b0a815),(146,[],5,0x1b1242c644741d0685d28107aa70780702d0e),(138,[],2,0x331252ca11f9791),o 131,o 98,o 88,o 84,o 82,o 76,o 74,o 70,o 67,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1072,296,152] [(134,[0xbca9867543210],0,0x0),o 84,o 76,o 70,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,296,148] [(138,[0xbca9867543210],0,0x0),(131,[0xbca9867543210],0,0x0),o 82,o 76,o 74,o 70,o 67,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1072,296,140] [(131,[0xbca9867543210],0,0x0),o 74,o 70,o 67,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,296,134] [o 69,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,296,38] [o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,296,28] [o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,296,22] [o 13]))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38 : ∀ P ∈ p38.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p38 (by decide +kernel)

def p39 : List Part := kids [4480,2368,1072,268,259] [(224,[],19,0x1953d0104af0c48bdfce3f33601ab25002138404008f1a67dcf884c409f72de0b2cc370c1fd446c5d000015f4d39131fe26e10114ce9d31c3a9de580e94222c62c12711a83),(200,[],16,0xde9093ac0c1144a2a717b91640890228482db012b4fb682214a074c902e5cb8cb57f4000086936e2a80440803c2a264105110480031c23214f7d),(168,[],10,0xf506323e872600b081b1101b67c28e08860dcab1f6402a9a36bd022e484b6d0e306120b3),(138,[0xbca9867543210],0,0x0),o 42] ++ (
  kids [4480,2368,1072,268,224] [(152,[],8,0x180468f7c3a25c108d124f8a1043ec761311e28a8c2215d02f9204e808),(146,[0xbca9867543210],1,0x1144a069),(138,[0xbca9867543210],0,0x0),o 131,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1072,268,200] [(164,[],7,0x66414a1b900b9008ae4290fd2201fe602604d4050c33900e831),(162,[0xbca9867543210,0xcba9876453210,0xbca9867453210],1,0x98b1636),(134,[0xbca9867543210],0,0x0),o 131,o 42,o 38,o 35,o 11,o 7] ++ (
  kids [4480,2368,1072,268,194] [(168,[],7,0x7a580499b11d001251fce200f2533d213e2438444ef7c4250ca),(161,[0xbca9867543210,0xcba9876453210,0xbca9867453210],0,0x0),o 137,o 42,o 41,o 35,o 11] ++ (
  kids [4480,2368,1072,268,168] [(148,[],2,0xcd371e6e429069),(146,[],3,0x5419380e53a4917fc04156),(134,[],2,0x2cc60579f1584c8),(131,[],2,0x299841cb6176b2c),o 100,o 98,o 88,o 84,o 82,o 74,o 70,o 67,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,268,162] [(145,[0xbca9867543210,0xbca9867453210],0,0x0),(137,[0xbca9867543210,0xbca9867453210],0,0x0),o 97,o 82,o 81,o 74,o 73,o 67,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2368,1072,268,138] [(133,[0xbca9867543210],0,0x0),o 73,o 70,o 69,o 67,o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,2368,1072,268,131] [o 42] ++ (
  kids [4480,2368,1072,268,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,2368,1072,224,152] [(134,[],2,0x1a307d2e1a2e6e),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,1072,224,140] [o 131,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1072,224,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,1072,224,28] [o 19,o 11] ++ (
  kids [4480,2368,1072,200,164] [(146,[],1,0x19148780),o 131,o 98,o 84,o 82,o 70,o 67,o 42,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,1072,200,134] [o 69,o 44,o 41,o 37,o 13] ++ (
  kids [4480,2368,1072,200,44] [o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,200,38] [o 21,o 13] ++ (
  kids [4480,2368,1072,168,148] [(131,[],2,0x39428425cc08106),o 100,o 98,o 76,o 74,o 67,o 38,o 35,o 14,o 11] ++ (
  kids [4480,2368,1072,168,134] [o 100,o 97,o 88,o 84,o 81,o 76,o 73,o 69,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,168,100] [o 35,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,2368,1072,168,88] [o 38,o 14,o 7] ++ (
  kids [4480,2368,1072,168,84] [o 38,o 35,o 14,o 11] ++ (
  kids [4480,2368,1072,168,76] [o 67,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,168,70] [o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,168,38] [o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,1072,168,28] [o 19,o 11,o 7] ++ (
  kids [4480,2368,1072,168,22] [o 13] ++ (
  kids [4480,2368,1072,140,131] [o 74,o 42] ++ (
  kids [4480,2368,1072,140,74] [o 41,o 38,o 37,o 7] ++ (
  kids [4480,2368,1072,140,67] [o 42] ++ (
  kids [4480,2368,1072,140,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,2368,1072,44,35] [o 26] ++ (
  kids [4480,2368,1072,44,26] [o 7] ++ (
  kids [4480,2368,304,268,224] [(152,[],7,0x306e23958388c00aeb9b6c058c8d9d01245e296d1241200628f),(146,[0xbca9867543210],2,0x380806cda40313a),(138,[0xbca9867543210],0,0x0),o 131,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,304,268,194] [(168,[],8,0x1052a112880a9490e019058172786dc10900eafba0c21525c260049c09),(161,[0xbca9867543210,0xcba9876453210,0xbca9867453210],0,0x0),o 42,o 41,o 35] ++ (
  kids [4480,2368,304,268,168] [(148,[],2,0x1b2939c4353661)])))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39 : ∀ P ∈ p39.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p39 (by decide +kernel)

def p40 : List Part := kids [4480,2368,304,268,168] [(146,[],3,0x643342e18c56f07b8da407),(131,[],2,0x2940673d33a0306),o 100,o 98,o 84,o 82,o 67,o 38,o 35,o 22,o 19] ++ (
  kids [4480,2368,304,268,162] [(145,[0xbca9867543210,0xbca9867453210],0,0x0),(137,[0xbca9867543210,0xbca9867453210],0,0x0),o 97,o 82,o 81,o 74,o 73,o 67,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2368,304,268,131] [o 42] ++ (
  kids [4480,2368,304,268,42] [o 37,o 22,o 21,o 19] ++ (
  kids [4480,2368,304,224,152] [(134,[],1,0x1233081a),o 84,o 76,o 70,o 44,o 38,o 22,o 14,o 7] ++ (
  kids [4480,2368,304,224,140] [o 131,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,304,224,44] [o 35,o 26,o 19,o 11] ++ (
  kids [4480,2368,304,224,28] [o 19,o 11] ++ (
  kids [4480,2368,304,200,164] [(146,[],1,0x1649d84a),o 131,o 98,o 84,o 82,o 70,o 67,o 42,o 35,o 28,o 26,o 22,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,304,200,134] [o 69,o 44,o 41,o 37,o 13] ++ (
  kids [4480,2368,304,200,44] [o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,304,200,38] [o 21,o 13] ++ (
  kids [4480,2368,304,168,148] [(131,[],1,0x134cd790),o 100,o 98,o 76,o 74,o 67,o 38,o 35,o 14,o 11] ++ (
  kids [4480,2368,304,168,134] [o 100,o 97,o 88,o 84,o 81,o 76,o 73,o 69,o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,304,168,100] [o 35,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,2368,304,168,88] [o 38,o 14,o 7] ++ (
  kids [4480,2368,304,168,84] [o 38,o 35,o 14,o 11] ++ (
  kids [4480,2368,304,168,76] [o 67,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2368,304,168,70] [o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,304,168,38] [o 28,o 25,o 21,o 13] ++ (
  kids [4480,2368,304,168,28] [o 19,o 11,o 7] ++ (
  kids [4480,2368,304,168,22] [o 13] ++ (
  kids [4480,2368,304,140,131] [o 74,o 42] ++ (
  kids [4480,2368,304,140,74] [o 41,o 38,o 37,o 7] ++ (
  kids [4480,2368,304,140,67] [o 42] ++ (
  kids [4480,2368,304,140,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,2368,304,44,35] [o 26] ++ (
  kids [4480,2368,304,44,26] [o 7] ++ (
  kids [4480,2368,224,152,134] [o 84,o 81,o 52,o 49,o 21] ++ (
  kids [4480,2368,224,152,84] [o 50,o 44,o 42,o 35,o 19,o 14,o 11] ++ (
  kids [4480,2368,224,152,70] [o 52,o 49,o 21] ++ (
  kids [4480,2368,224,152,52] [o 42,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2368,224,152,38] [o 21] ++ (
  kids [4480,2368,224,152,22] [o 13] ++ (
  kids [4480,2368,224,56,38] [o 21] ++ (
  kids [4480,2368,224,56,22] [o 13] ++ (
  kids [4480,2368,176,140,131] [o 104,o 42] ++ (
  kids [4480,2368,176,140,104] [o 84,o 82,o 67,o 38,o 35,o 22,o 19] ++ (
  kids [4480,2368,176,140,98] [o 73,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2368,176,140,67] [o 42] ++ (
  kids [4480,2368,176,140,42] [o 37,o 22,o 21,o 19] ++ (
  kids [4480,2368,176,104,38] [o 28,o 25,o 21] ++ (
  kids [4480,2368,176,104,28] [o 19,o 7] ++ (
  kids [4480,2368,176,104,22] [o 13] ++ (
  kids [4480,2368,176,76,42] [o 37,o 22,o 21,o 19] ++ (
  kids [4480,2368,176,44,35] [o 26] ++ (
  kids [4480,2368,176,44,26] [o 7] ++ (
  kids [4480,2368,56,38,21] [o 11] ++ (
  kids [4480,2144,1048,518,336] [(296,[],43,0x4eb10eaa983ccc0d411614424a04d8097239fdf5fbba61799e6e4500058c8024eb720628b220c72181bf4c0850b09b0024d500cc81332d26d294604d45cc0a6c0531c9780071006804e39559317c885b38a2da65b009ebbb56118c1000020008006e0c8742cd129175411749311e80d3000519000002901844677c2eca03af4ac4b65e655180b02000100a04588024a0176bfe7be6224b03b0716b42),(292,[0xbca9658743210,0xbac9654387210,0xbc9a657821430,0xba9c653421870],34,0x3ada213a46614040d6032fc84aeedcb8564186a9bb7040aaa1704b91030020b0042082048e2235284c5301e073dbee2bf0b0e7ed66110f144693389bc5c15db3e09f27c5e226aca150010007a140bea800676c9004d8032d610c0394010042007db1384201a83ac22d454a1700328d300ca200678e13b6e411a9220),(289,[0xbca9658743210,0xbac9654387210,0xcab9874365210,0xacb9438765210,0xabc9436587210],5,0x126493004fdf01d2e0b6380d34460835931f8),(261,[0xbca9658743210,0xbac9654387210,0xba9c563421870,0xb9ac562134870],0,0x0),(168,[0xabc9436587210,0xbca9658743210,0xcba9785634210,0xbca9567834210,0xbac9563478210],0,0x0),(164,[0xabc9436587210,0xac9b347821650,0xcb9a785612430,0xacb9438765210,0xab9c345621870],0,0x0),(161,[0xabc9436587210,0xbca9658743210,0xbac9654387210],0,0x0),o 133] ++ (
  kids [4480,2144,1048,518,321] [o 161,(145,[0x9cba218765430,0x9cba217865430,0xc9ba782156430,0x9cba218756430,0x9cba217856430],0,0x0),o 21] ++ (
  kids [4480,2144,1048,336,296] [(262,[],28,0x522ab49fa7020400839f809a68835d724f720c0800523c4cd530819a8392381702946aef136be05448cafa3260bd47bc7002238c6b6129c3e83fc6e48200248614a52b4169da118135a22e4461100b21c981a212218cad906b4252a948c04d34de021cd15d4),(200,[0xbca9658743120,0xbac9564378120],0,0x0),(196,[0xcba9875634210],12,0x54e540aafbd2cae001518c12160c9ed228b7efd40241fd43305040125f1971030084c4ced7e000fcb275838),o 134,o 76,o 70,o 7] ++ (
  kids [4480,2144,1048,336,292] [(266,[0xbca9658743210,0xbac9654387210],24,0x316a8440350103ca58e61f6d8531c7003452b741812a02a90400266153c00f40226988e31b4e29a0e2da4ad68e02ca0d54c105001100b1e66a722486608e1b23cb415c00a8d42422379559d043082e2473138813a93b30),(259,[0xbca9658743210,0xbac9654387210],25,0xa4fc7b0101cc211411dcfedc1a4d9a36000118d2a820208030080509f18d5016467b84740b1b4b7a52087f3cb36913dd171246d63b00080051aa63a638bba2228e28cb04c1106499442e8f553241030e227e28009600671ba388f),(196,[0xbca9658743210,0xbac9654387210],4,0xc24368400af532ba68747800014c1),(194,[0xbca9658743120,0xbac9654387210],4,0xe09682180cee11e5c092f21cb4250),(168,[0xbca9567834210],0,0x0),(162,[],7,0x66184bda500a7010911ca70593f8cab098086900c3ec8826223),(148,[0xbac9654387210],0,0x0),(146,[0xbac9654387120,0xacb9438765210],0,0x0),(140,[0xacb9438765120,0xacb9438765102],1,0xb822121),(138,[0xacb9438765210,0xabc9436587120,0xacb9438765102],0,0x0),(134,[0xacb9438765210,0xacb9438765120,0xacb9438765102],0,0x0),o 131,o 70,o 67,o 50,o 42,o 35,o 22,o 19,o 14])))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40 : ∀ P ∈ p40.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p40 (by decide +kernel)

def p41 : List Part := kids [4480,2144,1048,336,292] [o 11,o 7] ++ (
  kids [4480,2144,1048,336,262] [(168,[0xbac9654387210,0xacb9438765210],0,0x0),(164,[0xbac9654387120,0xacb9438765210],0,0x0),(161,[0xcab9874365210,0xbca9658743102,0xbac9654387210,0xbca9658743012],0,0x0),o 133,o 69,o 44,o 41,o 37] ++ (
  kids [4480,2144,1048,336,168] [o 7] ++ (
  kids [4480,2144,1048,336,164] [(138,[0xacb9438765210,0xbac9654387120],0,0x0),o 131,o 14,o 11,o 7] ++ (
  kids [4480,2144,1048,336,134] [o 37] ++ (
  kids [4480,2144,1048,324,290] [(273,[0xcba9786543210,0xcba9785643210],17,0xf3cb352300403fbc6780f00009841a25208086af8085e0dd681d43687a04180b61bcdfa14000572c2d6e41d8f4100da2c00aa116430000db479ef7f5140),(194,[0xcba9785643210,0xbca9658743210],3,0x306b50c0dc5480f288d60c),(193,[0xcba9875643120,0xbca9658743201],1,0x815946a),(148,[],2,0x2c942336c1f0211),(145,[0xcba9876534210],0,0x0),o 134,o 133,o 82,o 81,o 67,o 22,o 21,o 7] ++ (
  kids [4480,2144,1048,324,274] [o 164,(162,[0xbac9654387120],2,0x8a10f961351b22),(161,[0xcab9874365120,0xbca9658743201,0xbca9658734201,0xbca9567843102,0xbca9567834102],0,0x0),(134,[],1,0x13360345),o 133,o 81,o 74,o 73,o 67,o 44,o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,2144,1048,324,259] [o 164,(162,[0xbca9658743210,0xcba9785643120,0xbca9567843120],0,0x0),(148,[0xbca9658743210,0xcab9784365210,0xbac9563487210],0,0x0),(146,[0xbca9658734210,0xcab9784365120,0xbac9563487120],0,0x0),o 134,o 52,o 50,o 38,o 22] ++ (
  kids [4480,2144,1048,324,164] [o 22,o 19,o 7] ++ (
  kids [4480,2144,1048,324,162] [o 22,o 21,o 7] ++ (
  kids [4480,2144,1048,324,148] [o 44,o 42,o 38,o 35,o 7] ++ (
  kids [4480,2144,1048,324,146] [o 41,o 38,o 37,o 35,o 7] ++ (
  kids [4480,2144,1048,324,134] [o 37,o 35,o 21,o 19] ++ (
  kids [4480,2144,1048,324,131] [o 22] ++ (
  kids [4480,2144,1048,324,22] [o 13,o 11] ++ (
  kids [4480,2144,1048,262,133] [o 67] ++ (
  kids [4480,2144,1048,262,69] [o 19] ++ (
  kids [4480,2144,336,296,262] [(200,[],9,0x3206570d2e5242c1480b38aa015b3132d1e34004e35827801acdd8920c223bae),(196,[0xcba9875634210],12,0x241e82041d9270cca121a3460a231d8eb78ec12805ac40a90bc01c4e3022861124ec348bc9f1456b0024c3a),(193,[0xcba9875634210,0xbca9658742103,0xbca9658742013],2,0x86085b43919746),o 152,(148,[],3,0x31b0190f46a7b06005121e),(145,[0xcba9875634210],0,0x0),o 133,o 76,o 73,o 69,o 28,o 25,o 21] ++ (
  kids [4480,2144,336,296,200] [o 176,(164,[0xbca9658743120,0xcba9786514320,0xbca9657814320],0,0x0),(148,[0xbca9658743120],2,0x1a4a5383803f1f),o 134,o 28,o 22,o 14,o 7] ++ (
  kids [4480,2144,336,296,196] [(162,[0xbca9658741320,0xbca9657814230,0xcba9786512430],0,0x0),(152,[0xbca9658741320],0,0x0),(146,[0xbca9658742310],0,0x0),o 138,o 131,o 28,o 26,o 19,o 14,o 11] ++ (
  kids [4480,2144,336,296,152] [o 134,o 76,o 70,o 22,o 7] ++ (
  kids [4480,2144,336,296,148] [(138,[],1,0x4425543),o 131,o 76,o 74,o 70,o 67,o 50,o 38,o 35,o 26,o 19,o 14,o 11,o 7] ++ (
  kids [4480,2144,336,296,134] [o 76,o 73,o 69,o 28,o 25,o 21] ++ (
  kids [4480,2144,336,296,76] [o 67,o 52,o 50,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2144,336,296,70] [o 37,o 28,o 25,o 21,o 13] ++ (
  kids [4480,2144,336,296,28] [o 19,o 7] ++ (
  kids [4480,2144,336,296,22] [o 13] ++ (
  kids [4480,2144,336,268,259] [o 176,(168,[],5,0x1a3452e0133a20bcc1e4fc01183023c914423),(152,[],2,0x29f28c58b682015),o 138,o 74,o 56,o 42,o 26] ++ (
  kids [4480,2144,336,268,176] [o 138,o 131,o 74,o 67,o 42,o 35,o 26,o 19,o 11] ++ (
  kids [4480,2144,336,268,168] [(148,[0xcba9785634201],0,0x0),(146,[0xcba9785634021],1,0x7648146),(134,[],1,0x3808501),o 131,o 74,o 70,o 67,o 52,o 50,o 38,o 35,o 26,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2144,336,268,162] [o 137,o 73,o 41,o 26,o 25,o 19,o 11] ++ (
  kids [4480,2144,336,268,152] [(134,[],1,0x9122852),o 131,o 74,o 70,o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2144,336,268,146] [o 137,o 74,o 73,o 67,o 56,o 49,o 42,o 41,o 35,o 25,o 11] ++ (
  kids [4480,2144,336,268,138] [o 133,o 73,o 70,o 69,o 67,o 56,o 52,o 50,o 49,o 41,o 38,o 37,o 35,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,2144,336,268,131] [o 74,o 56,o 50,o 42,o 26] ++ (
  kids [4480,2144,336,268,74] [o 25,o 22,o 21,o 7])))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ p41.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p41 (by decide +kernel)

def p42 : List Part := kids [4480,2144,336,268,67] [o 26] ++ (
  kids [4480,2144,336,268,56] [o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2144,336,268,50] [o 41,o 25,o 11] ++ (
  kids [4480,2144,336,268,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,2144,336,268,35] [o 26] ++ (
  kids [4480,2144,336,268,26] [o 21,o 7] ++ (
  kids [4480,2144,336,176,28] [o 19,o 11] ++ (
  kids [4480,2144,336,168,28] [o 19,o 7] ++ (
  kids [4480,2144,336,168,22] [o 13] ++ (
  kids [4480,2144,336,152,134] [o 52,o 49,o 44,o 41,o 37,o 21,o 13] ++ (
  kids [4480,2144,336,152,52] [o 19,o 14,o 11] ++ (
  kids [4480,2144,336,152,44] [o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,2144,336,152,38] [o 21,o 13] ++ (
  kids [4480,2144,336,152,22] [o 13] ++ (
  kids [4480,2144,336,140,131] [o 42,o 26] ++ (
  kids [4480,2144,336,140,42] [o 25,o 22,o 21,o 7] ++ (
  kids [4480,2144,336,140,35] [o 26] ++ (
  kids [4480,2144,336,140,26] [o 21,o 7] ++ (
  kids [4480,2144,280,262,148] [o 138,o 137,o 82,o 81,o 74,o 73,o 19,o 11] ++ (
  kids [4480,2144,280,262,145] [o 84,o 76,o 73,o 69,o 13] ++ (
  kids [4480,2144,280,262,84] [o 74,o 73,o 50,o 49,o 42,o 41,o 19,o 11] ++ (
  kids [4480,2144,280,262,81] [o 41,o 37,o 13] ++ (
  kids [4480,2144,280,262,21] [o 11] ++ (
  kids [4480,2144,280,148,82] [o 49,o 44,o 42,o 41,o 35,o 14,o 13,o 11] ++ (
  kids [4480,2144,280,148,76] [o 35,o 19,o 11] ++ (
  kids [4480,2144,280,148,74] [o 38,o 37,o 35,o 19,o 13,o 7] ++ (
  kids [4480,2144,280,148,67] [o 14] ++ (
  kids [4480,2144,280,148,19] [o 14] ++ (
  kids [4480,2144,280,134,84] [o 42,o 41,o 19,o 11] ++ (
  kids [4480,2144,280,134,81] [o 13] ++ (
  kids [4480,2144,280,134,21] [o 11] ++ (
  kids [4480,2144,280,84,19] [o 14] ++ (
  kids [4480,2144,280,70,21] [o 11] ++ (
  kids [4480,352,280,262,208] [o 168,(164,[],2,0x29c82704a274b28),(161,[0xcba9874365210],0,0x0),o 133,o 76,o 73,o 69,o 44,o 41,o 37] ++ (
  kids [4480,352,280,262,193] [o 84,o 52,o 49,o 21] ++ (
  kids [4480,352,280,262,84] [o 74,o 73,o 42,o 41] ++ (
  kids [4480,352,280,262,81] [o 41,o 37] ++ (
  kids [4480,352,280,208,168] [o 76,o 70,o 7] ++ (
  kids [4480,352,280,208,164] [o 76,o 74,o 67,o 50,o 42,o 35,o 14,o 11] ++ (
  kids [4480,352,280,208,134] [o 76,o 73,o 69,o 44,o 41,o 37] ++ (
  kids [4480,352,280,208,76] [o 67,o 52,o 50,o 42,o 38,o 35,o 22,o 19,o 11,o 7] ++ (
  kids [4480,352,280,208,70] [o 44,o 41,o 37,o 21,o 13] ++ (
  kids [4480,352,280,208,44] [o 35,o 7] ++ (
  kids [4480,352,280,208,38] [o 13] ++ (
  kids [4480,352,280,196,146] [o 81,o 74,o 73,o 44,o 41,o 37,o 35] ++ (
  kids [4480,352,280,196,131] [o 82,o 52,o 50] ++ (
  kids [4480,352,280,196,82] [o 73,o 52,o 49,o 44,o 42,o 41,o 38,o 37,o 35,o 21,o 14,o 13,o 11,o 7] ++ (
  kids [4480,352,280,196,67] [o 52,o 50,o 38,o 22] ++ (
  kids [4480,352,280,196,52] [o 42,o 35,o 19,o 14,o 11,o 7] ++ (
  kids [4480,352,280,196,50] [o 41,o 37,o 21,o 14,o 13,o 11,o 7] ++ (
  kids [4480,352,280,196,38] [o 21,o 19] ++ (
  kids [4480,352,280,196,35] [o 22] ++ (
  kids [4480,352,280,196,22] [o 13,o 11] ++ (
  kids [4480,352,280,134,84] [o 74,o 73,o 67,o 44,o 42,o 41,o 37,o 35] ++ (
  kids [4480,352,280,134,81] [o 41,o 37] ++ (
  kids [4480,352,280,134,69] [o 35,o 19] ++ (
  kids [4480,352,280,84,74] [o 50,o 49,o 38,o 37,o 19,o 7] ++ (
  kids [4480,352,280,84,67] [o 44,o 42,o 38,o 14] ++ (
  kids [4480,352,280,84,44] [o 7] ++ (
  kids [4480,352,280,84,42] [o 7] ++ (
  kids [4480,352,280,84,38] [o 13,o 11] ++ (
  kids [4480,352,280,70,37] [o 19] ++ (
  kids [4480,352,208,76,67] [o 56,o 42] ++ (
  kids [4480,352,208,76,56] [o 38,o 35,o 11,o 7] ++ (
  kids [4480,352,208,76,50] [o 41,o 11] ++ (
  kids [4480,352,208,76,42] [o 37,o 25,o 22,o 21,o 19,o 7] ++ (
  kids [4480,352,208,56,38] [o 21,o 13] ++ (
  kids [4480,352,208,44,35] [o 26] ++ (
  kids [4480,352,208,44,26] [o 7] ++ (
  kids [4480,352,152,84,74] [o 50,o 49,o 38,o 37,o 19,o 7] ++ (
  kids [4480,352,152,84,67] [o 44,o 42,o 38,o 14] ++ (
  kids [4480,352,152,84,44] [o 7] ++ (
  kids [4480,352,152,84,42] [o 7] ++ (
  kids [4480,352,152,84,38] [o 13,o 11] ++ (
  kids [4480,352,152,70,37] [o 19] ++ (
  kids [4480,352,88,70,52] [o 42,o 41,o 19,o 11] ++ (
  kids [4480,352,88,70,49] [o 13] ++ (
  kids [4480,352,88,70,21] [o 11] ++ (
  kids [4480,352,88,52,19] [o 14] ++ (
  kids [4480,352,88,38,21] [o 11] ++ (
  kids [4480,112,76,67,42] [o 37,o 21] ++ (
  kids [448,304,268,259,168] [o 148,(146,[0xcba9854763210,0xcba9854327610,0xcba9854671032,0xcba9854231076],1,0x54c635),o 84,o 82] ++ (
  kids [448,304,268,168,148] [o 100,o 98,o 67,o 38,o 35] ++ (
  kids [448,304,268,168,146] [o 97,o 84,o 81,o 70,o 69,o 25,o 21,o 7] ++ (
  kids [448,304,268,168,131] [o 84,o 82,o 22] ++ (
  kids [448,304,268,168,82] [o 69,o 7] ++ (
  kids [448,304,268,162,137] [o 82,o 81,o 37,o 22] ++ (
  kids [448,304,268,162,82] [o 11] ++ (
  kids [448,304,268,162,81] [o 11] ++ (
  kids [448,304,268,162,74] [o 22,o 21,o 19] ++ (
  kids [448,304,268,162,73] [o 19] ++ (
  kids [448,304,168,70,21] [o 11] ++ (
  kids [448,304,140,67,42] [o 21]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : ∀ P ∈ p42.map Part.P, Done 11 P :=
  batch_spec 1 6 11 rfl p42 (by decide +kernel)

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
  p42.map Part.P))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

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
  exact b42 P hP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_eq : (nextKeys data4).drop 236 = data5.map Prod.fst := by decide +kernel

theorem five_ge : ((nextKeys data4).take 236).all (fun P => decide ([4480,4192,2320,2060,1160] ≤ P)) = true := by decide +kernel

theorem five_len : (nextKeys data4).all (fun P => Nat.beq P.length 5) = true := by decide +kernel

theorem first_five : ∀ P ∈ nextKeys data4, P.length = 5 ∧ ((¬ [4480,4192,2320,2060,1160] ≤ P) → P ∈ data5.map Prod.fst) := by
  intro P hP
  refine ⟨Nat.eq_of_beq_eq_true (List.all_eq_true.mp five_len P hP), fun g => ?_⟩
  rw [← List.take_append_drop 236 (nextKeys data4), List.mem_append] at hP
  rcases hP with hP | hP
  · exact absurd (of_decide_eq_true (List.all_eq_true.mp five_ge P hP)) g
  · rw [← five_eq]; exact hP

theorem finish_up {l : List Nat} (hS : Shape 11 l) (g0 : ¬ [4480,4192,2320,2060,1160] ≤ l.take 5) : Painted (quad :: l) := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H4 := by
  intro l h1 h2 h3 h4 h5 h6 g0
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 11 l h1 h2 h3 h4 h5 h6) g0)
