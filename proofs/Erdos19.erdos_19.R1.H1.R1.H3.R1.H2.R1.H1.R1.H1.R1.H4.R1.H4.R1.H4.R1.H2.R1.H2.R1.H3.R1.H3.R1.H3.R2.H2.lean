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

def data3 : List (List Nat × List Nat × List Nat) := [([7168,4480,2816],[0xc879ba3426150,0xcba9876123045,0xcba9873426510,0xcba9876453210,0xcba9876213450,0xcba9876423510,0xcba9876423105],[2240,2208,2144,2096,1664,1568,1216,1184,1120,1072,560,112,52])]

theorem data3_ok : data3.all node = true := by decide +kernel

def data4 : List (List Nat × List Nat × List Nat) := [([7168,4480,2816,2240],[0xcba6789213450,0xcba9876123045,0xcba9876423510,0xcba9876453210,0xcba9876423150,0xcba9876423105],[2096,2088,1664,1568,1312,1288,1072,1064,672,560,304,296,56,52]),
  ([7168,4480,2816,2208],[0xcba9873516024,0xcba9876523410,0xcba9876523140,0xcba9876523104,0xc879ba6543210],[2128,2068,1664,1568,1552,1312,1296,1216,1168,1120,1104,1072,1044,656,560,532,352,336,304,276,208,148,112,84,52,22]),
  ([7168,4480,2816,2144],[0xcba9876513024,0xcba9876523410,0xcba9876523140,0xc879ba6543210,0x9b8ca56743210,0x6b5ca79843210,0x6b5ca49873210,0xcba9876523104],[2072,2068,1664,1552,1216,1184,1168,1160,1104,1072,1064,1048,1044,656,532,336,304,296,280,276,208,176,168,152,148,84,56,52,28,22]),
  ([7168,4480,2816,2096],[0xcba9873456102,0xcba9876543120,0xcba9876543102,0xc879ba6543210,0xcba9876453210,0x9b8ca46753210],[2054,1664,1540,1216,1184,1156,1120,1092,1060,1030,672,644,548,518,292,262,224,196,164,134,100,70,38,7]),
  ([7168,4480,2816,1664],[0xcab9783426150,0x9b8ca76423105,0xcba9876423510,0xcba9876423150],[112,52]),
  ([7168,4480,2816,1568],[0x9b8ca53726104,0x98bc756a43210,0xcba9876513024,0xcba9876523410,0xcba9876523140,0xcba9873546210],[224,208,176,148,84,22]),
  ([7168,4480,2816,1216],[0xc786ab9423150,0xcab6789423105,0xcba9876423510,0xcba9876123045,0xcba9876423150],[560,56,52]),
  ([7168,4480,2816,1184],[0xc879ba3526104,0xcba9876523140,0xcba9876523104,0xcba9876523410,0xcba9873546210],[1104,1044,560,532,112,84,52,22]),
  ([7168,4480,2816,1120],[0xcba9876513024,0xcba9876523410,0xc879ba6543210,0xcba9876523140,0xcba9876523104],[1048,1044,560,532,208,176,168,152,148,84,56,52,28,22]),
  ([7168,4480,2816,1072],[0xcba9873456102,0xc879ba6543210,0xcba9876543102,0xcba9876543120,0xcba9876453210],[1030,548,518,164,134,100,70,38,7]),
  ([7168,4480,2816,560],[0xc879ba3456210,0xcba9876543102,0xcba9876453210,0xcba9876543120,0x9b2ca16873450],[100,70,38,7]),
  ([7168,4480,2816,112],[0xcba9876543102,0xcba9876453210,0xcba9876543120],[70,44,38,14,7]),
  ([7168,4480,2816,52],[0xcba9873426150,0xcba9876453201,0xcba9876423501],[35])]

theorem data4_ok : data4.all node = true := by decide +kernel

def b1D : Nat := 0x2bead747e714160a85a4616b804c8a15afb0742055e8cc24102892ca141c6b173a03308ff8ccdc18f44aeeda421eff7d18b476c10d333c64a0cd4eada76268a1b1a2f2050022342620902840c18c41f2890a20048082e55611b6e0221b209005c38025428304a4b403c886d091cb4c950a0100c200950700a8c48966dd80a03e12309e108e46081542b223493449450c8f82540c756c5fd446a0700205c55012d9240d09f4ad111c128028089a098a80241ab41a86023440803e150449220888c6c02340004b40a58bcfc1c8d62663dc5aa2688b87751badfb5192b4570cf39e3ff77bdccbf01fc3044f7d4d54382327ca753b1f7c86be8556ede1b69d1b693b2ccf6cd5b670f63f97c0862d43b590f6e7f4ecc3549bdff805711bf48dcf536379c6b4b9b21c5561f3d4c814fb9b103ff90bf48fc266a0ace91e26bcd18f1a6a4859ab91a4b5ce321b65bbbc028021000005008000e834108100a84308280c00008180000c1a422044001d0400044000013000800002206080010000180202400d801c0eb0000502400065040004605cf5b3dcf00f59a601e2628f3e85cc15b4ac77601089dd74a102114ce2e032cde44bbeb211a21bdc08540541701ca8996f2a01780cb83c0300c89f020766360ae43091edc355d080b2b9d12098b0601401cb4c2401bd80a25a980c08c089a1dc0598bc025b3fa04df0e991141112728b85d01e8f93d525481c1412790192d138a435c380b1244c9810030d0b08a31149a0158310744194107ca01038e345585608a941c31000280a45a3416caace3842cb810e109201a0a4ec338f0d332080809a22a0601ca752320c58027400a914802821972a890ac282981ba044a320830aa06874400e8a2b4fc0404e862924d40860a34013104bd16f14d400531810311209d59843116140875b63a01bf3f5976ac6ee514cb2db9ce72dee5014e07293bcbfb62283eb20d6dfb751ec23fb573d83309c897402bf5cd957d2fec095883f977475a5d309daf92d7b31697084cc0ad876b7d54cabd2d6e7e09c30464028448073e296cff641c506b00074844163860c41da2e62800a49609bdbb92c05789fb43a3a17380512e7c28bd639ea65631f45c34644526430910bc84523157d6fa7844754e9a010651a4ea7ab6a07d19d6dba01fea58b6cc023b3e28dc0f5bd514026d00269704ca4fb90fb0858410dca5fe5a3a00b3232d54050c13a1302a4f21c6294492ba54003491419a8241b843e119f3df9e988418478181044072dfdc250643e2e24febd20d8181704c10ba7a0a4a90159bee5b5ee3e36e2eff672f72113363e260a81a4eacbbe22bd50f71a85b1b36555dde37e03c90d87af40db43a30902a540fcca36259ebfa8c8435f2982351687e7518e4aff737459e8044f1ee2abae0da28c11aae133871afb80575a5725bc6cc006be0a90418c795b5a4efbff632d999a55c28c1c5a01c85a10ea7e2406b0da19d46192071a1b87e6e230cfd5d8239ac01d0d39ac6398104b3508fa438536c9ffbd701668eee809872d0f560c20ff1c38fad58eec98d345d0481c74c1b0ef34e5d2afe1fd8273800010460148000000800001002080014105208600000140ac000000094020880d002400ac4000000240000000100c809008200220500009000842008001300600220cc819263501ba485089ddcd956793832c90a50644f39b0bd4fa3350a002f2c0c817b6f8000ecab455404e90bada101bd24dc29d25a9c0ad1f6c47740216213a4b3207008613048102464077ed602f9dc36608e720460c8f5e43340bc131172369460509ac2eb509c181651b1e0627c6f316240049f0599017054c350bcdf5e9403a0a54f07f7e0ee7405c629a40ceaaa19904b9ba19ca0d008e7158910ebbee4d98cd4d88c2d84cd14ea0bcb4424dfc0d4ab845dc1209644714b7294a8c401121f9b82aa58222010020c01008100602010208040c402850108908100c215802900011cc20000012188000560000c0010108203802118001060010218012041880100018007882010b5d3b558ec2d5cb8e245a0a31263469f42260d081eb30a489d44913d0002137ad58488f0ea05fbd82d99d9d46b128199b29901b92008d48443985c857f8ae41d8633c440a2522e29d54448ac124d0270012750af6b1433af3086826d4fbc6233970cafe4e24a7988c2bb197254044a83cdca51ba09580dd40bc492a6206b04c22a8314b417a9a632bf551fb8e46d982bbddb7d56ebd8eae76d91ef318b4ff2027f328c8ea248267312c686e8b9a6cd453444198d8b100aa7250d67e1f32a2c871f7ae9951ffb8f080500c010226461408202041dca0000004010840500101924424773c0008d830000955c4660804cc02f090500060a50aad1030f958c80600c781300934849398404806416452900624380146708c08d224ddda81106662eea20062344220260889e1ec81a08e64359cc0df031849a94284bc00324300294d10304c092191a202d019e141801a59e18a45dedacc10038038242d857f70093499565a01df87283f62a974638054451cc6e19b227759002d50bb2f0d3c47a70b8a8aa5c376b0acd3802a080912ff7c8618c7797184cde053cd6049ff686d50c259d63237f96728290eb1036972a62aa7cc080660d0cc89b831d4a1375572606f2934078859ab50c03f67496c64542cf20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_0 : Between 10 [7168,4480,2816,2240,2096] 8192 1664 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],8192,1664,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_1 : Between 10 [7168,4480,2816,2240,2096] 1664 1568 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1664,1568,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_2 : Between 10 [7168,4480,2816,2240,2096] 1568 1552 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1568,1552,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_3 : Between 10 [7168,4480,2816,2240,2096] 1552 1540 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1552,1540,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_4 : Between 10 [7168,4480,2816,2240,2096] 1540 1538 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1540,1538,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_5 : Between 10 [7168,4480,2816,2240,2096] 1538 1537 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1538,1537,1,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_6 : Between 10 [7168,4480,2816,2240,2096] 1537 1312 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1537,1312,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_7 : Between 10 [7168,4480,2816,2240,2096] 1312 1288 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1312,1288,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_8 : Between 10 [7168,4480,2816,2240,2096] 1288 1282 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1288,1282,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_9 : Between 10 [7168,4480,2816,2240,2096] 1282 1184 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1282,1184,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_10 : Between 10 [7168,4480,2816,2240,2096] 1184 1160 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1184,1160,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_11 : Between 10 [7168,4480,2816,2240,2096] 1160 1154 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1160,1154,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_12 : Between 10 [7168,4480,2816,2240,2096] 1154 1120 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1154,1120,2,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_13 : Between 10 [7168,4480,2816,2240,2096] 1120 1090 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1120,1090,3,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_14 : Between 10 [7168,4480,2816,2240,2096] 1090 1060 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1090,1060,3,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_15 : Between 10 [7168,4480,2816,2240,2096] 1060 1044 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1060,1044,4,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_16 : Between 10 [7168,4480,2816,2240,2096] 1044 1034 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1044,1034,4,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_17 : Between 10 [7168,4480,2816,2240,2096] 1034 672 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],1034,672,5,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_18 : Between 10 [7168,4480,2816,2240,2096] 672 530 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],672,530,9,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_19 : Between 10 [7168,4480,2816,2240,2096] 530 137 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],530,137,34,530,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_20 : Between 10 [7168,4480,2816,2240,2096] 137 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2096],[],137,0,28,530,b1D⟩ rfl (by decide +kernel)

def k1 : List (List Nat) := [[7168,4480,2816,2240,2096]]

def b1 : ∀ P ∈ k1, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((((((((((b1_0.join b1_1).join b1_2).join b1_3).join b1_4).join b1_5).join b1_6).join b1_7).join b1_8).join b1_9).join b1_10).join b1_11).join b1_12).join b1_13).join b1_14).join b1_15).join b1_16).join b1_17).join b1_18).join b1_19).join b1_20) (by decide)

def b2D : Nat := 0x3fdf6fdbbdcf90a1e5a463bf1465158aa33992a41132a0a3ff625866735b436dccda6e192439f79b3b018a70a6676375791a61a817868390fc35d179c59433f9e4ad2fc9455852381e04a104802a14db79e02b9d9464ad88668d7b29812a62115449417f21417928008a0012100a7031854ab5c808341b82004014020d531120458c109108941022081b0900850453512830881824308c4212015410211409e009808225ce60420831204260264002c59a30045570d4001000108aaca01a69281c10604856000040f9580d0352214114559d00530e6da1cead2433a600968a001b41009090a45c917960122117c035e2150c0250838dab0201b53bce5aae809f8dc7c947a0871f38ebe8f957b4ad0f6eada304b9e1630741ee8217760cf865cb90af1d80589f831831d9637e4a8e66e5b086ba28e89b93ad948b3e6045387722c99bdb6d361051ca20efbf86197bc390c7a7204efce75dad978e88fef6367e05e68874a527f6282a2d7e25fae6b81d84923c68021bf56a9feef8b529cf80f27cf49596662b8678e33143ca7d617c63b9d7d51bdd2020e5a7bc86e77f2b9830ddbf848022010f02002440b01b041a08452225400001631081d084201a803022000080220103c1d800826c100a0098600086400021b8c06244081821820400020050010202495001869b30008200001904188c42024c2c7119960d9b0325a90c0f183ec35a211517c8c19c83454851f8a5f1a18c65aa93bd01834467218215b2b3e4b140082226a3c04162b65cbc5a02357c1e3600ff1d1a86c4c94b0c19a6c0adace8c638ac6432144c1d43b94095e300382b82ae8204a96602ed9f2071383090e87e05361173135d7c22e9609807b9724520c7ed98639864fd17111c404449538201526eb092742633b0301aae00011136f0f3a5bd93ec004ef386d61f008b069044905a027009039482a6822d29e42a337de420a0c1c6cb6564014421129c9a5ef00002dde0510cd21c21b9a40d09390060215f00703a92d0c301ca9dcb5304ca2304401172b002cf1002e28064552412021905524d101b81d49e8925a8028a1a822810900272a985470291100280194ca424900151838442b484209852c8ca744e105d12919018a010a805a7110688461409402a8f678d5080128211dc830f625448b5bfdc9f08d64e00a40688fc16f0731041d6c5917d7136165cdf7c3fa0b1c63ce2ec50ac89ad41e0599a9a8e1e7d805fa78347bc6dff5bfb580d9d6cc5089b4d7453c732ebbd81d62c7ca284d8bbe337820260dc2395c98921fe521882f209286f90c8c868cad014fc8148a590920d21822a67a1a2070d8fbf852494320586bda98cc02a148ca3613e8351b124c0597aa8d311e004b331eee32ba912240947001480448b16f2c039ed00067c8095a148baaaf0900bd0b070e933bd264d5c8b3b0291c0039fb80b688eae440d2c3efbc28f271afca51bcbd81263c3104c16d1c9e63dd246f9b3441aa8c1510222f1b85a44981f456c13d4bac840a8f2432f882886764cd08092658aa5350e4e9402f022c23301a11681b1204623a92a6815b7013a4da7369921a10948595070ee316750703d3422e418174c512852e40589196990d8a3d0588bea479de0f32679d69c7ecd7f0b8fea224018c72c44f9223c5cbd539c261610b31c3b98d889307dfbfd2aa59eaddc5c063a5a4d68d233196472cd414d61d2c7bc2b5dc6440b0452692219332f4e6c9c66ef43e2217f3291b32e574700a93076e7799cca3ba889015d2fafe55ac92dae8fe637fb4aacc64031821a8e2967b888a6f1c209ec89ab9b8838b7237cb9a3edbea33d0384c9dcb4341624e6275995c74e91afe0088d15d448ff73d982f3911e9fa733869c6e9e0e7b59426f31fbf4aa3ce1360d7783da58601ac016a1c1746f6c480cb20a2d2704b7dede6d4c3866ef950390a65db3f6fe99b9b32bede6b7dbcb461e290b909504b629b6e856e07bf15630000800084c1830004092020cc0200494a302002002402010882c400000040004e00000410100110400000010006900201400049911044080000e0003110004482020440400108000000051208112a2002d80012624473af424206b706c8da6068888200b83385a3300b119e07a67b589821f0e03f8168491125d1a251c116c3750507b5d204500d8dc05a57240029c90449e2259bb820034652122091d60cb4419a192184f8afac7d2304841091f406c0370c0491240080060311886904f050c429d2b406315601b01c4701835892c2e01b8064a0b912f21aded89b30405c95506e1923ab0eec9142e0e61b395ae5d6818a8617905650e41738a023220ead973825a92a41ee88fa048912e2a216668810115abc992ec36254b4c81250a58030ff50486f0b015af496aeae4ac0881073c05916200363407170d834801d560d451bd716c84824e3740081e40047d000102001640228020020459a010108000109402100207608800005003810108c352210288840084830356393044001620200407049048d01000062408884d00281100000f100000010041e02142448004011002f245947c04cb2519e8325089283d8d93c5c06c940a161280bc62f44308c7526391b21b84e74e476f8e9118d1b5653923e0e0150520800128348f2a2ecc124090d5d6739c01f6728dc570436a55800aa23118cddf4057fea4da71e111462c89353339f574a487949715024d1166f684d1a2a084729271d15527908121502319320fd5a31a376321200c149e0f6e640694de813d03302228419add3a81a6f01058c609642dc3184818e890958b98972dca98e7290bc3a59252489fdde965e22026928b56898898d9677f8f8fdcd562c93e025bb3f0516fe71bd6c3b2a89a2613e80d2b75e7f69bdeee10eb2e014e480385ffedc9c1200b8f1d833449028c0511a31480820d80c08023860e022000201012352944052480e1190c2100cba408880018ba3078014a2006030132200110e002b2010802c0014043502186b48866124212e02dc8d18e000300f04d12902485a61411499426e1b04285a8528c082412b0b3406c00501166196041ccc422c6a4004a46335c600140aec4897f1e0b90aa22c9a2ba889bc820a62087d185a0820164e320308923f200450a1ef59e208644816b20278d0d1d46cdcb5d7464282441c30421da3acdb5cfc88e2f1090515ef90d409b28d2a0eb8f6fd821d6baaef49e008813a624c680ca4e3a5554a546622252212e6bc9ea2e2897932590586d54f7904532a04148fb00126e62043922800a768688336e34827fc1f98202c044c445dacc60b1ab661a8462216e628001007932c61874cc074b0172a002a0e82515e5843ae1b3c326062dcc1ac498829a4f3020627320e5589054

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_0 : Between 10 [7168,4480,2816,2240,2088] 8192 1664 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],8192,1664,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_1 : Between 10 [7168,4480,2816,2240,2088] 1664 1568 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1664,1568,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_2 : Between 10 [7168,4480,2816,2240,2088] 1568 1552 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1568,1552,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_3 : Between 10 [7168,4480,2816,2240,2088] 1552 1540 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1552,1540,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_4 : Between 10 [7168,4480,2816,2240,2088] 1540 1538 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1540,1538,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_5 : Between 10 [7168,4480,2816,2240,2088] 1538 1537 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1538,1537,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_6 : Between 10 [7168,4480,2816,2240,2088] 1537 1344 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1537,1344,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_7 : Between 10 [7168,4480,2816,2240,2088] 1344 1312 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1344,1312,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_8 : Between 10 [7168,4480,2816,2240,2088] 1312 1296 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1312,1296,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_9 : Between 10 [7168,4480,2816,2240,2088] 1296 1288 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1296,1288,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_10 : Between 10 [7168,4480,2816,2240,2088] 1288 1284 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1288,1284,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_11 : Between 10 [7168,4480,2816,2240,2088] 1284 1282 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1284,1282,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_12 : Between 10 [7168,4480,2816,2240,2088] 1282 1281 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1282,1281,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_13 : Between 10 [7168,4480,2816,2240,2088] 1281 1184 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1281,1184,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_14 : Between 10 [7168,4480,2816,2240,2088] 1184 1168 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1184,1168,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_15 : Between 10 [7168,4480,2816,2240,2088] 1168 1160 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1168,1160,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_16 : Between 10 [7168,4480,2816,2240,2088] 1160 1156 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1160,1156,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_17 : Between 10 [7168,4480,2816,2240,2088] 1156 1154 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1156,1154,1,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_18 : Between 10 [7168,4480,2816,2240,2088] 1154 1120 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1154,1120,2,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_19 : Between 10 [7168,4480,2816,2240,2088] 1120 1092 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1120,1092,2,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_20 : Between 10 [7168,4480,2816,2240,2088] 1092 1089 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1092,1089,2,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_21 : Between 10 [7168,4480,2816,2240,2088] 1089 1060 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1089,1060,2,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_22 : Between 10 [7168,4480,2816,2240,2088] 1060 1057 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1060,1057,2,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_23 : Between 10 [7168,4480,2816,2240,2088] 1057 1042 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1057,1042,3,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_24 : Between 10 [7168,4480,2816,2240,2088] 1042 1034 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1042,1034,3,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_25 : Between 10 [7168,4480,2816,2240,2088] 1034 1029 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1034,1029,3,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_26 : Between 10 [7168,4480,2816,2240,2088] 1029 642 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],1029,642,5,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_27 : Between 10 [7168,4480,2816,2240,2088] 642 530 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],642,530,7,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_28 : Between 10 [7168,4480,2816,2240,2088] 530 276 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],530,276,15,667,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_29 : Between 10 [7168,4480,2816,2240,2088] 276 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,2088],[],276,0,48,667,b2D⟩ rfl (by decide +kernel)

def k2 : List (List Nat) := [[7168,4480,2816,2240,2088]]

def b2 : ∀ P ∈ k2, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((((((((((((((((((((((((b2_0.join b2_1).join b2_2).join b2_3).join b2_4).join b2_5).join b2_6).join b2_7).join b2_8).join b2_9).join b2_10).join b2_11).join b2_12).join b2_13).join b2_14).join b2_15).join b2_16).join b2_17).join b2_18).join b2_19).join b2_20).join b2_21).join b2_22).join b2_23).join b2_24).join b2_25).join b2_26).join b2_27).join b2_28).join b2_29) (by decide)

def b3D : Nat := 0x1fa5cb68d4f1402837f76ec7e74d307517d183df8f9b7e588bae1b4b846d49e86103b5b88013b5dbc7d5f686da3b17c894595f0bafe67e0665049c802c3faed666401129e21103049838a71155502441c082823a2850304830840112349c01c4191206281220c049011090d0f4a901f4110026a264c2000447926e023e1467903199f71290c414c5ca1622044415260520e822600e143071142309620a590990840500803f48716917544209185097401d2406006041e79345c24881000b04c248631ab56805f382764404acf3ccaa58539c815c828efbbc72ca4409f394a2471cc83d1123261ec888b60e9abe65705e226d4ff5daca8c471756b53aa6328259f47f91fb51df876241fd54bf8782ac0590ab063d3e3d2bd313f1676855bbc1b972616db38d086e1a1f6ac9e29217afda1abf9ed31ad391b3d2403dd731225d7fceffd400202002048b089100002804000041662082142205304008e0052c1200800080458180808020004020b4104098084100441112420e0043100004000c003210f0007c141a428200a3770b3cb0d05bd580cab3e958e9d621c930ba4608649035c368819298d2e6db3c9c08576dfb2f8001b5d80625818dc98363c8ce3095904808259217d0fe144d2d9388a48028a9276480101662a318036060c6f2147918591e9f021d07065d0505e640d0208950506c3fac5a30054444221063582ba43cf16b419b64e0002783884003c2720a14082048113492c572c2062f440e8a611b930c605a2c22543f60a916048dd6205212748044a209d4611b477401c3232a01788000f864c09fd8822224dce000428f141a3923601920c469c3ce84030a08e4202508b50e88811000688201101008e9236858f540c6b0540725c040a1a42023b03316203c5dab26f761bf747a2c878f25f05af80e7a7bd9724d2c365dce320f827d0f65785413aa219d66391bdb44076e3046c637abbc281d1bc070d1cb2ad5eb6d3de35ce1c114f1a600849ae8e71262ed3f590087279c18c40d5a3d0c632afa0aa0438e43ba65b1a8990b81338293882910d50b1838cee2e2750322b402d47593b424684c43d60076625ed869d80d7dff3e57600148d3348cd68687be00aceb2ba0507de33c13cb103700b7c4c8d24830bc51f9772a831eabcc59882a8daddb79c365042b64a6ad369aeb431841f08a55421064c0229e1ad382b228a221092cc4610aec04000c402055108140d81a34811083d03c05a9434f64461f3d102bca409942a55d08ff02e24c08439aac8288e04b0d24a1991046188b774dcf688d655485cf30f0f8105a54777a4e055b52b6ed0df8afd86040d4439337109595313e15cfa2b44409afdd695c9328a7ff7df84a1d86c50e2deab4bf64569034133944eb8c371f56d5f0347c92e990aecd67031b6f751a803c80a3e0acffa13538b16c57caa01670c577754de324f25c5cf8e1c4e64d94bb443382bdc5c7f784a2a3960b6cc08eb99f09d5e5e4d84494621774515b67ba8009b4641977e33c15e724912e55f443d3808e9a8b0000800010005008000000009820000001302018110000030008030084000a050a0802000040040000031101020160000900002a204200081004002300404288879cab3bd300d45a2175a3bc6012ef873d021026090139c8c3eb22e08b14f62c102020aefd3d98cdf001e744670fc03e89a1e4948cd80f99161746e20569906208c3384b459818e0e5719d54f459c412903f00d0e0e312026b2660511c501fe50835049c21cdcd280b44392b848b1d24b84532deb173a63c5441565ca0372e651c9a4a80cdd14bd60f07ba700c064eb024d394163ccf10630b596c2488e844c0a2858a4401c66f4044782c5904d4596420480107e8a3b570e68148d7f220ab435066fe108428c6040020c808204040090021202a4800028c1310304c00188c8000084e202430140340a07811a022846090041a484504400a0000a800808005940100020d300a81c5042020042e15044ea150228aa92ba9ca0a006871949e2080a51b01082a0a0d58c4ca603e62622250a26d520924018cbaa685aaaa733aeed15e36e06c3a50d5cc7c3da285a926efa6340296a151281425581a1101a87290dc89505c00062493821320d2a0e992c2184201468008822e410819584199064410003ba6862fa3cc2eee3b667a8c57dcb7988bd174ad3793195f196de1a98aa077d764c10e7622a5977321bbcb3b0d31514c076dda4dfb3264c9ee7618ec6bf5906a7e0c00891031a3300209a8222818010638a08808020a0c11208112ee22f5346810e0038689c000a80b4046047114108440008918040201123c4804c424440508469188ae16344046648f00aaa0b204524c224abebc802a05360a560008c016102970530182a1b77822a498058014166a953f4204190e64e12e143b80ca0c8291b10362900a43685cc70a1033e0403cb913c123e96c05bf805340853a02fd03734c998421249d40a974e7d64987146728d60bb23ddba010628033a535b261a9b87c29818c5a251194a1cb678a24f45ddaf65170c8859618e8876de8b4546b95045502b821aa501df0e4a74835e2c354c1eb216fdc8dc28ecdabaa62a4963da613313702d13e878

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_0 : Between 10 [7168,4480,2816,2240,1664] 8192 1090 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1664],[0xc789ab6543210,0x9b8ca76453210],8192,1090,11,517,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_1 : Between 10 [7168,4480,2816,2240,1664] 1090 280 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1664],[0xc789ab6543210,0x9b8ca76453210],1090,280,27,517,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_2 : Between 10 [7168,4480,2816,2240,1664] 280 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1664],[0xc789ab6543210,0x9b8ca76453210],280,0,39,517,b3D⟩ rfl (by decide +kernel)

def k3 : List (List Nat) := [[7168,4480,2816,2240,1664]]

def b3 : ∀ P ∈ k3, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b3_0.join b3_1).join b3_2) (by decide)

def b4D : Nat := 0x86e6c5f274f628b9c46ac1a0b451bf0e5776334bb0d03ba537c3bb148e0814f705baf6ce03980af3bd4ffc66b975117e2aac389983837302ad1ad817e971004a41480de0ad1c6a8d222246573b4c689903a450820600513884c34bac002e8a81020ad60466b8002e5841e0122411100c405a921885b482160533068869dad853a007a15148384c28c8946259c8832a2592a60c0f9661b8900a092ca898096e02801504823688015d00820c2534f8c61292f0b90418b49142209bb216819cb05cd8a3eed6432d3f5049e046fc028099ecdc3f84798e76fb40032d10d66e888dff822a00b7053e51576e7213b0b4640fbc89b20549264dfd2e62239892b4e54f8324ced93e0d83ef7ce6dc60a1901d3b6cd70abb64d654793c30c45d5b8fd9c8273b9457814fccc21848cf7a055734630014e533ea521735402e2aa8314180808c950004c4320c10001588022400941111001100c800040880c8058010040e00391042148084390b10029000280483189510a000a7240ba88088620b2037b89015f09002d980627138c6810e0585653e105b1a884c2383996910f40db0c6a10744e10e046030123c01d1a8f5bc101016a528200c89605401910d04440cd2a548ca41780304b2114b3094904313874b3c44500a45898cfa8a1a32a01bb08345225312402101304382b088413002aa508246161a4f5020d405846c859108943991152419660932aa600023000093153690b748471509184909d0823e244100a180e018143004022101fa226e443881023b6210514d11c01540051732302316116872046b468085e7c20d76202100b10018103431511a510414a0cd0644233d05e37565717e6c1e00c608516392240271308441472dcb2b33eedb3ec04d1dcad5586429492a91d16d96800ff8eaae64a7de52a25feb0e84449c7ce02aa31ef335a8794ebd4399255db3a9ac235ec22312c4a988c5c984a61c6610947342956f66f7205be01603a24110a0a2565537bc733a5e0954186854211204a0000d82c487da076aa4448070ccd50802ea496c1593fd47058a04d86e71c64d4c846bdd060bc12ee3377a3e28101926512000de776b6d0c728fa165228cac3c7eee047180c665f045a7bffd0923c2061510c463145a1ca81b28242a84cb2062041100923f45704252c7e0e0620e6e489f21204a21b35534484a421e49dad811fc403a2ac15069db62458a704269e828cc04627a2ac3a5e34db4b4d4573fd5973ba6cd63f8ef78cbe592b157bdfcd4e262fe995d6cee366408f9cce119022018e553d21e6a313d18a25ae92c292bc453208154e6f3453f391d738441fceffd8290598be54e07fabc2aac0a3dfcde760f343095bc3f8898b98bb5b04317234191315123ec972b488e03412726642243dd6f714def1ee8993f46746a0ff5cbce399013ae1776472192000666aad7f11e0892fd76bc7e5e98142379ba6322101090b4b0790b7e308bbe10100480400a0600a043080010004000058cb000a0080508408403830000003004804014000a0820280110240084420a80000842090010400000000201082164313201e81010ab822bee03c3577649200770af8af1784401201640a845e3358784c01ff008c34a2c014c409dc4420339c8127964c5d22001331299502ae16c820609002b40c9055300670843c81c020692097418e1ca041d02da22806a4400b04b3c602000d1aa74401ce3691d24acc00984b9035b68f0321c89e4840c0c41922f1bc8550846e090a696504c29cd216a725270c3140b8e0cb080b623e3f061c4029ac8edd5a3006c00840a068c4524d48c8330d5ca1da01090000200226811100a182812500009610089322000c8012002045100cdc9e2024a0f2282850888068003c80391440401481010c00200030201820b000805846070142488625058e0691085fd4a415d0a6200928a5368d04087620800080a5830420a983302100c1800d8041d880e19f78684426b543ce320f87d988c238ed32d66415180fd28855942d8fd008e80a011ce8120007a44082540008059050801031c15058843bb05360a2c2af181325b02c62cf2197214201ddd988ed2f28582857ce13d0eb863c650489e429f7e14df3bf6a6014aa43b3d285ce192cf09d60899de31f71b8b6737f680735adddb65c34e2458565bea5fa9e4b0d65a0e40067c1c2026982e17901206111035422b209e903105d82208fa07e414124000040944480a695c20641e00014086400055046a200680540018880384d0a8895080d0492412084002061c1716a00428233023014500eec1803c09a1928187d1b918c2c88240cb4c4050721a040df9c4708021fc3114516200d00c6ba4c439a7ec0942e3314191a9e81ce848818c4cc2615fcb06b6c41ced366a0670810e4a2e3f8632f543c216dc2462b090b0e88417207565db852ece65b5b80f0cea306cb84a2426131c81a404d4ab1b03d8ee80491620eb85a1ad45e8d58057a8844a7662e4c17324c423b5d8218331461074530520d7191cc859a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_0 : Between 10 [7168,4480,2816,2240,1568] 8192 1282 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],8192,1282,4,497,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_1 : Between 10 [7168,4480,2816,2240,1568] 1282 1154 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],1282,1154,5,497,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_2 : Between 10 [7168,4480,2816,2240,1568] 1154 1048 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],1154,1048,6,497,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_3 : Between 10 [7168,4480,2816,2240,1568] 1048 1029 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],1048,1029,8,497,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_4 : Between 10 [7168,4480,2816,2240,1568] 1029 162 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],1029,162,25,497,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_5 : Between 10 [7168,4480,2816,2240,1568] 162 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1568],[0x9b8ca46753210,0xcba6789543210],162,0,41,497,b4D⟩ rfl (by decide +kernel)

def k4 : List (List Nat) := [[7168,4480,2816,2240,1568]]

def b4 : ∀ P ∈ k4, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b4_0.join b4_1).join b4_2).join b4_3).join b4_4).join b4_5) (by decide)

def b5D : Nat := 0xb756286e0076277ec68d98049fbb2ca811d889e057ebff54cf9872be42b7b34c82a0c12be939ae6188593349e3d6934f322eb0499300a4ad4126ba1208051c3c8052100545182366e031cc6609205689106c895442899c119e80d5941188e8540190a00020d25b262b2429410ca0861a2010419fc646a01d62ca080d821884d000d00313882114cea811b5000f0020e5330a119712aca0e7049544d058086fbaa9a494fde8492547326e70a1f10aeb8cc2cd7939f84aeb8f39388ab2913116074c94ebc18db0284238fa360455b5466210195ebb304cdba0570c52466ff72ab84a1298ef1fcee20b04f3d5b2a632de16db6bab80968ccbb3d81cfd91aaf612004a1002204b0a134523919004410860a05101a2201124420000c00110c010100801062808000008f08880602a444600084a090dcab4e4e15a42800c0c1023e95c288aac105c0aedf30c8ed843150b308c12f1e145144b9b096792019a15c52840580d6840b051e4487d12e520600ea50893106d0cc316a323151741026f1e128a34998b607165809004c9d9e63903890702900e282378e94cb110274284020050128b0185c3b5441308050c00a4623c30280b8579042fe908e234f380044663a00843924283740d71872460f826a0089c8031c646a24d14162015d269ec30ef8ccc81a260fa3803306008128ec4043f0cd0402c8b4630500c01c00718440383e458206c2c5674a871e5fcf8a3132ef654b3632c672acb2825adf7c11be7839967aa7947723bf80f12e7e512eca15e2d0f00ac378cbe5eb20aec0f4fe90934ce620d9412a008ee8c5c9aed270441b5ebe32ed44aafaa28c4942b0b58a6207000c21a89ab96002514335224c821b018281621160f78fae444b7ab1ac2929144c5c372c2a8274d5b3c97ee738c409993146b85fc5637a519a84c8569100e21ea28763a2db8f818a54512b942d8c26e144813d49a0300042a58021505900d04a98d190b007660380618382628acbe2d13ceaca5a3803353d9be5e9c756bb154cbcd17405f3d80b4b2f22b07cc8a23176ba3ad351be45f224b525a4d72402814b8c8e84dbb0e07cf97b4f32eb882233e994bee2dae020cdfc1675f5ad74c32e8ddf5690ee9992e38be34feec081b9409b12608cc94e0bc7d62e3e7685f8a7cfa0468872ef0bd49e55ec3776284839505742316573ed894959260f806433935860af851061cfefd122001400210a22010010250000804008010000002088840020010010a000a20004190820020044080000400010c00800400400803510c76a32c83e1c408d62e5998948947aa0b2a1922580c38110a40d4500dcd5836b26e4340daa02b847d565904224c0110e19006ad7859112218309122b420ce331a1a8c5bc875082659012a5c181c21030b209884126030474388c2c78e808f478c326480383c17dc04e93a614c46904af86653c5e8a4e5d0324cb51aa071238c3d560375f5cd00b400e12309796e711ad6542bd129d3cec895000800818004084a0128c90004040400004e000102081880208c60840800030032c308101a104184046004200009202a81038405b903a230e570da5420193a7d9ddc4e0e0835a4387b42946a800f00f9ceaa55829a2ac532519421314a59abac696f4a1819d08de9abca1d88c1001230810a7e08cac1b04c3cc4191819992310808805d3780f71410418c8102708e8849a10c93180b5019900f1e294f218de59bbde63208ab38ea2d6f1ea62c96aeb4d0008b5583f74866f4b18751b4cd36b72ad8db46403238091d7badc20a8ae1020245a2480156947c2c2011f80214830080506cc8101188980406382458031222099412d042680680088425000001a620980f485c182299781434c1a9a733012c010e7abc02091265801982d49443ad43fa2422e935629150ca44889a28ec2a200c00505409712a12254289b46f15286597dcacc0fce4c80147f8d2027e95508e4f1b049419abfafc646fd2a0a8d215c77272bcda14a5269292072763402e35013159c208c19da4ea1a3ffc1e461a6c00f1367c28d861b5aaa81ec8386594054cb948f52016a60546

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_0 : Between 10 [7168,4480,2816,2240,1312] 8192 1048 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1312],[0xcba6789453210,0x6849b7c5a3210,0x6849b7c523a10,0x6849b7c5231a0,0x6849b7c52310a],8192,1048,6,409,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_1 : Between 10 [7168,4480,2816,2240,1312] 1048 1030 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1312],[0xcba6789453210,0x6849b7c5a3210,0x6849b7c523a10,0x6849b7c5231a0,0x6849b7c52310a],1048,1030,7,409,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_2 : Between 10 [7168,4480,2816,2240,1312] 1030 529 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1312],[0xcba6789453210,0x6849b7c5a3210,0x6849b7c523a10,0x6849b7c5231a0,0x6849b7c52310a],1030,529,14,409,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_3 : Between 10 [7168,4480,2816,2240,1312] 529 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1312],[0xcba6789453210,0x6849b7c5a3210,0x6849b7c523a10,0x6849b7c5231a0,0x6849b7c52310a],529,0,58,409,b5D⟩ rfl (by decide +kernel)

def k5 : List (List Nat) := [[7168,4480,2816,2240,1312]]

def b5 : ∀ P ∈ k5, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b5_0.join b5_1).join b5_2).join b5_3) (by decide)

def k6 : List (List Nat) := [[7168,4480,2816,2240,1288]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : ∀ P ∈ k6, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2240,1288],[0xc786ba3549210,0xcba6789423510,0xc879ba3546210,0xcba6789423150,0xcba6789423105],8192,0,999,255,0x4da6d5b58ae39d11f59f020756c0d19ffc8178e1862de60a315283010b80aee482d0233458641068682158c120042828181108512078a04400018ca6254e0964224b819401060904212100182cb303890895ac51810aa217e434e203b42281226b80fb51a973d065f1081a1111dbd4c2af1987baf4951cbdbf241230ee2cd50dcb9146892759b29687eff614e3fbe68586f768c649c0c742d3cfdf8e12f8247404a00411200d000800c00a64002006600041020074124140c0004021800100861287d6081aa4324c2443011163312114902c48a700996530403411343e6136210106609127c3f948c0364407107646078288e6b82db4e2c01c3452710ab9841101241fb80b4684437314400000b012234678822030085b05028ac91c2476614c2991808a4172b5591001594c52000a11130a5abc1faf40d5b20824c2271235074cbb64088f17b3ade82591d3d6fc4ce37ac524fd79e6fe3d773369fa590b2885d690afe9288004e44b008958028302240c5e6097000ab7e3e9830d88482186a5d2ea68a14478e2914a4e543a91e8db37f270b75f24aa9d2e50f9326961bc6c0cb4b24c14106a92e5134488914573cf30540079813e4585a0088a8a76ff505baf3c93a8d546f406636049dfca638a6422d85204ec14a122db204a0bc558255e1d14b39184d4c349ba0f5c7c219c9ef56c04c083bdd32829c0e09624d240c6b05ea7bf431b7dbab8b0bf7f9c0b2a00a2f6073c5354ad0f9783c5461141e23a8940802000800600104c00040a00000020181580000002000100200420400008a458360a2a11d1468e60aa224a55e93a8ac5c4b26b1c9029316900239810050410514114a403c5173402508c02b718b57b15001792648456ca8e55ac2469b64a9163e46db2194a5f1c9c20012c5eb568d0161345ccf9480975d2121a05b5e7900010119818042110011000842420080010080842042000038010040000144405738084cf007725496458d286a498a8c4cdc5e359f4179ac054cf647eb69612c2c38b99099b0f709879003521200c506da54846b44513e401d484e1510e2c480f6de0e8a7d2daf8e0f64b2ca0355a9fb741f06b8e009c5f1370722f7e013cc421089800010a0842c1a034240b015948c104000861000a02668006a015b2104829a6c3d2100a222840b81626c870444c794641e114ac407a22b0808480821c24b8ec716f412b06c9c5d1d1247b0993298186490128a7850b372890a9c3761f4447203ba68a0db5a0a2f64854ace1fcad37abc5ac9caebb0c52911cde1b68cd7⟩] (by decide +kernel)

def b7D : Nat := 0x26b69330a7b3290bedc1ab40ce0eeb14dd1b38428ff61d839113e83b106a4b15b3238919e1040911900a053502048d0c5580f643ce82818a82300c1a8281d055401c4892414a510a0282399992454022ac088010e0078203081c1794085060491b448aeaae282dc0642d68205a88115727d6aacba522ccc95caa6e65f5d65b25ccc0995891b928478108d2418ab41c5690a3531ffbef87489aedc4791c1b3b0684a233ee56228bba4e24fa0c48578fe710502d501c608224814192000100180c406102421432450530d8014000741731082a30060134424100229b50dc2b9215703669ec692422012a226e02b3402fadd7028a31ac51501c2e82400b08070700b52862d0fa45027e2371821016848b8688220ac23dd08480c26d0c6614c490116b019c08c3844140698681c310228240cca822b019038523a0209202c0bc2c901a9600a05708c8258716eea54500468421421d0208c4845229a502151575024b0e50c450395a5ed44800c3c81c612c4f7d22b99fe011e8ce27b190fc03ab037a29bca9ee609d1f3d5908333a333cdd909964907cb63bda806b1c8871329270c4cc8500955800ec3e068e2895708300836950b828dd8d04ec6653e439b565a1a42114614ec20802eaac218a404f796f6d2306613ed5b1aa60603c1e38721a46f640c427f837f244ea7b13d2c57c7a68191084a5408adf08768153b11cbddce0b065fce3b725f8b7a24b593e41d24d19f4bfae33e9e37368b69529d82d07f08aad470de4f0742e8dd6fafafd6bc7244fc8dbeea5da91aa9540a81a8704cb924810c68e10b5878cbef8589de71b827ae175b0ff60fcf3236c10b61405f462272a5e00b2e6ec06fad57520013028000001300181e00000800820201420044404122000085001080000000180082003da304433114390dc98045404079c47008a70e028545011bd09a272a501fbf609931580ef0d0c104ef9c2880e6601d9f334361c358a09571b8018d441973a0dc643434b3c673d0c887101055442fe683a49303125d13e5d40370c5068614b01456e989942de0e0e6718d1de4d810141006084442301810000088d006c400080020202060009148200c0225101602448030115a2a6a14868a70b98062abdc0aae48e540258662d2a4a4422d30bc3870b3e00f2205e0646e1c2d177b1b18ac1609382350740185111a69749d211a9049511b3848a0840d1137cc4fefde97eff97518de84aaf4ebd24d4d4bb707883f4dc5b71240a17c9e3dbb4bd11e5ef8798008100c02001475084231052411c4295012410800010c4b004a0008108860126801044b107901c4d675c822186f42a82022861023d82f8c38d904640824737cd9c107a0000d9e092afcab471820eca2112f63685e86898789a24760ae19b2c0f0096b54ed29be53ddc4a594edaf4f153bf58ec031aa0715424ec8035004deb3092de346500075c0143cc45faed6788493

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_0 : Between 10 [7168,4480,2816,2240,1072] 8192 548 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1072],[],8192,548,12,290,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_1 : Between 10 [7168,4480,2816,2240,1072] 548 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1072],[],548,0,66,290,b7D⟩ rfl (by decide +kernel)

def k7 : List (List Nat) := [[7168,4480,2816,2240,1072]]

def b7 : ∀ P ∈ k7, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b7_0.join b7_1) (by decide)

def b8D : Nat := 0x41b4ec9790629ac3609f6663910bc25850b8e25101eb8df98e1b1ce57906b71d16c5e62dbcc857d00821cb6000400844962a02220a0408a0b988d1408a0432bc1a105d301125b040490c000230202857656148b0188560a6915d9917500c70446710689440acc00254e028124da0da8107180504303108821da9d4581744160fac44b44798b4395a3827e86e5fe1d70c74b1acf957a289196b5aa0b6946cbb11bb944b15188d03674cd5685b232a3c9b14205295f4b085462b345b0beb7bffddda0d5d78a038a0d0082805a021385000000888004118005430008da3405a81218a01500040800020100028841605801b297904d5ec586aacd07600514607e2bccfe001c35a47acc25f02c878e6544cb6a85d22ae16042c04c7124dd6850c4143e125ab9841c7a00bc900001000309840a402d3ba0a4e136e58c361a844c1ea9115895109e4c224284b000342230ca3520f0e0e21439803001085892a8e4401800c39091b3021502ea46ac161a119bc0b04a440dd0c1188dc020f0c28824ec4aea58505121992c67d280a24579e71e97388e166752f09fd69b5d92e5014a481b7348d900f0cc787023ec70c221426c1661f89e6c9204703241ae7b0c29aa06555249a839f0014caa2c8a485801825c1818008104c83bb000137e4d44d00abcdc203c01701495f868fb51e4841de5f578fae9e332c39a423b8be89a65a8266c4cab219852ecc9af88c410c20a3308813476b042054621a44150b72be5dda9ae021206321325c59115445e59ae226391451df393546e9b591496f7d814cdd109a90325c3494cb0b16cff4ec091844f9533d34a47d2cfbf6ad49b7a2a35e4b295413d723436cc84e80e508bfded72b37c53f10420513f3ee95c4a30cdd2fd98a7e136eecfca364b4ef8c6a15317e98df4ec2d9eb6305d3c671d50c2a823f098566704180021004800000010822c115060004005008200838002008100820084400001880600100041059c49c4c0d244c08e82061928088160a80182151e80440f4f500bc7dea3a3b836070587e86c41405840d01634126324364179816aaa06e1a140a0019234120d945a302d234121f8806568a5c1140e360245c5a04146cb94c0848d3e2a019b18140083c613460047c063c51210380921060982242e63e63021c159c28116c0404004810801220600800082800c0802e020084a0c8aa80414203020080682406cc2ca63516a124bb99e248a5d48971bf2aea4c4641a6640b85d591524146a08a12008486d934001d60804056c60033d01eb02e07c95d1ae44d0750323233414482631c00451130006cc8e0361759baf0c300fcce78836c19b4650906386dd847970c3fdf8eb653ff8fb1719285a28a71288dbe7e4d2000c20620818a010873000000606c41500cc110f45007129621c100011e00455020224100022c80c9611488f6e60ea17802b12738b11082d133a020b295884004220210ec08aaaa70118b4d330102722b803cc0127a6fadec47825222856870026cdf02600817185aed11a05d0560a982a926160c6980ed533135360f0f4419051b04aced908a73503811d301fa8667c34a88b21d9aa6e6057ba93e6034a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_0 : Between 10 [7168,4480,2816,2240,1064] 8192 321 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1064],[0xcba9876243510,0xcba9876243150,0xcba9876213450,0xcba9876243105,0xcba9876213405,0xcba9876213045],8192,321,20,316,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_1 : Between 10 [7168,4480,2816,2240,1064] 321 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2240,1064],[0xcba9876243510,0xcba9876243150,0xcba9876213450,0xcba9876243105,0xcba9876213405,0xcba9876213045],321,0,54,316,b8D⟩ rfl (by decide +kernel)

def k8 : List (List Nat) := [[7168,4480,2816,2240,1064]]

def b8 : ∀ P ∈ k8, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b8_0.join b8_1) (by decide)

def k9 : List (List Nat) := [[7168,4480,2816,2240,672],[7168,4480,2816,2240,560],[7168,4480,2816,2240,304],[7168,4480,2816,2240,296],[7168,4480,2816,2240,56],[7168,4480,2816,2240,52]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : ∀ P ∈ k9, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2240,672],[0x685c7b9a43210],8192,0,999,24,0xf7a348a09c825e415cfbf6dff272ee10101880c405230e0080019624962806b4f38a40c2ce60fe742810c5b132c76e188dc0d41000014d7960c704d6c80d2c609022924994854d08340eda4cb10180008eccd942932aff⟩,
    ⟨[7168,4480,2816,2240,560],[0xcba6789423510,0x9b2ca16873450],8192,0,999,168,0x46c51a3bb4b0a0354aa9a2ff4b850137eca3e96268460c04dc24602000026028730901814209f21a411319516001508fc50b6109008cc0081205400020b66d3e92619ad22548ef1479d80504c8d18b1af2b445a9a6295cf913b9e3b35be126a7721a85b2e55e6cc53801080e002013042500880000c801000248a4000282d81690efd3889b82a136227f04c8be483342e9cd5148a4217690c84b10614083080108c35020026cc514286040357c200100b1804056080d91050431003399050a3cc28318fc16461eb7a9d2a008480b40eecc6947e6ac3dccf0258c4d41324731e465a5be27e6d6063da20ecf9735c469418b9714100a08c310501a08c95221d528d0ce18568230097979ad5009234251400525196b352682053921e8a4ae678424944f800af08a63a58146b9a606368d362096331a22a7f18b0d7825aff4e0359bf3c10db6973ad9646930027986ee4ad09bf5a24df7f0f319ac390cd52d9aa96edc4e4c473220020040080020824208c42a0040005042111004048d294f28d1fc80151d6013c1841e28a58928a19204cef0c63de5041b381084094096948ba88100e320e858d0e9978348d42889e2194016276c0221ac80fbc88403061015000be2ace0a00002b2802982080c01017ac8286a6a51400501070700ac0d2b121095b3887030f8f8a1229c140d13045dcf3d09320438203334610c29e11d8392bb81ffa1e26fd0bab5f9d4681c25541b45004088026a0049832a30216888139c050511c340a8833f47c80140160cd1c78e0041006012b2841270873cb1a1e49b443b23ff50560a9ac3a0620611fd43087bed667bb03212d414e9e10007007ee3b1c02⟩,
    ⟨[7168,4480,2816,2240,304],[0xcba6789423510],8192,0,999,58,0x49d053d4117ff110080047cc900a29fc08440c98600ce1bf4a619b9440f7feb00843249d24180b8002008814016c18d7441805220402a65532566419d1c02010684020090f44f2811ef16f4aa2b77d21389cca95010da1c24e0816a61126ef06246a2d99b42c334d377c1fccfa3ab4bcddafb0f20f6d39b00bbeb942108050000222a2698e0a245a4512148280e08e11c0e11102b34a836500069002314281b44e51a922811405b6005248c015c4f04d00c89052b4c9010b000a080001aa2427186019e068831c910c458419a6f279e01d37⟩,
    ⟨[7168,4480,2816,2240,296],[0xcba6789453210,0xcba6789423510,0xcba9876243510,0xcba6789243510,0xcba6789423150,0xcba9876243150,0xcba6789243150,0xcba9876213450,0xcba6789213450,0xcba6789423105,0xcba9876243105,0xcba6789243105,0xcba9876213405,0xcba6789213405,0xcba9876213045,0xcba6789213045],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2240,56],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2240,52],[0xcba9876423150,0xcba9876243150,0xcba9876213450,0xcba9876423105,0xcba9876243105,0xcba9876213405,0xcba9876213045],8192,0,999,0,0x0⟩] (by decide +kernel)

def b10D : Nat := 0x1b3a88fa22d2e5e8da244550b0747578c82f805ca440fb1d2ff31ed81ad6c64fb1cf428cb1294f0231df60b7d50c01c1caf2706651b196e89280c6c0319c9afcd3e2ba328dc1211a8340205025031160880839604803900e25c9c2920054818178226666540881e1122621c209a91a804c1504010020df8122b0e130405501058b3300189100a1b3902055086130e11210043019330614841b60050e50b0826af91ae0603ee044cd4f236085440420a222230bf100145ac1786103546038b03c051350c22626cb0020aa20260718ccb2ba481329af49364ebf7575931b83edae76bbd8b06e87e4f809d01628d856af99eed653468e1c2f1f667d2bbf417757379ab10379c9a8c5cb07319b0b6671926a9cfe5f40d0a3fa3b1f9de06c110b4ac71f89d40a8964cb6c55450588fc866eeb0ddf500d56d5d59069bcee3666c64ec6dd4949a95feb8ee088ffb5d9ef80ea30bdca6800020000004000c0000004060f0185910125011908800e301810230a222108001000620013002204162000131640048000580108816000100002106000230800808940233ae50aafbd6e9007bf57800b02b21332a495a02683778e413806228e0c451a4974384f1d228628d24ef1f6054df980ea940c7403e4d7ed0dff667c22a6a590a87a00082cc256656f02148f1a89f2746806889a2496b71904488c6300c3f205116724d2ca1a67079106206c58704e61322a6aced8005a999c001012d4dd12e1ac171c548594078191bf178ac10303097cac051511a020180239d0a48c0011100a940f85602e06955038058c0900bd0a218f1085ce10120011252a50690400177c01b8950d23481c08160a90000200083345a1001a02c34202aaa716802022ca9aac364d214102d0ee8d09542a1e820735ba1020b20710908c4c6a4e7086850891dbf7441792080696a08d0b844d0704e7f6305030be777c1f4693d883a1d936175247d73d48633c352411689891c96da287b48ddad81533352cbc42d0572f30a496c36fccbe767f2e00a27459546f21b55c4a202af7c20dd0a893e54010434dd1f40a50c3c70cb301f5f4e44e039a2087aa24406410b0d3e4c28435651b76bfda5054130b0891235840a18f9a9f2805810418de21090579580c50a1289943174d5f358be8539da9a01201d3882000dc2c6298bf88eb33c0294c1275c16b4e11fd3e82bab1058002f9f70dbd0d4187e4e00626f4ac53900c588c25f100124e16b3e525adff4d748338d40809d941c10ab0bf73bc7ed3671a9440af406b5cc416fde885242301d828195ad3ec355d2727f1f11090e733f28e9d4152932e30eceeda42fdb20e16b2986103089388ee3ae682fe37d0f5b1600c7627aedcc2231e91166313afacf4c90589de8589190dbe402ceea29bdb94400215bc5776ec3e66d88205e158161a31e0a9d7314912b00338326c85cc6bc79f3127d18f5387b4e551064e94e362e087355eb521cd6214e56757e14f9d1311a6312e4021959b02f17554d67cb60832bde23689c4691d02b4b34f3480c0df2dee672a05515e6896ff1696500eb8782aa03896f41839e1886d6b90b8367fc9de98b94664c3a06dec44c8c3994db43afaaf98a00001048044042001000000400080040e180010000004182820840000142100406011880400011108030000400100000800404130c000082440040000081150000000122dbd574929025e5244c29410d50034db84069e27bcf90000bc6199934f005244804031944b8ac7108240019d39a3b4efbfb1146661e4bb964d85dd4e5f90614047e56e467fc0a45782dce4deaf9c4b2d51133e347042f3a7451a59d5c05c38010ad6260645d081dede6b1891483e0f05b2344d254e60c3130a494440a614a6a23c1103a1a967f0a4bf8480f3105428e038e78f36945fe700030cc8630144cf8b824363a09321f37b028c6c37a1d905a1a0e9b246e5f446c4d7335d90507eac312506d4c14f9c53a0a8ec01401014d8050480000858a8041294200c2a20a80001068b10ac84000a0280220900210028100284020ac00109800601180850223602500018413018918000062c40190000f85e1111528840c78832050a420e001484608e63350a801a190903a4a2acae00ecc4508934e08fe9007ea43153098722b052a80041749b01800d0360616fcc1511049382a3a801f2b81c87c42051e2e258b7e4a402500d52121c29409e01e02a17040c28268030a035402b5848da9c044005807982f6627b693dd92ba3711994beb02460589bc8ea8b758fe1ab5864bd0a5c20b7ce44c603cc804f1d19def2537f9758389dc40181fb5f5e5a7ff9ac67d5df42e58c114473ba3019cbc1fdbb1aed3a86cada89e3b52325200054002b9833042142a011004704102030203009203d18840a890b10800182a86040409587000131c44944c5c0018a90221082022104180020000a619247343020a096ca4c1a4a810c2358b56ab967a800d6109e40ec3726be04011a812501785180200c1d11db53c045a22049b159410d1029748a0808c066103ed65c59a8b10480403220106d38016c0930aaca58b3b5aafb06610492ed0f8884870d8edf2a48075d269291be4383107aef81a01f50d594e077c9c5bd4b08ba83620a374d1c741c1391b24c94964a97a698853e9201b8a6a6609059728c91104f8a8995819e924de2651d0c5c33c1d8275cfc289cd0c0608c013a72d44e81229f98f0924ea15c86c333216521db0d970c2f391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_0 : Between 10 [7168,4480,2816,2208,2128] 8192 1664 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],8192,1664,1,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_1 : Between 10 [7168,4480,2816,2208,2128] 1664 1568 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1664,1568,1,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_2 : Between 10 [7168,4480,2816,2208,2128] 1568 1540 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1568,1540,1,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_3 : Between 10 [7168,4480,2816,2208,2128] 1540 1538 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1540,1538,1,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_4 : Between 10 [7168,4480,2816,2208,2128] 1538 1312 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1538,1312,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_5 : Between 10 [7168,4480,2816,2208,2128] 1312 1284 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1312,1284,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_6 : Between 10 [7168,4480,2816,2208,2128] 1284 1281 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1284,1281,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_7 : Between 10 [7168,4480,2816,2208,2128] 1281 1168 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1281,1168,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_8 : Between 10 [7168,4480,2816,2208,2128] 1168 1156 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1168,1156,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_9 : Between 10 [7168,4480,2816,2208,2128] 1156 1153 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1156,1153,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_10 : Between 10 [7168,4480,2816,2208,2128] 1153 1092 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1153,1092,2,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_11 : Between 10 [7168,4480,2816,2208,2128] 1092 1072 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1092,1072,3,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_12 : Between 10 [7168,4480,2816,2208,2128] 1072 1058 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1072,1058,3,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_13 : Between 10 [7168,4480,2816,2208,2128] 1058 1042 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1058,1042,4,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_14 : Between 10 [7168,4480,2816,2208,2128] 1042 1033 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1042,1033,4,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_15 : Between 10 [7168,4480,2816,2208,2128] 1033 642 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],1033,642,6,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_16 : Between 10 [7168,4480,2816,2208,2128] 642 517 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],642,517,10,541,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_17 : Between 10 [7168,4480,2816,2208,2128] 517 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2128],[0xc879ba6543210,0x9b8ca56473210,0xc879ba3546210],517,0,59,541,b10D⟩ rfl (by decide +kernel)

def k10 : List (List Nat) := [[7168,4480,2816,2208,2128]]

def b10 : ∀ P ∈ k10, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((((((((((((((b10_0.join b10_1).join b10_2).join b10_3).join b10_4).join b10_5).join b10_6).join b10_7).join b10_8).join b10_9).join b10_10).join b10_11).join b10_12).join b10_13).join b10_14).join b10_15).join b10_16).join b10_17) (by decide)

def b11D : Nat := 0xb636a248b70f31a4252c158e97ba67a303710244c63b520585afa7e090ccd42bb7c410f04a955c56c88f5df78663fc44f7d89fa86b00092210d22ad5bc68410c00d22a029732cc1310af17b1008f2c45310325828083b01a02b4c45e3643000edc801048101acc66ca3fa80c6016628000cb9d407b022aec2044004634a814243920281467000004062e0330a625099004066b58800a901a65101000116da34be687b66c6ed733536ebf7beb3c27b2b2bd38fbab2e3ef05f880bc3e7dd62a1ac4d86f07d5e41a15c3ae56648d03047fd1da7e73e5890090bda3ae9eea8b61da1ef4a77c0e88e37a20dee356b96d2497538c4d0eee163968e235c375f6b0ef6304f098853f502002a0004048a46000ce04128482c85010a2240b40540462514218880005300110884000008000810c142c288088064044040216c99483801b138488d918e5a62d129a4067846c680cd07c0ad2083132afd8429c37305a9921a95b9b215108493f2ad456d9c0c0c8e0ca10b3a0c0d2462dcc4ed1065840cb095642700742b827082b509cac30b3812289489df71d459ba808d0f00900742ae838c76c00940d323300d60f1fea2101920a809049644df1840a07134042851a8882c1c88cc2a424087c721c684a1a033d960202b330454004253864640590c8200a437d348ab301890d890025b85470469eac3209b48a100892ad888ac18631cb50409800303cc002424c50ef27bdadb5a5aa292ebc9b92367b84b1e0dcb765501fbd66b4d4abffcce06ddedb70efde483d3410f9868da3d6863f58643c870b16a129c883029e81d454039026453a17714c2c90e7dae1220f47261b4258b0faf86e01ffcc72874872fe7cc04f857428916b2004128767d339b5d886d18157dca98a50ab3e550f5b14f33f689dd96ab005c511da50f6b4157dcd0c9fa87ee31bf0c103a13e6e03932c557113211d024d8353131b9856e268039c14d0458a223c7d0638628978304097c4a2f501831eb00300409acd992050dae1012ec5a29e4563304230a9e055195bb892543e1d8c1c231adf2cf8ac1deecb6a0bc3db7a444737f52ea8a1734465abfc3beb2bce37de3d9783d11bb465d0a581c671553c7fe69125512a8e388d4bac80322d069b14fe8cc25856a46c120b983302d815d49286e22f3d065663137da447c40f1478ede7ea231928cb536b55037b46425fd09822aa812d157ea1e80832150bc80077a18626d7c45371f43367644008d0240018001004002008400801002001000200000000200808020181024000184822000408600600240500808a324120000180198108784226161d9ea261441bb6222d1375a60b328cb241d8489659176a410173088ee795b986602e405074abbaa091420be20f254b261349599b226a06382e809920d2a780436284cfc88525411a189c0143a109cce6593885c2f009040a1802d572693334d9456640523d588d31be13f1fed5fc878b9892883197b19d3922129e441c4e8ea36e4ce4701a3c68525225cb191f6744a9160a071403f8749007040100e200001100040401040890a0010450050011211b0200b0010000c158281000230c000800102001408030a08c560005224075124106a065411f40adaa00f1072aba08810d6f070b527e1026ee1f67090109a2fbee08c93083174d454320608631c901400954268a89861ae033805c640990f44206b63ea030ab52a2380d0f513d9a6d0281e03a954000e328a2a8e795ad1c0211588fe022b2e5b08a379a6ed1ba92abc16734cddade8b8ebd2a2195bc22f97c3856c7d99c95eb1d222c89e0b6340b17a5733fe733eaca21c1210122c0980d1044893c00000622ccae991a40a174dc0041201789e57023a6a4091c9901cc00110e09509c081d640d922002850308664084222913c4ba20a618506418883110ccab0011235d0de00a09460428a0087003671115145888048012314c892482ecf77846dab3e0233dcbf995026180028cf42014008893888f7844912e7c72ba2418002c045c83dcca6830f14de1c2fc036bb0385d98c3960ef002ae1808037d2ea9ee7eb104ce35f00d34093c5c3ef75c4b4523957bb5355cb538545f875e97154e3641046c663bb0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_0 : Between 10 [7168,4480,2816,2208,2068] 8192 1568 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],8192,1568,2,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_1 : Between 10 [7168,4480,2816,2208,2068] 1568 1540 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1568,1540,2,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_2 : Between 10 [7168,4480,2816,2208,2068] 1540 1537 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1540,1537,2,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_3 : Between 10 [7168,4480,2816,2208,2068] 1537 1296 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1537,1296,2,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_4 : Between 10 [7168,4480,2816,2208,2068] 1296 1281 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1296,1281,3,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_5 : Between 10 [7168,4480,2816,2208,2068] 1281 1160 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1281,1160,3,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_6 : Between 10 [7168,4480,2816,2208,2068] 1160 1153 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1160,1153,3,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_7 : Between 10 [7168,4480,2816,2208,2068] 1153 1090 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1153,1090,4,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_8 : Between 10 [7168,4480,2816,2208,2068] 1090 1058 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1090,1058,5,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_9 : Between 10 [7168,4480,2816,2208,2068] 1058 1034 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1058,1034,6,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_10 : Between 10 [7168,4480,2816,2208,2068] 1034 560 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],1034,560,9,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_11 : Between 10 [7168,4480,2816,2208,2068] 560 140 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],560,140,35,417,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_12 : Between 10 [7168,4480,2816,2208,2068] 140 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,2068],[0xc879ba6543210,0xc879ba3546210],140,0,30,417,b11D⟩ rfl (by decide +kernel)

def k11 : List (List Nat) := [[7168,4480,2816,2208,2068]]

def b11 : ∀ P ∈ k11, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((((b11_0.join b11_1).join b11_2).join b11_3).join b11_4).join b11_5).join b11_6).join b11_7).join b11_8).join b11_9).join b11_10).join b11_11).join b11_12) (by decide)

def b12D : Nat := 0x3f702cb777f6ba5055e7670d750513766fd9e63c54541213b8a794c4190f166f3f0f4f13562f5229dfa41635914e021906d8f5f54d9f5c1c5a0ab4022e84044311f6120207400f3835446806148a24213100258c630493958c2867e34c602843014908c10599248b81068bd23674d1031445148202707018f0e439824a02220b2431b0a261a22ac04640a0a8d480633c42028435260000e2a10a0500804b9809a6891e22180a126049ab188a909263bf0f6eeb5d3d94133073c8a985c84ff9d1a59493c3e81dffe3fe82d059ca963f6e42feac3ecf14f764b4014b1fc6c544894cf0f5596237641caff04d17220449058ba85a9356c3b84764fa3b3883cc880dd74635d5fb80a44daf162bdb358573200f5c5d206154c0b50d05242d9ed2442d89fbfe30a4000080140430c092080cda24542074004c1001200044800204106000c00110218288c0410202840200040100118020a00080001209980050c1405751c5e08071cdc11c8841324076a239c8990a23644e03553e42c51944e990f28f404c658051480f5c644194609861c43d1b9e1a61013f488aa12f1514fc18146170905b2011a238108af03e8be93671b74f9028a8d3a2980889c7d560818146138e500e16cb8a273df48394db0053027010200660541d061333287c209a0480a54931a3819b174e940ca09a504430036a1751c22091e050d804059508a1940844340e02458a6cf8a129812ec172430250821302240033d1740c82019212129108280870158068eee0d721522b04539881c941fc1e8a8802984180b2c40b0c844441d6011aa04d2346fde1a05678261a218809e4d390bebbd33b0d8f44b2bbc6313360cdb9ecaec71d8e1738a86bcac644b7b54c58be66acbc82141d3f2dbc40957aa19890b70fbb1d07eb72cd408cd05582a03a3030a46c503515237bb38a11806b0f00b274e28831db2269a407cc0d28e42c1730adab8b20848e41513cde3c30b131142b63086d609c4ae3be82b18d8c2322e1b5fc411d0a3883a85ee831214ff541beb759a12228e925ea53acc33cb6cc55cce4690310a8c088c31f95100b1287b4f23a0600095670e5ba20380605cd646a294ea5074640e42883f1a20d683500c6c00ef5160a8465f54ba9bc958816b90410a3dbc7ba5e0ae8646e64880d0952fc2b37d602f4420f0b5bf361b1aac1b33fd4ffe4bc5757c54a4130f75b92a004efa5d536ef5c4938c628fd13258d50449c2e0a6187d8babea672eff2b2259befcdb58f866e9e63cedba4fa91a09bab0e95d7ac9d4510aafe2dd593342258e954929b86edb4a30be51c4703cd8aec4f8dbdb289dbfc71b6b36a31e355a76de7875280fa7e350162ee6ba465744c22846480958dd7ab4583c4107cfbf3b0b020280380004481008110410004000104084000046012000e0000008068465202424018001c060000000084a0018221e480245501000040102853d5e1e2135ec04b235f02861c96508b922c61044ce4d16de45dba769844ee227e432dd04140ee74aa263b8e045b0957825c00a81627302cbb40e1290c1ac5fe29a50c56e038458b32c66c93413393018607ba108b9647a913005e1240be3f04048d029fb9a6a1e0025481a0c18a0b840c63109820eb3617715340c418502a9612848893380402feb84466a1d8c4f271e16c1ae29624b0518cca098549e11fdd2572b8050801200282d0bc266012549180200102202990c0214a002b040001010420401a1802060026e00000581000c02801e10400301002000810123802124208b101028000012248808507f40142950a4d812c32c402aa21313031a7a9792f0273504433d0a802f806847385a8ff8168854ae9e39061c259497c9301a50362f53049de4204262f89ec0210a00956410083efc5ab8058ba0c7d538d591152c05a4874c0981ac1843b086460c0130e060027809b99046ae1858a28a11864ba3d4829601943e206f72760ea2a368af798c163e6af70cc119b1804ea138c764116b30514b3e163f0cdbc5442006e445eeede56290722942daef94680560201004122983116a4a10690000500a81e4510cc6a2151b01224920000106000958040450204000c018622ac0414a9284621424c3b0035205be22801a484a100701a5043ac5b9c921710f8608848854583036912917c5b2163bada8e258a1348ee34ff882540d4984404ac622e00b01c82d89846a226f9281183c67203481d48058b6df069012b6dd8164686e054c49644842adb6d028059442ddf46a80e61bf2601b9a34d64c216ea0732534414041210a8c8f5111b1b40e9a0cd7fec5e93bfdf948e21442644d7aa17050b363b2807331bed16c189d02cc49425dba85322e3e32a8e0dd14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_0 : Between 10 [7168,4480,2816,2208,1664] 8192 1060 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1664],[0xc789ab6543210,0x9b8ca76453210,0xc879ba6543210,0xc879ba3546210],8192,1060,13,466,b12D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_1 : Between 10 [7168,4480,2816,2208,1664] 1060 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1664],[0xc789ab6543210,0x9b8ca76453210,0xc879ba6543210,0xc879ba3546210],1060,0,62,466,b12D⟩ rfl (by decide +kernel)

def k12 : List (List Nat) := [[7168,4480,2816,2208,1664]]

def b12 : ∀ P ∈ k12, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b12_0.join b12_1) (by decide)

def b13D : Nat := 0x170f0af66c05c7d9a02739fbfe0639c8a76bc774ae5e6e3fa10f722754f451418967c4cec135856957978e170bb32cfe5eeed104f74b83210ffb092e14305665ae43344c4804a9ac894212fc824d81c25b0160d5836e604421f62c24d9ca3302448e801b4281a98a8c93040a820894424aa8042d860f0478408001a640953c52228a34a44800808290a80500c940a084d152b04a1a881028268042815325c8a0922b91204909c78915a9002cde135e751978cda590d78edad9bf73b24c3c7116ee93b79c9b073933bc1958943f8a4a618550695626c1f37f17f0de1324e9cb7cf809d7d64f45162ead5ce24dc1842d8e7e9f62da4f75a997a755b8d947d7ac6b17964dea867043ba7ce05d0f4d326f96285193867a6bab465f692bf9a731f051d52208404014444440400202110382802870000861029826001002280000000080089094080000028dcf005001101004104000b400b40080840802ce84f151158c0cedcf0e01546280d49c1f7b1814812c0d5b4bcc150640373bedb11a4bab33e8c080840c7df11d538905fcd24c720f4a21431a0361662d60cc08014b162d01a0121c2541831dc4a01180150acc407005826c92e14852a02a699c50800c21282a42800a4d629081128b8858b81f89210e00a3434682c03154ae0602510002402e46814b208d9c08a259956e806041a289802cc26243b410e0078716021ce0c6440345402221420032140f70244443012054128f0c21774c69540c4bf18213010e000c31408080cc320bb06a99c86dc217607980c1458f18308c4084441e607109d5387f4b958db972ef2bbdacc957905b0fc92fc63d78e4336735d78ded9f40f7845d8a58a6d7123e00544bbe79ed760bd28bed1c6ae52cd82bf4a4a120cc130da7092735ac87c1cfa48a8442eb2587f81c34449e101f5d85cd48ca0c3ccfe5c62160a0290a70155606f8a90a47a196c4f1e883c4ccc27043706d0d34949a46dc80c8afa187b5e42591355055e5d3d9c0947595da6e5759022a0a786ad5adecde45c90c058709807e03ec7390239250762d1d5c0781b7598cd20c002a0d2a0100f64700199f3c183a5893180fd0c5f531ae64afe0a356a521fb63f063818229b319186e842347dd08490e41ab66f16aa512e7f93a0e251f255991b2503ce0b47b27838b94bca8d3fbd095055a88af2e6a4f9f3e5bfcd3cf8312475c7f2940f660d0436826e160ae9712e66140dd0497258d6e46b79a8893ff4e54b17b69fa74d9c66a8d13a9e6ded70a062a9f9ba291de2755e4b9474b5fc3ec8a23ce09bb1aaad87bc4541b76f21eb04d5e74778746feae5f776d82969dce78588244e61f2396960f64044bfb182600cc0683dde73fd6165eb3041802c020109a32000800528800004010800118808000080a1001040004080200208a004200400018328180d600120000000a0200220100001bc10509b6a870062de00af040a27c34734088900a40be87a68844620304868440641200780829f5a3164041c8021323021e7a8ca21288e03a1810c8d30b122059025c91c84a09aa940c389b39a092c2112000012d8834a8113f42c695140b17c52440b00d9ec864d10dd723b83209a5400512287383ba529144c20b2a8cd05040a42a6cc848a900926051e029514c6056c1290b9a144b0111b9504c0d028898403403b39e1dcab84b13b90f4ac944400211301010081000014c0300b010320302601a82102cc049837000040008c4052000029b0836146004000c80dc4ac48a4504000282410014014a2414467a33941b66c18a25ea4e5644a628fa22a51491e5a1e00efe94f980439046d221039401582101a292310520cb0550cd94e28c918020a62e3b33db10dd39dba6844200106b410f0f05284971d4446c9000e5ae1871ce0420b4040829905086a211e8c2c8084881288afd311b4189e2c96777ad633a0b7abedcdf8e8c2fc69ea603f7f9ef38d94cb1ea48098510264b2ebd60baa47a054fa8eb13d75833aea7c8162d7892d47de3a28050489180080102102004206030d91116a31808c401084c0348197834100204c0546960c02200244625024a93d100720042b220311040000003147d3142c33f1160729e4ed02450224042c52c1090710c88a0ab30240c46c189350c00816a4a0a0c8a118c036031004d05020eea371d64a03d62cb038413eb44c280c41317162df170c200ac7931171a9445c4aa969c1cd70d7f000834f986e4fa19bb291745ec4765049e487b441910aec3c2dc454f53cc8a2d79cbcf52d0031c15d157b90d54351d241650c76d0280d10f761a8f83405f7320a24035662618019e56281eaba097141a77321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_0 : Between 10 [7168,4480,2816,2208,1568] 8192 1216 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1568],[0x9b8ca46753210,0xc879ba6543210,0xc879ba3546210],8192,1216,5,461,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_1 : Between 10 [7168,4480,2816,2208,1568] 1216 1104 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1568],[0x9b8ca46753210,0xc879ba6543210,0xc879ba3546210],1216,1104,6,461,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_2 : Between 10 [7168,4480,2816,2208,1568] 1104 1036 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1568],[0x9b8ca46753210,0xc879ba6543210,0xc879ba3546210],1104,1036,8,461,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_3 : Between 10 [7168,4480,2816,2208,1568] 1036 280 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1568],[0x9b8ca46753210,0xc879ba6543210,0xc879ba3546210],1036,280,16,461,b13D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13_4 : Between 10 [7168,4480,2816,2208,1568] 280 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1568],[0x9b8ca46753210,0xc879ba6543210,0xc879ba3546210],280,0,53,461,b13D⟩ rfl (by decide +kernel)

def k13 : List (List Nat) := [[7168,4480,2816,2208,1568]]

def b13 : ∀ P ∈ k13, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((b13_0.join b13_1).join b13_2).join b13_3).join b13_4) (by decide)

def b14D : Nat := 0x150bbb79d397c53cd835acaeadc785d6a8f94480bbc9a54b8647b3baf78d8e168fab26dc6ea0e4a8d67121b706e1abfb94a1a79582840d282cca5022c2c01804251d8de5384390c5e522ef18359dd11a80284a02d20490c4d690911004d414602a85ce8075e92920e14a5b4084800060a809292a88806808b008000204018c098820814b10871403050864a43c12b98401882b54a0004e000cd5c5b92b09c441ee7dea3d9ebe1d31b797a83a0a07a0e156023c3972f76004d9a085648d358eeb4cac9477ad81c21af35123a98d8d2ab9796fdf1aade54ec89a8f684c0a2c9cd6e9e0e2efaaf6c05545825274d4de951cc238df8249c3a1146db78a11591ab2080002004001000022000883080011380034a002208c01408a004000583034160800080081180608002481003201ca0100052081bb91a8b1d91a40741151138165881ed1092f806c0e5238d628a68e9d390081c8c107a0eb800642006ddbcf1630413914a0ca485a119b69c1e0044ce950c66042e0768c9001c9070062f604228dc8104cba05378817748669121495866d505c23408e3c8414114f2883cc2d90838ab3041100a0011cc1ad0445803a59c2a901114003043f524c01111110c0b29f941054d100283332092aae92c30c204148a5818513af18715c8280a141c2696e1018e14923100d32000032418392a1b05820012fbea82be44233349b8bbb08dec4ec0796f9ce4a038fb0837f7579132463db6978a32b80c467ed542f5556348d8c3412b206009900357ccb175b70d80a91bcb1108200294c17fed108f8936ed89f64f26440d808634c3f828f0c46a098dfc51073a4cec15bd126ec08bd4871c41018bfd88d1924e2ede55cfc04009508ac507d133c4644d5d55400658aff69ea71cf401583dc21d6264b80248838cc0aa1b9e6be04023cf6a420c8b1228683202aba77c2026d1b9a3cc8409e5fb11dc4c5516421463728021829227061326d870f51ea38db4307ae1b0b4ed9136973aec932562cff5e5e7580b9bd345402b2f1a26055045ea56f88816ad9d28bd8d11f18ab259ec15ae6ec5729f271c58cc9ca01aca460ce8241c237e881db586ae99f498b781266149135b67f46d4b6bbd372bfe21f5213cc03f9ec01062e3b6155eb50710bdeecc902ac0aa35d12fa3d2e13c9057e89167123530914c47c8bc0f18d92069150a4edc29b16af498a4c0bf421c090430022012300080104188062000800000080382100008482004002806200004008820022464080023140480028002403081c343302445a0071c473698018758d8ced14b149164a181921a424f36404613d149e90b06426007d44b31ab8d839440f6458e28619843cdfe147764663ae33e1da6074a6fa640851098fd2214848aa10000a05a0600392a80b19910804c8d821e933b8a8f60b01ae0c2637222535349c68c6260288c96cad9ef101a8b518da3369f61e4103450ad19670c70c46cabe7100888e6055943e414d80800c200a1e42240c8f04023419441040410022010818c0251c848c98800a00140410082010840204411808143860101058c8cd6d84071484944b4440e39024888da67840bd162b5508e0490c8d080055128b0a81ad1a75b10716008913c38f0a110f83030683a9282b0a0a99b3170eb61c340b8258c9208505a52811a88c37032240040f0aac860b70e6a0989590863d0c20111020a34235d8d9bf92f234d820a7d6a38cbdef723e1627f7380d38282174e7aa8d845de1633216e0cf2ba21eaa62a5776e7d0808e14a8814a24001d14081010901611158285000800018048211a11811023008002c4122420102869980c08ca69495080100843200d1512452da18b07198338a602aaa1e0018e4fa988b801718009a2317188f2a04b1041049346000ac40080128abd4716dc600ea7d4067613f2b1c80318a6593116dc992f3dd40008245aebbe3c721482fa44c40d0121c53ba6bcfe12b4b63d681a3811e4730cb478eb338be8b85dd25d1e2932a68388bb6dbe90996967d83a8937551bdb050d511d0f29f0e410fcacc820a0e6c9acc88e23e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_0 : Between 10 [7168,4480,2816,2208,1552] 8192 1160 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1552],[0x9b8ca46273510,0xc879ba6543210,0xc879ba3546210],8192,1160,6,406,b14D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_1 : Between 10 [7168,4480,2816,2208,1552] 1160 1089 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1552],[0x9b8ca46273510,0xc879ba6543210,0xc879ba3546210],1160,1089,7,406,b14D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_2 : Between 10 [7168,4480,2816,2208,1552] 1089 1027 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1552],[0x9b8ca46273510,0xc879ba6543210,0xc879ba3546210],1089,1027,10,406,b14D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14_3 : Between 10 [7168,4480,2816,2208,1552] 1027 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1552],[0x9b8ca46273510,0xc879ba6543210,0xc879ba3546210],1027,0,64,406,b14D⟩ rfl (by decide +kernel)

def k14 : List (List Nat) := [[7168,4480,2816,2208,1552]]

def b14 : ∀ P ∈ k14, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b14_0.join b14_1).join b14_2).join b14_3) (by decide)

def b15D : Nat := 0x42ebda59a7af3e5aa788b5064cdff69f162929295d654c9c99bddb6dbbd7a955ea7f4a05da9472a386f1c186174998a592c18883026712087f401fc25132a1492418044808b46182104424500e120430808816430514004c2945a6028291810c149014380280910b56582c3b405aa85007a9215a413a1581710446b9238c924a914a7f41e31a6197bf8d4909149380d477f4c5ef3e8c0bb045e3c96d058adff3ae1ae2b8f06fe6e5a353b5d0af06509e1939414c165d61edb5319565e04e5cbc54c9878e50fbbe4434f8c9c73f3a718c1421f012009a60426c2108a1000309a80000550c000888f242150000241086802824042930004000823c2241fd02a8b301225ad28b12028a40c042841203c020c1b21d00e94b002921d2c87218503fa033e4c80d483c947c9014c4472a5d63c8c0115f3b68a04935c954069683b477289d802b5e4b6f033fbe4eb0172908c110b0b50e8c041381108210488ed062200602c76061c304d04149a8015a04e3b20638c04630a11888208d6169020a0e1909502581d08820300a6c182102e2419a4077008261501202080628e3030180eb33f77d280f60374b564e1555285d56199c89f9000b5db7e6ec02cfdfad8cbd78f8a9a1016f4ac20e6a5380a2441e8b44f292d20e5a2a9889319414b24256ae82883ca940a169b00a1752a48241455df93483fb1601957f6bb0b0a90931ba8a8c0f8497c920bf680e985a90213ff93251100c232bffa5e644c140fec634e7965c8301eca1081384001ba25615226d0eb24420f0909bdaa50151fe518a1c8538c0b10a8c0097d82e12200fe7d9d07d38d529246ad64211af5ab22f1ef05ed363346224b676beec31a8a34c041a0f4a89a43213633653749f0fe8cdea0f29b16534fb94a1230848a44d5b33f6503cf5ed373d9721a341f511d4096f266c7c1e98730a3865165f0166bd118c646707606573ad8d4bfc788ecb33fd0c2920d89ef94510800082900010001a1003200000050046004209c024180006200800002240a080200000001025c00a000b64a12cc2e073702d5f83a8080f16500f2412c138641bc12244fad2402449844b9936943900446a06dcdae40515c02000068093297a16c39a44963188ba288e35a0621e632c20f0218c381e78a509402a51798c7c0c878e1621a092700f2fa69029c81a5e3a1ead020898c470721584482e2824a05b4444e103625a486002c250301300008000a4800096000480c803e60043001040488208015104000481024220804310b460a8a031584d8b5c49fa4323094d1408242652833db112345190a328ab401d0ec16c8aa7aa08f61500483600a4a5363209d1e0504c0d0820f445184d80656a40a924760c544ed892c158407000163d3c418c54e17649c1d7c5e43b349a72547533a9a0b392016bc156392a7c733b49b755a20dba797a5b4dc44e7af88078482080649440490f418be8c6040a580d31401a810005ca51612922b8280851060d02b3167418c48810a4c3e8f268417244020402e6302a146a08114c2dc1f944b5030ad8287a6274082049800d213441354ff6200126f6cdc3219421056a2cce51e010ca50154d86a9910f1c2a414831ce1abe9502660561e803410032199e85820049e935735a2af93a8081c51f62276fa951834e7b24d10adca1a01827a62f8772d0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15_0 : Between 10 [7168,4480,2816,2208,1312] 8192 1029 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1312],[0xc879ba6543210],8192,1029,19,331,b15D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15_1 : Between 10 [7168,4480,2816,2208,1312] 1029 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1312],[0xc879ba6543210],1029,0,55,331,b15D⟩ rfl (by decide +kernel)

def k15 : List (List Nat) := [[7168,4480,2816,2208,1312]]

def b15 : ∀ P ∈ k15, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b15_0.join b15_1) (by decide)

def b16D : Nat := 0xa7134499b017ab4113bd0bee05ef0b9402b88fd76f7f358a0be579e50facee3fb0f98996c4c120234e48010c00600855150a91109113530016633d2012244566560f09290a200a6521208fd491905692e00ba60ac8152e4e448828652814c28c88133a98898064161542419039051d8eb198b1f073eb199c6ced81b7b39fecbfe5e9d7beb4450862f79c81231ab14bf444abf8baf435cd3bf6810be9540118d70bd05694c70b336a9e09a1f72f708903d5648cfd1122400821402917001340407008204150c08082a00010824040820024200080c0152900aa442de608a09040fb68a11d067610342a1b705155dd8b79399208f5da81d0052e22d21c080c30428e28d6a052ecaf0e0ec5573808027c315dd8ae69b41b70db0b52af263aea84cf21c481c10861300021c38180519ad8e8f28a1024b1a009280780220288200e690244713b063172104308803e1238660a222026040d6426934455c0c3c078d04022cba1823c2302c46c6cf7d8eb42d9e1af6fff2bdbf4416b73fc58324ddf19c9674c3126c4d48383384b4542184f568c07310d500c99974135505c031029819a4643e110b560a58743cbd7419697caf27ca3e0026807d397385e4c878e2c9a24a20a250e3c5c194b4172fac2b884487a64650590e270a245f234120213a0b21298c5023430621a5440885095501d52483b229682796a494fd0e4f6e4e12cb72353c8fb495cf6b5e4ff66e36b021152ceecc2195598f48bc930a3d07ab17d1045678374fdd4db9186e77890e16cb9adf04704c03d8f36021db46f3f1101aa8bcaf4352dbfd59357b7715e833b8e67b667a47baffe47b356949ed1a547d45b789fe6c2ff818204000804001000000000082002800428040410208200008020001468300000805008004caaca62db04409a89cc29b050e9501b92187ac414405e76510b59ab87c249262d0ec2646860b515739721b8e40391c306d516d34070706980289389009ad2e8804e32f72a84f4ef709b61058315c70c48e7e054ddc4116b4478e80dc014c22a35cb5649970e7c632d28d1a02102808210048006a2002080101938c28b1400020008104800cb00a04408400000451104d8ec606d64934e4105881e1da3e001195421ba0103d2aea22d10bd18b004298a80b8a46910dd5645a9014b91490b075886200739702a82c170664037ff00284fa2a02530df104c29834069fcd1766346eaaeee098839d4bff5ff611a15947703c28c59fda1879e70410636da8001486c19500008c808a014780141095850a49a708030060091800d40a70a004901000847b03211000455273063060b0326060606a41301882c06710d0a73302658341a12e42b151a2373dca0326afbbdacdaf850053b11d8599892e95ca0d269811002973292dc5c0f64053d3494b0d1035187213515eb072cc458278e490498344ebde93e265a4c5925e2072a2b69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16_0 : Between 10 [7168,4480,2816,2208,1296] 8192 517 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1296],[0xc879ba6453210],8192,517,28,288,b16D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16_1 : Between 10 [7168,4480,2816,2208,1296] 517 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1296],[0xc879ba6453210],517,0,45,288,b16D⟩ rfl (by decide +kernel)

def k16 : List (List Nat) := [[7168,4480,2816,2208,1296]]

def b16 : ∀ P ∈ k16, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b16_0.join b16_1) (by decide)

def b17D : Nat := 0x1dac3065deede5f305a6f3f387a07c23aabbc8d857ec16c4b3063f07f77a3a52362a3e4a955055fc0bfce6088850c4e648a00513c061f0a040430187b2a42881613621b2410c900e09af04c37a0cb9148d1088c11805818224a8425919882092382018b411a880240b5cc0030421128901bdc71901e442128d132440b88c509e21e5351db95e9469006b661222b494007e29265cf7c2f790053431c029c41a0de8b28b59d40b3290a57b6f212a3480c0941ffed929c78710af1afd1677a442ad02def9fcbb839e143aa44121b8496285382e01422e074010000804608027204042000886202800000040010a300101100049a000ab45049100000082402094010a7215e00a4c30d9204eb0639790843916d2ea9e01821702ea212cfc90702c02a94c8b9d2e20d2e710269a93fe40c30ab1d7ac0d306806487595b80e122f1313aa10092dc0828205c33540a580ccc400a650d4920c2c078022311129e4151335032300544000a216c28398a95d140dd0447bad2594b5aa959c210c219300e65418e13f461a02484883a30090408204633d14a004301102090f08a828010348202155010d524929b128260b9f2a70efcecc0c3c086d9dccfad283945e4a93f7fda5780bb8200ed28a2fda97d1a7ad48b5657815ecd00f8d081d4f20b10d5f29824a81236400d88c01f7262599259870aca9fe1e31b94af8ebccfacc3169a2720fc000f82988595bf88a31ece8a830e86f2d0e021bc08ab14cae9fdcd26a010870880c4080685232d0d1630effe03748d4e61426c87c5d1d35e4a9232a3cf50d78b74c667100a91002882a6006e35806188b88005ac4038e6fd01fcf78257445175719360113a5cff1fcd9c9997afbc72dd01ffe1bd316da7cbcb250c4d39168791a769ce7d4dd6dee021bb4fe426a9e3bf01380077a98d96e8b52f2b7e3157a748e9d52cd7eee0595b530a2a9ea1d74254084bb6928d9b8a13045c4c14840b46d918ef09b539db5fc7044131d361e408dac92799be13e1b400a0604004100002001240420400c60000000100b00206100018b41000000100300860000010040842000e390a6a4e64132cf26e246402ef3c2534d3203a75086147aa34000db1232509333c1652ba5308adcec1e598f410e9c2a22337c0d492010a99019101e32002d08a168233f44086a31ad102803351f1a0b2bea6738154699262421438e243225946065e21027f0d04642151265471ab499279de01a7b283cc04dc444ac015064ae860101000140208044a0180325020078149120020140000408026200805918104080088821030010000000c65139001a8128f6012305c14211580628a8752592d01b2a94e22281409087108119811b435174b91abf821b40a74629ec93099072158d0613201800c49906887712b90cd09017d22c60fb54af3061c64bb8753a069778c7c1a6019849157e6d8d339c04a74eab96138e8cd4b084f93e2d6450bc879ae104481b9c24515208a1cb12002414107120062000b8021f20160812d00c322b02010a30151421f017004041280d002810440500081196a565218c3850a113b01627805c2300100d89330022109621aaa17832a01a10384a08950180e6685e06281cdc054b32fc73a4823f193f861c46e168c2e98da9883a9d863f6e5f2e02640e7446bca15d7006193e274db90c0a78343fc8604383462803cea82940843aa1309988fa5d0a570015000dc534352153b91491356d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17_0 : Between 10 [7168,4480,2816,2208,1216] 8192 268 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1216],[0xc786ab9543210],8192,268,35,342,b17D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17_1 : Between 10 [7168,4480,2816,2208,1216] 268 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1216],[0xc786ab9543210],268,0,35,342,b17D⟩ rfl (by decide +kernel)

def k17 : List (List Nat) := [[7168,4480,2816,2208,1216]]

def b17 : ∀ P ∈ k17, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b17_0.join b17_1) (by decide)

def b18D : Nat := 0x2d8debdfcd4796fa068cf358749e1a3661e7fad77665b3949cdcf3b727d775b08fea02b0aaf0ef6f30b5482cba8135a61046c95440850116020a20e12809400c3c190843c8f72a006200347546a84402a4006815230f86089d00b08e20200602a57112eb42882527c874c68188e4382a102a4418f41200102260a886922091b920257a369432e897b58ce02e5a55aa4c16402d37dced282858674ac22a67f9a4717d60f7f7d4950da307f28af1d5340404d15904ff4e0a551951f30ff65c510d17b12428d1b0fe6ba5f97a320f06761e7e47ed2c0e4c69000801408c800400620108034e085020688800108e10600442202a60034008102410160040910822000005d081102c8432b6c910a8c9b0626c01862aec8a5ec00917c431370b385801808a800491c750406a18a6d0400e05100c8cac21b053b85102441aaf0e10ccb1b90608050ab56b003cd07c08a14926812adda99b25f5b7f02304032814e9317c0aae38001080b8f44c41f9ed42451d12fc4c18067001070de830b248001484201abf12b1d58907d0200c0482000ac400208414232000210a51441806400a900820b1e029001961d000540fca80b8281da07dc87bae4ea9db9cfa55709ab2000bdb36a3be27962c5640fcde75bd9cbc69511341e501e5e944c96059d0c500a7bab3672f3ea2638e91414c2ad342c42be2100115eaadbc9d756c306087db091a47026f1419b20831b05fb9a29c0786a0b3a0ff4c6bc25afe60271228faad57ae108a8520a292fa95214589da203645ca569b80da482936c6223280e4528552d2311a919edc12d2a73d201499884a3aa1a02b201dabd0aaeec011ff005cc77103accf1467df59d3430453322eebed185e02573e40441094598d26d2eca7d31c6372e31bd87c0090b9e04062535e28da5c5a971aa13a24ab5b0012afdab6f252884d56c39671a3af81ab5fc2be58a2446971976e1788729aa6bd2814fc24083ad0135737303010f77d78af74c32dc6cda2810a010133891be1673808300000080e200020d10840100240008000108050000082c0020000000201404c101880040290030000008c1f1af78843ae82100d637685b33f2e1e2c90861e2518aa2cf33a2555e1ed11450f4847a0b8846140ac26403c5e3d4f45794c34b81e3a84101accd2d6910081cd25c4207217f123c17222c40e10d8e7f418d214594b2a428c4a1e8c789a786388970f81531bef8541615fc972a9f6c43e0b5e05b5210b3f183b15695be36b9568663c0786884202004032002e8d3700602c420002088902a021610100088920002904c0008030040014200d02007022857b8b9d6b99f9a28590e519a70b33ea268c30bb8935f88d20681b4608a24a701416b21954238a45082165dca797e6111644400103d86e48947940d099355e6842fa281d5168a943cca1d0da23c5c4af4aaf73dc7e641b23d77f08307316e6d9feb82378c3409f57380dee63a25eca2bca9369bf3c47123e08d7cf740688d30215884820009000201295c44a452f02403211039800a0050550d90c600c2200400154d01240002c40e45183100f63aa124b0a8e1000040160a0a0701b90b008943e94004a498002621adb39280402500c10241eb65988b89631aa9ae93ca03088dcb988072999b0e30a78b8c0973995f8b9410b18a6d1c2c80994240f008888662f191136a979765e97862513a804e3c8721f5ee325d41ac75d290595098043c3aa252a408668640

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_0 : Between 10 [7168,4480,2816,2208,1168] 8192 1058 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1168],[0x972c8b6543a10,0x972c8b65431a0,0x972c8b654310a],8192,1058,7,343,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_1 : Between 10 [7168,4480,2816,2208,1168] 1058 546 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1168],[0x972c8b6543a10,0x972c8b65431a0,0x972c8b654310a],1058,546,10,343,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_2 : Between 10 [7168,4480,2816,2208,1168] 546 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1168],[0x972c8b6543a10,0x972c8b65431a0,0x972c8b654310a],546,0,66,343,b18D⟩ rfl (by decide +kernel)

def k18 : List (List Nat) := [[7168,4480,2816,2208,1168]]

def b18 : ∀ P ∈ k18, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b18_0.join b18_1).join b18_2) (by decide)

def b19D : Nat := 0x2b0b08e34ab01da2cc64a605ce2c528e209c16332c521272b0298ada54a5cbb1d15c98556b08f57ed31358201285d58800392130688510cc4a55c00805294198390c3c9118ca0224a4c25368d0060c5f12a2a42088063f94e0090ee119680849c2184686a8f0c0c150001f09010c191c94012c0c52820c0f854401a521476dda00db6ef20a531cae94aa8171e9fc9a56d1b2f056f114c07dc8dd9168152738e8b58932580bbebe4dc6011b6e408133f396f30a5968f95177619cbb23bab5329b981fd09f75e92c0947d4fda33bda26c125d0cde12c9e004311c284c1050001004400842000452010043a807122202810104504300009082022902288080119482368b0b885c0288a587a044a458a6516cb773b8111d22024021c33924044115e428b42019a61050ad318140a8800c08630442b75c0031630a1e488893c119851d80801a80842e1ab3424a10360505051074156e4231de0c142094819405d5c29010460088042002402031a90dd606817c4b12668026540200079f179119000094918ba3158548ad408860afba437c4ecb26a22f2c184908a7c49806900041186623670d2103003381535001a8fba0a472fc6a3052829dc68ee34eb93a2697a78b825c091c05a71678cc03a0eb5842f679185cecee4b5fd45a0c0829aa84f4d80a530341001100900650163bc8614a39770309ac08386228787d660a45700a20650274340d4f859cee0ce291a0de72cb8bd3d0440280500a12446201d6d9440d8a2dac1414bdbe1f45606e5d849915b1084c88d0722aeba5802ca7b4c40de496ba77c999a873284727c149cc8d6a752c12422a900a488407619db39c8ec76f73ed376d68b56b99897d2eb2ded589786bb2c9e8bf8ef451b21337af98b12957f0bc743c9bc57dbe4ed583440ef949bfef426b027fd5337804ab2ab2ac58b863b9c36add8c0253e28d7849fb0db1f9ad197d7ff4062ff8ef014adccd4ca821ff05d469daba9ca52c28980cbde8ebc3bc95ae1d5571f3c71a0a000018250428000100c108110244100086020100002008030004001080104111100408000000604010105574809c414016525264a1122b50269970e243c1f1313ec283810211b5c53e21828ce052941150708b8b121ea9663008a1605a22030342a3800298c39c94c8730d1a2a0420286e558460c060542c1480c2a0524c1298375060c2be21912c9a018cbabc020a16101c710d8c019c780f4482635751638b3368c832d4abe4c52373202102228b9310001d00603012404142b2404500200050061025180100000013024b08440322408281641031189730d1b127a281a8173616669281247e8a0a1618b8e42e2b8daa28c64f0312d1c205f1628111d00b88814d994644c418d808e9048a9881c8808bf92121a902090088a657051ffd7c4b490e2926818a63d620bec6e9d992ac8257f917099483edc1d98a59a6ba18ad03d9a870f04e868c13d2d5a4d1446659544454d466c11442414043488082788002a52503422e200cce11542aa200e0008026028084200445880250298080a6040064940016c05c6d4418a6d52023304146150c41320d5421ac0db1c92794e0640980c84922b8412975020f122e124708b3382137a326821096e44bb80f154dd744ade9824810ff5ca0d26a1649829c611030496ffa82dce994875e1846b240bee185912669c5613a2440aae04879c7da80b07b7eea47566cf97a485bbb1316093fc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_0 : Between 10 [7168,4480,2816,2208,1120] 8192 1034 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1120],[],8192,1034,6,342,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_1 : Between 10 [7168,4480,2816,2208,1120] 1034 548 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1120],[],1034,548,10,342,b19D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19_2 : Between 10 [7168,4480,2816,2208,1120] 548 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1120],[],548,0,67,342,b19D⟩ rfl (by decide +kernel)

def k19 : List (List Nat) := [[7168,4480,2816,2208,1120]]

def b19 : ∀ P ∈ k19, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b19_0.join b19_1).join b19_2) (by decide)

def b20D : Nat := 0x60267c27e0917499a7446610d55d44e8dc3ad364f56129a91f1dad64d90a9c8220d2fe42bf302f718c8405725103048607a188061a4c185c7342815ca3415100e2f9094055580c4510410c2cc86d116431b028da4203b49385440a021a346a204ac7e22102680ea0800b0aaa00610a08a1a330104826056707466ea28019a1ecfb2853a31b58567410f6361c447a64db83bfe7795b20a8c29801501aab10618aeb143a734b714c67c925f91e981080bdc3bffc21cca301026ab69c5747c8e175471559cd6dbc0420051102c0486000400c8260004409c60520705a0008002812d1b040404110080804630102763c25a82ca1033018e0798c23d1ab1a8f42858da0d21f91163d768080d371e3424b304511c5430813f396d2e6a8288096cf96901d9098116220025d80a554702a06ec0e41b695304796d5d3102e80082251897146708521504980d066542e010b440e10001f002ae242931249c4e0d801010081890a2345482520a89002a58ae22272899a980be74a8304fbe80941005ad48a594181824d6c852762055c03ea6c1d4cc006c0e50c0820bad0f82541e0fe50f74fcd40d9e127767e1ffce2e03222739d715b3974721523417b542e62b6d014116800e3161224ea019cb71b0d271b4c9cc90563162e30e0c4de29c024563322a8498e05b0e6cc28f5485aec39600402a441014d18f181f2aa2d485f4e6890842a2a626e1612c15ae14e8130a9b8f5601c064c84e890b5d143ec89f448c010110b51484388b03e3271546e8cfabb05760705942f8133e15c1e0f903a93ef8aa4c1a7a57860939807a3d1a9be5b99a02c7ecb300a0fc8a2b504f5a1bdd472380039043cbfb9d664145bfd55f65b825138fc96626c0c9c37f3708d103ce02aef8979dc010bf3434681a8a6fb6bfdecc66475b890211b2979ad8e6e64b74ed61e615e4c10200c002010000200485111202081281000090002110000840200d14f400800082004000010003ac1400a18eee371d3022aaa4cd435c50219d866c90e6a65038043102900c267cb110a181e5ed90145ced207d8a18a404cb6082ece0106d32e99a07500e412ea099cec20301f2490e11a4ad15c29890e5c9d2ab86e078b9f705244250da38d102a4704cbd0e465a029d4f2a3006159de715b856982fc818b081041401006a200213420030430005800d000111c04404e180401c08e03402500a000800800a5086019294a24115ae1c0002d4794f23a7990d1182605a96b18789242b11741298b456c10e33f160450af00a66880487e0848c2780287ee00642618e420a29a21a723201750a827ca905a5c42f09e8fcda5e6923dd23f190d97e012221653a7a44ac10d7ec014c9180f8062987d15d6b4750941694875310020088103a1d000000002474b24852cc001842625012b008012703c000202085a08080011220088b88402890482707feb93410b402308338fa39d0c2f4403a04a9808360b47153043371fc641ca617882c6a284c0b745862062e70a6ca6e6c502b7f9c4a660088698ea6f2c81e44a19181804f862dd0ca7a973816140085c0c19cb8a54118db255b0a1a30fb06eb448d0dd0ac321693e39284c507d1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_0 : Between 10 [7168,4480,2816,2208,1104] 8192 1029 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1104],[0xcba9873546210],8192,1029,8,316,b20D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_1 : Between 10 [7168,4480,2816,2208,1104] 1029 321 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1104],[0xcba9873546210],1029,321,19,316,b20D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_2 : Between 10 [7168,4480,2816,2208,1104] 321 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1104],[0xcba9873546210],321,0,54,316,b20D⟩ rfl (by decide +kernel)

def k20 : List (List Nat) := [[7168,4480,2816,2208,1104]]

def b20 : ∀ P ∈ k20, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b20_0.join b20_1).join b20_2) (by decide)

def b21D : Nat := 0x34563ea945d2fcbd50447ea79aa68421bf4933435ef95f290f19ea348856073215840c8591c600481fa52ab1c9d832044283e0400304e1340c4a2676e03308ac012128a21a58016240004891172e21401279c1e8080b4445200bff90a2e0667f6d20510a5942b94a084f323308bf1294204fe68d25812f74f4830bdebb41cdc456450b90b36232d1491981f2ea19333e9bdd9e8c0424094a04282e010e450000b804408a2408007886002430020005001800056750046540463844031bb11e4e290468061e0104cb4f25723781071366c88b6b4d0c0c066c11acd854438ac004a60e20070089384c9563867200259b21a88111088ca1432c667e00d4338830fad06d1040ec122581941d15018278559393058842e00464071804200924149a03b6540b0229710388216a278c4d9009299aef6816c2c25d4957cf03022ac7305efaafefafeea2ce162033a04410bce041d2205709982d34683a46285aa85ff422246436b542ce5130bcc95bd429b01015e5549043b84302f0629c8240aa2225ce656fcd85c548eac43091c37b829024ecc0cc8569b53359553441d605283860834a21c80df75c6948bbc68a9b359fbacd344f2c14e036a61a6c3b2ee894e2e01e39895767b16725904e7a19755d257625c7d100937b7e0873d3968d4cb10939b865ae7a422d535538e2563ab331d672ae34f62257742311a974ed40202010002080000000400280044420200e0043d00000008800040810ca293231b6066018b6bca88105872ac82b7fc74a90126ba474c21b03c62c596958cc48cc87e01258d253802a31b42ce203e1001841a6031b940d0a3100a7c1abde741bae02de0d1714c6200143c857c90b92c76ec9807eed73c408590010b4120458a094000b02000201001248e8161b401108264001081f9c822c1c0110469d5900cbd014c63219e7b284132480bbb29e00ea9a598c186db090121588107409db02de211a8a28c31060000a0acf0c02a1a5740420f440fb5b104c3c77a20ae59b1b5d262a305da08e40030526b1e488e913040130b1002013125d0080102d25502a8002800a18108100280002228cb2ad2a0431051812a00a19d3924100045164c1401603ac52404d223324c1e91a130b10d0c081c6cc380d203ba1667b081ce49da99c323d388e255a53588892129fdf148308d79f4a239202e418ec8e25701294823486a72044

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_0 : Between 10 [7168,4480,2816,2208,1072] 8192 259 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1072],[0xcba9873526410],8192,259,35,238,b21D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21_1 : Between 10 [7168,4480,2816,2208,1072] 259 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2208,1072],[0xcba9873526410],259,0,39,238,b21D⟩ rfl (by decide +kernel)

def k21 : List (List Nat) := [[7168,4480,2816,2208,1072]]

def b21 : ∀ P ∈ k21, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b21_0.join b21_1) (by decide)

def k22 : List (List Nat) := [[7168,4480,2816,2208,1044],[7168,4480,2816,2208,656]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : ∀ P ∈ k22, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2208,1044],[0xcba9873526140],8192,0,999,223,0x266de664aee2369f0f7515d2fb031ad2e4b1726a6fc97a0016015eb10a54b52e0320268855c055897000022e0f62c024c0063b4c25a64d058b009020c8b10021142540a00a2cfaa3c0183e843831014314122090c5d534ebe86b3a1978f15ee151f4772f4dc3b8c612686e33620ac46f1daa7acf13ee255cbb4525639c69ac0ebf0c3ec93d3f0a5eedd3a1810900c848018060a000060000011811032829000f202062122c10001d48c06e0a8c573ab44680462cfc4050200e8ca5a103a3310183d6264351c4d49c50de196174438168e00321015158f742172673904cb056b2206a70b92d0f85048902050020c563c9642c0800f29258094081e09bac011c84a020c0322990e1670a4010003405a3ea00890b00062811da2de23a85b46099e21605abafc6e7fcf91cfb9556a75aca040052c0520344250480cee7a34caefe71160aaba984aa8756d633925659a1ce52af14729aff2dca04eaa5cd38a1904c248c1068b462d99e62d5987830629f7a66dc0003a08f4442a10edd5341a8422e07854c679c81855954ec3aca687047ca50887b116b6cfb7662b7d8445e4a777ad870c56432edd3b4f494df698a7642333c4d739418be5a561615a869bf2b0df7d7078ef2cf65bc45455ce62ebd645147178d2d196cbbe3e947f2e100228140092408c02000080402002010508004000000001421000241e7001d13c1b2ee492cb3e456580b3f9a4e97e3807963c4478decab620215827700635cad457f5eca1403600239070bd0c543540963df24a40440003fa2c91024e7479f872fba102869b055b42ea97450c36b21d808000100400210813008001010214000028048014950c902400860030947906602b0c0e91ac423060a9544ebf0f92a4520422de220281e87403f4918bfb401b1280f172f31008451d1024148d890dbf074482bb800666dd86d91e04e937a4bce57faf2cee109521a81b6e3a26b362f1073020e024d8053494610b5009b08830450081882e092d401ac46918a00fa01e16065096d01d4851c086ed927146ec4380042033c003080b7931cdcff9d6823566a48af0eb4d759dbad89823695b1e1b844071b90d9c58ec0c4c2a5c1a20261e892a0eb18c0f490101da01c286f333⟩,
    ⟨[7168,4480,2816,2208,656],[0x974c8b65a3210],8192,0,999,25,0x7bfa7589c10511047c1208c87e64bb812100046465f487102388976b1824485f6d360c2c50c83bc5a462bec7213fdbaac080efd04400009037462104570acdf06c10182099e265b248661126ad198082d0b532153feb3b4ee9e4d⟩] (by decide +kernel)

def k23 : List (List Nat) := [[7168,4480,2816,2208,560],[7168,4480,2816,2208,532],[7168,4480,2816,2208,352],[7168,4480,2816,2208,336],[7168,4480,2816,2208,304],[7168,4480,2816,2208,276],[7168,4480,2816,2208,208],[7168,4480,2816,2208,148],[7168,4480,2816,2208,112],[7168,4480,2816,2208,84],[7168,4480,2816,2208,52],[7168,4480,2816,2208,22]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23 : ∀ P ∈ k23, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2208,560],[0x9b2ca16873450],8192,0,999,182,0x10dd557dcc1aa46d724a4f1afa1f84a794b75cc545e6bc0c40eae00c2b9064132481692651e4111d8c22c449389d4648147ac110184320010a1860802408010560e6020401c97eab56222fcc01b057d51dc368b3d330971bc2f776ceb41354d320ea795655d4247c699b933fd1d78f86dfd3061000140204a0c1210058a040060005200011d0ea2109e71f022244612ca852c68854488795e11e038088103ac084d04688c510c049e012200965058a85d4428000482e452825daa40f251d61450088110094d2186004ea8200abc0080085694328081043019b32508cb30801804045995116f2f98c5f7179d989a61039cd28e82bd7c19294e44be9e59af43c6c291284524f25d09a8bd35cb23e43a8822c6098049d48ab10f302f220075cc18780130606dbff9b0318b6d03ab13a18d7c24b41a2b042a31817050b953197a051a3069ab3a7407d1bf0272a0da96f4f62718d8b47a6fc1dbab0d1917322a6d3d437cea3b6ad8d768481054dd2b2e46ca5bb4a7b484555bd28b8c6d33567463215d32e4e86a028020000804400080c020098800000022480001001610112a3437c24429d890f624409ea8822d7093701b50511702a04c6b2e20f0a0303c1b61139537e0ca544c84d4e1484f521d8d3e82b298889680059cc8e7e268c667081100000680485020038d12000910080c041102000010040315af4450c4146210c116a59b3555c3a4b2878f0ca666eb7848040128c0c5042a5ac2201a602c940105d65031257bf814e42e7f9fd5f5f53fc18a6ffdddcbfd877f4750b1003b60c6c225402090814012482c04e0100531402c024202105000d6409969a0826f228848600f99202a4003f404c8006f843235cfe1c6120394e3b1f547b02191120e36fa134089c96422831830bc89a0818eecf176601691e80⟩,
    ⟨[7168,4480,2816,2208,532],[0x9b2ca16083745],8192,0,999,163,0x5379b76e8eae0752fe13d50a80df06cdce3f307086056c0400e6011d830462a5886e1205030b48106007122253000d4c420253220c80003f4b8e8260e22422055060496ba1412f2b469829d7cef90dc27549bb149c62530cfce48052d9e801c1f89d03f57dea1434000102108485c00105010602080002502004153062770680240545ef0419dc1434f6ae14a3a601090b155004242000a360a0208792902cb60355248228160512184328a0245f2ce06489cc10032c1a08baf9251580019a80b9600843a2284470020040912695cc57b54a99f90f0edcb2311ce6ee0d9dd46d3fd064a4ba84eeefa1a476650a40011c7e3a3833b8d061dbc5b42ceac10f4b02822e804e615258890e44818c8349840263131228a69c94990893b7980b0cc292f9fd86dd4a0850cd7ef7f3fe3551fba5a099e0cb6d484c9e871e2de1a49696e6d3cd322c6339857e939158ff6c49a912a712b89b560e6f4cd00a6000001100280200508401098222022460400000412c1d50dd1ae1a7d02075d8c800382802307a1637b494ba90c40230469181a2d04604a20c329099de4746be537b8a8242d20ccb431082264983153a0483200000192060110004060429b00020000190a30001f407389050f88b94091228c891b12d8288ea16c27a710609166ba89e22a6851800e3760c4099118a8cf687597eb65accb31e137bd48e623afb6abe0dc9000204e01da48c08019300405210581801101010d7901702b04a6664e44488c7d19de0a823583d5dd34449f837060df188781ae70c3549b4087c0dc735bed461d44516d044c258f51e8740806b1c45d041⟩,
    ⟨[7168,4480,2816,2208,352],[0x95468bc7a3210,0x95468bc723a10,0x95468bc7231a0,0x95468bc72310a],8192,0,999,109,0xc7ba8e87d0e5fb04584aef58e178a041c2de061e2c9a0aa03a32a0b86450e801c802080200d80840b3c242dd34682185b2aa57497ac50ed6c4d5e5ff177c38fd655415c940011245c0222a0041015008812dbe7200c0cc62299554904eb1c0099511020311217f0327008cd0011420d0d884227886c25080fd07a250c0710180200208e500d802025296942c3d88ba225f7f506be52018d341dab8c59451259cdf88e91e399569e8b1b73e6e8bd10e83281f515181f9aadec42ea95f15c69d894aa9bcdf5342f51d135010717fbedb3bb0e984900f14f8eeaa8398643e56f33b978b36e430329e5040010028a420881221002000041c8d05421286120e2870ce02364386ea343010b505632108010114723c7d91a415282e4aa0d28fa5b3431e0200298004000a3200402805030c203622ef8d2c0663002ab80c0832095491e4a0a561030db518575d97e682fd364ede275fd21680a4588b90114018008210080800309919800170012a62a315049a6e6be6aed318508b4442afa2d8b16cb144e000945588330215250d07⟩,
    ⟨[7168,4480,2816,2208,336],[0xcba9873546210],8192,0,999,125,0x1d40c1ed2c1d236bc556511ab43b08a0084aa4cc9406c8304212d01617100738940ad00b53488208c6006145054b840584817b1130231ae20fba910c44ff927ab915fba87d87a45ea132feae03ea700a111800442b8100531808480010013eae541a14180193e80513adad895aa28c48292ce6f0161ca800b809c7bb530408ac20e10c0180324403404344d05cd4ba1ce8848e226e258be4f440812c1b6d7177599d574bfcce8e1730c5e1c7344213a7e52820c14d97770b7322ca6a4f9ed82ad14af0d0d104cf4ac5c4fcafe2401c0e45edb0ec955ab5295445310a19c57a6087f604e7ee0d6400e30111b7017d5f709f265a91cdd9f7b4c5326a90daf7dca1f15e430e4bb1acac3a8600200000060040020a20010024900c6dfe39302b4b1cb84aa477d01c1300940033025c1031c67c04400f02925bfc45e18a054f42dd6db10191ec9ab097032000011000c400108618060440188300bc07c42af9d92071401604940a320702b90e2145c29e5a4c60b6702dd08a3b88ee2c239beabe244ba2d4648d0169e340202204801801204220002c921040516a48469a7d38222ca68d00194b38b45908a19871b759682a3ba061a8882df27e03db7627c8c1b71cad8b00f2f4283⟩,
    ⟨[7168,4480,2816,2208,304],[0xcba9873526410],8192,0,999,87,0x53347624fedcb767171f8e03521206508040a14b1650611ac9e25c184880605159727ba67cf9c3317a5c1e548249bc8dca5ea59a4086842070b442100000002084208a1405710cddb51598a5a15e0802e62c35421b2c4e28db1801c440016050b0502a49c7443017dd060a8e160b665c8ff8399dfa6708da4c889e2374a1ba34a52faf842fc58b4e81c396f9a0807bd1a0cb29351e092dfea738302502093f487b6e360bca4a52ea4f46fe8de66611980cece322c620e1ebc3030002020420400800080388a6825ae1b56183826a50335793e7295a4011e6cc4527e78f040ce4800bfd81041800c6340442085010084148f2720426400703854a008ea8e209eec09807034462cd5869472137b666fe6380111019002d006a20a802fa4083488720d10804ac2000ad696ccef88bb4de7a9f26460937521540bad0170⟩,
    ⟨[7168,4480,2816,2208,276],[0xcba9873526140],8192,0,999,74,0x3b73f73fedfce96fb757410244893a040d054a0202449001224828a42e396aecc2a552389408f9031377b8233a219024200089008100020940d32fc8305622c359e18d2f9268f685f0896a8c2912c104064710800071924eba522a3a9b7db7a145d6c50e1a51712990a64a0e49e4e91bcd1c00c2b1ae2ed831c08070da5e9031b8661c6e6968d12c3910afb19d8956da5444e6d4434fd14543d0018ba680008008820010200003e0581c4326f25688774072b4424daeadef5f25a4d19c356685478ac08c0010052a100801699cfcb35614499947a5860c6c650040f605c8632c36a19b733fac39822830a083046702124375e280ca30e20a386e30320ad2b8b0984210b1d3712413ac1bf4764⟩,
    ⟨[7168,4480,2816,2208,208],[],8192,0,999,39,0x2622f919d1842129d804548428014172e0bf3e0f8c7e55399040110020d4495d27ae24dba327783aa03241678288823d112ba6ead6ac60f1ab976c8f9ee6d92e44f060460c0f3d720666a948920eed63632868040000000964e768c682a9294128c0592e69a1a001a642080fa4814080631144614175f796446740439880043010c08bd3d6a836a8c1ce44b05d0⟩,
    ⟨[7168,4480,2816,2208,148],[0xcba9873526140],8192,0,999,17,0x1baf9d02496a0070f5704b3010243120a9e0a51aa417eca6630087157d7eead8f29fb4fce040028994cb004173642440448606a5d950041154e429cc7154⟩,
    ⟨[7168,4480,2816,2208,112],[],8192,0,999,3,0x1e74618818920c84271e0⟩,
    ⟨[7168,4480,2816,2208,84],[0xcba9873546210],8192,0,999,2,0x32307d87338699⟩,
    ⟨[7168,4480,2816,2208,52],[0xcba9873526140],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2208,22],[0xcba9873516204],8192,0,999,0,0x0⟩] (by decide +kernel)

def b24D : Nat := 0xd8b48fe66f63b5414b799dc73ec2f11a16f5322fe6024880be04e0bd3702557fac141c9649821d157a2da44ddccad3fd23da9a8a68812dd89307911148a99ac0ac45fce9142200a631f0011f01700d004111002c4c24448408a8803200d0062002055c905a0080101ba094846c38820200014a091802cc848108cfb2250400000ba28e45db7d152c8dc2c0104089a00108310ef8e02b7c233c39032c2404f016a22c0576588824b24174309441e2a2a000134e0ae28b480452003115027104d0a534766300000182482c2c5acd58de3e4bbe6b1c4063398d9167936cd5cf542d9ddcb442f12570bfb099cfb804049e846aee908dd4ade1739ba807c6fe81ea3fdb68d511b4a3edc9feeda205c9256cd33632d4c57d5376f8ec25292a46c9aaf9383ba822db33ab33910e1550cfdcda652b322115394905c44c142946ce753b43048c40939da30b7701f2816b0238d837a4c040920808602002210024002a800a6861811008000844502004c28002884030448225040010406400000010118000045509804408400621000c050030889081003a0b3cd0200607605c6f00a241891104ce5830c4e4317405289051d6a29155d031fcf1258404314c3ae12fa46388b203eac6308b40e08338989900b6082f804422014d78594c03b00585020c9d344ab2c10e056bd19288588bf57463ba8dd6581d793d50058eaa7cd0b8812b0a0accef9544c46f71912802458b00a7d91a9523d85f0120666c7b01b4c221415a034080080c08bc98d00c0902838643904620417b60982923269c100040131774088c44c5880004d4d13408203a2140c4809e8282801c3a4308099801800e0820bd69285cc255974d36042632b8006e02c40104a98928604100256c0516286ca116060809151b3124272ca2b04c33740418405285120595c2081c5a89712028a514066dd0f2f415d8e4e146400127564272b65bee1ac5e8fbb2dd46dff8718627662a709893446aeac0c8ca3d8168c93641e4d5e57440b7cc539fcf7f1dc03492609c33165ca8027cc9833390c20751483c93283941e55e9810cba6d6379a223c5e79b9c80bb10899a4bf3186adcc18a404534530158ac883cbc44fccb4d070a511ac340554e545e7008d2135668e0999f507bbf041ce8e6d5af7a659a7d18c292fa80c9918e9f263cf290425acd6629981a6712f04d603f0c5a847ca3193d1b45efa656af03ab80ad11a3c8bc10cacb3fdc90e18a28a2489afd6430c08a139cd30b5214404c340ae874660e70cf49f7e02801717e512ce1e843501ca5461315839f092e8298dc052ad5d88bab4a6156fd5de11999ee24d607a9f9a2630ed18d5c8318a9844d243f453d6d86e938a83113c9edc76efda6eeb842bfe4f42018d13554163b5b6ae42c51f7639607adab1ad12e3ac912ba4fa2ac7f84c6a1a60138d1db5041028e8b56d8032ed55ee194dc6d3d1a8ba87235bb3b0c3607af4c05ef3dc37fd7f29f1ddb2cd5b6d77bf7069c7245c6b9cc00a7105e66c2281da383b47c5a049e2c9c466b7a89b46e16f852155e52fb7413e7ad28d0a6cfa7da91161bf47423b0d801ec74661a69818a1ab1a4df76706d1b52ea3f2eac4e42c704104201520a0440042000143320200600000100080800002000240031068081880c210071102000002c0005000000140000004000a000000300010814060000000000053cfad182895f836d2c2238b488449601a4c5421c6a1d0cd15cf9ace4e8818660393c2dc000f93b6b3c09e52680b62698b18872652556a62343968816069614c46f3346e2820cdc247119a3790e8a634c15c19879aceec5b0d039f0035bc2e90e41524647f104958c089e674d01a680a1c3c383879b9213f008c1994435e8f52be07bd4119a8a5b34309baa4815181b993dcc00849c480019fd27126f4a91e96c0d3c644015b626740c2d084ccd900d1439ac2d092e2a3fb6f0204fc58fa9328457c36cab071faa0ad9e9503539160220000822001990018845014008014184b90a400224022200641108005100302a015280010204cc032a09022070cc21089841844829040c0608066640009428688c681e5d03e81c89b4247e6422a729a5158b4334465bc41c9c11c621b6630970066ca44b6a546b2a45131b855a4745a8d219413070641b096226279556118340d4b5a5028061c01d23751cdfe422c630027e3567cc9e584414bd6892dd91958aa0b5040a74c590d2006b58d13312805120c50e0f319481650e123342ba4211b6a919b12060c7d217c8cf0ea9be8edfe8fc92b1900f2ad0074f8d107b863bb0da9eb8cf1abd80955d7261b6aa2d64c79c509aa3cd702a22e32d8845a1a46dda0247fb7ff73c593656a45804011401a2c44d8ce02d100840b05300ca0180d010200069904428611a2241010002e2d400221094094188006151b0c1fc018b0200404a8242800010200440080200081faea403e180a1261158028918044804d01246909211de29664000098c41084c040110100a4d0a908e4a663c184004f06020010845419a131ac29c7610aa201705cdc227ae860882064a554afb519625b7942dd08b503a29a08023692b4c5c84908c26a503c7be9a014362be6a5e42d249a0dc1fecb7e1194c5668e2f4e4765024d7b7b2ce1e4ddeacb1bccec0918a204e22c01b064f82a200cd036a2aecb96060134f8297ea902abf554459a19e12af7a52a0cbaf86d50132e144502382759820c70ec0d811df9c8714

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_0 : Between 10 [7168,4480,2816,2144,2072] 8192 1540 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],8192,1540,2,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_1 : Between 10 [7168,4480,2816,2144,2072] 1540 1537 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1540,1537,2,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_2 : Between 10 [7168,4480,2816,2144,2072] 1537 1168 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1537,1168,3,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_3 : Between 10 [7168,4480,2816,2144,2072] 1168 1154 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1168,1154,3,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_4 : Between 10 [7168,4480,2816,2144,2072] 1154 1090 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1154,1090,3,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_5 : Between 10 [7168,4480,2816,2144,2072] 1090 1058 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1090,1058,4,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_6 : Between 10 [7168,4480,2816,2144,2072] 1058 1041 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1058,1041,4,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_7 : Between 10 [7168,4480,2816,2144,2072] 1041 1029 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1041,1029,5,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_8 : Between 10 [7168,4480,2816,2144,2072] 1029 545 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],1029,545,9,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_9 : Between 10 [7168,4480,2816,2144,2072] 545 138 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],545,138,36,540,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_10 : Between 10 [7168,4480,2816,2144,2072] 138 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2072],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca53476210,0x3b5ca49876210,0x9b8354ca76210,0x3b5984ca76210,0x9b835467ac210,0x3b598467ac210],138,0,26,540,b24D⟩ rfl (by decide +kernel)

def k24 : List (List Nat) := [[7168,4480,2816,2144,2072]]

def b24 : ∀ P ∈ k24, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((((b24_0.join b24_1).join b24_2).join b24_3).join b24_4).join b24_5).join b24_6).join b24_7).join b24_8).join b24_9).join b24_10) (by decide)

def b25D : Nat := 0x8cb57ca9d676e9d28d3d04abe5973a1d7915b8f29ba717462654633797a985d2131aa934cbcf93736b6369fd2a20606958e3d387032b12127fea15c5164983e82458a826242e7104186e0086dc3b020984504280596a39472424c0088558cc000500820c4c01002c4270160002910804512408c5c303686948c769c348a328002044e21cd64008934a20584cc51e9b8c51903a642ca8898842515e0fe268cca41af106dd36650781ecc49f2efecf3fb8e0b118223dc1ce6954a62c6ac233763b582bd1f5ac90c9f309e2b357aacef893daa74b02450a267113c0de8be2197a7ef322dedbfd391dd09fa31a6c8561cfb668b001be57e8d921a9c02e716a8f47085420021404100a59400221a804c0c00900601838900208808a001b8c10405400020601002026448000900980704090a941240015801064a5b498d04dbe2108a9098fda1043f1c225c24204b2bfd029d296159b1470cc1322e804bd3695883300480128484c284213c838f063d4202ae91185b082407592e6c851c16a6dc3dd67390c704ae03e706c7fbd4722460bb840c49a00cad314a2a294e2a59800320412a410e240603aa8c1064281c30c14802810024612bc4afec047950777a4aa84680088421654840e0208d8c60a02a9203100ccd2294584c6cde0208220468a145115b10985fec4d081ca0011c4253c0429a00c83d7b24e400010d078330104b89d21e2591655b4d917e2b148ce28216b44e32a81c18964a0f6983e70ba5eb50b9b4550150dc3cac65d0261b024e122c4b9b21d7f2666096a63e84a9f2c97027b2c0100c32688a7e998451a378925907b509e04d531389768542c953193e07c666fd2d858f1e274fc40716089d589922216b264822e4920ab052699030501a9584067a23d39921e604f2e0cee49e49f10cdf51b5092a85a784cc4a408606835003808a41a36043a92c64138749aa61cbb39414330cb8861637222b7c88a588aa5df204d92e026668240cac15e793efa34420e536c43dd235eac433098af9d6dde0b1d928cd1e8b1375feea58d7ff831936fc3130099703ae55f52a17a324f25d9b2d0778b97074ac6741e028902cad8f9fd9a4256e8f04a5b731da858d5f4cefacb885f05952d88a1819543cd6606fad36f9a28d8ab22e71584a22b4a9f3386a6e4fe66bbefbdb3dbf6eff42b783e4b7c900558d7d28a08407f2194e87be096f94d6ff8f8735e08800001400004860502008025010404100000004a0800080201004d02404000010000a4004000008000010007200420000100693671d6538d74848d285e00a15964f4817242715a50060894da2598381d92bec12994008e8f8689087464056c62e58d9d1018cc56ffcd2d3db40a1c3c6fd2628b2c92f93dbf834818946c5054b4ecb6670b0bc3251f4476077ec65c71972fa433d604a833ba768fa4d183b1df472e422d8ab9494f050581efc904067416503f8d0001321695dd04cb2268d3ba0463c1b08ccd08131b8e02c2288007e08103090000808080201242241488001400141868d00200081101200162220411210400924001844012000304100023483c2c08b4087b2265bc853ce8a45a25459a4690b5855382831e867a42054ba208a0bda64f399812d006101790dd1279a6b58258055a05dc20048c87cd1ed3d71b0b72a29cc090371a0001c8eb11e80004137185143e9a03b016d304799289f37e3e24ca787505c3ffba9d4211bc416a9400d2499c6b7109cc8a741859b79a07163669eb52c2d7d943ed9ee769d6fc8b605ef391f0ce7af231b90468880000a49b48b2fa830804681161815004c01440500884801a200410100424a618ca1a04300e0017420020a0110cc71068b90332e55389101186803842cc0b35430655419ac08086a8bd312040b99585888d20b3186211a6a0171044220c29422190370a23e216e63fb8623ca8098120089ce0845f8ace61e0058031d2b7a5a2961721328400acd2a54a165532a53e6c2d61713424445a4c56ae379709e6f3697182abb9812fc6cc66832dce1cb18ba5cbd9856f01eb5c373a24d6b062b1321bd00756616e47beeec4220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_0 : Between 10 [7168,4480,2816,2144,2068] 8192 1216 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],8192,1216,4,409,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_1 : Between 10 [7168,4480,2816,2144,2068] 1216 1156 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],1216,1156,4,409,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_2 : Between 10 [7168,4480,2816,2144,2068] 1156 1072 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],1156,1072,5,409,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_3 : Between 10 [7168,4480,2816,2144,2068] 1072 1042 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],1072,1042,6,409,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_4 : Between 10 [7168,4480,2816,2144,2068] 1042 656 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],1042,656,9,409,b25D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25_5 : Between 10 [7168,4480,2816,2144,2068] 656 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,2068],[0xc879ba6543210,0x9b8ca56743210,0x9b8ca46273510,0x6b4ca29873510,0x9b8642ca73510,0x6b4982ca73510,0x9b8ca46253710,0x6b4ca29853710,0x9b8642ca53710,0x6b4982ca53710],656,0,65,409,b25D⟩ rfl (by decide +kernel)

def k25 : List (List Nat) := [[7168,4480,2816,2144,2068]]

def b25 : ∀ P ∈ k25, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b25_0.join b25_1).join b25_2).join b25_3).join b25_4).join b25_5) (by decide)

def b26D : Nat := 0x1fe8e3c2685d30432416944583d16e437e693a334445d1791f2d583ac723b32b8316aa2dea5352bb5728c133dfc552ba65f04420b5546c99a07431300932ec006142801304cd86642226efad942083828783e011950c260cca14320a054894f2d28080a309a21481d8289482650910348d848029c81450026012c12f4983020d111b98200049112c88ac0d03b9cc444002260c5808b144000105ac2cc1980131678430a82f321401c84a424ffd07c4ecf30017208d292468d18f14ddd8c4022c224979f2af283ca8a19842fae9f3a28c7a4437568a719295ca0a2a2a88f1c7715b698f1c55861803133709321ea9fe4aaa7dfd3f0b45c06af58dbc2100d5fc692c0f5a763cc94bfe548bf9e870051c352aac36acbcee6a4a1cba1dd92bf4a3083d084200300040000002080004d8000833a1000800680100602248302010c80804a4224c005400a80008010416001081038001050053d8000cf85e362700fca096683e80233d64b062190945a6c9a20a03a08292216280c0a02d431ba02f9146601ee081557830e8c5c207511413c08413248c094843190ce0b8cbfa20884b488bf84510437bc98a1fa3582e0682165238815d6129420822092041190d694a8188bd5880047b23803017500261739d3029091212100ec88a6095009580074a122928235e010c0232240758004a4114142f006f3a150268850ea1010108240449a625e41a1b80d1881108525d0c14d420e830c11049455e123c82c21b142d9022b89364004872a0197d580952101d1e10aa0e21804796a14302020302183cbd7875f78bc5f9cedac6a1b9be3c098ac2083af2842c364c1b324b12b438c7354316bf02c2c33430fb5eafc064505948a0e6eac0e8ebe367c8b80c9b2532c234b7e791aa4886f3b2285f91064c7f92691120448c062c840cd0e9ae174d891707933405aa002c74e49083da198f10321570ec6a45fd930345000e38890528cf11d8b3405bf0386ac283b144f1368e865f446da928363e9c47395ba496e0e7c6b4e25c96f6cc03dba20ad85009114d57c523b74b18ad9a06f55994aac7058a0e6a8210d0474714c1c41448dc2e08202284ecbb55286e4802e207081df0d1b7e4039d8508297c031d73a8b40339056116156a702f3894e953202de9031205b72229a4cef2bd6c69af629e795309320da101d70c605df2060e18388ceb751775f1a93b74a578b2472cd6116f7d41a9080c67b604d431ad480326c6397b7d230e887a2fac720d693ce1304ab988d11e8f60e6de9e7c98e835404c43c50ef5476e6afb0c13db47acacbf30a2a3f71d80b1e8d82473c53b54c433741c65f196c1e1fb8744aa11ab3e8179de5debd6efd36f84db41e00000040800c540a400000340800000020004882000000c002220031010000010011c300b00200930008080588200000a284900450014008001f166cf749303012259293c066e4075ca2f810c8a6140321920094f1d909a35714a1c494e9cc066c927c12ec0288ff860b0a683e4176d7e20f51816a789c2342a18044d89b00981a5025051041831b880caf34432838cae08353682830880a2191a277984d41cd41a34001080fa039205303b877353641abd80408d3b754211973d6c60ba2ca16bb709984e20ea7857860054a3b900426250e90226a90512c30cbcaf880989345135908401f3a00189041608402840000600a060a2202001030008004048000100250000000000ec04080804d00e41000a000d80080207c10fc0400a1a010123a2ce40651c81804481641468930ab9a9e55d0308e943620f791db91490b42b13c22358741660f802d4840f78412ca30b020001a3069cae0a014289110d241c4a4abd6286f9206462727ff2310f545cd084e0a2c42338d50c11e4090a90138c89c092f5824b008e41860002c04c33d7134251484dfa27cccbc92a28c4b2be1b47172db4291fd8757ae4aa02bc332ca3d17003aa336aab8ce6f1f764bdad595b0429194c2cc55f43b2a36aba86c1a28489e302588348080466096000004874718110501808460c940640e0009c4000542009689020048020c2b90270320283840027000018230780884c809d146c16a4994212c2385c6080108d0d85a446d626405113a2936437cab1015092eda1ee44602680102181b6220d20e3091ed021366c11e230dcc8cb22f086b07508907b2586b56253a30e519ef2c35a2b171ea983924219d3551b168aa4230614f7fac3f2390ca6884288284ba9bc7d30304016649703841855cca42fea022185a6c89f977c75f4218a048912849b8bc08b0c5eaf81fc6580b3824a04c018d65772d941f8f326

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_0 : Between 10 [7168,4480,2816,2144,1664] 8192 1064 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1664],[0x9b8ca76453210,0xc879ba6543210],8192,1064,6,459,b26D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_1 : Between 10 [7168,4480,2816,2144,1664] 1064 1041 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1664],[0x9b8ca76453210,0xc879ba6543210],1064,1041,7,459,b26D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_2 : Between 10 [7168,4480,2816,2144,1664] 1041 290 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1664],[0x9b8ca76453210,0xc879ba6543210],1041,290,14,459,b26D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_3 : Between 10 [7168,4480,2816,2144,1664] 290 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1664],[0x9b8ca76453210,0xc879ba6543210],290,0,56,459,b26D⟩ rfl (by decide +kernel)

def k26 : List (List Nat) := [[7168,4480,2816,2144,1664]]

def b26 : ∀ P ∈ k26, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b26_0.join b26_1).join b26_2).join b26_3) (by decide)

def b27D : Nat := 0x751b6ac34c9c205178510d8bbcd10f0a7fe3890fddf7860f04ac7142bb7e84b5a1f5342bee52c8c5046de855a891eecf4f6a07dac4c49f05d520a4407009a0696a10600e6ac33808410640244170a20f17a48025c89b314610c1982012050c664201085c0e6516193482b434098024a40b50bf6081690601d51941046a2a8d10c4a82830560a80802c2252408b06b0a41d66400d0889cbcc701711aa142ca780325686ad70506f74007e4b13715011e3695e66cbf60792e219f88a266fff4a4995255bced6ffb624b24b669c0fe8cc2b2b65501bdb39268f99719b13dd1668578c40a475cbe46d6581945b79c5af8b604e92be70a12b29970e36de7b83aaa46e781806325a638814626c17f0800184000880a285667480115504044104a004110618289002508000210901100da08006000d0408106065004928800083104c605877b8658be22230570808908eca86a28b4185da1221864d34a15871302d4a63a0262536768842262a3048410b9245448af502c339fa50220871f282515930188b2fc808e8439ae2072be8414595095d083f5152140c8a000136498182a9934007805780c617006c46a192a20104960200066080c32208529500804a0054802b1a20024d9b824005048404cdf2d402f32630425d626386b831aa85002704002000a0023683440098e1c3400952548df730176a04444a09ee512043db6c2184241300929b80818cc39a09d94384482441867c8e2c9dc904c3aaeb8c344bd401c922191ff8d2186f6ef1ff3c478086bd9b87521f00ea623761bb79db277488677ff299a84fa9e71cbf8a283482e58da3019131c58a0215c3f6356c82fec8d88660ec1d97565e64c499a4a806b413da3302dd2608c49b38080854ee14f46bd1840b4e70054510204052a94db6831898bda6601074048a7a602091918971aa85a15097bd32fd7c4c89821a786b1930210a08940429b45a5848b18be2c6a6008c30d869ac0f9ca12c01849a0f930a932c28625804437e1f0c4b2c350c6f20c8a23909495f3e015ba01db90813f6f01a60833fe9dd61e02d46d9f3d6825b1ee58eaa429594ddcd22d66a3a0e2ce00c19b761691fab3add2f0e112f781fcd57bb3040780116b1d68ebcd5c74a6a1e646bcb81f9f08c09929ef5d5c20d357c745d1c20754b5537c03811de439723ae000661c128342442d4b68690e188f045ad6efb623e7afc169996d6c09b9b5c67c9b5cbf1b9dd49dc6c6750981c3c0dd3040b30796fa1be235fef9c685c69af0fb242000000204110028480b014504000000208804000080030000001000043090804020040024000020002100000000002600800010000906ee499bbc6d9c42794ca3249a3b3358b750149e06e98ce9b6a6844218a0147be475336181d5e93050cb4b9490df688642fc3ab23f400b70845022f38511447e1212f768e6da543175e27404e52010480bc0cb256331c902a8c3e967da10141b469a0010412f69c7039f02122e70dd064691023c4fa3270903677c35321e6e500884a4091a96e130b2563b459c13cc189cece6008149d8570a2d1972577c3ed02108401d60008688000020c201220413400844010c60000500021822151c0000020a3a5a2a03020020308506098892212404288010060e6240202257155473fce0094c1eb242d3111e87014babae4488659ca43b4a098304400517c95c089cc1a4884402c541399163e25798110cc293311104a4890d34940102c013c3992ac104ec2aa5b882194042a6bd64b0052490e834c398cb4a40c6776088d05386020b4059b08b7643374e89dc4e2a933e165bd86c27d3dcdf10505e74bb83785cc9e6fac5b3bb3072772a79ebd5118aac82294fd94047803b9f1c800094080c054ae8964104280c1210508144c2b4d93000504c844031370a44242055001080604260330180081ca00082000100c88a130102906f39a2411609cb157c288ea095220390004c21b840208a0c0402092d38c88b4096d123082cc585045404ede5d822c85003d3980313f13abb3b4b387420e4128105568209e32154c2a534184f36a7032b4a404358c00a2402d64d7bde9050588cf38980a52c3522b4c0428b654906594ce14200ae24b538b5a3c34940d231e8d4211864010603b389a85ba21d3c3309788b726ef8224ce72bfee25a9b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_0 : Between 10 [7168,4480,2816,2144,1552] 8192 1153 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1552],[0x9b8ca46573210,0xc879ba6543210],8192,1153,6,428,b27D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_1 : Between 10 [7168,4480,2816,2144,1552] 1153 1036 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1552],[0x9b8ca46573210,0xc879ba6543210],1153,1036,8,428,b27D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_2 : Between 10 [7168,4480,2816,2144,1552] 1036 273 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1552],[0x9b8ca46573210,0xc879ba6543210],1036,273,18,428,b27D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27_3 : Between 10 [7168,4480,2816,2144,1552] 273 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1552],[0x9b8ca46573210,0xc879ba6543210],273,0,51,428,b27D⟩ rfl (by decide +kernel)

def k27 : List (List Nat) := [[7168,4480,2816,2144,1552]]

def b27 : ∀ P ∈ k27, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b27_0.join b27_1).join b27_2).join b27_3) (by decide)

def b28D : Nat := 0x1491ea882666da1ff482b970102a04d0c5d8aa180b09fc34df15edaa9347e044b1a85f6b329439e942fdecab36a0080c869cb29b08306911b7818041483106985473d882270988c05c84394a801911443cf410c102163b8eef906118b9a03024a012e1096020372c920bc618a154860126a401298151a961100ca075442101041f2220822808228c9f6e021dc0bdfeb092eeb21aa9e6debb87d97c2ec8680e9fe9d26a5a04da3cfd0d924ddd95b13781e4db1807be65b2bb8907488c602a71944384f1f8e96d89c82b90b13d6a4c90bdb598d333f666f37598d8fa16f764381b91b42200419120460045003540109040401020088000140c2b888008b0918016030a0a40a8925683480aa129088c006ad690056bdc2a990b0502c610121253075913a171a800100928a18305c40e02624122b050a85b422e084b2053b1612b00936066ea0f20810bcbc208f356010f400248000d98a9821304525031392f51c1600a20c944a0090c1583a24002041c10b00608cfc08e604046282c170259001c03a12e0654044e811dae00184c4c1a10100a0a03d172702ec7eea5a18521e82890041048d208a0885412c37591020808dc901dc81151288451490902e67740e0e8014282e7381e07d30871b7587acc2a99ab909d0414aaea6ed3e9f15bcb1ad3c66045ef8f902167406277038f3685798d9ddac2ea2a115fd252076d25331dd7016710fc64c03786a9272446f2feca1dc7196b584f177db311e85ca87f0e37653b19c8a4e982a2d017330324a5790e91b0441ec81c8101a1cc8a8748dd1483865a58d2810092182e8150668c0523016ae0230549f7a0647f70256de0b3431cd6d22e68f42437a88c48a8211db8aa971637788b81203777b82dc656aa6d2b192ef71eb7f88e0995f36fc2e5182dd1913ca7c485b0b1cc3043df418006812e0920d7269d5ca0232803041f5a8cb87b7932a4a068b5b547ae3cb52443fd78929de4d03ba74f8be93874ba59af6208647cfc205109d8aff2e5bdbb61f9fbbc287782444a3c69be19c643e7c06146d9790f7be8d335973a7d2c79ca809baf42172aa040800460020000211a02002844301008010411008000200800850201810004041000401a010080005084200100d1a2914860231dcc520024680163f38a4d04b7449495c7c914a56ae62d1c90a4f5fd81c0906f164694b4acb340eb468c852101cc7739754dd1ecb32311c904211056182040c0083952120320a841afc54948aed2a24a8c2078a432668223d8b82142dc0828bac5192820f2401997880b0342544d0c1a8108a33021640330191cc5a0706f72ee0042000480020544101451700888500094010010043046050800418000060a8238008200100001180018030100c04c27d11a76d444a624d747d82b427394db14254cc14c31194c4b0d8488600c20c5aea59795ef4001e3f86a2f8261573283aa1884028ae20368d088d1d8f429320ac1ea1e80d0a6808d923c55411d91094b2f7b2933014f18aa022a2c3c50ebcdeb00fd6717455b691a7915db8399434bc653c4866601abd97c7dd766d463239e27b7e3d672e4108b0025958a3a94008441480a851800088a01ab10a001430182481001902a4020040200c820a00013308a00001268298c013a4215e62c0e0bd2a1621ce1a02b0a562dc54868324161fc050005efb43a2200838786d201b2bd81d6015ea33c66973e06400580cecc4805c006079abc04298f5ec792485669bc27a1de2ba41aa02f14c094d5f1bd2add8d23644ca08c779b20e296301cf47fc80ad0951547721848b467e20a2bca3349aa1fe4dd09673eac32b8aacf01

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28_0 : Between 10 [7168,4480,2816,2144,1216] 8192 517 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1216],[0x98b64ac753210,0xcab3789456210,0xcab3789426510,0xcab3789426150,0xcab3789426105],8192,517,20,361,b28D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28_1 : Between 10 [7168,4480,2816,2144,1216] 517 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1216],[0x98b64ac753210,0xcab3789456210,0xcab3789426510,0xcab3789426150,0xcab3789426105],517,0,51,361,b28D⟩ rfl (by decide +kernel)

def k28 : List (List Nat) := [[7168,4480,2816,2144,1216]]

def b28 : ∀ P ∈ k28, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b28_0.join b28_1) (by decide)

def b29D : Nat := 0x78028b35f5017e26fa0f5be8df585d24733f2b7060760c6e40e94a6cfc86d3769829181041e3a9cd35efce51522473974081590e30486944fb400b44005a0146900c3b021444b542016113880c2056c2384ab404202319590118917e044d008f260164086880022c4bc562544700c08160047bb521d0452534407a8f488331a49356c46626405f2e8273b3f3033dcb158111207ea0cf7c150bbc4f86ce213e686532727db349926fcddc9557007fc75155ca5c3f0044afc240f2c4cf37c671a4f70b9c77fdcf7a246dfb1877ab2d7f40416777ad9a4c141021240000641000460c0000892144000804436c0891a410d4348a00028210080180c08121004100c8201395ac973f41071b6972c0f2be603127002aa15922e4c437025602802f18db1c09d4c64a94b0043150499c0f36136a85ec2a1f7204862419c8686824592030029801422c270d956c00a13bcc30d4acba4a2680808a418b800d8699d4844da24440b0cea24034c06952745c90006022c5828003a57891088e921014c4c18705cf004816e4f0c056d2249232528042b36a90330d120746056a319244a868909002c4a06292d8043400903441f69345979edd63a8234db4a45947a198309999231da61a95c64bb3b8c8d4a286b7c35629184ae0bc86ca88846764815016bd0d26232861307e398c1c0ad2910fca162785405859138f7c62063336221210478940cc50d9111219ef922526f1298659eb8ac0360769d380649e709ab1af0c1be890046802a98a81fca27d01427c176a42b77409e4b2e20ecf9b0e2c6c5fdeb778e0a0664211e01415ca9a041520488894c0332125a190a00384982c94cc90c42029516155dc3793277181f855bee82d37db486ece07d0d99865adfb03b38199a5108feec819aa41f32346748ac2160b309adf9549cd3e658da1ede002ca4d3f03027f47f05a29b3b936551434b060b5ec299288792c74e90c8cd0744583ae3f963bfc300b25688f2e88ad6512d95d09d79e62f96b05a4ce004f6c0024a014240470001400000000028010a04510000000920000852040080020500100222c000020c09084002990b647026402aad7d72b172a521684a0501ac8608a48f1b0743c05e41c1e1d147293214285845406e5db41287d0601a21091a240b904c84400801e60023a8a9486c49c2168310e1754a5ba8872038189341d092db86c989206069421b60dd0e20948a1cb0ab1c24a4df5ca0db1a896497535a6c80824c82c980da268b80a193262100800140494a025c2b00048300000b80070044002a480040200201ac004080c690c821a400808100708391e800712b4d4a8305287470c03b19e8a3b0f862092808dc461b628886b250ee720002a491cc9ee0580d4050452a00ba0ad432850346a8427e85108d63228403145c36e07161500fb2106821a04e40489910f99a261529dec08370e8f2e8ff5ab9e7b573245dc51c52151965c49498859f1aa3704b69daaac8b1a8921cafde21a024080204000549800483c9608c3c46c0503084002500202000062b5400218040b22023006500158001189ca7e8f020a9842000049004064507201a028e46ca209f0c3089e300559e209c120834880e1565d066c1f50db91aa3af8234234a8e7e844ddc7755af4a1c1a0418059026c488183c77501daedd0abe703b4a87439ba06ece6643de529418843b03d49d9611491905f096270fba99a6ef0acac40a485018055a6304038500272d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_0 : Between 10 [7168,4480,2816,2144,1184] 8192 1034 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1184],[0x98b645c7a3210,0x98b645c723a10,0x98b645c7231a0,0x98b645c72310a],8192,1034,6,343,b29D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_1 : Between 10 [7168,4480,2816,2144,1184] 1034 548 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1184],[0x98b645c7a3210,0x98b645c723a10,0x98b645c7231a0,0x98b645c72310a],1034,548,10,343,b29D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_2 : Between 10 [7168,4480,2816,2144,1184] 548 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1184],[0x98b645c7a3210,0x98b645c723a10,0x98b645c7231a0,0x98b645c72310a],548,0,67,343,b29D⟩ rfl (by decide +kernel)

def k29 : List (List Nat) := [[7168,4480,2816,2144,1184]]

def b29 : ∀ P ∈ k29, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b29_0.join b29_1).join b29_2) (by decide)

def b30D : Nat := 0x69fc4add284f487a910a3a8785c467395fae41612448c4c0ed5c0e562b1d41483354565d60d008060408133ef6306d28440f03a2940029899601850dc4c002c704084265ec0498206534286b2a12201a0855880030a008723e0d8a210cf00cc83c86444464cfa71c7ec092425104801219401018112011facdac6a710be4aa4a5b4cd14007db706ac1fe2acf9d9260b8c465b005fd6056c10ddc7aff467adedd0a81a35d91eb2cf86ef05a56f8f5e2eb1cab26f9fbbe999a95f3bc26415e525c4f1b0f67d3408a0080202df307208082220e81301810000001020004d060000104425c07004221011544206c510c8b60a32a01030aaae23ab008c80c608d680c9e259340c23bf39b75b07e0bb42382844170f0062906f1347e40328338ac9450005b048f0004e2c9847cec88234fca08840982a8a32a68084d604aa435160424881027a291e1480383311208aa780964810811100da848208c10e23a044c66f30a98c108000b2a00b130002040568c0e81d48c62b0fa9361cea91c6e48f66a043d01983b444200800041d836de54ce3fd7e915c490f6ac12c3764fa65c771940dac79055846ec42ca42ed79c57a27900061d4c462ae68b1ad11e11cfb231e20b403078b04867856d0403d519ed5800818907c334c7a56654041ad0012267c984d81d210f00e05d9458d67bcc724e1121251c44af001f73068f4808035b3b13735ea38908f5c30327157b043cc25481bd4810bcaf44f958b404ecd81dae947b53742c87e4625c1a696ee7020caafda8280c8ba4962107bb843b6dc1c1ffc44c2322e0dffbd19755d061411011a714418289d7585a2df458422efada9947219e54481acd6a63e10d486402e042f14981d55da3c74779e159482b711355a530360191846130a642a69bca9fc46cb12bb70848de4f455c9818a246ec58a334e48480000800020000c84800001202000000100800004000208011080000200004200083050001002f4024462f9b1029460223f50100b46e75f11e6f697489336f751c4b72a80b1511d943900b84dcc4e184408930329d24d41f147495840d1fb2100d42a0301200491b105593097481370d1301b442b5b19ca482432021560a0188ba3276a21d8c66bb22b85ca246b46212c9eacc79cdc2a6022d0bf6530100000100a0210c030000429461070400838e00010001c228308a001b02008481d0202e20220f1687621216c951581f1751868d401c162f810823a15726c42a48eaa7500e0ca56781a22a38cb321fca5307c1ed4542c7132c8c052853c006247002f791379074142806dd8204d1e1e88709443f410159ef3ccc3c144d985bafd66d291cd0342d9657a1786d497257866a08198e30e2903d5bd728caf58000008200133028208140200452c90a04010329882c130013000a40c2020a1140d202b9d8200240e53ccb90419082796217c93164000c274bc8008210289490972c3326b02e3887401ca8001bd59756b8df1a44ab5720d41415c02d2db86ee3c35508a4bc6c3065bd53087be820698ccb2042c8a8064317ad8e157ac3c1e01048c1d01eda40ad25e312c0e17468575ce4547cb09b83d990f531262cbdb9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_0 : Between 10 [7168,4480,2816,2144,1168] 8192 1036 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1168],[0x6b5ca79843210,0xc879ba6453210,0xc879ba3456210],8192,1036,8,315,b30D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_1 : Between 10 [7168,4480,2816,2144,1168] 1036 529 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1168],[0x6b5ca79843210,0xc879ba6453210,0xc879ba3456210],1036,529,15,315,b30D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_2 : Between 10 [7168,4480,2816,2144,1168] 529 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1168],[0x6b5ca79843210,0xc879ba6453210,0xc879ba3456210],529,0,59,315,b30D⟩ rfl (by decide +kernel)

def k30 : List (List Nat) := [[7168,4480,2816,2144,1168]]

def b30 : ∀ P ∈ k30, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b30_0.join b30_1).join b30_2) (by decide)

def b31D : Nat := 0xe35fcfa68665727188b983a7d9a3df0c09c78d8c765c6af2bcf33c0c8d3fc5d6138222e0b611ef707cd0cb7ec96c00b147002231855801911100008ac1989c40180d9ca417382b2422144800550bd08a26400823444181d0004180e602087ce02021429e20723a18b81d03808f70693008804160618290112281100228c05469c005832512f1811ff92b9db387f8e029e6d1fba5a07859f4530d61b1199259d8d71b645ee02f9931e78389d175280818f546222946f601c3ae2adc56fc67daec31d107e4ee8726b1b4285f278c62d0b9b87416039b4bfac9331b98541e60c0025680801ca040009011010c000a000014100055105024106402b0164a00188008920482b004808601801204020041679d71ab1bffa0734e41de42bf3be076d2d10190a065c00804e0d029b39a12b61134a36c1aa8da1244f16868c4421c0895863f02c290849a3c23292a82f5682881f670824340a8653360dc690b180a43fe098a1e183b26a134ae82a2aa8101100d008a038c6111b206222a03bcca9a2195225904e30008c60092661a280008224020224b061035408608087053e8252854200f0120502e8854208280c9102442490c56fb10df300c522a78ab02d9c5ae124c27854e7976e78bb603e6f34e4f52d472b31d84317a8a460030067d8c482912297fddc34ea1525e6bd9520a4d2375495b4f2d0d5826b12a0a636644d78925a859691b2bacb006f68197652c1652a12d8b9d920c632983cd3004e18488435e6094b712662c76b718ea1d07b523634346386d2fa53865300b24108d0dcc28c162881a8d6421e4068a371d3aa46a30a1025fec856266245809079f4ed5b1c345f2286247b5f461e8927a90691f91fe86315ec287fa76fed06a2bc71ec39579cad0904dce7db53d2712fdc9e2bcfd8f82ea837580ffa5a78b61c807bc2f4ae97aeeb06f8ec02a2cfeded1e8ba4dc2eede6db353b93c810aa132f25546e550a741d788406e626d45e3941c50b74d7c55ae046a767dee0ead7ec9723eb7ff65bd9fcf222f562875044a035fd1b72b9ce42890a71c53a17e5e9cbac2975782abc7ebd50092000000000430400000210009008000514008004080a270080008002080441001086008880041082a802000409005018309c884822218a45f4b269502411638a50b172801926653a28a9e89d09c7bc0098321912bc8340e3cb71079740363bc63232b51043d04a79436e88219dd6892d1000c4968abc7158cc02c900618c09e8484e50403b630cc81a5333dba3971c79449ce6803089940508056b0e54811023896736b6bb47cf646d1108cc5470a6081ab21b001109084c20d04000a0090401202452b2002060802000805b0400100009100048da20000440080484001081154e92116bc84a92da5ca969681c28a8d2062fcbc89cc879bd02243bb5062b467502126ca3e98cf2c59d2b968b4112221d38c01743401c12840a5907f488417c8704c4c25e59403003b9e8ada9f7a8c0544612a749ae485e6a52aa9e4c7121426bfea93d4bbe7162161b6c0d74ce382c91c7e3264972c08288d094b144be655f11456f9e8767b024e0a1005395c60400460080c00450444200818800648010122804031b0812c004081e02840421881204540ab00027a54d122504554d946b0e0711000514423c21a0cc27d332e318da50716208e00b407881c18503a220c5b28541a4ff2730035f800ac4b07c898abeb810902802dd2406520d52098e67b12484157a350e169702abb001688e45444ea942f43d41065406be658cbdc554643d2b788785dbb788e4056ed014451b0d4a687af9be1f42cee54b10011450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_0 : Between 10 [7168,4480,2816,2144,1160] 8192 1042 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1160],[0x6b5ca79843210,0xc879ba3546210,0xc879ba3456210,0xc786ab3459210,0xc879ba3426510,0xc786ab3429510,0xc879ba3426150,0xc786ab3429150,0xc879ba3426105,0xc786ab3429105],8192,1042,10,361,b31D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_1 : Between 10 [7168,4480,2816,2144,1160] 1042 146 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1160],[0x6b5ca79843210,0xc879ba3546210,0xc879ba3456210,0xc786ab3459210,0xc879ba3426510,0xc786ab3429510,0xc879ba3426150,0xc786ab3429150,0xc879ba3426105,0xc786ab3429105],1042,146,38,361,b31D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_2 : Between 10 [7168,4480,2816,2144,1160] 146 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1160],[0x6b5ca79843210,0xc879ba3546210,0xc879ba3456210,0xc786ab3459210,0xc879ba3426510,0xc786ab3429510,0xc879ba3426150,0xc786ab3429150,0xc879ba3426105,0xc786ab3429105],146,0,30,361,b31D⟩ rfl (by decide +kernel)

def k31 : List (List Nat) := [[7168,4480,2816,2144,1160]]

def b31 : ∀ P ∈ k31, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b31_0.join b31_1).join b31_2) (by decide)

def k32 : List (List Nat) := [[7168,4480,2816,2144,1104]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ k32, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2144,1104],[0x9b8654ca73210,0x6b5ca79843210],8192,0,999,262,0x307d951588ce4f8b74e214660df35866f159fcd2c26b57bfbbbee13b6167b6cac9e322e6a07cc0c3ec2300301cc5981404101000867791496c08007020e4f22e046c1030607408b4a00a71393184a107a1edb4bfb5462182824bd110063c0c254120084c2e30734c6f155b00b709e0ba3aedc5062b786e8492c6efc86d6c7794db1fe6129e955cd09ce981c769ceb25d5dcc9fcb9e780c365f9d44fb37935455dbf9769a405c08004200008520084832004001705120060060a10ca2123001e20811140842ca00cfe0976e95e839c88106b6bd5830325b849c1d59412113238017530a2b947a081366c2c5ec238d95684486086ee828cc7c0dc1e461249ec4de614f56809822615e391361c383235050311954000287c0030a360040120583cb00c84eb088e01212031b8208f031200e92188a268dc1008041912432c5824980d36400c4190c47268e3e7a0f6dd2d93224c766d07a9ba39f0752bd2a7d72f0b93efa59603d50a1adac43eeb90f496e8f788b43d13a929473d187894802a07eaf0ce6b83c2692cf942b1b52540b009bccb20873f209400582c3196136e6742100da46fb49c49d8020316b8b429f7547411132f803e2c4bc6af85253170963b620ec8034068c34041d73a04f2a1d9c4320d0855f36dccec3cffed9b9ff05eb2a32017b9fca07c8c1ae33088e6d1cb62ca02e00d155b0c468d82cd96395702718f7084f9f77872007652d6a9c9eb127a452bc787a3954f479b0d6ae41967fc15251f260f7effba3fa281e63365e4e0000000480000001000040000000002000000000003800000e8285044818900023f89b21496d898d1a0a16c66b7ce44841367f7c173c15bec70114004acd0d86d471607a46a088b1e7cac498feb0455865d0a3137bd8301d188a17400f1246042f11aa05d31e4922832a228905774af76db7c86d6edfea9011e00c43582ee840c2b1e00208000400000080142404120a804080810090220800485082202490a100788800d1c7508eaed788e9a609223504aef034eb34050455c2d480e17b49084136198f8c8840a90ca8dd50f60129104341b10562e74431924ba10a5719c1a6b0cb38155330afd80b45c698a7d7a90a2c68b77240be92d544aa801b16d958983f1f10d16cfb40340801194002a450b50604040200411ed47700021a2021870182a0073044004a8c2885c98a174448292a0266803268b20006230c0614222963603416213c804490014c49ca0e49589524f3c0e81a2e356ad98928523648c40c2cd66a36f0f0aa3905da2aa3bea1a6870b62a864c52a3e8ca0d8603a78312e3608312211d0070d0557⟩] (by decide +kernel)

def b33D : Nat := 0x13a9b22f97af1b3981243f3a3781e0463994b163844c2fb6c6e7d08fdb3b70a47e2704e14044530019c1c5a5542a9cb08048638422d04051d8a9a648db128820429a4550e04551042131c0405106091a333914835aa071414138b088290042025d032c15c285657474178420ccd5ca95cc25be3cf1eec09216b2535e70c82332139f6b55ebbe913cb303c3e678e1f2f5ac85f52064e6abec5d3c115552996ed51716e66880c09800018014c81004194080808200880435a0c2060c252140000042011408a9d8e1228493c0588351c0203810eb0f68809650d0400992c200aa39140e844611decb40e0750e22003bfe0008d7c49e05149c4201cf0000b4a28714a6230092b0808dc002c0b101c08421122785808004d0171111c404c51cca00083c5a308909dc3a91ca483a2751588a930c41014b11911f4624401bc8c308ab0d8a08224106a00a5a7c13fa645235f79c8910dbed28421800d9eb0bb0b175bcccac1b4337bb5642cef0d6dcd4158dfb5903eac8660ca4c21e5128d8a942814357c03a80c3b1a26c1ca820494118571100e2869d30d91a78880959d2381149a1b00298f084ab36abc03e1b8a5479bfd19268c84c1f8c074ca7417090a2a9287081624d093006a5c5448c0dad93e3eb455863e85a50234345ebe242c9f8fd98d732a0f7a9f2c4ca48481818d900e83515c8ddbf3ad725f4ca775ff2e68dbd9dc93a6ccc65070c8734e3a53134c733afddcd6d84188a017a0892440d2d68e718b25b0b827182c91014c970b0a908000000111000000100000200000002800014090008000040400100810000088b00d82494774c646ba2dff346b6e1bb602a071e341124cd79484f7049139879138114c957608182ef2294d6274e743c614a5cda04001568620fee54ad4f2d511400436d0aa899cf550738fca2f15e027e72767506adfd41f1d73764dd66fc1f270c600200300928205a4821981400215034026100430280012200100c0102400c11c061aa8a08a6981c251493235584012600600168e54365c68636568304a08b1c00647541a33020b4a0416799b0b55120125e42a2640b143421712b6027192bf8e801dc9786cd5ceb13f0c4d323349a61d8f988d4e29d04a0e7eae49c7bbe0448c4f1ec824192818980a0033088438c02a0398884080700402610d8704240240120108d13e9604020816008c25a2803124006002092188334ee86002834c4f640f48968146db1a024e9966a41357a1d12b5a044e5d380a7912799f09a3548033586ba61e2eec150fa907ff083731c83784c7877c0b781c5b3ecedb02c2b03babf561594ae284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33_0 : Between 10 [7168,4480,2816,2144,1072] 8192 268 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1072],[0x6b5ca79843210,0x6b5984ca73210,0x6b5ca49823710,0x6b5ca49823170,0x6b5ca49823107],8192,268,28,261,b33D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33_1 : Between 10 [7168,4480,2816,2144,1072] 268 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1072],[0x6b5ca79843210,0x6b5984ca73210,0x6b5ca49823710,0x6b5ca49823170,0x6b5ca49823107],268,0,45,261,b33D⟩ rfl (by decide +kernel)

def k33 : List (List Nat) := [[7168,4480,2816,2144,1072]]

def b33 : ∀ P ∈ k33, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b33_0.join b33_1) (by decide)

def b34D : Nat := 0x8e8aa00a492dde0f276dcfb672fa6e22030e33b5b5a9e1601a7f29bc893b5278e4f98ee92f43f0d1e4c348805480a21800530932e47422d4946241338227619b928005840432673d9350cd784208594180c363aab4f1024d8ac9244080890280b8c88cc5598004460304252d88888c2280c1202a45000f9e7acbe85670b83143c65d3fe5ea60988bb52440d6dcec48f7c3e2da5e301b4caa07d343b08c78e5d81ea010f19caa1e6f6cdba28bd1106e53b5d0d713b3b4e0200378aef057540bc0c12ae13aa3344003820764040306182143400a0600618000001000022001a01380000004802244838010845810a06e450e8935a208100100c3f80d1f30877f4aee346410eac17604739112b77dc115029072884adb35d47848823a7cc8851020826410d098059342acd3eddde40aac31ddc3fa6c4c811c570379806026be4e659101de434b20f4e4e1906c000b000c40424985811c1869160c10a41a88c123d92130111180080824622200034cb0003124d91b010ee301da09620264027122091a51be413165800104782ed0046534349fb5e1895028c09b157c9cb240f0f72c8fe8ff009e6d67d58c184d22f02928952dcdec02def13163a81c0ec60227a191c34fcf01348f452564c41729ae2b8d71211b5a1bd362269c8f28bd5544e68ff3602de1274d0d473388020aef0fb40475e6e60c6d0b0a8d4cf968f559584d3de419477b891bd51003af109919174f046638a129042404c0b8aa158e67994681fa4da04e0eb4c561b2cecffe3e7378c6479c221d9fb75d34eaec32aeef7cca68ca010cd6a2859b15630fc6b4b746a7ea00acf963d131c088e8f2b73dda1c94edd368a53aede83f93dc372f495249dd93996a0de9a72732c018581cf20dc9831e1941dbf49957c7b7de106412abbb9c74599feba80facca264ad4dc9a400abb460000501d481004088e0001400000000892080218020400a104340000002200400801100040000000e36036091c5a3d400ca108c880700e60d2199231d43a440a88a737530d15c0851c865a218c2bd00d198c40146968a1212d0e1b8346a604444481640998bd02d3c85a1afb149420f6f0e304111170a20c20c0024ac1887418feab98c46a5c728031ce12d98611a5881c823e104a601e100ac66813a35a40111104002400100402250224800240000010440400c4028802022140000318210810810028030058e84f3138902c8f33892a4c21ea8a6a6856631905e20ec402431dc01aa1481c2a62c36c35454f58c8aac0f4d32baae2bc82e4c355dda0433ba4a9a12708d437bd2d8a1023282456c0004e8707a84a8b0a52a49fc753e108fd02a1e3c2e7d32ab3ed0d1b1a5f27207337cec82193f744fc3512f52b6400509c400482918a01c0868120052030820c569ac0065482b2140920131314060c0188238006000da8b00313a096651e20a70128378868a492108443459035c4063240e4040c021d28c40503df890c2c2086a0064e0cc1b6866ddb9219efc2e76f9c813505c58030781620409b0eaeca0c6300747a108b6bf1bdaa8d55a3b645dd11a93fc17bd0ca2a8549478ab1003e9bdd4e8e8eaa8c7cfede86d61bf66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_0 : Between 10 [7168,4480,2816,2144,1064] 8192 517 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1064],[0x6b5ca79843210,0x6b5ca49873210,0x6b5ca49823710,0x6b5ca49823170,0x6b5ca49823107],8192,517,15,316,b34D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_1 : Between 10 [7168,4480,2816,2144,1064] 517 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2144,1064],[0x6b5ca79843210,0x6b5ca49873210,0x6b5ca49823710,0x6b5ca49823170,0x6b5ca49823107],517,0,59,316,b34D⟩ rfl (by decide +kernel)

def k34 : List (List Nat) := [[7168,4480,2816,2144,1064]]

def b34 : ∀ P ∈ k34, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b34_0.join b34_1) (by decide)

def k35 : List (List Nat) := [[7168,4480,2816,2144,1048]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : ∀ P ∈ k35, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2144,1048],[0x6b5ca79843210,0x6b5ca49873210,0x6b5ca49823710,0x6b5ca49823170,0x6b5ca49823107],8192,0,999,278,0x1064077f46c05a79137bd7c31f175da9054a39de6f51359c0a73c15701e1a4cc9223d35fc61d040ad042a4f2113808909220242941425581288018482632502d54ec6e21ad5480e383c2c438100c36201a5000040821120ac28062105f14122116be4800484078020c8498e4191b6fd442054d48aaa4984f15ecfacab729c4a0ec1e068d89e529f50172546111cc2948f70fbec6712ab3f1602e9ff868a280e19b83ccfc2cb25087ec4ca798128120890628d30000480412101290000200001014013156420204182008000280100980417c19605081829c9f8e15b300b2ecf491a7b7a6502802b314aa9766d823217983c090d5072f1d2044b86b651c08e4863d76c071443e92c8001291840815da43b1c09c2642d92068016032a6a920204700a900809a4f848c06050ba9c0025c418ac802982c89c0c1030640605d01404b1b2a81a50a39dc8681cdc9e2a3104825c60a58c4df4084404034b8a28b9e0444e0a635e907f20d8aff6437e315042d071ad4a0effa8b2e45a4d9c915885d6031d415456cb90d1732a420352994086d2d11f83f28169cc875605c686b19e443b680504d2a8c02d020192c00872621387d161b09fcc4424e8258ccf7cbb1603489e3a16188e2eb556121b11ca58d90a1bdb570bb4e9ae2a000f69da21004a03a0a1742699822367d930e819b4106cac13280dfd26e7211e370765e7b9a786b7a968d9045014e1b656125de2116b0e7143f8458692786589bbcf22a02e38be03b4fa25d5d3dc8a5a91ba9bd931c2f74fb967794485420c7b5d5e8eed5f48e6629254f2b5e955a7cd26fbbc2cb94377f9a8000042800108044005018010a0100000048020900000400020090040020020000410096df431526a52ac6ba3f97e8113ac8108a032710f94be650c2143d00f6255516d878201ad3a46dba2351a4aa3c64485785fe6b000b9f64207fb45145608fb90c08990f92e05fd65621dfe9df42caa0f1b53d081f5d8b81f23190c5da99715e13ea71110c430dca8a008000050110100002000453201080922c01008ce0000026804611114012020001100189ff86c9422b3a0395310c920931c511465220cc6e136c21240239ba5ea53576689971b4411d286a183fe986c410886a80e25d0b8942204e3f8c16529468c9169a9a692c4f40bc7995af058e507938b667c6116d6bc257819e563415d0397cd26b84ff36bccdd8ca20a88079864808a4244c012194628128010251084120d80506050014702ca11080052821541001a4c8092c2408b20800758b0c0812210cc24087c1c62942a40e00081505805a4e8e5313ec232184198a81d245344f0444cf46e6278d03e33ac09723cce7e514e544c1814c700c4176a57371af71146d6aa285c5a39c0710812c951ce0e0e0309752d9749d⟩] (by decide +kernel)

def k36 : List (List Nat) := [[7168,4480,2816,2144,1044],[7168,4480,2816,2144,656],[7168,4480,2816,2144,532],[7168,4480,2816,2144,336],[7168,4480,2816,2144,304],[7168,4480,2816,2144,296],[7168,4480,2816,2144,280],[7168,4480,2816,2144,276]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36 : ∀ P ∈ k36, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2144,1044],[0x6b5ca79843210,0x6b5ca49873210,0x6b5ca49823710,0xcba9876523140,0x6b5ca49823170,0xcba9876523104,0x6b5ca49823107],8192,0,999,225,0x1fcf020fe9f75222a689dfa25d4cdc6aeb55bfbee6b26e8a5aeb651a6a22c0552b70642121980ac010105285005306cb84e1c007503b5902588896956006c12060000a02c307d61c589000121005070812c002305226512394b1d2fcb954571c3fa639ab04d887936909a423c686d3ca922d7f02f44f41b1bb5bc9c9d7e22ab5dff9e68e9d364f7e64b1ef24f2004102114c6106009002211790c0431608848410840444c2b02460903d900e44490e48858458016010124e4070912c8124a180100089c3a440603c6080828031c9b933381a018b082910dee01410c2c741c4a6c9a056300049c68238accd108230124018044194c642538205b07884180d14427709048040898120aaa55604f010ca24908e14009402023d2007188fc60e11e64407d3ea542afb63ed094eda064e3ed81cc06f6870eaf7fc2400d3b2c82078c3f740226a20a2e7489b8db332050429260ced13039cde808cdb7801bc139f1fba54a16479a6a1243561c1877da441225043e5580adb95fee7220d316191c6004ea11c5ab4478219b70dc890050039c64d0d4ff8cee7c24eca6a0613087ac666846ea2803f045a563d2520bb8237c1d9d4a18490a09ded1a3cdca5843fb536282b1273cfc19f2a5c88feaa6ca07a95440e8295a84f694767e53dc32c7dab06f001000000060401004004080004008104000000004100000000000403b76616225828ef5fd57148939cf10a259ce1d376477e66c94951048a03264719ba5a9a2e80ba594d1e4b103a3cb91ea38488fbec84904cc6ba56979409091f0304a316022b572602171233d91489ef11c184aa7e48c22a000001860000004240561805309c80014040801008001340001b0402ac92743caa0c385e0510e2896101369d5c59a3d4737c301c04cd407402c7631e2b5f32ce63ea2862339096a18be1cdb9fdfe222f34c3bd55e87a94c2c513904745d47cee51fdb13364f6a996e24e024f6dc6e5aa008000770589041000458c4920a22630036030100000980c8c580c2038a4d34419223443660931db0602e083be0645c613e301c939510ef491b0d9508498064727228c02176877084c64115b6d44e9da05a022848d0234f4aa409c5c415878c612418f700c972cc8e8682b5c7a5d⟩,
    ⟨[7168,4480,2816,2144,656],[0x9a4cb86273510,0xc879ba3546210,0xc879ba3246510,0xc879ba6243150,0xc879ba3246150,0xc879ba6243105,0xc879ba3246105],8192,0,999,114,0x3fb6e0439e165b0e4c3d4890edee91100992f21486d534890e14c420f21a909b40020a08204820424a56831fbcbcd11297eb6f9dcd368286c3413ddff792725a53caaca73668fbc42002089048004352251883200030f332695145bf4a0b7200851254a0382a13025a0d618080a4178d254c096403c513c2a708386700101cb05c869f02210e503c21020ab3f0406259cb6016fdb59ff38ebfe211e5e2bad4d0b8f06622929ac1c1031628c64192d190e2f3df5a56a9585588520399d540745d9ad57b42646600190320460a698db61156669da44e8f6fd897c92c9e3c707858e76c060bbfd3169ac9223254d15266f9f11ad088400000000800a04400000000005c8594dd524c8d440c930549743d92488880401527115b3468198858c49e3a83acd98a4570a4131e52ac10c430000808200800c01e100000024a40f098a8d5709e88085b81fa2b8024a3c02138d360a1be1884ad137edc6da16de1a11b1eaf9e612061201f1487131284207000800a800a5120100a000010e261310129523d00aa2470d66145924c8d83028868e270826882b637ff2e628d1a91e5416⟩,
    ⟨[7168,4480,2816,2144,532],[0x6a4cb53289710,0x6829b5c7a3410,0x6a4cb53279810,0x6829b5c743a10],8192,0,999,151,0x5de236d53f33eb7d4f4f60f072463e9347a2a0a0022d04c280b00342c33a87106aa00810b1a690e824a078c407a128790231de289b2d1c9c22a2ea91cbb7e5b726e5375be16cafadfc96a859dca6f7e520ba6858a863ee03fa6ae5a5e39da80420500428140544004100820002006500400936370e37a291c4266551307ad5719014dd69dd6d5200c91f2522aa52c100d58184b20a14c5d303919227d00b0a4ae01480860a10120de6584128501b100e00e940339222a1a9d58900114fc259f4eef2a4098679d7cdae9a7af4d9f09d6944936235d6822730ba9a9822739ae95746214f08cdaa0371a9988ed9928b7397d26cc9511f0ae434c219396d058a095d3e46e01f70abd2915a0e3dca92dbaf91b7e12ca2e1f8f6baffbc5a9ed7bf876a8a01948a220e20ba30ca27e6b0f522bd864fdf5592012161b1c9c62bd3cf86401b0400061200009036000200000000100080508d1255c393939a860092784d4084a35d666708c246f703802ea030009de492a6c079983830894c4f61c4481c3a1e01df48935ac036625878589000080020400812108874e070202c02800a0022f50a6c9d3b4b021c2102291101810296ab52905748720690439000c20838244e0f90c7c401646b92d4b721203b1410769e13c1ef4f94ca5900c0102c868bc4a8527014064899e310440328b81f0d0050282681581b97a30a8429d234c92944b20b891084f81d250015510584c0542e222eb74848439fb41e7515cc4900e9d46a5aa7302⟩,
    ⟨[7168,4480,2816,2144,336],[0x6849b5c7a3210,0xc879ba6453210,0x6b5984ca73210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2144,304],[0xc879ba3246510,0xc879ba3246150,0xc879ba3246105],8192,0,999,97,0x13419553d0183ff479918cba801aa42110004803400cead96412040906f5025e407888910155e827c900eb87b8f720c46107e2815d3e81db910670376c408222010080801004043280cc00ce0e133a15e0f871c223a90a060e201b4e38a4d07046005288bb0004002886029804490009801ebc38ab288692fd08a9d04cd8d73e02369dd57496f107da2c6201e42814006f40a37eb8921033d12875e0d61e03be2024448004cb6bb35091c6f580b7c258688ea8afdf4e3eae343666a1e3c309232798294e5b6bac5a0d3230fc450008800000820000000101008121a10ca9a2288ce4bb6b1f0e60417b12850bde7ea032bc053427578b0aa611407ed0c92d420502282526100000002040005c6e294d6c46d17829275c19a88440f6803b42cf4c01653663c20e6690370d0cc4041d22c2701c0d542100046001000288c0e08844213f1dc3c3428c8bfc06b167396d515aa00ab526b03845053818b7727d49c6cc⟩,
    ⟨[7168,4480,2816,2144,296],[0xc879ba3546210],8192,0,999,4,0x107052dc09e67004405b80c9f4101⟩,
    ⟨[7168,4480,2816,2144,280],[0xc879ba3456210],8192,0,999,5,0x136c87513220c294c04bff0e1c40c3830064e⟩,
    ⟨[7168,4480,2816,2144,276],[0xc879ba3126450,0xc879ba3126405],8192,0,999,85,0x9c67c5549afe3bab13e492610015c21a8642d2c04e206492108508096841e00a625f659d990d2fa9aebfdaaf7fef21c5d191a2760f40010d600981a14014483038549440a3e2913800a2040da827709a05070881a098c10638c3101833310c2119e4c20885720804609c63722995012b50e821035e13439e8b9bf7cd922b20ac45238d0723814012e6c47cd582cbcbc3746545bc04c11f6384f184060b4a63c2aa9f05cf45e3605eba9cda51a3ac4c89a3c5f8d080018000404980940000010d135954e8a1aa160601a379984545a418804612731b8045344d2ce25354617de0880c4219c07864012040e816844120fc3408d6c0010dacea0002c1e4d097801df5a30fb57162b5331af9849080c802521806fa0a32d819289928241e0020069aefeaae1ec0706cc010ca0e5418292137849b81f0⟩] (by decide +kernel)

def k37 : List (List Nat) := [[7168,4480,2816,2144,208],[7168,4480,2816,2144,176],[7168,4480,2816,2144,168],[7168,4480,2816,2144,152],[7168,4480,2816,2144,148],[7168,4480,2816,2144,84],[7168,4480,2816,2144,56],[7168,4480,2816,2144,52],[7168,4480,2816,2144,28],[7168,4480,2816,2144,22]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37 : ∀ P ∈ k37, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2144,208],[0x9b2618ca73450],8192,0,999,27,0x171a0639804a200fe00b781842c44795f31200081c95ec4e30384391280330822e01f6820cd04e8aad202694c79bb411cbd700d7894277b578412000040b663a690f17ec0301ed0090000a4172ed6dbd7312dfa183b480898909e242a51338246709⟩,
    ⟨[7168,4480,2816,2144,176],[],8192,0,999,22,0x52abb62c95a240a0e5ca264f0176898024899a9245085485e6ac8801fc0c4493489d229e33a92e19e03b3d0854d6b020221835658cac82f20058c0500814204058c769c250b1093c0ac888fa6f9125c⟩,
    ⟨[7168,4480,2816,2144,168],[],8192,0,999,16,0xf526080113827c50395b04026295728db0b20e05b9f7405b3828c06729216307d37e0200e188ac439dfdc4001b7d13c45fe50500d0c8f7749a34⟩,
    ⟨[7168,4480,2816,2144,152],[],8192,0,999,13,0x5bc450090972316210c7796acc8b13a17abdde1d6180d7db2220b270045b4bc01f12824048842c28f0828108de02f4⟩,
    ⟨[7168,4480,2816,2144,148],[0xcba9876523140,0xcba9876523104],8192,0,999,9,0x19d200db02f016575912640f882990b43f799180020e849801009f710822edf1f⟩,
    ⟨[7168,4480,2816,2144,84],[0x9b2610ca83745],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2144,56],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2144,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2144,28],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2144,22],[0xcba9876513204],8192,0,999,0,0x0⟩] (by decide +kernel)

def b38D : Nat := 0x28cdd904710ffe4e722d6f6f2e6ca9bcd234240467c40f49c6e1ce7c1310e9d13ad586dfc0098d302417a182822441013092262c8a429a02320346d003282428282148f36940a4870b08480ca35282019b40544e3180c01004c064012e025a0c012a14b2b161558081002b924020112cf104c63df52adcfb4744e93038277ae14fa9f2d5c7308fc9c9a6ba35c0656b8b30480f7c8e3ae9ddb8adf02a42bce2042691806307bf6b83a1779116e930dd613088efb48d10fb5944b03028011a0c14000114342090880008171446400809c019821402021040146030003061a04000f09ea92c6aae3f82c223088dfd81a00a2a4160358ec0977ab0752182b222a16a806790e34c4058605e36a2cd8c188db68406ea0284119aaa5e616e44c401c14a48f889d836b86160b35e1120b04308e6684008c13324095d4083a1210b98000a180005a0548244813a9b204b340fc64ab141ca38820564e50401200108005800912c19282040842412420c44d2014136c800c004216c1a3c7cbd2199ebb2d2a427a1dee628874a11528da63dff6b3dbc1f2e70bb8d2441e3bec9edcb6007db25982bb128dc76001d06e334c61ac142fe952800fc808142de0329af73b218196a6ec19a4b1bfe508a7e64a1ebf136e2b8a1504d26191f032cbb2c7eb52ede03c6a2db0bc6e0200968c12022041d2014f798c08fc504c5b6c248780c2b7b9006f019b649644e0d087d0c2cd78e01fc712ef1f0c0d2071a916f083a933112476a8c07114d354bad1cfbe497e3c724d780bffd9b66d7b3dde14df7eb480038fc4705bbd85d05499b463c259a040d8289c0ccebc6f8023fa5afd644be6834fde9237b2eebc91f0512575dbe5eecb54ed5c9b5db460f44413aa6823df290112601880040800080010001010000484000000000010404200300000404000000000522581320759c462bcd3b4e3598faba923080683c04c2587706c6822d0c4fd090b0db0683f0a014de610f207609e279c080ec0285830a00234777632aedc59c11c141f825279d226f30482444b80147a90c141548d914894ce8abaefe9ac40651bbf04089ea3593a5cd698a7d8de54aca60412008094620b20a004010401a47d018980108122136114a4c14002108e00102a8030800248694f9b80e10521d4f01818470220b01495d85c81480132d40c031e22185559f04a0290da26ae91449089860880090049aba5302547025403e0924060b02301b206340b86a140ec92050a6146d07359e8d742eca9a30cde4e5655147b276f5b19e729fa90106f3490d6fcdacb8d8088061230001d502000208c9b86f32a00199210e843500aa120049805100800661000510c6301d02221ae80aa23ec15c84814403566a1122144cd238402b05c50a08854612439ce4a1040120a5c09d7d538fcaadd952644be9bfad5d19c4c2e0a9a57c9fd77dffb5056d212c68aeeba757369d03719b26ff3740913e1f41847a188348c8aaf4719479062032122d7ad043a3a99ca729b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_0 : Between 10 [7168,4480,2816,2096,2054] 8192 1153 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,2054],[0xc879ba6543210,0xc879ba3546210,0x9b8ca46753210,0x9b8ca46573210,0x9b8ca46213750,0x9b8ca46213570],8192,1153,9,298,b38D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_1 : Between 10 [7168,4480,2816,2096,2054] 1153 1041 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,2054],[0xc879ba6543210,0xc879ba3546210,0x9b8ca46753210,0x9b8ca46573210,0x9b8ca46213750,0x9b8ca46213570],1153,1041,13,298,b38D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38_2 : Between 10 [7168,4480,2816,2096,2054] 1041 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,2054],[0xc879ba6543210,0xc879ba3546210,0x9b8ca46753210,0x9b8ca46573210,0x9b8ca46213750,0x9b8ca46213570],1041,0,64,298,b38D⟩ rfl (by decide +kernel)

def k38 : List (List Nat) := [[7168,4480,2816,2096,2054]]

def b38 : ∀ P ∈ k38, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b38_0.join b38_1).join b38_2) (by decide)

def k39 : List (List Nat) := [[7168,4480,2816,2096,1664],[7168,4480,2816,2096,1540],[7168,4480,2816,2096,1216]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39 : ∀ P ∈ k39, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2096,1664],[0xcab9786543210,0x9b8ca76423510,0xc879ba6543210,0xc789ab6543210,0xcab9783546210,0xc879ba3546210,0xc789ab3546210],8192,0,999,177,0x48ea236c324d2276ed955e5eaf59519748af1e46f6a0a0b4441001200031da90f9c5172889331456309c53148e00d950f86f3d461001010160613b64048044b0d014018fcdfaa71c0b674b9b2a9ee2be54b638faf0874a56c651b087be8b07cf56db53aece118b011f2cf1e7980d040d451000288408140430400480421b029310220a4400010c603ba02c1030e5e21d99a410600c3631ceb2959e2c22119a00c03cc89420a19098831810512ba01444e00212a100600400042088a40198814b39974a8020605200e48a270d3dfb4c4519a0ab212e5020244221e70e10ff98b11f51da89123ce2b356d2f273a347c217250c14f1c537d1d889ec8a0500c8885ae0344813d02767b4b02f004501e5399115c9148aab374d85b2b09ca9c065b54318e80888fa90342946fc78c11ec2e4b93a5832480793f151f45924b41886b37cd7f01fd82a3e85963c3d6809fdce4e189adb4cae40d1c84d215a16e6e6cc466261850bd8cacaca7c56530102f7a6f94ef50b6a3ec80fcd8b0805200c801004803900000014002800004400400000588807083b62693fa16cff62e14aa3e13100e39d87ebe482804884325c1f9106cd9d2a4a75f303487d851debfce349702be86309c88252819d66f8e0a90624d1d7607040009048086040435020086051345000222044580401462ab612ab4b829e14e1ebc4c305d2db0c21105280d16ed19861cc808e0820a749a588a2c3f2c03584e0d250e58d4a8d60da89d88fd282ddb133a0abab91c471912e02884c18490023042a00801ea0870840d5421041080a38189950c050ae09404cb520a21422d6011050da534afeb25af823404b0130843539e0a2c2239946114e4808c38462549c86d3517a90488f2420883e844321649566a⟩,
    ⟨[7168,4480,2816,2096,1540],[0x98bc756423a10,0xc879ba6543210,0xc879ba3546210,0x98bc753426a10],8192,0,999,238,0x2059de8b92d8fd71e36b7194749556e3bf4bb1c8df42d96f6ddb4c947f61bc8782388b81c4180c6006f2712109d282162aa424c01158252a75a724d50cc17514c0b0051848356424381a0811b686510e443482024b1409410824946a8f153792de94a1e38640226ca3b3b583c5bd0e6e1a9a328ebb8386687997c003acfbfdf4f7f1f23be57a6cdceaa2626abaf19b560e332e25fa2c140814321008448381805504a502220c081c9213c328e202650051204203a658a607bb9aed61694883612947528b1a01b0a0905004604b56b942451aab2e285c7f211346822080a08c09863162344c018161dcd80442c0c2541340445821abd030044c40206621a6a280d40406022b00026c1a4263c8a9b0ec6217215021138e4c48326759005150816687214141600480e4705448a48e136046812350a1e4023778da78e39f49807cc042541633c99ffc3a6c6278226d3e0b99c4510e310ca609f0c1d988b42a889f4540e2c6966cd04694bcd02ad00a20820e84f76dee1b6faa33096a93e3ea88bad2a72343c9cc4d5034482c8571482e94cc4d907291d012123140021035f5e4664020d1dcb6bbf4d4207ff710c3c8bc93e0e4c923e83e359890ee184b506aae90e412342e55cb690e3ccba542e4200a83ff38f1e9f54edc5fd0abc8b3dbe2d4a63833ed4b843ee216811a710dde1870e63e1f48aaa06bd6efc838b920801018084041208410212081008240c0604140008000100002048000012cf12c1048f0624468083218083180cc0064da85418857b956c3245a24f9b07a9c1662cb64409825c8048a144b63a9614320665d0897a58e331863938dc1e8e1832f134ce827330baa486240008c06ed88ec08060f7c906b540000c000208105008c220000020823000160104100023001a83410102040465469d6511303ecc8114c4160cc5183580f2ab1ef972c515904b7191af7e481692443cc8c962c1ef3a9560d4016e1fa60ea5b1866e010168428f13d9db8589a1f5898ee71b2413499915334a4ed3d524190c68f1819b7bd0622c240004cf54c15580aa2a0269030a40a42211a1480800280087a218d0340e2b4048828c7089405452421211009d680318004b13461da5a0510097ea4c1876b0e94401a008080112472b18403512a852a575172c82b12d5a464056f68f54184df99bc06e23e3417ee3ea680889bca89cb1c2ca020ac41⟩,
    ⟨[7168,4480,2816,2096,1216],[0xc879ba6543210,0xc786ab9543210,0xc879ba3546210,0xcab3789546210,0xc783ab9546210],8192,0,999,195,0x273a02a742020034609706f53c46e3a10af1b3880e34d010a600b4a5902868c170542b21593435a30eb8a0c9a422c295282ce002402222c78021528a840861019020a04409228404593b329f2827ad5b8b5b46001266e8f8579a91e19c3ff7ce984f4c7f341a40e65536d6775e8513561b0691ff8c3e6c36b632a8411004088491830623524211042250aa121484008501d60224cdbf14ab45021708940338982911a8b0340468874a801108c296a8c46010500122003128214001162704a17c008820a33824c9500b0082043880a80a01b3040489d6082e201cc02110ea62057603c3be58a582063cc815206a851c80314421e42fdb80d9cc70347d086f67727975245f305720fdb853b29a37743fd2b7bb1124e1361806c1ec8304583545fedc29354cd55c894d6522d3694604811d74042611741c948024aa41404776201266399490e14e4b1d61ef10ad7a376cae17448752fca5e38a0cbf4cfb27f2ca843825716c0821d0f7685d4e52805be86208812844213cb588ce2cde2fa8b27946c04e437296090d9f2c50caaa812527925945075eb618eabdead782410c0e02005148c050822008000082508214486120000000008000021ac504a140c52b60f59b0b15a0a914a3995c73ec8fc02fca76e8ba085000462c082a9cf62112240c420c31a00f5dcbb73637030b8557282d89835c1ac38e54c1ca0d367f646a1e86b0004c031a25424800292700408a8840880000001402122115019214148352b2d6e2821c85e62430ca4e55181514919118745c45e18420e4d9e913422e5d40588813351c298df6145885f34cae8922679179786d1d17b7437e53f8b04898e24b2152c004003123149102f40c6c860700d0b2152000cc0008229d20d16731598c080c014622063815a560811b96623ecc22204b8808408913753347e905800c69a404234932b315e47e741b140ef268c094c2f3000e831a60519d45473aea812a4a01058⟩] (by decide +kernel)

def b40D : Nat := 0x15143ca0a593502b17bd92d1395c9c105a5e05d817895e23ad2d80ca0f12f750950804e430022883ab8a42a4504b4c09412da002f5620f03330c401c36181cb140bd0c00eee3ba0002d4a1030000ca462925128440083240495ff12461e34d2d034a72e781e585ec2b272ea4ccf1ac322539665839d5f016dabcc541299d4f923faa4f6ae8ddcc67c7ddd17b38b72ef91c4e749f3d1b74ecd33c250f000200950010ca2001044080800006c0042444b10548088008100011092008aaba290549921a817e0588b282a17c11c408c486541a5a141bf228910b2c40ba566e1ab3630033cb828a87852e2c427a06c40002a4f5d369f0d0d22d03190010a38cd44250c193b6c027422000852c506ccc43fa2b4510018260c234692dc18c208198519c302494e00c290f2448d148985600ca5901e51a0f9261ca2fe4625f21955601f92510c259929883d50411d8a761967857d28ecd680471aaa4c5c8b909d10ac29e904c448009410b30446202830e820ad73389117857892c6c060b0f15561ead9d29cfcbca9dd4684fdcc9941f57f63068d1c742c4b9094a7c81bd883dc0306a8bc859d7be81e2e4418a75c40c14aed991b310ffad2aaf3ab52e53ff3d01c8e7edb8c9f219645eaab9a9f9016ad688d71f6f38035a5748fedf8c1f9e991c60359873f55f21ef5478840ac83783c2a66b37da520ba9aa0737723321174d6797fd63017a42e1acea88e7ef072cd5808cc2910a00010104000240ca88020004804044800008000080000c0002048000400000a2cb0e05b6e290822b786538274c112199926838864c489bbcd026dd17daa38283aa82e3b86280510661fc0743c618a34462b45470c02140401d5a461574d336951143ee05e22c69899002f0e14d1044433608690c3c2b9a4c34e6b3878180300020a0a91f409494400000d03041000480102000e00500084900210c100fa746a381a070198590c0664a8045545d10b9600caa86d90ed103428061f78b2126655004280f00d8ce49d20160e6a392922a70da8438300c6896370cab1ae938ed3789b5315baa720c8919c54acdaad4b51a99fc8077552b4e39611f610c799402b09004000400048020708aa40e020418a0c812080a000080803021604304702430040cd0a048244746280810a04871a88ba0788034ee193c25c12d3af9842bd083dd24a40251e8212ec5192580251a58ce63fe272ea4368152a532074c82d21447bd3e629f519086282003130cf9c0a9069ceaacce07e9e4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_0 : Between 10 [7168,4480,2816,2096,1184] 8192 530 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,1184],[0xc879ba6543210,0xc879ba3546210],8192,530,23,249,b40D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40_1 : Between 10 [7168,4480,2816,2096,1184] 530 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,1184],[0xc879ba6543210,0xc879ba3546210],530,0,52,249,b40D⟩ rfl (by decide +kernel)

def k40 : List (List Nat) := [[7168,4480,2816,2096,1184]]

def b40 : ∀ P ∈ k40, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b40_0.join b40_1) (by decide)

def k41 : List (List Nat) := [[7168,4480,2816,2096,1156]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ k41, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2096,1156],[0xc879ba6423510,0xc879ba3546210,0xc879ba6243510,0xc879ba6213540,0xc879ba6213504],8192,0,999,200,0x93680d2d341828be08bde1d6303cf92db0f49136894bbf316e1101a8088080951d0b8550a31091953b131af4ac9d1a0940d0e0aa44701c0d4a8264728158aa082ac0e8450b500021b62029aaf0101231c748fd27cc53f71ea0ddf15d60cbd549264a90284d89bf4580cbdfb1962555b7cb95c8ee43da7c73b7721b12fa11020400548840813000222d1040680630012000410146029102cc4be9a3368e1a8acad1006d059629831e866122bab0b12e8459c2f52b30b52ac516dcd224b412a04e9807da84b8b97124921830160048105410bb02307e580a7010021201dc028101e648848cc11ca1ec8b8e44d98c0120e48aeba1652022d12ea80932f5e9a7a99ef8f1f410610d47a04d224744185766371cda66b6426840cf3f416f981250d18504a608206140526ba0780505292bddedecd0d01110f91a365fd055555224322496128d42a4d430121230e810620442ccecca3bf2cba64fa638f08a37fae9f02aa05679f902288ac567324b29c6078c04c1ee42cc72ea2aa6e0c4cd8d4b28c812862108508fcb3390c086f6794278b032880028f1bb0d1451f87a08747b2bde67c549a4d7120ff0a7a900404800028000020169920e200c95c4001808010000c00000429a9466d034393cf81020a097e000280140611a42c9161b28a3b836e0815e3f15621249e00ae00808150524046b411c451e5b1803f6d067eb154c106c6185836a180164d592dc570dc723000d18000e0528200f4401012020040040108e080000000828155064bdb112c5d84098862e5897703fa76a6164ec3152f0c6912000a900d053c6f0218c6a02c621f0b16430e3d93861278647e4281ff39b77e46b79f69b35c37ff6acd69230122709e3e2002d430f72b601410840002004941e010206500084900180e03a8284600c09ac8e7624b5d8292821e2ed210c4c6a65a67b09bd824fc554e5670ce4306c09222232a26423820264a7c4d4b3ba292c7aad1ac0c3140c06855a964c01dc04e8c9e900000704⟩] (by decide +kernel)

def b42D : Nat := 0x87c00ce22420493e3bc4575dfb18e8c22504d3055ecf475d3325254a9cd14f826ad48558484023a980000436843041b2010e7c1585048620391002c266b545042548480b8404b122a2b2255b860318257067e70c0912d78a4adc150be0ec8a1191d69085a68afd2c846a86be2293331bbdc703ad7c52ceb6d11ebd389feb207defb8b5cec175afaf70336e336387b2d3ead6b82a38687da91e839818ab4e571fc31316ac633099d2780020c204a08a62284021808413108000848ac289203428151801c90188440780043e80e8890233a82a95f492a9144620803ac20003128e1c0a142a31b090809583042015e1cd3601d12000ce639f1c4210c4499ad4444da0d0911a307d002885200e192488938a26840a342213a6e004093b04296a20921410250810270a3621290d190084139a020241178600ae22083955962310108aa36e4040419836c0aa0096851232784358e524b7e9b6e1fae1d43e8502b3549a5217baeb3e4df9263b2360881e2b74516748b060774b04c20629f683a9178ac4518801ab48241e20426815a0e531193b6eeaa286c9a4e056b5c00cd84a13d502b959d39ab0d1283a8bd940a682bb846310e6948a8d92c41a58189e0de91726345c351d437025e06dac7b338ebd22a046fe5411864a7846b26ee91bb41c8df77962f6720094d65d0bbf44798722af95570ad934d5a84a775c7cf28ac9861593e414b35d97dddede09e0966eab8bc622971f4253cebf8473a922d2433e351fbaf61e58e44342970d377328fc39767b51b925c725f698e20a8322ac71b030084060000840000090041200000404000000482811a001040020000004d000001218a8982fcc149f8642040e21ea28c5c99fbd4c2484204d7559d4c7e6d0594539e011e0278504112c60ecd302811190800e567e2b4955d297eca46d531c84ec02d112498ba37033866b4df0204336196c56a31255024b63214cb740f039bac04f6209dd7e000122002e7020040518008844112400000460c14008080202010c102000a020a400a2b46ec0001496910137eba5032015832a4cc0543e18850f26959a1657e8caa2df0d96957d2000c0e808b0e944a228222fb48c250eac1440ac4827982a068b9625d4060f146ab1a8ab0e2c8083141bfb9517051c837c8fad0a374884caf9599b94d817a9550242880000e12c85440980090100c9928940820025341068563134004081640028d5a841a2d108c291911e92d420f4492140142a4792801a6c1900540ac4fa8087b091fab6176bdd54223811e2325609c04467e81a1585490f5bc8130521412fb9de0439c4d962e21f7901a04750888f2059837c82630fbb92a693f802515c5560a4ed2d9208

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42_0 : Between 10 [7168,4480,2816,2096,1120] 8192 289 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,1120],[0xc879ba3546210,0xc879ba6453210],8192,289,27,269,b42D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42_1 : Between 10 [7168,4480,2816,2096,1120] 289 0 :=
  part_spec 1 10 ⟨[7168,4480,2816,2096,1120],[0xc879ba3546210,0xc879ba6453210],289,0,46,269,b42D⟩ rfl (by decide +kernel)

def k42 : List (List Nat) := [[7168,4480,2816,2096,1120]]

def b42 : ∀ P ∈ k42, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b42_0.join b42_1) (by decide)

def k43 : List (List Nat) := [[7168,4480,2816,2096,1092]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : ∀ P ∈ k43, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2096,1092],[0xc879ba3546210,0xc879ba6543210,0xcba9873546210],8192,0,999,237,0x12d803b33a515c2591b424616836483b49bf26c352860c25ae40b8956366c589434b1511045907083104b9cc2cfe2839248de1a89181b4b8dd8827a092004124440551054338314a0006000a0c26c000729b20c0520000104022627c0dc1b51aca008afd22398139734a10292e773c5484a6d632c25862139c1e5137264cc6539fb2e03cf5384d115f140b4e41f892b9d5239c58d0b40010800306c10186800000088045c40114c2958b6163084108002ac0b8509429cb25c1d4010a3a4a26983450d4204049112000030801ac240999c2feb3d7a63606360e11f146154bee0c37b0cf028923a02d0230bee102040448510247405042ac32d0de2ac8076840f007f081722603dc2b105c9507cda00200c58519c88c4859042899400d101cc07ab46803811c003c1a1427abe504ab03d6d9abb2daf3b254b7a0dc61dfb25b098f501b93fcf01bc72d602411b3e3214e35b02570c51b216a1133b8721839ba4145201a7112a20ca0d77c3c70bcee736f00f519a0e6a28d219e203ca7d1d4c3280c71a2961991a08e0d0f883a5667b29eb934812304a1a4ca5211354425c0a24b3368ce9812e640030e272e4c0f3117c2979704f79513e93f26c4ae83a633e0e1a94843b712648109eb736708b07298e4718fd67c642a40f6ec04941ea8a0436fdfe25ded00e8833a1670ca03083b39ee867aaa5749828bcfda000004016042000040220001003840018000100401402000840140800000ab100374940c712832267af0b224a04069f6415ab52a6b280a91e13efe93d5a883028862b8a6237dbc983026148d3968c0430e63924c04af0744eaec31d11c0443e36e21107db4fb825c849050c850dd68185e337422bf37f50003000310821022200c0108008418104800081648d01221604002404004922019c5180d74ac961c91a60bd20b78b6018c4539230074701561580638c00cb9008d609557ecd2a0c51608e16010c0986dc20a30a3650544a21db304a7ad0c87e60fc1a9d492a9e17c9ab8013ae693bb27c4289e9d91320a8035140c200000154c45100260813003280824000000001000080048660932151280c3132b501d124d002304430213285c8b23e19e452385089826f975e296866a401242eeb041c31a0f222b1b654c3cf82264bb9dedc2b6600f54feeabb1fd7fda03fd34395d91642228e27f669d159552cf56a850⟩] (by decide +kernel)

def k44 : List (List Nat) := [[7168,4480,2816,2096,1060],[7168,4480,2816,2096,1030],[7168,4480,2816,2096,672],[7168,4480,2816,2096,644],[7168,4480,2816,2096,548],[7168,4480,2816,2096,518],[7168,4480,2816,2096,292],[7168,4480,2816,2096,262],[7168,4480,2816,2096,224],[7168,4480,2816,2096,196],[7168,4480,2816,2096,164],[7168,4480,2816,2096,134],[7168,4480,2816,2096,100],[7168,4480,2816,2096,70]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44 : ∀ P ∈ k44, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2096,1060],[0xc879ba6543210,0xc879ba3546210,0xcba9873456210],8192,0,999,180,0x36213d4547ff3d080d6f553538a7daf3ed8a11f234aec21284111331d216012001ecac2240184ca150e9c460958ed60aac84824200e5ee40043543907b2068c02201320438afc09e31542211307750ba50a1360950cc355d0e33324abf25ab2095608977e0f2da6e0274ae98c023b50f610122005a204110880280204240199010080082000010c7014a2859d128b647d2159ad86404d0d25627dcdf7060408dbaa552204867b0698e98086222c616aa050699a9534d0e4c490987884a08144c4825581a1af200c8625410822901202c0087520a54a93a6800205e5012d2211888a76468ff0f2f8e0d6ef07a1931981d3a89e27e55bebd7144a804ff0c0a88062ac45699204a4dd98c8082b59ea8f1106c085b25394b0a03424b74140bc22612d2c534a53680b65b22df4049149c517008e02650988eff5fa4b575399f1378325f709baa3efab9af2e36af3929681170e6a40aa2d4095d252a463d822bd87414a34d3502c3223bd6735c7ab341e502f8bd2d5d160d9789c625a641cadc58b0441820a088c880600001414000d0040021040208800063225d1426603051e26feb4886c2dfbe14a72399337e6aa2a6805826232d883cac8a08230ebb0a82a9e5005039cb2a5460800240499f3828a39150e73a3dce8a9f74342080429104214a01487020d1c040200251924000040100f62a966c9c8a05a10060326142c4c0002490b61c236d5c378c62094c150ea2819a2a060f0b980468219c01229bcf4379a4991b2e717a51c4d12c2e19ee23cf9a64af0740140240000432c1126818000e8424882071c204a06a45fcbdcb3a108852c28102554d042da14400c3c1a05902a567963b0657cbad655f89620e99d7d9a50e25f9d8b5caf2834b0c1d24c705997854d01664135d20a7f74550a82⟩,
    ⟨[7168,4480,2816,2096,1030],[0xc879ba6543210,0xc879ba3546210],8192,0,999,153,0x12999929ff6f3b7eb3a9b8a7bb7f3d001076b1cc0584ae4902c44820c805a08aa090124529c099b011200314054b01136022128d1716c0690e003788199a9528df4e93f6cf20c631d5d5d77e864263c910184fce85dacfddbf3d9add1cc3889d0004d0c010008002140a0609082008010a448041781319328a14c62500fcd8316ee020485cbca04e0248d0ca00e932042069204561eb8d080880120e0116d460664b92442114401081bec58432b260fc04050704d2240c4a0509c716009c31c74b430169f66bb96e72886ec75a7009e2b8365d6360a2f939e228116222ae05e67c0f42330804c10bdb1c520502a4eaa6483d9bc9dd167b6a5810164050617f02642a9911d424787437a353db14731d6876f240234cf918b0aa417f6127030ee4a203b74e6fe29b3cd56128131385744a1039989912bd42b632cefc74ed08fe0c2b02d726ab2a200a10000400008100002051a2020008081000a292d250843a52a52d74c3c50480ddb309c4e4605d5a9b3cb46641b8b6a7a08038181cac6be8382a807d7441162056b6924183358e86c6e55a28000142a00001001200010022100452e00111a110d51680f3453606641d590e33e1428a381000d1f6a747be3eaf8a2d271f81000e430553b21d6732b069b93ce6853a1185aebe7c59d83dbe7030e04008109440093184a1004c8192a501210a8501409937844da0201d004d8084002421241aba9d037014ceb141f88a916f6fe6fb2ad29f49fbe32efc512d66a3dbce26dae0254d89ca5a1b⟩,
    ⟨[7168,4480,2816,2096,672],[0x9a5cb86743210,0x972c8b6a53410,0x9a5cb83746210,0x974c8b3a56210,0xc879ba6253410,0xc879ba6253140,0x972c8b6a53140,0xc879ba6213540,0x971c8b6a23540,0xc879ba6253104,0x972c8b6a53104,0xc879ba6213504,0x971c8b6a23504,0xc879ba6213054,0x971c8b6a23054],8192,0,999,13,0x196e412d34a07d7dc0b0007482e3402528a744d5f916146931bd5456008198561ee4e002136994619388018ab850c0a⟩,
    ⟨[7168,4480,2816,2096,644],[0x9a5cb86423710,0xc879ba3426150,0x974c8b6523a10,0x974c8b3526a10,0xc879ba6153240,0xc879ba6513204,0xc879ba6153204,0xc879ba6103254],8192,0,999,36,0xf1ee09e24283a49a4ad080a0484001803c7ae6951a3850103001008cbc7028610d8f96b9488d0b0200400a44936c4873ba441b03ad201a3ee18c669051c042889b8cdad33b0fa6bde88adf26202004000910771da4015320c3c41c11a3d6604040c201db88520f65142510ae8e94539d982c8300d82d10c570571dcba2058f22c208c⟩,
    ⟨[7168,4480,2816,2096,548],[0xc879ba6453210,0xc879ba3456210,0x674c829b53a10],8192,0,999,116,0x91e75f5f9d6d47b6ee2dd1b7d698d5940a282000a2190144202605827802060c7cb3d59c608000949aa74036e73b349a2fb46524d0186207de56c7cb0ea3502819b2588e5bb9e2d2d004d10a0808d2d09d010310a0252dfd10ed07366292520d2a0480fca525810810f7c0052d40c0384b4d801032d890630809480dbc60b0ec8843044220218507497220189000006a82719736da4e7bd24684fe447720c203b30749b513306028a0321392412cc789e260bb16a94d7c65b6d40a0d08c791949ea0545fdf4a69c0dcc278d885ff3477d8bcd901f50ec9653620b00c61e16c03e20f0e4277195f6b8e7ba6004e753fb211a66c336d65c00020071000018002840000480005b545d8081b2421848437a008108e84ec08b009c61864e840c0dba22f42a2f1110681b5a34c849396331fed008021000990910890282000001000875c82b040464b40710da5299abffb4248dd942d6a67404614b77f23ed8d1c81e4f1d130bd53b1895729899a00004200246004a241101400440014a1a100e8b89fb582e89e1461aa2b3c8ae34a0d2f2fc6fd00a0fcf4150eefca4240a119a44360978c21a79⟩,
    ⟨[7168,4480,2816,2096,518],[0xc879ba6423510,0xc879ba3426150,0xc879ba6143520,0xc879ba6143250,0xc879ba6103524,0xc879ba6103254],8192,0,999,75,0x3aa0cbbd432220a4a5d941964531d01b210400500435490040930f735ad12cff8f83de7a50d9fd6f812bca4198258da0a0602010422847940960a39170f210770d59292275721e9400e0a4a7be13a80ad08880b029001d88480162ea69a874da81096bbf5862190c0080523af0105018f69a8ea1bd221db8d759e69987411220a038888dbb867c04518b9259083d85d7642cf0760f134a889e7e450c2dc393d40104818004000b814051d345467838420ec1838285f9d7c89851008d3e088c1d0cbf2a330808a5080128b006200224c056e35ae03929c93389681dca0403c561811e1728dcb1d0831e1c140e040ac93c40289505143146a2005598294e7c13e44a14c87acd2a2059ec1e98402fec7c4d⟩,
    ⟨[7168,4480,2816,2096,292],[0xc879ba6523410],8192,0,999,4,0x4e1b2611506866f7ca44103c7c10f⟩,
    ⟨[7168,4480,2816,2096,262],[0xc879ba6213540],8192,0,999,5,0x1c6098d008f324d95839ac1221806463a2246⟩,
    ⟨[7168,4480,2816,2096,224],[],8192,0,999,38,0x1f0e743cb5280448c90100a60449a13d3ea5e01e6b24d3c04800028846493805cc2a28a21061a280a10059500d0b2e19dde4f1883b09074e41914852befdf7930a1c8ade370c4f0dece88a1a3d932c24e81020000020304728873858927979e04013b15000850c240349e2c364ad4685092a401c6da2164951e3c88282b830c0918504ab1abdc3ef0f81⟩,
    ⟨[7168,4480,2816,2096,196],[0xcba9873546210],8192,0,999,25,0x108815968441b030da3a82fc8ae8a8991903a063022930b612288080032c3f340740105430350e2924aab2aed9ff7496569b47261384000434f1ad48df1661156b43040040119781264703d47a001284356488650a0aaf8855280⟩,
    ⟨[7168,4480,2816,2096,164],[0xcba9873456210],8192,0,999,15,0x7fb26cb3020d0fe05e80840894d12019718401e5500098b53e4d5cebd293fec40205da8410804d2411a25a6f0b12608404d0e3216b73⟩,
    ⟨[7168,4480,2816,2096,134],[],8192,0,999,4,0xca4c7128077748a361c2c08fc0f52⟩,
    ⟨[7168,4480,2816,2096,100],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2096,70],[0xcba9873546210],8192,0,999,0,0x0⟩] (by decide +kernel)

def k45 : List (List Nat) := [[7168,4480,2816,2096,38],[7168,4480,2816,2096,7],[7168,4480,2816,1664,112],[7168,4480,2816,1664,52],[7168,4480,2816,1568,224],[7168,4480,2816,1568,208],[7168,4480,2816,1568,176],[7168,4480,2816,1568,148],[7168,4480,2816,1568,84],[7168,4480,2816,1568,22],[7168,4480,2816,1216,560],[7168,4480,2816,1216,56],[7168,4480,2816,1216,52],[7168,4480,2816,1184,1104],[7168,4480,2816,1184,1044],[7168,4480,2816,1184,560],[7168,4480,2816,1184,532],[7168,4480,2816,1184,112],[7168,4480,2816,1184,84],[7168,4480,2816,1184,52],[7168,4480,2816,1184,22],[7168,4480,2816,1120,1048],[7168,4480,2816,1120,1044],[7168,4480,2816,1120,560],[7168,4480,2816,1120,532],[7168,4480,2816,1120,208]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b45 : ∀ P ∈ k45, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,2096,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,2096,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1664,112],[],8192,0,999,3,0x5506a161a1fe4165568302⟩,
    ⟨[7168,4480,2816,1664,52],[0xcba9873426150],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1568,224],[],8192,0,999,61,0x199ba8c81900af730281a00751c08457a940204561f1c55c2863caeb4917710e8319fbf97ba7a1352002010080166040f7a0809889089022c850328d680c06143a21442913928c44089588072396062ece60ceeca4f0e80f4c03dc12d12e16435ba91f06924804e5a73970f92f627d0f1c39ef90c3eb2fe6c195923478750766ece800010a022881810544972300998044bd0a814900518e2a9844483a2ad82dc8240100006a9428889e76468c234c39f43710108002540ec2814161e8c85b23c00004c54c224c61cdbc99900ac90b8c54e7684e8466abd47ff474641a8⟩,
    ⟨[7168,4480,2816,1568,208],[0xcba9873546210],8192,0,999,56,0x8890f91ddc047232902d2429e13601239208940cc0273286aec98e07a9a994a9217e4720460a109000181420812f2c7cc10021804a0b89e5c00828003000022e1787df0bcd517226b5cdbd5a233e881baba17f27d374d41ec20232416684b0089455eebf95ee399c698aa0ce491f119708a127293d90a60000100a090040748a6b31e406a850cfc29536c5b912db2f4570c3ae12185102e44202a92006ec08bcb4ada5269c0229c05a19b20a3b842241700c20000c069e8161ced5830024ca2f8764a6078f2540282bf950⟩,
    ⟨[7168,4480,2816,1568,176],[0x9b8ca56723410,0xcba9873526410,0x9b8ca53726410],8192,0,999,8,0x3f204f180600633a2298b712271531b5ca00635fbe10ce899b886531e2⟩,
    ⟨[7168,4480,2816,1568,148],[0x9b8ca56743210,0x9b8ca53746210,0xcba9873526140],8192,0,999,7,0x6b03c0f7801a42020a80720fb96edc1093af7613c7c3610ee0c⟩,
    ⟨[7168,4480,2816,1568,84],[0x9b8ca53746210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1568,22],[0xcba9873516204],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1216,560],[0xc879ba6543210,0x9b2ca16873450],8192,0,999,14,0x1c1134d2240239bd9d0568c2488804e04460d9b3919185606e215acb1824c0602e11a8cdc7080918045806304300e3fe23207f⟩,
    ⟨[7168,4480,2816,1216,56],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1216,52],[0xcba9876423150,0xcba9876243150,0xcba9876213450,0xcba9876423105,0xcba9876243105,0xcba9876213405,0xcba9876213045],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1184,1104],[0xc879ba6543210],8192,0,999,156,0xf96ef95e88b059b44a49d24ae1f8e1c9231006973d144a19d5c240200489842fa05c6204d731b18408834860808ba9e680031c015a2913300ca4cfb1f9c0ccc1aa8671219e51410390b4cdc061b03f48d1f88e794c5783e4c6fcc085baf238e8c8c08128019000063023280d1802002c009e800700904140647d6a98c80d0e08169c610224069108f04642ae2c273009d8d1c20431810147015740e502ae0501120384a0baa434a06d41022110865282d41fa9405583a4d4401421b020aa89ac458011ee353d89ec772a315933b4e963982df13f94e4f23d7708e943e489a31236d7332f099a848674051629095438d0e5c4af5d9207874403e5d31a0a18db2e9e12e499b77cc3af5f8c13a32481270ea0741ef017d91883856e98d3efd7d2f032a62631b7294830e8c01e9c84b8e5d72ba7dd056069195b76d4891cc20188d28d15d429b0bdcbeb009c2e7000600280802800200800001010000000040000aa110c92727c58c81004c8566e90cc09568570af5a104d440a1286c9d44d430c8544ea14caee985da997d5a4a82060d01418a850a56a628e0128708138100a3080010200484a604a98028080200121c018b100e31546406930119b4219c15278086800c4c4754259bcf17e33909c04637809649bcecab51420d65db548f6d8d13a321a2abd982e8ba04c8425902c45c125299a900110040002404000a123810409202188810654a602e4980c01a272ac9184331b0a08c10e3ab3aa42a59887dc55820f4d0305c8526c334ea5460244329e80f5f9022b9⟩,
    ⟨[7168,4480,2816,1184,1044],[0xc879ba6543210,0xc879ba3546210,0xcba9873526140],8192,0,999,64,0x3fcffe5fb61906679d90e2620319211f6068011144a60400bdeab51e9045ebe23ec2c8c00e6ed53802020a0000104121955020b53147949c8dd4f13dc3e7a64e80825e02301129055f1801d8c3ec9268f791fcf33f5665881b018c1988c203774e1c983bb7442420140252a640982149eec8238fa430be54030eb5c60525fcab525ea580116e903b0880800100004040977e047cfc4d0e98852175783e9411b7b607485c45f72890410008b04000024424c77048aa533d30209e52468d929802caf7e228b9307741260220028668468751780bec499188409a6a84c705f1b991a8119f84ba0f0a2e⟩,
    ⟨[7168,4480,2816,1184,560],[0xc879ba6543210,0x9b2ca16873450],8192,0,999,14,0x1920945122a81f947400674e09690c79c208ef03885a3a83185942c57cb1031a430f0e7e380c1d0a852617bb00022f7ed401b3⟩,
    ⟨[7168,4480,2816,1184,532],[0xc879ba6543210,0x9b2ca16083745],8192,0,999,14,0x3478080946d045c2fd000381af9bdc160d27e47b3e018a704329301eb43f04022ac5879c0e183480084027adbb40007c5892b6⟩,
    ⟨[7168,4480,2816,1184,112],[],8192,0,999,4,0xd50fab0061087706e14008206304c⟩,
    ⟨[7168,4480,2816,1184,84],[0xcba9873546210],8192,0,999,2,0x20348f8a9163701⟩,
    ⟨[7168,4480,2816,1184,52],[0xcba9873526140],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1184,22],[0xcba9873516204],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1120,1048],[0xc879ba6543210,0x65b347ca89210,0x65b34798ac210,0x65b342ca89710,0x65b34298ac710,0x65b342ca89170,0x65b34298ac170,0x65b342ca89107,0x65b34298ac107],8192,0,999,111,0x42eb9dc8ab229ce8e48244c32c9b610000240a04201a005c0c27348538c92e9428c338896a00050012b0afdd5c95b52abff2522c327ec17fc967fa9293a6b037a670be0de1700c4f00004b20960000090ca4000a262122a069a001e1144c2497a45ac8c33b58514ca29bb8c1c52b0460a8884e1807700303662311621834a4e6010fb102b0613318d901074c76b129a74097efd4d319539408442a382594792fcfa205a19391bef66acb9e81dbbc63b94b46146b9ac23309c02c40c669bae861f1300329144e8ae343e315168ab90561ffed627aa80cad6f4441d57ea255bdce096e01f5c9c04bb4db8a5d950040210020c4010000088050001171781d6ca622a1fe6e60a346938580882854188499d4c9d8d22e690dfd6624b659d832e2a988e57aaf50494010050d0284208143008522c30c1c9f60601ac1aed008b4a51a3888770d690860a618002068ca2014515aadb4832c7bcf9797daf3a30d810182001432046e00020000a12488d4f94f848005024042403880014081080a411ac6d2808e354c39710178a5ea09874207552d7d181⟩,
    ⟨[7168,4480,2816,1120,1044],[0xc879ba6543210,0xcba9876523140,0xcba9876523104],8192,0,999,124,0x3a4c7fba70ebf0011001011c04f724223f00372261538167b310301c056f414004100190a040e1004694202d80092dd56d34a6abf36876a3b64912f5bb516adcbf274441e66a15c3a4693d7706f20210880a2a010400098c8041080180418c841c1d0c4c07332613d3e141a4cd598c36e0955229737413420c03bc10825464219046020128200428c444200250881964491bcb4950d49c6391205ba44d683472734fb9cf27ec4a0dab67a9889171165e9bcc2122356259db2975c049b22e3ab3759d087cd55e9a374ec707448194d024b418353a928600c00a280f939c9a7f5b5da7938e3a0a89cae38c3aa943fa9fc85129a7445303439b992cbaae57c9cd6b1c9d3061eaad9b4060200000010012006410090008000049e51b3f2786f68aa192f16355682bb30cc052998aab01c50347f439809b207105b7cd93424e0e60b0c50b410761e0c420200280006108120cc24a0000009091d097514c10813a53001a4c28a0e332cb1fe9389180a504c20db5f91099197bfc8dcb2a700228303655968074344896804006816400000108c0a90904017484c243044833018f857065644939405d3aa72308ce795f4c983708924b08e49285db99433380e4221065449c8⟩,
    ⟨[7168,4480,2816,1120,560],[0xc879ba6453210,0x9b2ca16873450],8192,0,999,86,0x1988a441313f00492717846098c0da08e688005b208c2d949817dc0410e4111021162e5072e69221b4b69ef40b1cd19b136b4d0dab150900596424080058372c23d1da026b40550611020488097861148747ba708d0412a9be7c642f4000c0c0008511060a614260f45c74e0db5d172d0493da8a7c4bc3e443a3c4750d81ce8f640f7a5678e778fc884d4a6c42936743f811222c1498a53c9efc2962719c38875e2ddcabf6f97b269a1ba377d4066d4966741337b93ef4401002284204401100080448ad1300c48675285e94b122508d32c4228c05f04e2ec8d5054f0a29780714110000028a000000980004900a9721174d2e0812f82d202ef2525eb80ba2185e9485431a19dc818cae2898c20400e000ab40180784183101200c21506c00c169871066811aca467219e640cf04e4188bc780da0066ccb⟩,
    ⟨[7168,4480,2816,1120,532],[0xc879ba6453210,0xc879ba3456210,0xc879ba6423510,0xc879ba3426510,0x9b2ca16083745],8192,0,999,59,0x544edcf1fb1db78c3556008905148421041f440555620400b4595f6657afc23bb89a36f35100042008d1092700c5081881d6581acb424844b853438c1104092992406a1599189208928247b2922ecb83f064685832614d43b19fd0515a9767c7ca197a24b6097706853e75e586ce30b7952f56882e25de5251f6c61368c0200201000004403bbd8c15d2cc636c2b618210b90cb0054c5e5041c9c000000040a100d0827019970a1480e3848a7868022c88be2a8ea01a1d9e0100021e200980ab1fe5a4200886602293e24d1dd135a6f69dd2892ca901⟩,
    ⟨[7168,4480,2816,1120,208],[0xc879ba6253410,0x64735bc8a9210],8192,0,999,0,0x0⟩] (by decide +kernel)

def k46 : List (List Nat) := [[7168,4480,2816,1120,176],[7168,4480,2816,1120,168],[7168,4480,2816,1120,152],[7168,4480,2816,1120,148],[7168,4480,2816,1120,84],[7168,4480,2816,1120,56],[7168,4480,2816,1120,52],[7168,4480,2816,1120,28],[7168,4480,2816,1120,22],[7168,4480,2816,1072,1030],[7168,4480,2816,1072,548],[7168,4480,2816,1072,518],[7168,4480,2816,1072,164],[7168,4480,2816,1072,134],[7168,4480,2816,1072,100],[7168,4480,2816,1072,70],[7168,4480,2816,1072,38],[7168,4480,2816,1072,7],[7168,4480,2816,560,100],[7168,4480,2816,560,70],[7168,4480,2816,560,38],[7168,4480,2816,560,7],[7168,4480,2816,112,70],[7168,4480,2816,112,44],[7168,4480,2816,112,38],[7168,4480,2816,112,14],[7168,4480,2816,112,7],[7168,4480,2816,52,35]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46 : ∀ P ∈ k46, Done 10 P :=
  batch_spec 1 5 10 rfl [⟨[7168,4480,2816,1120,176],[0xc879ba3246510,0xc879ba3246150,0xc879ba3246105],8192,0,999,15,0x5a8188422d5a99e66d7108186f89de360a8182d68815e1c06700623c6af119f1000196f0bea0c480001b12d0cd27a595344495110ed79⟩,
    ⟨[7168,4480,2816,1120,168],[0xc879ba3526410],8192,0,999,5,0x6a25f28294344941aad062235383d8d12206⟩,
    ⟨[7168,4480,2816,1120,152],[0xc879ba3156240],8192,0,999,6,0x27d0997b0048e60696a301c65e005d0a99867d0d0a08⟩,
    ⟨[7168,4480,2816,1120,148],[0xc879ba3126450,0xc879ba3126405],8192,0,999,10,0x2f4011ba889ce051aa48c48e94070365017abdee9b9203120fc784165000b2eda013a2154⟩,
    ⟨[7168,4480,2816,1120,84],[0x92b610ca83745],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1120,56],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1120,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1120,28],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1120,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1072,1030],[0xc879ba6543210,0xc879ba3546210],8192,0,999,59,0x4e4a69a4629222a90c5b0062ea800a1010045120a3a2ad8c7d8907add8774de07807fe463b00052c042003f4c5991a6761dc014158210ee15dd00458e0030120000404a22c0211cc2e6e0783b5d7e22be24222030c63a1b41e6d6b0f7707d95082365409383cdc3e5a2570b5939248ca0a5818890f0ad1659c9d249196b0308080000100898026c519ce4f2ad109c4b3d448a148a2392a5d4d1602c4468100051c86820001d05c44252084648112220c001817e9345bdfa160100a001124c222001087408b03938397b81bf3927e97f57aeb85a93442⟩,
    ⟨[7168,4480,2816,1072,548],[0xc879ba6543210,0xc879ba3546210,0x9b2ca16843750],8192,0,999,32,0xb07c2e1998140083000bd73831c22fea8682812908040006c5ba9a1006f9840104a22109900cc4648d4625ee0ce1cd2417616e12599cb2e0f2950a56e6cc0afcd7efbaa30c00000531d21122817d5fd053b571f25309024080142d8da0e450a2d3f74bce8909a00652d41ee9e63bd96a39843489⟩,
    ⟨[7168,4480,2816,1072,518],[0xc879ba6423510,0xc879ba3426150,0xc879ba6243510,0xc879ba6243150,0xc879ba6103524,0xc879ba6103254],8192,0,999,12,0x6dd040e83e4c1c6094b41b4a028c97927ecb625174ca44e2c3f80014558d444184e29e0090c120681d868d4⟩,
    ⟨[7168,4480,2816,1072,164],[0xc879ba6513420],8192,0,999,3,0x21fba9627053106c0742b8⟩,
    ⟨[7168,4480,2816,1072,134],[],8192,0,999,5,0x1720cfc82c801ae8c442710692826d10070eb⟩,
    ⟨[7168,4480,2816,1072,100],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1072,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1072,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,1072,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,560,100],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,560,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,560,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,560,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,112,70],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,112,44],[0xcba9873516420],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,112,38],[0xcba9876453210],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,112,14],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,112,7],[],8192,0,999,0,0x0⟩,
    ⟨[7168,4480,2816,52,35],[0xcba9873246150],8192,0,999,0,0x0⟩] (by decide +kernel)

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
  k16 ++ (
  k17 ++ (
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
  k28 ++ (
  k29 ++ (
  k30 ++ (
  k31 ++ (
  k32 ++ (
  k33 ++ (
  k34 ++ (
  k35 ++ (
  k36 ++ (
  k37 ++ (
  k38 ++ (
  k39 ++ (
  k40 ++ (
  k41 ++ (
  k42 ++ (
  k43 ++ (
  k44 ++ (
  k45 ++ (
  k46))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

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
  exact b46 P hP

theorem finish_up {l : List Nat} (hS : Shape 10 l) (h : ∃ P ∈ data3.map Prod.fst, P <+: l) :
    Painted (quad :: l) := by
  have e : nextKeys data3 = data4.map Prod.fst := by decide +kernel
  obtain ⟨P, hP, h⟩ := level (by decide) hS data4 data4_ok (e ▸ level (by decide) hS data3 data3_ok h)
  exact all_done P hP l hS h

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R2.H2 := by
  intro l h1 h2 h3 h4 h5 h6 h7
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up
    (StarPairSearch.shape_of 10 l h1 h2 h3 h4 h5 h6)
    ⟨_, (by decide : [7168,4480,2816] ∈ StarPairSearch.data3.map Prod.fst), StarPairSearch.prefix_of_take h7⟩)
