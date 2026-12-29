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

def data0 : List (List Nat × List Nat × List Nat) := [([],[0xc7594261038ab,0x987c546ab3210,0x9a86b7c543210,0xc7895a6b43210,0x9a867b354c210,0xc8795462a3b10,0xca89b76543210,0xca897564b3210,0xca897564231b0,0xca897b6543210,0xca89756b43210,0xca89756423b10,0xca8975642310b],[7168,3328])]

theorem data0_ok : data0.all node = true := by decide +kernel

def data1 : List (List Nat × List Nat × List Nat) := [([7168],[0xcba9426153078,0xcab6759843210,0xcba9456273810,0xcba6753489210,0xcba9756843210,0xcba6759423180,0xcba9786543210,0xcba9756483210,0xcba9756423810,0xcba9756423180,0xcba9756423108],[4480,2816,2432,896,416]),
  ([3328],[0xcab9846213057,0xcba9846253710,0xca89b56473210,0xcba9856423170,0xcba9856423107,0x9a8c7b6543210,0x9a867bc543210,0x9a867b354c210,0xcba9856473210,0xcba9856423710],[2208,176])]

theorem data1_ok : data1.all node = true := by decide +kernel

def data2 : List (List Nat × List Nat × List Nat) := [([7168,4480],[0xc879ab6213450,0xcab6879423105,0xcba6879423510,0xcba9876123045,0xcba6873429150,0xcba9876453210,0xcba9876423510],[4144,2816,2592,2336,2096,560,52]),
  ([7168,2816],[0x9b8ca46213057,0xcba9843256710,0xcba9856473210,0xcba9856423170,0xcba9853746210,0xcba9856423107,0xcba9873546210,0xcba9856423710],[2240,2208,1408,1344,1216,1184,224,176]),
  ([7168,2432],[0xcba6879213450,0xcba9786213405,0xcba6873429510,0xcba9876123045,0xcba9876453210,0xcab9876543210,0xcba9876423510,0xcba9876423150,0xcba9876423105],[2096,1312,1072,800,560,304,52]),
  ([7168,896],[0x675cba9843210,0xcba9873426150,0xcba9876423105,0xcba9876423510,0xcba9876423150],[112,52]),
  ([7168,416],[0xcba9876513024,0xcba9786523140,0xcba9756823104,0xcba6549273810,0xcba6543279810,0xcba9876523140],[276,22]),
  ([3328,2208],[0xcb89a76513024,0xcb79586a23140,0xcba9876513024,0xcba9876523410,0x98a67bc543210,0x98a67b354c210,0x98ac7b6543210,0xcba9876523140,0xcba9876523104],[2068,1168,1044,22]),
  ([3328,176],[0xc4291b6a83570,0x98765a342cb10,0x987654ca23b10],[7])]

theorem data2_ok : data2.all node = true := by decide +kernel

def data3 : List (List Nat × List Nat × List Nat) := [([7168,4480,2592],[0xcba9783526104,0xcba9876513024,0xcba9876523410,0xcba9873526140,0xcab9876543210,0xcba6879543210,0xcab6879543210,0x9b8c546a73210,0xcba9876523140],[2320,2128,2068,1312,1296,1120,1104,1072,1044,784,532,352,336,304,276,112,84,52,22]),
  ([7168,4480,2336],[0xc879ba6513024,0xcba6879523140,0xcba6873529104,0xcab9876543210,0xcba9876523410,0xcba9876523140],[2192,2068,1184,1168,1072,1044,560,532,52,22]),
  ([7168,4480,2096],[0xcba9786453102,0xcba6879543120,0xcba6873549102,0xc879ba6543210,0xcab9876543210,0xcba9876453210,0xcba9876543120,0xcba9876543102],[2054,1060,1030,548,518,292,262,38,7]),
  ([7168,4480,560],[0xc876ba3429510,0xcba9876453102,0xcba9873546102,0xcba9876543120,0xcba9876543102],[518,100,70,38,7]),
  ([7168,4480,52],[0xcba6873429150,0xcba9876453201,0xcba9876423501],[35]),
  ([7168,2816,2240],[0x6b7ca89423150,0xcba6789423105,0xcba9876423510,0xcba9876453210,0xcba9876423150,0xcba9876423105],[2096,2088,1408,1312,1288,1072,1064,56,52]),
  ([7168,2816,2208],[0x9b8ca73526104,0xcba9856713024,0xcba9876523410,0xcba9876523140,0xcba9873526104,0xcba9856473210,0xcba9876523104],[2068,1408,1344,1296,1216,1168,1104,1044,208,148,84,22]),
  ([7168,2816,1408],[0x9b8ca76213450,0xcba9873426105,0xcba9876423510,0xcba9876123045,0xcba9876453210,0xcba9876423150,0xcab6579843210],[1072,224,176,112,52]),
  ([7168,2816,1344],[0x6a8cb49213057,0xcab6859423710,0xcba9856473210,0xcba9856423170,0xcba9856423107],[176,168]),
  ([7168,2816,1216],[0xcab6789213450,0xcba9876123045,0xcba9876423510,0x9b5ca76843210,0xcba9876453210,0xcba9876423150,0xcba9876423105],[416,392,304,296,56,52]),
  ([7168,2816,1184],[0xcba9853726104,0xcba9876523140,0xcba9876523104,0xcba9876523410,0x9b8ca76543210,0xcba9873546210,0x9b8ca56473210,0xcab6459783210],[1044,400,276,208,148,84,22]),
  ([7168,2816,224],[0xcba9856723104,0xcba9876523140,0xcba9876523104,0xcba9876523410,0x95462bca73810],[152,148,28,22]),
  ([7168,2816,176],[0xcba9856743102,0xcba9856473120,0xcba9876543102,0xcba9853426710,0xcba9846523710,0xcba9853426170],[134,7]),
  ([7168,2432,2096],[0xcba9786453102,0xcba6549783120,0xcba6873549102,0xcba9546873120,0xcba9876453120,0xcab9876543210,0xcba9876543102],[2054,1312,1284,1030,800,772,518,292,262,7]),
  ([7168,2432,1312],[0xcab6859723104,0xcba6873529140,0xcba9876513024,0xcba9876523410,0xcab9856723140,0x984cb765a3210],[672,656,532,276,176,148,22]),
  ([7168,2432,1072],[0xcab9546783102,0xcba6789543210,0xcba6873549102,0xcba9786543210,0xcba9876543120,0xcba9876543102],[800,772,518,292,262,7]),
  ([7168,2432,800],[0x974cb86a53210,0xcba9873526104,0xcba9876523140,0xcba9876523104,0xcba9876523410],[208,148,84,22]),
  ([7168,2432,560],[0xcba9786453102,0xcba9873546102,0x675c849ba3210,0xcba6879423510,0xcba9876453210,0xcba9876543120],[292,262,70,38,7]),
  ([7168,2432,304],[0xcba9876453102,0xcba6873429510,0xcba6879423510,0xcba9876543102,0xcba9876543120],[262,164,134,38,7]),
  ([7168,2432,52],[0xcba6873429150,0xcba9876453201,0xcba9876423501],[35]),
  ([7168,896,112],[0x675342cba9810,0xcba9876543102],[14,7]),
  ([7168,896,52],[0xcba9873216045,0xcba9876453201,0xcba9876423501],[35]),
  ([7168,416,276],[0xcba9856723401,0xcba9846253701,0xcba6543219078,0xcba6549213078,0xcba9876543201],[259,146,131]),
  ([7168,416,22],[0x954621307cb8a,0x954621307c8ba],[]),
  ([3328,2208,2068],[0xcb49286a73501,0xcba9846253701,0xcb89a76543210,0xcba9856743210,0x98a67b354c210,0x98ac7b6543210,0x98a67bc543210,0xcba9876543201],[2051,1168,1154,1027]),
  ([3328,2208,1168],[0xc7b95a6483102,0xcb795a6843120,0xcba9876543102,0x987cab6543210,0x9876abc543210,0x9876ab354c210],[304,292,262,7]),
  ([3328,2208,1044],[0xcab9846253701,0xcba9856743210,0xcb89a76523140,0x987cab6543210,0x9876abc543210,0x9876ab354c210,0xcba9876543201],[259,146,131]),
  ([3328,2208,22],[0x987654321ca0b],[]),
  ([3328,176,7],[],[])]

theorem data3_ok : data3.all node = true := by decide +kernel

def data4 : List (List Nat × List Nat × List Nat) := [([7168,4480,2592,2320],[0xcba9873546102,0xcba9876543120,0xcba9876543102,0xcab9876543210,0xcab6879543210,0xcba6789543210,0x9b8c546a73210,0x9b8c546a23710],[2180,2116,2054,1312,1284,1184,1168,1156,1120,1104,1092,1072,1060,1044,1030,772,656,644,532,518,352,324,292,262,224,208,196,176,164,148,134,112,100,84,70,52,38,22,7]),
  ([7168,4480,2592,2128],[0xcba6789453102,0xcba9876543120,0xcba9876543102,0xcba9786543210,0xcba6879453210,0xcab9876543210,0x9b8c546a73210,0x6b5c749a83210,0xcab6873549210,0x9b8c546a23710,0x6b5c429a83710],[2060,2054,1312,1284,1072,1064,1060,1036,1030,772,518,304,296,292,268,262,56,52,44,38,14,7]),
  ([7168,4480,2592,2068],[0xcba9783526410,0xcba9876523401,0xcba9873546201,0xcab9876543210,0xcab6879543210,0x9b8c546a73210,0x9b5c726a83410,0x9b8c546a23170,0x9b5c216a83470,0xcba9876543201],[2051,1312,1296,1282,1120,1104,1090,1072,1058,1042,1027,770,515,352,336,322,304,290,274,259,112,98,82,67,50,35,19]),
  ([7168,4480,2592,1312],[0xcba9873516024,0xcba9876523140,0xcba9876523410,0xcba9876523104,0xcab6879453210,0xc789ba6453210,0xc786ba9453210],[1168,1044,656,532,276,224,208,176,148,112,84,52,22]),
  ([7168,4480,2592,1296],[0xcba9873546102,0xcba9876543120,0xcba9876543102,0xcba9786543210,0xcab6879543210,0xc786ba9543210,0xc789ab6453210,0xc786ab9453210,0xc789ba6243510,0xcab6879243510,0xc786ba9243510],[1156,1060,1030,644,532,518,292,262,224,196,176,164,148,134,112,100,84,70,52,38,22,7]),
  ([7168,4480,2592,1120],[0xcab6789523104,0xcba9876523140,0xcba9876523104,0xcba9876523410,0xcba9786543210],[784,532,304,296,280,276,56,52,28,22]),
  ([7168,4480,2592,1104],[0xcab6789453102,0xcba9876543102,0xcba9876543120,0xcba9786543210,0xcab6879453210],[784,772,532,518,304,296,292,268,262,56,52,44,38,14,7]),
  ([7168,4480,2592,1072],[0xcba9783546102,0xcba9876543102,0xcba9876543120,0xcba9873546210,0x9b5c746a83210,0x9b5c426a83710],[1030,772,518,352,336,324,292,276,262,100,84,70,38,22,7]),
  ([7168,4480,2592,1044],[0xcba9783526410,0xcba9876523401,0xcba9873546201,0xcba9876543201],[1027,784,770,530,515,352,336,322,304,290,274,259,112,98,82,67,50,35,19]),
  ([7168,4480,2592,784],[0xc879ba3456210,0x9b5c826a73410,0xc879ba6453210,0xcba9876543102],[70,7]),
  ([7168,4480,2592,532],[0x9b5c243a86710,0xcba9876523401,0xcba9786543210,0xcba9873546201],[336,322,274,259,67]),
  ([7168,4480,2592,352],[0xc876ba9523104,0xcba9876523140,0xcba9876523410],[56,52,28,22]),
  ([7168,4480,2592,336],[0xc876ba9453102,0xcba9876543120,0xcba9876543102],[56,52,44,38,14,7]),
  ([7168,4480,2592,304],[0xcba9873546102,0xcba9876543120,0xcba9876543102,0xc876ab9543210,0xc876ab9453210,0xc876ab9243510],[262,164,148,134,100,84,70,38,22,7]),
  ([7168,4480,2592,276],[0xcba9873526401,0xcba9786543210,0xcba9876543201,0xcba9876523410],[259,146,131,112,98,82,67,50,35,19]),
  ([7168,4480,2592,112],[0xcba9876543102,0xcba9876543120],[70,44,38,28,22,14,7]),
  ([7168,4480,2592,84],[0xcba9876523401,0xcba9873546210,0xcba9876543201],[67,50,35,26,19,11]),
  ([7168,4480,2592,52],[0xcba9873526140,0xcba9876523401],[35,19]),
  ([7168,4480,2592,22],[0xcba9873516204],[]),
  ([7168,4480,2336,2192],[0xcba6789453102,0xcba6873549102,0xcba9786453120,0xc879ba6453210,0xcba9876543120,0xcab9876543210,0xcba9876543102],[2054,1296,1284,1072,1060,1030,560,548,518,276,262,52,38,7]),
  ([7168,4480,2336,2068],[0xcba6879523401,0xcba6873549201,0xcba9876523401,0xcab9876543210,0xc879ba6543210,0xc879ab6543210,0xcba9876543201],[2051,1184,1168,1154,1072,1058,1042,1027,560,546,530,515,274,259,176,162,146,131,50,35,19]),
  ([7168,4480,2336,1184],[0xc879ba6513024,0xcab9786523140,0xcba6879523410,0xcba6873529104,0xcba9876523410],[560,532,52,22]),
  ([7168,4480,2336,1168],[0xcab9786453102,0xc879ba6523410,0xcba6879543120,0xcba6873549102,0xcba9876543120,0xcba9876543102],[560,548,518,52,38,7]),
  ([7168,4480,2336,1072],[0xcba6879543102,0xcba6873549120,0xc879ba6523410,0xcba9876543102,0xcba9876543120],[1030,548,532,518,164,148,134,38,22,7]),
  ([7168,4480,2336,1044],[0xcba6879523401,0xc879ba6543210,0xcba6873549201,0xcba9876523401,0xcba9876543201],[1027,560,546,530,515,146,131,50,35,19]),
  ([7168,4480,2336,560],[0xc879ba6523410,0xcba9873546102,0xcba9876543102,0xcba9876543120],[518,100,84,70,38,22,7]),
  ([7168,4480,2336,532],[0xc879ba6523410,0xcba9873546201,0xcba6879543210,0xcba9876543201],[515,82,67,50,35,19]),
  ([7168,4480,2336,52],[0xcba6873529140,0xcba9876523401],[35,19]),
  ([7168,4480,2336,22],[0xcba6873519204],[]),
  ([7168,4480,2096,2054],[0xcba9786453120,0xcba6879213450,0xc876ba3549210,0xcba6873459210,0xcab9876543210,0xcba9876213450],[1060,1057,548,545,292,289,37]),
  ([7168,4480,2096,1060],[0xcab9786523401,0xcba6879543201,0xc876ba3549210,0xcab6873529410,0xcba9876543201],[546,532,530,515,290,276,274,259,35,22,19]),
  ([7168,4480,2096,1030],[0xcba9786453120,0xcab6879213450,0xc876ba3549210,0xcba6873459210,0xcab9876213450],[548,545,292,289,37]),
  ([7168,4480,2096,548],[0xcba9786543201,0xcba9873546201,0xc876ba9543210,0x954c216b83a70],[515,290,276,274,262,259,98,84,82,70,67,35,22,19,7]),
  ([7168,4480,2096,518],[0xcba9786453210,0xcba9873546120,0xcba6879543210,0xcba9876453120,0xc879ba6413520,0xc879ba6103524],[289,69,37]),
  ([7168,4480,2096,292],[0xc876ba9413520,0xcba6873459210,0xc879ba6523401],[35,22,19]),
  ([7168,4480,2096,262],[0xc879ba6123540,0xcba6879543120,0xcba6873549210],[37]),
  ([7168,4480,2096,38],[0xcba6873459210,0xcba9876543120],[21]),
  ([7168,4480,2096,7],[],[]),
  ([7168,4480,560,518],[0x654c219ba3870,0xc876ba9543210,0x654c213ba9870],[]),
  ([7168,4480,560,100],[0xcba6879523401,0xcba9876543201],[42,35,28,26,22,19,11]),
  ([7168,4480,560,70],[0xcba9873546210,0xcba9876543120,0xcba9876453210,0xcba3879106542],[37]),
  ([7168,4480,560,38],[0xcba9873456210,0xcba9876543120],[21]),
  ([7168,4480,560,7],[],[]),
  ([7168,4480,52,35],[0xcba6873249150],[]),
  ([7168,2816,2240,2096],[0x6b7ca89543102,0xcba6789453210,0xcba9876543120,0xcba9876543102,0xcba9876453210],[1408,1312,1288,1284,1064,1060,1036,1030,44,38,14,7]),
  ([7168,2816,2240,2088],[0x3b5ca89746210,0xcba3589746210,0xcba6753829104,0xcba9876523140,0xcba9876523410,0xcba9876523104],[1408,1296,1044,22]),
  ([7168,2816,2240,1408],[0x9b8ca76213450,0x9b867ac423105,0xcba9876123045,0xcba9876423510,0xcba9876423150,0xcba9876453210],[1072,1064,56,52]),
  ([7168,2816,2240,1312],[0x9b8ca76513024,0xcba9876523140,0xcba9876523410,0xcba9876523104,0x9b765ac483210],[1168,1160,1048,1044,176,168,152,148,56,52,28,22]),
  ([7168,2816,2240,1288],[0x9b8ca76213450,0xcba9876213405,0xcba9876423510,0xcba6789543210,0xcba9876423150,0x95b6a7384c210,0x9b765ac843210,0xcba9876423105],[1072,176,52]),
  ([7168,2816,2240,1072],[0xcba9876453102,0xcba6789543120,0x6b7ca89543210,0xcba9876543102,0xcba9876543120],[1036,1030,296,292,268,262,44,38,14,7]),
  ([7168,2816,2240,1064],[0xcba9876513024,0x9b867ac453210,0xcba9876523140,0x9b8ca76423510,0x95b6783a4c210,0x6b7ca89543210,0x9b867ac423510,0xcba9876243510,0x9b8ca76243510,0x9b867ac243510,0xcba9876523104],[52,22]),
  ([7168,2816,2240,56],[0xcba9876543102,0xcba9876453120,0x9546213bac780],[38,7]),
  ([7168,2816,2240,52],[0xcba9876453201,0xcba9876423501,0xcba9876423150,0xcba9876423105,0xcba9876213045],[35]),
  ([7168,2816,2208,2068],[0x9b8ca43256710,0xcba9853746201,0xcba9846253701,0xcba9873546201,0xcba9876543201],[1408,1344,1282,1216,1168,1154,1090,1027,208,194,146,131,67]),
  ([7168,2816,2208,1408],[0x9b8ca73526104,0xcba9876513024,0xcba9876523410,0xcba9873526140,0xcba9876523140],[1120,1104,1072,1044,208,148,112,84,52,22]),
  ([7168,2816,2208,1344],[0x9b8ca56723104,0xcba9876513024,0xcba9876523410,0xcba9856723140,0x95b6a7c483210,0xcab3879546210,0xcab3859476210,0xcba9876523140],[1168,1044,152,148,28,22]),
  ([7168,2816,2208,1296],[0x9b8ca56743102,0xcba9873546102,0xcba9876543120,0xcba9856743102,0xcba9876543102],[1216,1156,1092,1030,208,196,148,134,84,70,22,7]),
  ([7168,2816,2208,1216],[0xcba9876513024,0xcba9876523410,0xcba9876523140,0x95b67ac843210,0x9b5ca76483210,0xcab6489753210,0xcab3589746210,0xcab3589476210,0xcab6289473510,0xcba9876523104],[400,392,304,296,280,276,152,148,56,52,28,22]),
  ([7168,2816,2208,1168],[0xcba9873546102,0xcba9876543120,0x9b8ca76543210,0xcba9876543102,0x9b8ca56743210,0xcab6479853210],[1092,1060,1030,388,336,324,304,292,276,262,196,134,112,100,84,70,52,38,22,7]),
  ([7168,2816,2208,1104],[0xcba9856743102,0x9b8ca76523140,0xcba9876543120,0x95b678c4a3210,0xcba9876543102,0xcab3549286710],[1030,280,276,268,262,152,148,140,134,28,22,14,7]),
  ([7168,2816,2208,1044],[0xcba9853726410,0x9b8ca76543210,0xcba9876523401,0xcba9873546201,0xcba9876543201],[1027,274,259,208,194,146,131,82,67,19]),
  ([7168,2816,2208,208],[0xcba9876543102,0xcba9876543120,0x95462bc7a3810],[140,134,56,52,44,38,28,22,14,7]),
  ([7168,2816,2208,148],[0xcba9873526410,0xcba9856743210,0xcba9876543201,0xcba9876523410],[131,82,67,50,35,19]),
  ([7168,2816,2208,84],[0xcba9853746210,0xcba9876523410,0xcba9876543201,0x954621c0b3a78],[26,19,11]),
  ([7168,2816,2208,22],[0xcba9873516204],[]),
  ([7168,2816,1408,1072],[0xcba9873456102,0xcba9876543102,0xcba9876543120,0x6a5cb79843210,0xcba9876453210,0x6a5cb79423810],[1030,292,262,224,196,164,134,100,70,38,7]),
  ([7168,2816,1408,224],[0xcba9876513024,0xcba9876523140,0x64537bca89210,0xcba9876523410,0xcba9876523104],[148,56,52,28,22]),
  ([7168,2816,1408,176],[0xcba9873546102,0xcba9876453102,0xcba9876543120,0xcba9876543102],[134,100,70,38,7]),
  ([7168,2816,1408,112],[0xcba9876543102,0xcba9876453210,0xcba9876543120,0x954621cba3780],[44,38,14,7]),
  ([7168,2816,1408,52],[0xcba9873426150,0xcba9876453201,0xcba9876423501],[35]),
  ([7168,2816,1344,176],[0xcba9856743102,0xcba9856473210,0xcba9876543102,0x95b6a4c723810,0xcba9876543120],[140,134,14,7]),
  ([7168,2816,1344,168],[0x95b6a4c783210,0x95462b3a7c810,0xcba9846253710,0xcba9826453710,0xcba9846253170,0xcba9826453170,0xcba9846213570,0xcba9826413570,0xcba9826143570,0xcba9846253107,0xcba9826453107,0xcba9846213507,0xcba9826413507,0xcba9826143507,0xcba9846213057,0xcba9826413057,0xcba9826143057,0xcba9826103457],[]),
  ([7168,2816,1216,416],[0xcab6789523104,0xcba9876523140,0xcba9876523410,0xcba9876523104,0x6a4cb53789210],[276,56,52,28,22]),
  ([7168,2816,1216,392],[0xcba9876123045,0x64a38bc579210,0x6a4cb83579210,0x9546ba378c210,0xcba9876243150,0xcba9876243105,0xcba9876213450],[52]),
  ([7168,2816,1216,304],[0xcba9876453102,0xcba9876543120,0xcba9876543102,0x95b64ac723810,0x6a4cb23579810],[262,168,164,140,134,44,38,14,7]),
  ([7168,2816,1216,296],[0xcba9876513024,0x6a7cb23849510,0xcab6789453210,0xcab6789423510,0xcab6789243510,0xcab6789243150,0x6a7cb23849150,0xcab6789213450,0x6a7cb23819450,0xcba9876513204],[22]),
  ([7168,2816,1216,56],[0xcba9876543102,0xcba9876453120,0x9546213bac780],[38,7]),
  ([7168,2816,1216,52],[0xcba9876453201,0xcba9876423501,0xcba9876423150,0xcba9876423105,0xcba9876213045],[35]),
  ([7168,2816,1184,1044],[0xcba9853726410,0xcba9846253701,0xcba9873546201,0x9b8ca76543210,0x9b8ca56423170,0xcba9876543201],[1027,400,386,259,208,194,146,131,67]),
  ([7168,2816,1184,400],[0x9b8ca73456102,0xcba9876543102,0xcba9876543120,0x9b8ca76453210],[196,134,112,100,70,52,38,7]),
  ([7168,2816,1184,276],[0x9b8ca43256710,0xcba9856743201,0xcba9873546201,0x9b8ca46253710,0xcba9876543201],[208,194,146,131,67]),
  ([7168,2816,1184,208],[0xcba9876543102,0xcba9876543120,0x65734ac8b9210,0x64532bc7a9810],[134,52,44,38,28,22,14,7]),
  ([7168,2816,1184,148],[0xcba9873526410,0xcba9856743210,0xcba9876543201,0xcba9876523410],[131,82,67,50,35,19]),
  ([7168,2816,1184,84],[0xcba9853746210,0xcba9876523410,0xcba9876543201,0x954621c0b3a78],[26,19,11]),
  ([7168,2816,1184,22],[0xcba9873516204],[]),
  ([7168,2816,224,152],[0x65432bca89710],[7]),
  ([7168,2816,224,148],[0xcba9876523401,0x65432acb89710,0xcba9876543201,0x64231bca59780,0x64231acb59780],[131,50,35,26,19,11]),
  ([7168,2816,224,28],[0xcba9813076524],[]),
  ([7168,2816,224,22],[0xcba9813026745,0xcba9813026475],[]),
  ([7168,2816,176,134],[0xcba9876453120,0xcba9876543120,0xcba9846523710,0xcba9843526710,0xcba9846523107,0xcba9843526107],[37]),
  ([7168,2816,176,7],[],[]),
  ([7168,2432,2096,2054],[0xcba9216783540,0xcba6789543210,0xcba6873219450,0xcba9786543210,0xcba9876453120,0xcab9876543210,0xcba9876213540],[1312,1281,800,769,292,289]),
  ([7168,2432,2096,1312],[0xcba6549873102,0xcba6873549102,0xcba9546873120,0xcba9876543120,0xcba9876543102],[1168,1156,1030,784,772,656,644,518,276,262,148,134,7]),
  ([7168,2432,2096,1284],[0xcba6879453201,0xcba6873549201,0xcba9876453201,0xcba9786543210,0xcab9856213740,0xcba9876543201],[1058,1027,800,770,672,644,642,548,546,518,515,290,259,164,162,134,131,38,35,7]),
  ([7168,2432,2096,1030],[0xcba9786453120,0xcba6549783210,0xcba6873549120,0xcba9546783210,0xcba9876543120],[800,772,769,517,292,289,261]),
  ([7168,2432,2096,800],[0xcba9546873102,0xcba9873546102,0x982cb76a53410,0xcba9876543120,0x981cb76a23540,0xcba9876543102],[208,196,148,134,70,7]),
  ([7168,2432,2096,772],[0xcba9873456201,0x675ca89423b10,0xcba9876543201,0xcba9876453210,0x675cb49823a10,0xcba6789543210],[290,259,194,164,162,134,131,98,67,38,35,7]),
  ([7168,2432,2096,518],[0xcba9786453120,0xcba9546783210,0xcba6873549102,0xcba6879543210,0xcba9876543120,0x675c849213ba0],[292,289,261]),
  ([7168,2432,2096,292],[0xcba9546873201,0xcba6783459210,0xcba6789543210,0xcba9876543201],[274,259,148,146,134,131,7]),
  ([7168,2432,2096,262],[0xcba6789543210,0xcba6543789102,0xcba9876543120],[133,37]),
  ([7168,2432,2096,7],[],[]),
  ([7168,2432,1312,672],[0xcba9873526104,0xcba9876523140,0x982c7b6a43510,0x928c7a6b43510,0xcba9876523104,0x9846b7c5a3210,0x9846b7c523a10],[276,84,22]),
  ([7168,2432,1312,656],[0xcba9873546102,0x982c7b64a3510,0xcba9876543120,0x675c8a94b3210,0xcba9876543102,0x9846b7c523a10],[276,262,100,70,52,38,22,7]),
  ([7168,2432,1312,532],[0xcab9856723401,0xcba9873546201,0xcba6879543210,0x675c8492b3a10,0xcba9876523410],[274,259,176,162,146,131,67,19]),
  ([7168,2432,1312,276],[0xcab6859723410,0xcba6873529410,0xcba9876543201],[259,176,162,146,131,19]),
  ([7168,2432,1312,176],[0xcab9856743102,0xcba6873529410,0xcba6879523410,0xcba9876543102],[134,22,7]),
  ([7168,2432,1312,148],[0xcab6853749210,0xcab6859743210,0xcba9876523410,0xcba9876543201],[131,50,35,19]),
  ([7168,2432,1312,22],[0xcba6873519204],[]),
  ([7168,2432,1072,800],[0x982cb76a13450,0xcba9873546102,0xcab9546873120,0xcba9876543102,0xcba9876543120],[208,196,148,134,70,7]),
  ([7168,2432,1072,772],[0x982cb76143a05,0xcba9873456210,0xcba9876543201,0xcba6789543210,0xcba9876453210],[194,162,131,98,67,38,35,7]),
  ([7168,2432,1072,518],[0xcba9786453120,0xcab9546783210,0xcba6873549102,0xcba6879543210,0xcba9876543120,0x675c849213ba0],[292,289,261]),
  ([7168,2432,1072,292],[0xcab9546873201,0xcba6783459210,0xcba6789453210,0xcba9876543201],[274,259,148,146,134,131,7]),
  ([7168,2432,1072,262],[0xcba6789543210,0xcab6543789102,0xcba9876543120],[133,37]),
  ([7168,2432,1072,7],[],[]),
  ([7168,2432,800,208],[0x98267bc4a3510,0x982cb76a43510,0xcba9876543102],[14,7]),
  ([7168,2432,800,148],[0xcba9873526410,0x982cb76a43150,0xcba9876523410,0xcba9876543201],[131,82,67,19]),
  ([7168,2432,800,84],[0x982cb76a43150,0x675342c1b9a80,0xcba9876523401],[19,11]),
  ([7168,2432,800,22],[0xcba9873516204],[]),
  ([7168,2432,560,292],[0x954c826ba3701,0xcba9873546201,0xcba6789423150],[259,134,131,67]),
  ([7168,2432,560,262],[0xcba9876453120,0xcba9786543210,0x675c489ba3210,0x675c483ba9210,0xcba9876543120,0xcba6879103524,0xcba6873109524],[133,37]),
  ([7168,2432,560,70],[0x675c423ba9810,0x675c423ab9810,0x642c109ba3857,0x642c109ab3857,0x642c109ba3587,0x642c109ab3587,0x675342c109ba8,0x675342c109ab8],[]),
  ([7168,2432,560,38],[0x642c103ba9875],[]),
  ([7168,2432,560,7],[],[]),
  ([7168,2432,304,262],[0xcba9876453120,0xcba9876213450,0xcba6879423105,0xcba6873429105],[164,161,37]),
  ([7168,2432,304,164],[0xcba9786523401,0xcba6879243150,0xcba6873249150],[35,22,19]),
  ([7168,2432,304,134],[0xcba9876453120,0xcba6879423105,0xcba6873429105,0xcba9876543120],[37]),
  ([7168,2432,304,38],[0xcba6873249105,0xcba9876543120],[21]),
  ([7168,2432,304,7],[],[]),
  ([7168,2432,52,35],[0x94261038bc7a5,0x942610387cba5,0x94261038bc75a,0x942610387cb5a],[]),
  ([7168,896,112,14],[],[]),
  ([7168,896,112,7],[],[]),
  ([7168,896,52,35],[0x95462137bc8a0,0x954621378cba0,0x95462137bc80a,0x954621378cb0a],[]),
  ([7168,416,276,259],[0xcba9856723410,0xcba9876543201,0xcba9876523410,0x95467bc8a3210,0x95467b38ac210,0x95467bc8231a0,0x95467b382c1a0,0x954672c1b38a0,0x95467231bc8a0],[146]),
  ([7168,416,276,146],[0xcba9746183520,0xcba9786543120,0x954678cb23a10,0x9546783b2ca10,0x954678cb2310a,0x9546783b2c10a],[38,37]),
  ([7168,416,276,131],[0xcba9856743210,0x954672c1b38a0,0x95467231bc8a0,0x954672c183ba0,0x954672318cba0,0x954672c1b380a,0x95467231bc80a,0x954672c183b0a,0x954672318cb0a],[]),
  ([3328,2208,2068,2051],[0xcba9816053742,0xcb190a6873542,0xcba9856743210,0xcba9876513042,0x98ac7b6543210,0x98a67bc543210,0x98a67b354c210,0xcba9876523410],[1168]),
  ([3328,2208,2068,1168],[0xcb492a6873510,0xcba9846273501,0x9876abc543210,0x9876ab354c210,0x987cab6543210,0xcba9876543201],[1060,1058,1027,292,290,259]),
  ([3328,2208,2068,1154],[0xcb795a6823410,0x9876abc543210,0x9876ab354c210,0x987cab6543210,0xcba9876523410,0xcba9856743210,0xcb89a56743210,0xcab9876413052],[1041,290,289,274,273,259,19]),
  ([3328,2208,2068,1027],[0xcb89a76543210,0xcb492a6873510,0xcb49286a73510,0x987cab6543210,0x9876abc543210,0x9876ab354c210],[]),
  ([3328,2208,1168,304],[0x9876a5342cb10,0x98765ac423b10,0xca89b16753240,0xca791b6853240,0xca19786b53240,0xc1a97865b3240],[7]),
  ([3328,2208,1168,292],[0xcb89a56723401,0xca791b6853240,0x987654cab3210,0x9876a534bc210],[22,19]),
  ([3328,2208,1168,262],[0xca794b6853210,0xcab9876453120,0x987654cab3210,0x9876543abc210,0xcba9876543120],[37]),
  ([3328,2208,1168,7],[],[]),
  ([3328,2208,1044,259],[0xcba9856723410,0x98765ac4b3210,0x98765a34bc210,0xcba9876523410,0xcba9876543201],[146]),
  ([3328,2208,1044,146],[0xcb795a6843021,0xc2891560b3a74,0x987654cab3210,0x9876543abc210],[]),
  ([3328,2208,1044,131],[0xc8291b6a43075,0x9876543abc210,0x987654cab3210],[])]

theorem data4_ok : data4.all node = true := by decide +kernel

def b1D : Nat := 0x443141fc8cbc8d66d00eeae4592277042637112935cf51608ecc2c43ccb484f9faa671107018c73949939771a605c2e5932fbcbe7bc108b4147a39280ab289247707f0e4c0000268686924788410a603a31e500c04a04d2a2717d31d056420401485ab85500c00a00b90048449220406865148328380100e1018c26d841082d280616f51bc54010000a94f025408600060920895804862444a8061611af02328c3818b7269e583b0a1a396c7846e81b4d2e67e02c9794243a6c8ee245aad9c6ae15b5e32fd97b42d201433b92ec7f92203983f293d78cb0422939fb4caadcb433c1c1d1a41427fd6ffa5f31aa3c49aba02bc2cc67f57378e4c0e9fb9f50a021403f13b875665eb78b600310e380c0120c4084000848108199ecc4200088070b01a20015086215a691c446008124081201d2000242480881840040280c0222b8a0005514a5631c48f8c302c20a64033012c963f854b2459fca46996a406e3801d52c49f66558291ecc258071027b762556d1b85120851c230ac4a1bb28583435ee5e60010983fb745004a2108b822518a808243081115c51f1052e0869a52935f50871e8128452a5c8a481032e5050624e830846d741e0f03069c304eec108206704e929b00021e0fc312fc482123019cb401045500110442215e03941240842c8912b05099108e3b8281a1b07860014880104b7d5801914c44101820c02ce502b79894422343ace3aa25e61a3856a0e86aa4404c33c956bc252d8ccdcb0e1b177b36dbe45a0b95fa3c7cf6a3ad1c855293ef0f4f57d6bee7a6710930ad4a752331b20ee9c5b50cc530ab4247832a2043111810e8841d48019924d2865f02473805441700af408f16c8c888c16a5b194228d48d85c0b156e41b38092952cf44b0a1002cc2ceb867f6f115e2a3de4c89a96692aa819cee22b3b645dfe8403703868f4db0708453a003e4cf2cf0b8614ec784997806e94617c6daa86a70c0054b550fb2364433a94c9c5081912d080918b101f3e6865a10a5010598e1367e6a155e2011f4335c213e6e3a3fc2d516a936fce40dc4afbae492addc9d6fd30f2db8e2317870e8f5a1460d900a7237728cabfba37b261a19a4b6142a870851d75de6b68d91bc3c57779240ebc5e8fb87db9ee12f87fbbc1207679de3da1c06c82b5c27359356e534f2b49a50b454ef6ea4dff9f0c375ca420e942ba62fc222722554e498ddcda7d68e018b8c7a0103e8e0935393f48ac069abc77731fb6351047d710d7a7c61df31800000008100000200402000000080000801820000004180000802000010010001002428000080120000100090040010000050211c5c4ab13e700bb864b507875163402321601604edd7110226e48334d9ccee66f670f81b4340de09a997b0ec886b6a17c502d021de421318114b5a16b25c113d9496449432bc119e14b980cc0051ba87ac2440e73c56b28ec004a0105509aef1c0b60578fe64768c060c237983a6b40020f59153b71d32e7d3210c24be447ad3ff2040b941a1bcdd82ac5df2b00b54455b734071740b350f79bdc06606869ec3c04480900c2130084804982506401222600110100086c41cbe1018d1c10412014c14006a088004004028010124101a10200040208035915065214cc1a306684350d8b660999df0256d0651118000c060243ab9894ab183968165684bef0d96b876c16741c68fa0b01d5a1223490e62988330a2606650b93584440f20e9425b69186240ab47282852c580a0825005c3431bdb33040cd8806be5891e81ac1a01e579a7a2414e6673ef10417d47cf3110fa7cfdddf5d8b7ef8464dbe2cd13f255747ab74f0fd82cfef6ff89741f0617f7b3fa0850bb0000d00a82011541820850000c08c0802080a07802010000d102c41838818010901289508768cbc11301390cc01844140901300818e2342bc02964c028310508c5c32506601e1453802d72157c0299282445743a2c220532a26812103200ac461138e20aa9c6ea4c46278d057743d567628d204aa31a6908882b0f24cf03b863481a334011a6224d7d11101f648c7c8a3e0e2b56207152aa7c2aabbdeb57c676d08e8d5ab0d0726da08075114517f97c0734d1aeb05134ece8ef2cd06c802daa414a79598215b11c431fe90a801184e0c016028b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_0 : Between 10 [7168,4480,2592,2320,2180] 8192 1282 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],8192,1282,3,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_1 : Between 10 [7168,4480,2592,2320,2180] 1282 1168 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1282,1168,3,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_2 : Between 10 [7168,4480,2592,2320,2180] 1168 1120 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1168,1120,3,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_3 : Between 10 [7168,4480,2592,2320,2180] 1120 1089 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1120,1089,4,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_4 : Between 10 [7168,4480,2592,2320,2180] 1089 1057 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1089,1057,5,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_5 : Between 10 [7168,4480,2592,2320,2180] 1057 1034 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1057,1034,6,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_6 : Between 10 [7168,4480,2592,2320,2180] 1034 642 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],1034,642,9,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_7 : Between 10 [7168,4480,2592,2320,2180] 642 112 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],642,112,36,424,b1D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1_8 : Between 10 [7168,4480,2592,2320,2180] 112 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2180],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b8c546a23170,0x9b8c546a23107],112,0,29,424,b1D⟩ rfl (by decide +kernel)

def k1 : List (List Nat) := [[7168,4480,2592,2320,2180]]

def b1 : ∀ P ∈ k1, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((((((((b1_0.join b1_1).join b1_2).join b1_3).join b1_4).join b1_5).join b1_6).join b1_7).join b1_8) (by decide)

def b2D : Nat := 0x30517fb23c2907d1fbe7c9a8f94bf49574bd258af78c3f460a2a46982e558ce50a60a4a61290deb66ec62eceb0c19a1c9019ab874f5814029804000b3925108800513490408a011644170e48008224402560d00c405a1412280e4255c8480419049dc98952880c998000621820708eee43930a2b30cc82ab21907c80e1a4c023404d0076486b6a080340cc070e851b0022801a09ed9b848050ca21c94d809214338c0e92f5ba15f6805cafc185197bc14abee525690e47ae2a7ee4798da6352d0ae93a15a569367306f16e7081293fc42f497e3ec1c44ba5833a57b76ab9333157d90364785051be30a8c6b67d57d4847cbce7e71d405e1abba340dcfb682d840708f66e64c7ca80065561bcd62000002814090008049810008004000d80a2a400440094b000a0600002a006904001d504908a2683209141003bd031811622210a0003186783400d09069a041a141c60630e89241528fa0190043c58583cfd016aa5301cc883e9245565f220a84bf5008230b320276b93d5a8bd3c35480844671534389333ae08312021d02c9a0020200ed0d0a572d11782296a222624a348954d10838938429062e4014944015c4a6522000059001f396812440084483c91d09729a9e1c0c0211210e508221a1a4c8c00042002fc06b84586a9842100108020be220e60c00a46b21c9acc03005596294948d00090a12108583854d5132210419770120004c7042409a40b2402404001e56a30b16f64067384759f6fd9031a7ecab49918b1c2bc95b05d5775728c8e949579e388bbe0aeb1a31ec6d49aae0752966e58d0a1058b712abeaabee8dd88c9040bc2a80f6e27ecbe41dad5ef85e2039ad0c50a64bce724a5e564779b1cf2d80256c919c08d1202d126826f622e18b9731c19025408a4d3c2491837202d4101b5b75608597580b9af343141e12d63f00a510730a742326e799c08cae46d73e728816981bd1f07840f93cdd4acb055858537ae36d8c3612307cd1aab1aa3e51e12287f3fb1a7869a4c28c06190946a039b64150abde55c0980261540a641c1c2cfd5237b8b8840d18d9fcca56ac4bb73d65ece695fb6c7c1a9e6ff134b9438fe14067a1e2ae52b5c1f66b48c502b3e7b2a895bde1d8148750d2726624e2c8c669f2a3b6418d9945a76ff90826e2c3b096a9ccd4c86576380bb3dce36f00e5aecbef1107a723a7c5fae05842be2dcdc58937109a13fa0c828c5c0e3a48a05f1626bed62016de5423ba614809a97024f1ec8bed6154923de42daa5a113d30e8b84d1c020046000002000010340840008224c00020040020180610048020000210000000800330200000120000032200000440008001c411002300c193a035f962042dc233484328151f3b82a50800e0220163021bc2b0e398217ca30b32190b157190905104c3469118493829215556718f83b6c88a4440850a367158322c0422a08c64410819a0d160494e1966f1044c0811e7e1721f21718d58c20381e596928010e0397a247e76c3198261e2bc022c4c26ce36b42cc5d171e003225264ebda08ed2116968811411b467a29cd320622e69ac08b1ca50a531f46040046a4484a02004000020911a038250400200431018509800440840000a00022100540000500400400c200000a40618001820421636da2446c4e8356cca58465d830081c2263d1416202f0e951d7aac58d19350e236797e08f0b8bda31cab0414c9f9654700fc8a34a1082abc88500701540598d218848649c55a01c5539a4c4040f01aa8a9302d1a470e898d08b1c95805b3b85a2d6d4b011b94721861c2c899c77368f6f5bcdae3142a6c399e9b845f9b067ab5a2fcfa25fccc8f965fdd7eccc8198f7ce6c81568bbecf022ff69fbeb1db70d3d398644820180020200512adc666b10241c42681849b8d5c038500111a65008c10a6035502107184ba4a0101a02002005402284a0493030666c777852c7436a9b508a6402b30a0c104a12d914003a0caa2928663a5cdbd05700185a009091446a829010f463e21f71a8165b071930f150e902428239aa542994060563f90ae6632bef026237138e80aaf9932f4c2c8588e5fae609a8daa0290f203f82441c5db494e08876aba05c457a1490910a7c0e5f6e480bc53c131040baf3cae035ec12b4a9ee0117cb0472308f0b8eeade6b4f8e912cbadc4a602d94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_0 : Between 10 [7168,4480,2592,2320,2116] 8192 1168 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2116],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x98b654ca23710,0x6859a4cb23710,0x68594acb23710,0x98b654c2a3710,0x685942cba3710,0x6b5c749a23810,0x6b5c479a23810,0x6b5c429a73810,0x9b8c546a23170,0x6b5c429a13870,0x9b8654c213a70,0x6b5942c813a70,0x9b8c546a23107,0x6b5c429a13807,0x9b8654c213a07,0x6b5942c813a07],8192,1168,6,430,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_1 : Between 10 [7168,4480,2592,2320,2116] 1168 1058 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2116],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x98b654ca23710,0x6859a4cb23710,0x68594acb23710,0x98b654c2a3710,0x685942cba3710,0x6b5c749a23810,0x6b5c479a23810,0x6b5c429a73810,0x9b8c546a23170,0x6b5c429a13870,0x9b8654c213a70,0x6b5942c813a70,0x9b8c546a23107,0x6b5c429a13807,0x9b8654c213a07,0x6b5942c813a07],1168,1058,7,430,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_2 : Between 10 [7168,4480,2592,2320,2116] 1058 1029 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2116],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x98b654ca23710,0x6859a4cb23710,0x68594acb23710,0x98b654c2a3710,0x685942cba3710,0x6b5c749a23810,0x6b5c479a23810,0x6b5c429a73810,0x9b8c546a23170,0x6b5c429a13870,0x9b8654c213a70,0x6b5942c813a70,0x9b8c546a23107,0x6b5c429a13807,0x9b8654c213a07,0x6b5942c813a07],1058,1029,10,430,b2D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2_3 : Between 10 [7168,4480,2592,2320,2116] 1029 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2116],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x98b654ca23710,0x6859a4cb23710,0x68594acb23710,0x98b654c2a3710,0x685942cba3710,0x6b5c749a23810,0x6b5c479a23810,0x6b5c429a73810,0x9b8c546a23170,0x6b5c429a13870,0x9b8654c213a70,0x6b5942c813a70,0x9b8c546a23107,0x6b5c429a13807,0x9b8654c213a07,0x6b5942c813a07],1029,0,62,430,b2D⟩ rfl (by decide +kernel)

def k2 : List (List Nat) := [[7168,4480,2592,2320,2116]]

def b2 : ∀ P ∈ k2, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((b2_0.join b2_1).join b2_2).join b2_3) (by decide)

def b3D : Nat := 0x120963f45d1f9518c7749c631c32f00abf9792eb056a09918b1d2208ea217536de06a11204a98c2a41ccd145d160d8122545d408208a02100040e04310e0ad05016200800420212856d43c90058005018350aa2c81200a02228819284091c141169a8dc17354e89163304a1096f46f581148c61695481819125158030224488212d41f018ce33061af8187d30d35a24682729a28e87f95e231d0bbc8a4225846c46340de59ca6159a9631f8b9ae204ffa220c3f27b8150fd83ba692db869045de329cbc9dd281f9edf9f6543ed3967644a2c0232b452fd52799bea53fc8fe964a21000000c804004980058000c0d4300218318030400000621000008214ed601000008891080000000340128c28c5b1a008a396053297033d88e9126d871e605e31493d00ce33bf01e51804af4d5cd9397330aff26885874081410d9f4ec8dece058a468f5605ca619730d18f70275d69a30bd0ab95700004027d259d111cb89fa6922d681d404242011c084448df08bf840063802a391023320919ad640011816200335408d085438420a050462a051903f4b0488837188904800382034738c39008043a424d90201083b66344e4e8440c286901e312a84574cc865727202196bd1807c21370fe350222dd6febae45d3324baae668d9396ef6aca24c8065c36697b1a48617e9cc4f7451a99c490aa2444a8e6442d73931cb89804784db7d3005a874ca13390218cb9054b7e6b86338045d8129a015a0ff139793b29652838cc2410a3eb3e7bac921c96c5d16c62ccc2b4d9377307305334c8007a8392657c228cc42c50072828946610308de28e3a4a04498203eefc00d348549e9083c221161f9067820161c66344aa8426ea4c54d441e5026f250547b4ac3c08151fe7d74bf6d40cfb2436b279a62c5df16803a41f8b2db908164a26d8d59f335dec340a238673b7e39a00696628b846691d801512ebb60caed089b83d0d298bfe381330851cba9716c60a5f6f132071f2eb1fdd23eb5a6d642fdcda0a9092dd89a50c26bef7507dc20392402da7aad0d11daf619dfd7cbd28712550002000100140100220302000040000c00620000a00000610040460004008050000804221322040000000800504aa94d971313263e6b204ae24148e11c1c6416ea906d54471cdc818d9c003d358695d2c726039360f8b709291c7b010314521933d701036856e9e224f36019c18351d6e0114ac05584e75e821629421638156630bf0c7cafa39d72a1354a11245ba0f11b94413038079323d668b5f0d31597082087e5ce2e54afc922abc82b2772e4a90139062088192c305930500150440400011340a04005000232244c015242200a1010083a00012100200080022081c890c902249648142d5ec0604688cba320a0149e86ee4600d18f514d400e81097bac200d766246c5b3450a40f1302600b18092e90061ec21c6e6ab030a0a8463281a316132c4292a6d27a50bd0dcf120311522e0431868219d094346c3f0464216beb00a4b457a303482a791e4f5763cb8fb0ae17eab763bd7d20fc27cb2be4b21f9417e3aa7ef3a2b1d1a22144a014820002140044052028805423080104008417a39100a32a520481a080800600a29d1c8aa018a21052a660105202c541a501d00d00e02a300ec2ac8010c14940c116b8a4a8441ab022d9874332490402089f320a4b304d89935819da8cf80b0c71a75a3d0bfbaba6b0aefb883d219ff7554942d6d6cf15cf64f6589c5cd4f89f3488309a766375510b8b9f4397723522011682459e7ae8a19c80923ac13f8aef75201e3263600ec0cb3a97f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_0 : Between 10 [7168,4480,2592,2320,2054] 8192 1281 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],8192,1281,4,357,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_1 : Between 10 [7168,4480,2592,2320,2054] 1281 1153 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],1281,1153,5,357,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_2 : Between 10 [7168,4480,2592,2320,2054] 1153 1064 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],1153,1064,7,357,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_3 : Between 10 [7168,4480,2592,2320,2054] 1064 1034 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],1064,1034,9,357,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_4 : Between 10 [7168,4480,2592,2320,2054] 1034 208 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],1034,208,26,357,b3D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3_5 : Between 10 [7168,4480,2592,2320,2054] 208 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b8c546a23710,0x9b5c816a43720,0x9b5c416a83720,0x9b8c546a23170,0x9b5c816a43270,0x9b5c416a83270,0x9b8c546a23107],208,0,42,357,b3D⟩ rfl (by decide +kernel)

def k3 : List (List Nat) := [[7168,4480,2592,2320,2054]]

def b3 : ∀ P ∈ k3, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (((((b3_0.join b3_1).join b3_2).join b3_3).join b3_4).join b3_5) (by decide)

def b4D : Nat := 0xc8e25695ce400669d8c76431efae4c2e570b767f10e3b73f7d977337d54a3c443fc68631d482292ef38e730eed493044284681083412060bd206a308b67945221041588da8939c8c08e469fd40418d44001b40906452012cb20c1b6448c3548863609600b802b8ae6a80c0014eb50d4391091210117880c80016960915f1601ab304541e608261c0a8165d0769a165b3729492428605986a792ec628f75eac2517612fee86341d077a9116ac8f8e5d70d6f9fee44ca353cf1a74c8a97de0b5f708c1dab61db98bbbc9544642947b7f1c2cc26f8c69ea571cf8b151a0f7a4e3a4b9108340104a48e840442190101602800c3202c4440080008408200ec821c080819009c3018402a00545a984f111801602c240818995598c12e5e07c1e1182641509cc2cc4bc52c2d898091d148e05820c4d00a42af45800048745160d2371ad0441ab44560bfaa21e58c4830f0e0a6943a042a036c04026044b491aed853084d013de268008c2808c09d760b100a24709576169022350608ae60e4b07c002000b0a45a39f9127044ac5044ce305481302400a024088781444264e8c8448500903348646ca2000b80840059689401a492c20250014c8987988024842c00e59e860480ac8ac1b7d095517ae53364bdc90fab2f6a47bd7f17806c2624680da57a0d565ceed32263353f24be03586157d2280a474dc4c190dc21104809a51b0a1669f840d820242be8c703510352d33c67cc9091247092053040e44ff000c245d04d8fde4581d41727fd8c42fae8cf1696cf46fdec20dac25a1f27c71a741a85070f8df6f75e82cdc01f1a1c952da5200b8624e257c078b6ae1d337570e609feb1f48f0e0a4836405710a3a0227368c392ca629e4e1fc35b48bacd4e5732772bc9b11cfcb40a96d08471d060ad0cae78e43f27f8845d3b87a019bb7fb9bb6c95ee8672b5e6f9231e4dbb578d1a6294daaa4ec668c41a8053910bf9184e06a19acf5d67f0c64f4113d18790d32fb6794bf94c9c628ff4baf7199877eb2ecd1d82901639049fd2a6d54f65542ec8a742d32b6577d42ab98aa063563ec54d98d4dec40042001000081140320000000512000000005001009c845000303c8008200130500000000064004215004800055c4040168b23124660ac850f6852726c044a157c30a09d107b83c01c3382ef40874e7a33f0c8e50ef55858c9f6272d5408cff4300b837a9e4cf4021371e747a9209418886105607000ada59032034eb647e4268c2c728d4d685059f5015957847cd4112123bacc50aa7d33e7648c9c64610050a9d8005831bad8a424631266221e51a01112c0300022618062c18041540840409810c200803228e10c014c0018c4800182004000084d01210011a08862802231003d0a073f4c8f0599510bce4480640a45a2c6898c787110fd9298b0262e58d6392249542750350b8accad6c261bdd054409214201658019084481f34c34d1732406b02a24d78108ce0302678ed2a5eca902308a171d40057600980f5e53bfe3a013c72203bf77e50bedfb27a8ef17bfd7d16ceaeacd0baca40006462bc36de508b04c0b64d72812a08c002a404005233102871aa490522e8080c202d416820905842c05011842022c2820a0207c3050021028440402804b2a514d8c60260e302225a586a8b788905a14a090e35111a8d4106380004181ed8ea3c0869012720150bd6ae493ac185768335120dc802cd48397c80e9a60618c331662e08932235425c4181a02450f617a268fa4a78c79bfcf5b02d6b1d617439e1a0f6bf0a93e29e833bcae4cca3ac54f81366404ac0682c005e753941844a539d08b4a30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_0 : Between 10 [7168,4480,2592,2320,1312] 8192 1048 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1312],[0xcab6789543210,0xcab6783549210,0xc879ba6243510,0xc876ba9243510,0xc876ba3249510,0xc879ba6243150,0xc876ba9243150,0xc876ba3249150,0xc879ba6243105,0xc876ba9243105,0xc876ba3249105],8192,1048,9,361,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_1 : Between 10 [7168,4480,2592,2320,1312] 1048 529 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1312],[0xcab6789543210,0xcab6783549210,0xc879ba6243510,0xc876ba9243510,0xc876ba3249510,0xc879ba6243150,0xc876ba9243150,0xc876ba3249150,0xc879ba6243105,0xc876ba9243105,0xc876ba3249105],1048,529,16,361,b4D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4_2 : Between 10 [7168,4480,2592,2320,1312] 529 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1312],[0xcab6789543210,0xcab6783549210,0xc879ba6243510,0xc876ba9243510,0xc876ba3249510,0xc879ba6243150,0xc876ba9243150,0xc876ba3249150,0xc879ba6243105,0xc876ba9243105,0xc876ba3249105],529,0,56,361,b4D⟩ rfl (by decide +kernel)

def k4 : List (List Nat) := [[7168,4480,2592,2320,1312]]

def b4 : ∀ P ∈ k4, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b4_0.join b4_1).join b4_2) (by decide)

def b5D : Nat := 0x1321a60b5ff30086423ac4c2749d0f1268ef8872c7da3cc1257c623eaea91e93ec23630a7e84ee8e90218621424b92a40741014281a2cf46d042c03009b7a2062008424a408e61a018460c03880061c24492d28464e18008d2402001c1322980c979e9506a0240094222180504e180c00225c600213ebc316d894531bcb9c64113847d558b0e27d365a27f7a8df9e11cee16d7dd193dda868667a99f834ed707d2af91d79ee901773577205e3271daf816f977af89ae12e3050d08d1cb55350dbf4c5c05d5c550ff992dba0404331808008100254000018800400206a04822b0058000106400480c81055cba2000c110080101174644452d2b70b2a8018a03f210f01ec080201c224710800e1c52eca30010c5022e8bc96248182162624ee2398cb25a09d02d8992111f8cb3060020e050b89232e9e4746864462c00c055f309a0ad540c1a107040940b290245062a40122262021000107102640861454c702930a0830e940a2413092c643248d50c5dd8002485c01440811e0c6c0f4933ec2c700ccf8095400834064a50028b48264626a6945c0ca140e1f3c49b96a7a3a612115e49f6aa7f37ec1868952b14b2b71d1cfea7f051668a0955bc0532f14aee39209a5741306033b3ad139d86e183c904a981ef268d5e00d54e00c0a82a60803722dcf6384b893e28641648e5c350728ad291209c51d0560ec4b911044bc6ddd1510e8d4038f469dc7c388085014199803d6d45e868a3b4e19b10803a9241ff4b8cc4068726b8883c23db5bd6b6586ee46429416ad18c459029dc58e998b9aafce672d516335620f510920610d2f6a03260b158a45c1c5b277bc0802c4829f68b76626489f1ec2eda7d2a36f1b77dc237c4d564b154b09a15b364bb4d49f12036524588220c75260c6d6572973f0a2b5fadf001990ed87e9cef8728453662bc0e51cab6d1e096b3234553c1c6e1e232ce06b4f0810008240044008800808003290201020011a000104240a00010a48000c0080020800000b0080210210503148951d1aa86e81b3f4095a9c64d0a727c7e6d04e0bde32880d8902e3ededa97a9422584ee3c91946c848140519453138cd100b4281477e2048af04825075901849bc8cdc049931d321d83c8ef4a04c1a903b4cc34e6c0828c3d508458cd70c844aa4e5a7a049e0f86068ac419c669ae8a18109ba7415f01494140426460538800220888400184022220108003081c0002004480304010128c48000506a0161d5080a568e440fc209d70461a1c4b10c38a66eb5379600f10fa42a118c264580d028881ae138877061c2122a44046e629181b7644800ad90aa7540448065b1c085a3a7aa6caa145524a006529d028569801bb0d9e8bb7afdfd114d5da800f76c6cb4ab670ba0dc0250b606a090bd792ef2b7fdccdee48e86a8280202410010dc11289002c12100227328bc08c0861a05090060490888330921f00811928102010945006dad323e280420b1106842631ecc42980909f00e24d6b20c41a7339c20946005257001b2054684951e6d73401ea8b1a8ab22bae0f2fc94466241ddfee1b4b285007929840a8590450851916ca7783d298b39141c63524b63a0b59205dd8fa854eaa37f5478ea938b932223284811b6a9ceb60a3eba9b63f6c6d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_0 : Between 10 [7168,4480,2592,2320,1284] 8192 1057 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1284],[0xcab6879253410,0xcab6873259410,0xc876ba9543210,0xc876ba3549210,0xc879ba6143250,0xc876ba9143250,0xc876ba3149250,0xc879ba6143205,0xc876ba9143205,0xc876ba3149205],8192,1057,11,325,b5D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5_1 : Between 10 [7168,4480,2592,2320,1284] 1057 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1284],[0xcab6879253410,0xcab6873259410,0xc876ba9543210,0xc876ba3549210,0xc879ba6143250,0xc876ba9143250,0xc876ba3149250,0xc879ba6143205,0xc876ba9143205,0xc876ba3149205],1057,0,68,325,b5D⟩ rfl (by decide +kernel)

def k5 : List (List Nat) := [[7168,4480,2592,2320,1284]]

def b5 : ∀ P ∈ k5, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b5_0.join b5_1) (by decide)

def b6D : Nat := 0xea99dadd193bb9b1ab97254f8f4eb3145b7c3eb2423cd94fa5e8a766e7c59025915b0d596c80402160099201db188218e84f03c0a23a0084ffb65c219884441252146212a4202982831b1cdb2c4429029d1040b8c380d814060ee042888004810210015c144640c820002f28322a404d3195fb7aff3bb84f031fe9bed14e07c8e40c7c9bbb1b1ad00e25d938d1bb17d7bdc0df49a60fcf80f550b33f4c93a3f44930e2268dd30592372dae22b84eb4630faf21400302004217aa412178811000821411292a8ee084027620004a208000000001020048143644208708054180db6740a1468f14e0572240a083b9f4008d8012621cfd54241c4c4a19a5000dc1a078ad0f21213101880888015001019440448e7e423020e552c03ce44552811900b2702447102492a61e01080c0138000411028340204408298550660060903140910133490052e70c841158c0438cd971495a00467067589a5aa709aa0838548c334e04460da75c425373428828b10603061a18b3b387b4c6af3bc0907a1153c1f8b15ad8460967232389ba48f1638a7419462df7789dbba9a8c628133c90341c26aecf42d3620925a541b3085d3241d01548289278006114416a0a8d0120c883f00e0d09227938310f977dc9f565c0e0acd928b170e63bb6da741fce426d401383a69a9c555f10c9c31025642121044579909020038829c0c4862446b1c08103403a2aa8355a3e01e08defbd932d5d847bac45eb41d97f8a2c0be155fc2ccb60d462342503826ab92c52a09d62aacb0f3285079f5144b959acee00260c4c7d36f66b7e57098de9b6c98f33c6fe277dede6ba268891877af31da0182dbffa4fa32c60200afa7a66d9992aae9f8d534ca2f0a6922757700b940002040004810109000003000c00040400100101000002250020154004000000400000800590620cf544996f2006135642085509f5adc3826543de2e691cc4240eb91685b51b7cc93bcaf5357e14dc0039992e14d1001428263c0a88c22d009499360013802b1a83ab5e8e13e7412538473371c64b5f949ba25406a430324d27e9ad82dadd78aa55628956165a06abf693c7c4d901110108888101cc08b0a0084100081410402204202202020124800081001b020004010602494264233227051160032ff9810b5bd1749eea6cc88e0c3ac604ac03097dd00c1c6cb11055a3b80f08d0d89d044d9292d849068d5a134d713cc2f3550f5012474ac72be1035ca003ba599e267713716f83bd68c2f3db44528ed732435eb77d04355a37fc8d5dc55b010181e5336f42081b2828050ae001840006420098010a0af0008041400c680062063470031045d19b02422a000000a8a10809213ddc680886134e12c801129a131e31c32a8c40c446e4171d07022294c20803867f30e6642a78f2103af83ceace264e8a51881c518404e8a3f99631d54128c44a154afd881400960aa74c053d11962484ae4228606586a0479a6fa7dba40054b6913a28514ea360b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_0 : Between 10 [7168,4480,2592,2320,1184] 8192 1042 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1184],[],8192,1042,7,297,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_1 : Between 10 [7168,4480,2592,2320,1184] 1042 656 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1184],[],1042,656,11,297,b6D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6_2 : Between 10 [7168,4480,2592,2320,1184] 656 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1184],[],656,0,67,297,b6D⟩ rfl (by decide +kernel)

def k6 : List (List Nat) := [[7168,4480,2592,2320,1184]]

def b6 : ∀ P ∈ k6, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b6_0.join b6_1).join b6_2) (by decide)

def b7D : Nat := 0x4b118fdd351a24b128d8387e145a4ea52079c21ad057683785dae9b47b834a41d9f4ff0fd930f0e083106cb3307c402d200090222da211b80b084c94192022048c00600949900120c08002c41bc283720aa130c0103204082cc49c80015ac02a0f4320a404e855972a39a26b669048f0600c002a03c5c00b363f4055f25b78a1336c4346c896387606aea2f8d848bafa75a58f332dc302fc66b5908167c7af75c4a38ea6a845cca2142f2720bd0d3b92f46c6c9c4a04a8d3d43eb18a840baf542174d0b86c682800401004aaa7000004008010904c60412b840442f508c1004905240000910100048a403004417068b220f884410aa26fb465daf259109041433da1c021710d606ba42a060663c57eb348e402bb6713e095c7a80000ea3d30b532c12210158e4018009c002106d7829a42b8232c20b78061ba8e899c296bf50e094a012a81360607080021001649548d8e43181c00050dc0c224182c8020448c2005842120008b084b0eac51c40e0b8f71414ba4916811260186041c1a8e2132d486353648191734ef22bd91656d9445e31fb5541d06fd46121c4af306641eff5096a046ef0e3ad5793b9e603c23bc10561d93e4e0c221c20dad3e572002a032441ec8b055cc26f20528c1d5346e42f40ed2ab0c0fc60d2e93d6404d23b5269f0018024777848f02544120c962e95779b029074cc1d0a26f718db16d91b912757e2791261458220dbeabe012efc8c8301a03dd89a29a00ecd944a00882fd804969609932fd64d0202d8b2ed81dd8f3b569da4e33cc58c9ff586acf221340859306a562e05d42dcdf79c084c6983accff02352d98d1d734bc1123d63cb52e31fe05eb9f991d0d4fff81acf3f0813a517f459d3ee85465686eb2de7b41b5f6bfd1620b091b1776fda25b31d8d8851927f9a9b3235ed50adfe0efb164b0781fba07000000401c40400ca0c42a40200120100000000001104800000001c428000012000004000000620c3bda601212a0d43543bd51c0b6e06a6a9fc9fbaa66ab527a395940005abd28876a32a406add0183a0ab32222901cd11631d41ac30093632b6dc8c7948732248f3a843313b1242519b6a270fd43890c7364899e0020e214331c1011ede16eb3c078374b884137a2bdb5a3b4328e4ed268051390c9d080211c0400102202c2d08d005386218148c200112400808640000e081820c92448c0404a03889b480c04270ff6bd90018051078a028d47a101822e6198929380ddff04501ca3443110a98009c000030ed882f08c69485c0d2920238019403e84352dc2d8f348198dd3e0e50090300a13000624f43260054bd2e23bd480c63f7079447ed711efe69614fa4de20866178f7dcd9a2a72390dce7254f4e7a53032948102e06a8020501100106252100001822c0211010e0828528212024112a84068058388404231129147c06054c59ab0c6886810d872442508048c0eef11051280120d0bc8900371178740299a00c2331f01e7489382500100a46906500129504c2049768ea2f52c23150805fe5200664d72c853c68b8ef88b516836e37028883ca0868618cfa20432a780a61e0d8b60cabb5cc6dc1b38f729c14b8807a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_0 : Between 10 [7168,4480,2592,2320,1168] 8192 1058 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1168],[],8192,1058,7,316,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_1 : Between 10 [7168,4480,2592,2320,1168] 1058 644 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1168],[],1058,644,11,316,b7D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7_2 : Between 10 [7168,4480,2592,2320,1168] 644 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1168],[],644,0,66,316,b7D⟩ rfl (by decide +kernel)

def k7 : List (List Nat) := [[7168,4480,2592,2320,1168]]

def b7 : ∀ P ∈ k7, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b7_0.join b7_1).join b7_2) (by decide)

def b8D : Nat := 0x1a947a4b5239e1e1f646a272b394e151c9620b81c2da778d1a1b55ec8d4b1a02ba50186079544183605134040684618661ab801aa0020812996001843af4b28207463b0d024ca13e1c9083027338610400abc2aaca84d88827dc8700006a9500b90048a2860ca7dc50016d50d0c78e7553104f8aaa1044dbdccae6b118dc3d0d351ea25bb3c997adb9ec5633bda71f7c2ffb76f60e47fc011042c820124880108c0810300110020c02d0228200c004280900800020202911000c134a2cc306c162c417e9985b80021022c30261720240782cc934b50c41478c0736d996b00a002c1a4b2332cb409d61707494481d1108ae1654175a882688f248c9224c346a0850f85200a4030421ca38918210e320490a100b01422ce01940448a269600491e064b48874144b028084c92c2383e644185c8e903071daee16d80885965ce7109d986ed6112518f312deb89c54ab8651e7594e392c391b7cdc80a0249d2cb201e7e7004b4c0907713d6c434021a5a2b42417cd126fc02f880c12a4a08cbcd832b0b75453b43544959c4900981ad0e6461af21e20c1042f24bf2280cf350e20a1cd900d523200880b26e87b40640e2f2a9aa495b4ffb2dd9a40ec4132c6bf9fdb5624c59119ab1e421e2e2df3195e33db31badb23c1800699943ec4ea03bb9e32bc187542d2fab78bbe3a684b707cf5b8b1d3e2b74aa96338ad8d78257df81dbb39ca64294a5a05ea64611464db80810400004000980001200208340400120000000000089020000001000e100415720a6a32740c7ea91f11e712253bd02f7429e897c49f1f175f90d4229c945843add453891c16084af0c921826cb1dc91f91f3a18840442dc20edc314a823453ee8af88146b22c2052c4d96602c71fda55ebf8b5ed9e233c7440a470894093018041804c0808210001000102c00100a0142244a08840402c90811c895c81746a148944830bb91da5fc50486505cc09d49100b40e4512865eb1a4129d91f172f062019c580a6b484119e4578be4500670e45d808c1e058951aec572c569e14bdc216c944aa6b73b55dfa686c11433abb20cdd6b06673c6401408429100516808c0002419f2808ab2044040162c89e0008009d00104801f036d305df40c04a24aee85881ae6a28ba2436f9104241ff6c8ec054df290d38bb6473305610bbc7397059042d7072628c284a80e1012cb5e659b68f9878b44930bc04074ea804a2e96dc380173f5ba2a5ca74850e270b220634d8cfa

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_0 : Between 10 [7168,4480,2592,2320,1156] 8192 518 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1156],[0xc789ab6253410,0xcab6789253410,0xc786ab9253410,0xcab6783259410,0xc786ab3259410,0xc879ba6243510,0xc876ba9243510,0xc876ba3249510],8192,518,20,247,b8D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8_1 : Between 10 [7168,4480,2592,2320,1156] 518 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1156],[0xc789ab6253410,0xcab6789253410,0xc786ab9253410,0xcab6783259410,0xc786ab3259410,0xc879ba6243510,0xc876ba9243510,0xc876ba3249510],518,0,56,247,b8D⟩ rfl (by decide +kernel)

def k8 : List (List Nat) := [[7168,4480,2592,2320,1156]]

def b8 : ∀ P ∈ k8, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b8_0.join b8_1) (by decide)

def b9D : Nat := 0x92b99dd6144abe57a5e839deb0d0f0e7e4c3a897b0de239340a42f8a94a2883a86ec1f0dee2767959390b9482bd622448730c43b00289211209ba9029c014003680b42100110d804405431696bd4e02181096894ca81303624018160018a483958a00853a07a5122029c95ace3518435230430c052016351c8cb284d78cee0c96706248d7736a062d95385ca029b14fc4499438a59e2bffb3bd35bb0806ce810b5a9cdf300b72e002da36f9bde38268160a9dfe3f950853f282508e60dfaadeb600daed483501048e0310045160061a024285a3002100a3120001c6000a06180900044c0c002e00ea8e0002e0020008000400d7544050309a83200916294862913162c711d89e20d499fa76627e5825222e3cad018fafd4ba88342b6680084486601540320272a8210070e864be840301c27d00050a45070050411ef05880db170e04543088e0e2808108480b0040130410d1330006091b203401084593880993701241119030e340c0022558e063000cef5a86409d743c135de4899fa91084135049d2a3008e8841111d05d1c021619046423bd3419bc0132aca67c3dc1e0d6261f8abba28cd130ce8121061d7d2229c74cb29a9ed7801648da2b7dbca2021a00cc043a842c9446e385719a0bb4885ac948a68cf2df7c117afe37226b5322282b821c4ea127a4a5852ddd008deab19591158695136002c10346f049b434ce451d7229d3b2818688500f64f430431f9f015e4387dd67e0862010a910cc50aa9f079b70208d4de01ff015972355282d74a83ac745f90bbb7e5b19092c69db06ffe5cf8ccf18c78757c36755d81e61e149c585e9c9d127f083d85380ca7266364ba1d0d3b452a2d3a6716047957269a52a14eb2629c44c2b043c37ec47b4ab03fc15a9cbe5f3b8554464f11518f190b214cc4c4ef174e981f83248f8ea4a984ba0589ca60fde5906e68a33847e6a7a00000080c804e22104000740800040045020000810000500202100040440888000824001800180021ccc0482a0b64128921e6211a6b2e2ed117114a801e91654b8704e6c7a524c8937e092c1c20f00082fd4420978c820446aac33e055037cb64434482416b0c502da4a039a2aa2118032c570011979e1e813f402601e1abd060560c8f005866c9634414fc62061d6392aae4701453d0a9bb5acac0a4c23bf0978b90d800840000c04020810008006182104100034200a0008e2206419006280040022010c0cc113450c804338a339ae4a7d04018d023e14a2dc218f111176bb06611a80289ef3859d4c89889a6045d19210084842c4c139836f3346bad89de41879ec9e25210dc042d021502402101475a0eb21c386c46232e0c73943af1aaac9cefffcd6b783d487903f01d47b521482d73d779690fd90389ad5e45a33403cf578aa222263280d72000322945214020800a61a71a62104080000124222103240008400614134008007908ba33380f800800a108935283e8056a93011c833cc363084083198042092020404429081462e9e08eb5ba02ca211e4f6914641e07884e1bf141956a214dc6c20460d070a29b910181439a4d0904a2de863368d400295c6aa083995d701f3013e1dd6430ef225bb4f2cd20eb212a64782b1768902c875a204761

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_0 : Between 10 [7168,4480,2592,2320,1120] 8192 1030 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1120],[],8192,1030,8,323,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_1 : Between 10 [7168,4480,2592,2320,1120] 1030 321 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1120],[],1030,321,18,323,b9D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9_2 : Between 10 [7168,4480,2592,2320,1120] 321 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1120],[],321,0,55,323,b9D⟩ rfl (by decide +kernel)

def k9 : List (List Nat) := [[7168,4480,2592,2320,1120]]

def b9 : ∀ P ∈ k9, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b9_0.join b9_1).join b9_2) (by decide)

def b10D : Nat := 0x2b86d0b7790916e0e22b8b1fe5658ddea0a218dee35270dacd74052d7876329fd5ba0034c206b08c105205b520ec402c450304043d7820922188e6ca91a324cc180dc16e28609983101405240909211f3006412a7c04584a4382854b08171c0418c8644428122802904822405e419160122f0b078b90498f0f42c7cae7727fa1c68f8c813344c4d782a25956111a021f5e505349bd1f18539416202f964f3f2ec3fb0405d0af474587e439c53c1e6ec051b05a2453ae052406d8bef9968841cc2fc4d12678225c4201404a2010e0080008a0c1004040001c80a40800800220000204c000018018444001121d00000034484a81628c2fc28f59202b8462eca701602c913ca3c02a4c568846ba5893026c1b5b27000d64738d29034ccc20a84d4d04736b88eb5e1c3440a35b449810a14c9ca22c7563922999c6e25802fec2e0a0244060000922960005002430490d9247d03a1d426019c40cc0cc00d0118228dac044bcb204441d476c7a714e4a60a76403696a00c3092640be1702e47908e4cc4043a0a6b8e500140e240433c6a9828293c8974512b5459d4e9ea4353301c1c87acb98f1e721405341faf6ed213e8dad5279e387fe558a4352f262c79d4cb94a89b53f14124adf894921373b881c6574c220ae3018b85cc62a04c1a129a1b5783232485882c69f40132216952e4c001c510bd605dd023698aa76428f055e02d816dc7ad6522c3a41633d809df614a21c64778109865acfcab82c0b8b20518d1658b2dccdfaf8369c250b540e71ae5063b668c37227a5d423284696699901a9207d1982067bcd5295faf6e516ab2ef386d61832a6c36cf2583724c5a4b690cd23d7d2f807158743dcfcfb70e1f6a235a291ae4fd4a5382625dd211468ad52cb31bec066cf732bc400ff47b75375be0f6b2051bb71e63d38ae1f67efcc538a8b27a422bbc0041008000040200000210005008010085000000002d05002240000000001000000025000000000234716de1f9e184d0f2b7b88c22865b792afbe0a21a01807a60af32eb5598a51d07e66058afe230308a8d16564d831e885ecc91602e20c2442b28a29c4d222b945316bf3ee7c0892a391d0d2390fad3562b8818bd8af1135e4923adc149b0ad143bfc1ce2442c2ce34106a3f7d900a6c1b7f61a9e5a926c70d82041101104884a090200086c081480807090088c0410a0010a80100040100b420c00202011102c8034400380c414c518e2020e4b85a14444100b0846a1985a5341a193b05a1142d28902545ab0aad271b80cac4c03535040cb04193a2e12c7a01260121f86a50da95668758a9e734a0d3099b0dc4e66b127f778910df891df847f35fb8c5c5dabc52756e056ef7020252f04edfed4756b7df462099e50c0090c8b004219100321700a0081044858821f4c8022c92042050988008190080000038c080a0a10c40bc8404242829db2520791cd42c85a08a50080b1644054016b5042b128020bf236b0c3d18597acc2e29168b7a8c856baf9d42215dc8365a824c55487269fd221e301227e4916c3c00767454535feffb0798e6d6f380f0806338308188cf8280c7c0adbe360b03b7ea56aaec0d11c91c57f2437da25668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_0 : Between 10 [7168,4480,2592,2320,1104] 8192 1029 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1104],[0xcba9873546210],8192,1029,8,318,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_1 : Between 10 [7168,4480,2592,2320,1104] 1029 292 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1104],[0xcba9873546210],1029,292,20,318,b10D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_2 : Between 10 [7168,4480,2592,2320,1104] 292 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1104],[0xcba9873546210],292,0,53,318,b10D⟩ rfl (by decide +kernel)

def k10 : List (List Nat) := [[7168,4480,2592,2320,1104]]

def b10 : ∀ P ∈ k10, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b10_0.join b10_1).join b10_2) (by decide)

def b11D : Nat := 0xb83f709aa720bfd7d164b603e657b5caae1af44ef46f1943c64393782cc292b216028b636522291422144c640813110008406594183142884ce40e0ca00200265167a2111025c3996229cd86834969938290c0a83165ae1a63664c8816b31911210c95ee0102884dae69101442019401299ee507657e89515bf422ac096ef7898f26ae20740cd1afaa06a1a66f27e973b232d39892a82369898a7f48c911882f844d7dcbf2e2f3d04ab737a3737e16065dd21c886a5f595b032052901c586404490411004d8010021004088e32711801280588000982044a2130400000108e0d2f430181181240ea8aa2450e6deac992200500829212a0246d300cea3594062ae0d7ca54280dc3231180043bc066904de8d56e9236008c8667eec7c04046c66121b05001a1772563a721408925166d8400a7c302061019d090a62900e30333e612324084860a60055099e01141408834665a61807a62581cdc996f822b0301928b086480102c40ad3348759780a1440726a87ea9fa2462d3bcac3865c90b1611b46021dd3f40ae1168a7e5b6d4c439c110566525798aec019b3e7103ce684b88beed611601a854ec177a986db013401781f4b40019dd5f6bca5443c82d8dff8a3f218bac3c9c2d2748964f11f3c51b4632efe66e3010acab848b449316650b0583505480e9849560a2352102c00d3300ed03a8a42d9344d53c2e6b4b1414029b4451bb02e81b62447d90af04ec655f707e88e55f8f4d93999d870441c9aea483c5e965b6b14c6b692221ba406d6e1669f51806a27db9974dd1875ee1c4e87c24a90cbe0af4b06f6fe78a4ed4416981d7c8ca76f931c44a66f4b685865d6ddc1ffc44c1ac18e1a31501f3ba0ff375b3da087a40c78e04800000000000100000000000800000004002002000404000002000000404080008a40040d157a0810e08e0064743268c61427598582fc5944e8393a7b802d222edd31ae28401129f3a80290983a048fca565090da9ab24cb67e19261f1c0099935745489f657400a2428d24a4616ab2970b440bd8b6cc14dc10bbc4c38864ab439e850b58e38f41184793161bb94678743e7101400000050010c02c400c90230800c808400109001082700801240a00280c08111001408408188ff6929187101102914248a3a6146225442615eb3c06125e11b5cac7e3d48c8846a86b80351ed962bb22055022806754051d35c487dc76c82a080ee0dec3f50341d305aeacfc940a2de053234d3639efa8de8514db44db34178b6a3782bf54604553d1adc6a9d4ed186b05d84d94f0c00c200534018041458440c0012c200b041888a1712594011006000f80d04202240019830c2421cb28c17c4bba8038ab2dfc839cf09a41314c8c5a4beec818fcc03b02a83dc37922762a54c29f23115642e02192d94239011ec2688f0be3827848c8d8a3a0416a23726b078e6603d50005956a853fe129c8351c2b10ae8f085660130a2f5124202a29908297733018eb4a3b6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_0 : Between 10 [7168,4480,2592,2320,1092] 8192 770 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1092],[0xcba9873546210],8192,770,10,296,b11D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_1 : Between 10 [7168,4480,2592,2320,1092] 770 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2320,1092],[0xcba9873546210],770,0,69,296,b11D⟩ rfl (by decide +kernel)

def k11 : List (List Nat) := [[7168,4480,2592,2320,1092]]

def b11 : ∀ P ∈ k11, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b11_0.join b11_1) (by decide)

def p12 : List Part := [⟨[7168,4480,2592,2320,1072],[0xcba9873546210,0x9b5c476a83210,0x9b5c426a83710,0x9b5c426a83170,0x9b5c426a83107],8192,0,999,230,0x16cb5aa63414405adff9b5aea90cf904035965faddd48758c2076c5641a60900240227a200820301d22310304482122d810840a741cc9b440014011ace607541524d91f35080422020cd638441a98a100088c582e22e0700d963461eb96bca005e5322478e9844240813ca2d189c9880a394ac31f9640717008eaf3305b6fa5c0fdecbb5b0821f406f8f7adef80e01de041001a0809004100800008211402020a2808002e801004c0c440908080921505d990fed22127da5f020c5361401bc21c04212a68842a04a8203ba0f8552908cb09a479995086118dc40443479013e08580808b34b1a4d254628480f082090aa903d8f264a084009100402804040047200121c086aa74453c11e49ac5531080002c10626c8038ad1562af4040416b1081c6f2a25079a23678807fcffa0f18f27238f11094a944300dc0e3480f01b43240400009043487120ccc83d14c924b2b90e1225f855220b48a0a9c1f438ae9b0d8a42e9e1948c6b097e4e472028c4a76a5a29f298d12dc8090336ce988a86ba7024a03e4310b66ce28513c88fa49ed9600601d29069d23343c24c78d8d10c04dc73ace58004403118e7a3641d487378ec39c178560812d6f764bac3de3ac7f1016f053a39098f94d7d3a726660828101620d8f782c4a5a0141da6f85a76c8e4da80f3f40ee2bbe883901001000c00000901800040000401c00c6000008800200000000002000013c9d3c7d8e1186800e2b0ef4688cb8c10b238529e3c69216da0b3630e8bebc526902d61857c38b03ca921b900b8de263351e891a4711b8f8ada88b2e8e259f12c85a806028a958fc063490784cad3925e7803231f0b42000d1d4208000a081a1011420042816180000210000040140100220207fe420222159e965f979788c24a71426083b125b6ab7067a38304508b5c842603023de6181408ba2815cb5268c67c5496d0016136828525c519759d1208bf8c0a304b970b4b3e99fc1eaf1b24748af476ba6b2d0a2e203480a0823409004280060344c084250490120c001b4011017928281d5b09a979f02b191e119404902ca42368c921038b5000888840085207040b5e4b550f11881bba4b403e21c947e0d290a9f00ca60f3646ec827701d09016bd139cf8db1d1edd035c1246c83ab8248da12b22a52090a0b3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : ∀ P ∈ p12.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p12 (by decide +kernel)

def p13 : List Part := [⟨[7168,4480,2592,2320,1060],[0xcba9873546210,0x9b5c826a43710,0x9b5c426a83710],8192,0,999,221,0x1247b8ea717f460c88ab0486a0cc6d64a3174379a6e3a39964fc1feb420d14cef586284b11226050cc0820c4a25140186c8dd17811c86904cb8010000042810266205d59192c0950a411de200a10401e100c04d9099c7250221c9902fbbc18729e92a0448db5e44d57640ad94f3349e672e6073fc521182a05a174c5e05c7a79120aa5597bd966ac30ec94400009621100328026827809001228000040008001052088008cc044547bb44c06f249c8c9c41b359368228ae13101ac774462b77b092689620d821a381156c41761cd9fea34ae5fc0c214fa2802cde6044e8c4b10da4ac5000228130d08c40a0188e209b1538a26c29044133b1a9504212c08870f24b1031009d007c0a884b2100388c98204dc642205c1218cad53070ad6101e1eeab4862a1d654e7cdacfc6f533b0cbded48876084a60084c8b0ce060eb38032c749992502911001e7c02821815a0fd0cbe38ec968f034b9bd053464e51860edd5cb8e382de00a846de6a11d223912589bf60c6a050b74049585283d53a06d3698e216146533ab06256183387ab39e324c82b1beb87d1ba183ed6126bc7c3fc64446c6117b4bc82a364a0e06ad2c951b95eae43371a95474ad09d8f4efba20eccbf4e218d394fc7d1a382ab94119c6793e519679da2450000000c18804004940000c000800000040003400001420200080003d4cbb282224c66880d8501c2510ecf0a416c84968345870b4090c3b5686a60118a2258d855980f819f0109b8969425ecdb8c1418f84be430d26c63c64807501365445d2aad266dc6d4b80880c06b12266ebff000001040504420086100a2002451024106048220101020431a10000d69d140e10d56c4a424322c2e047720334e1a64c34d6a792700225a163120888b8cb62ca6375033a60a936c145ecb7119e3d54d0028e37b180d02ea13aeed0e734d4f65bd035f1646deeec7e2a02a5a4a8b93000100013a49f50838008050085214405830000390303ac04c080b48567041842d9014902a7b7c199d444554287dcf212838013c911c0490a10a404005a2b8e32189ec34403353e54669590dc32058083d69684a9e50f54b38c8818339b84d72b2902d844798324decf113263994b⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : ∀ P ∈ p13.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p13 (by decide +kernel)

def p14 : List Part := [⟨[7168,4480,2592,2320,1044],[0xcba9873546120],8192,0,999,224,0x3fa8abb20318b08430fde29e71d5210fc558a42966a209b433e5d5c8188952106c9e44a7185054b029089168a90c40e240c21075486020f4275020661041125025282a4f8437668506a299050f09c308b59d8600fb2f88412ab02b1955641f27a481d34698902d649f1e4a64e3443a6ed5605725c350c55edb653d0eddaf87a5f19a42b42f0aeaf729e610c32281009022200800100200a04004500a862807018894404001003608915480494184d63eccc56c5713628fa43915a858636289a1b2310021916a550f99c9a16fc099125d943305142947c07a56099639c00681402689110466c00085348419801094054049280800088084101009dd4b5964cafb913caa020023c67f2360b8a3028502851677394dae500200e08b1c1bcd6d8246b89ce54a4446fdf57283c3b24c42844857376a8a49a148cb8008b80553566e5101607b4a74af4789092b3de0712e2ed5f235263025134c9b6c00e65c7a581c0e217db85082aae032554cd1183a4c20bac09d5450092b0002d9198281c190286ce415431e228181453693694e71e4ecb22e1ad16f8374d0114f9d7bc6cc156136c469d51b2a6f29923323b0c1e2376a4cf2c558fdb42befb33a21515f63924628737197233f245187b3a38aaea22de29f856df97aa7296f7b1cb656890013800400a024000010000b14088080000022640004008400013001ab4407395b14d9c203e7b2a4ca51263d9cd48919cc29ce029d54082824046929e11a1a5602638b3443e7155f863c0812dce0eb6a8a668c46b9407fd35f55d969b1ae403083c02b00c8f3cc80b3ca486109e6c2e000c0801000240044002048041021208842100a000440028844100304c3092667b682e899c419b0d32b1ece55114e85e04300895392237088350b6ce01551c0322395b233ea80de543ca8a4248b3cf964318da881ab9cf6cdf538b22f3ee1eb9a6e959557ac290ce10052e3135886cbd01ba096ca2800e410b220740500030840100000008700000e4c0c6a0804592015540c186b491083eaa0b4f49ea9e2988c689d9671b3a3951363578328fcd4e2421fcb1da291bac572430dcee12c9cb38b9546b1620cd4790202a51ed92c93c83dddc81391f151b2194971ec1481885889⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : ∀ P ∈ p14.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p14 (by decide +kernel)

def p15 : List Part := [⟨[7168,4480,2592,2320,1030],[],8192,0,999,203,0x4e7887d3b6915895789beecf26bf90ddf9d41ea5d7bf4ae1df410401690a2002178010c4a218925918030450268813374114f0d962400e230d1908400303344930c8b8933192024190125c638a60d60fe381a40a43a469fcd439ae31794b7e50cec9cb221ef5211ac5dcfcf15689fce73de99ea33458b461d92dbbc4d38b80a000c09500001a402029004308100086a0a50c24002240840122cd232055170c35a9bad7661018a6ab098b146156b0b58466d40ab0808bb0ac10132d0962b1c50274c00503414e6626b4c5007830ca4190427c04c1201c3442eba060480418951d7a084422c0a8c6134566a07f4419f05050a00a33f25504c44450005463329b6384ee0384172132f12e66f068d00ff4b746aad274bf04b103901994719514a6d1300c10723400a9d20020e8940214186070f1e494131c354a8a1158798002ce2c80602522e09d7d654320b06230963dc81daaa3680f4eeb087555d5154c3066c1e8ce3516851a82a1bc7f4e22c35d10aa10aa6c7e12d6cbeea5eb6f83a116fb0c00981625de1748e3ec60e5b34845a46d8e72f3c87404c874ce24d0d0a2105a45280ccbdbb09e14708d6e6f9438477d200004100a000800200008500700000001940828100040200a0be997613e2cda1861168a1496159ea5cb4c5012c0eeb761a0a765ec0aba42edc3967f2fcebe60709668a9ac440b3006fc4fd68b2a450680e6714fe0d37296485d55c2d914896265401faee200200c4200224910002c80234960d2046000720401108202021040de623019a68d1ce86172124120124245a1035d9ca514ba94463342377766da2c96409b405a1c9204024e1569929400c4d32eca8865a2865d9ab34de355b018b4a101aa242ff773c9c21814820881107800901024c42840411660b1110b000288c040001127080150203c88d5416012a23614300158861ba88ac7b0164858b047b3d85fa72fb931aaf0efc9b34bbfdb6eff7552b396d93d69ba3730e74b22c2d81baa4f0db0c48373e245f813bc097ad10⟩,
  ⟨[7168,4480,2592,2320,772],[0x982cb56743a10,0xc879ba6243510,0x9b5c826a43710],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,656],[0x9b5c476a83210,0xc876ba9243510,0x682c4a97b3510,0xc876ba3249510,0x682c4a37b9510,0xc876ba9243150,0x682c4a97b3150,0xc876ba3249150,0x682c4a37b9150,0xc876ba9243105,0x682c4a97b3105,0xc876ba3249105,0x682c4a37b9105],8192,0,999,7,0x41222bee420114bf00f40c6c33519714c58f4211f3ca8082a8f⟩,
  ⟨[7168,4480,2592,2320,644],[0x6a5c489b23710,0x6a5c483b29710,0xc876ba9543210,0xc876ba3549210,0xc876ba9243510,0xc876ba3249510,0xc876ba9143250,0xc876ba3149250,0xc876ba9143205,0xc876ba3149205],8192,0,999,110,0xb61f24e141776ce8dbe7a1cedd81a6886052c2246b8133141b24a43144903404616c10cb3288110560b824a60911371359ed2e962123b08168bd6bcd1e6c08c4b169f5277000191504010ac1440004b826022b90088bc3ca90f2023f4c1f6731b39400a3a4e0006904858405860b24d283580f3120418826802684e048a5f00243330c0884612004c456035c23b3def477290a2abdb2e1240149189c2073582660d00441530d15748f6c185aa7e98d2b087a89704829343e024e040032ac15c87288619a05e15541091c031911ff9e564d0ac7bf114e71d8376329e2a1cfe83b04d734098e43950086540000302d0000124020000801182008393903b22830542e97df220e1e4bd4a022576ec9b522a0166232f2673150a102ea0166398920b010002040600a40480001040c48013e9f12da61c260cf06caec8e1708f7c4cad04c48124e1ec6331821846e3ecb3192732e16c956d41aff1cc41340ba510824210008216888482e82c400814e2039eb8a08011828bb2b5906264ca5e18804895290d9301603c927e13d32dd8fd695a⟩,
  ⟨[7168,4480,2592,2320,532],[0x9b5c426a83710],8192,0,999,45,0xeaf3e9793510cac6c4200270814994728f39cad41ada3c162111f0e503173044480523044c44826a382228817d00c284908941f1020268801e71b4a3bae88e464d05011825b4d14e70024665443ba9a5a951ed325483e5407cf5f120f593cd660048020402082990eb4e80604cbb6a3240a94670926115200000100d1476aa9d7e10b08ea58064edc93a12c2a4c0141000005946090b2a2414de150095471c50c2d7eb⟩,
  ⟨[7168,4480,2592,2320,518],[0x6a5c429b13870,0x6a5c423b19870],8192,0,999,140,0x5bdff35ca785cabd2d100c77c6c47f3aa444641417408a2c6a409913cc0241b640c319989aaa80b05c3949924e030e420090520465beb26eaa4e291ef2be81a35ff89a419b2e2834128c28845f516f63324eb9157e19c520003422020089a3692004114004001004005b9809c2894325c1001296e2ed098ec002171c838d24421604129628240a73a72cd8924b0081828e000ab00000a00a804104123608015686c1001a440d1644ba543bc48014969af1c91fc38aac79b1f7f48c5b47e3c74224130113d5a3744d4114cccd5903ac57784431ad5436c1c9fa0afaabb0a036e90268792da81ef09096029cee28304224a83d71679333744290785b05bbc59265aefe1573d05a59b78c3fa44576c8874fc9db0812e271372ebc8a16dc4a9d610e491cb44f6ae59bea5e5201188050604002002800100100009500001e8253a0c931130f1d723663a2c23229393c9e4050820dbb3950c32620ac565060d5ded6ee55c219d8ba06fd50a29aa641a08ebeea18828400100011200020084a001e0102a010221497127a56ad5e319413549013844510c03d1b400ec60e463fdae1014fc1f2b90703ae46ad91b4c019760758bd1af1c9993e92840828593348081a221818900986003b688237253228880a6610466c00116093804930d655d590f09225fd55e6655c6eedbf478f82010e9c1c63d75e4a8431aeac0396dc465⟩,
  ⟨[7168,4480,2592,2320,352],[0xc876ba9543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,324],[0xc876ba9243510],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : ∀ P ∈ p15.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p15 (by decide +kernel)

def p16 : List Part := [⟨[7168,4480,2592,2320,292],[0xc876ba3149250,0xc876ba3149205],8192,0,999,108,0x155e38b8440bacf0a0c6e8ccfb393c4c8b2000ad4091109a1ada8028093700fdb50846ac04145250904159b0673381410b80fe76764eb3e580bf8456097d6bd0e2fba9b280200233020642c400121030888290c00042549b10963858948060235be0401d49b93b84882a4e26f2cba0000040281da1b0049183d04240942fd8cd6e24c4dd22a300d5ab81af4d4e8bc1edd1b39762484346ce11561b7b81604e4cea832ea9715e8882f6972f92ba1d0a4684d0e3fbcc4400b21d31d7377dabec178442a940bd26764047d595e2940dea5e54740c067a680250760b64ecfd7b4cb1b46f7f736eb80102001181a2040200840800007526c0b6a5004837c583356e4c817000496c180c183c9b6070d505144b5364a4850c8808a52947dd840008002c808201040080000880ac9708f90662818238104d3651791c8129c15c1872007a6b171716c48c952fbef39c998fc21d6487eed31885bb730187430394100000028e7600000066838600942232864185780ec517b9c5e240c9ce091bca119941e600890e1fd9a1ad4⟩,
  ⟨[7168,4480,2592,2320,262],[],8192,0,999,101,0x1e11e94b7c04cc4ae67fa28f890d4482e812c82438329050ab0600588018202484284201480360e2650965060103d6a838ff4c0c07b38a6b0b35513562d09d0c02004008100002a0100915031023c435192830c0366e9417745a492c5173fe3b518bed2aad04c14a1e489010900a2365247381d10d01813b632982e4d2440b9597a1b62ce534422c9d076ec30849a16412502a842cb39299ac3d86d9cb711efaea0372a5110f71dd929f340c066d651388c5627dd8a66586069033a054c959e6099550b35ae918604d7a9c1bb01bb0d72430acc2307d100004004010c000000220000429424ce91831d2ec8cca188844c6e8caaac9c34fc06d0393006d237134120a7114d9f915340088000924088100a04055810010305c208e1ba3c031a912f718507fb0b0bdc21a54c50a0a94402485adf10e2c79daebf119ee20401020189041180a4059023941bc14742a29f52d280122c00786f121fc5f6e179d47d2f90b361fa1e6908e948438ff240785⟩,
  ⟨[7168,4480,2592,2320,224],[],8192,0,999,57,0x1a8e30cd9b0e5d744492d4f824a219c0108580682020c0b48dfdb89a5ddd1113b3b4706d006034414513007c85e44a18761de00482a52a01174822060228206881e09884eacccaaab2e0f348c89b448f0876464e0c864171a28943f3bc9113e8263a78edb27c11b09414322f895ae5c3382ae9c8cf7f37b9e6d110019020e00009279413a082686b3b51933001b111cd44451a215026001001482420c4b4c2aa19cc8f9c0e48c02482230e0bdf782140b15c208aa8008000a82e880a8db6fc03081aeca233185b711e89cd2eab48d4⟩,
  ⟨[7168,4480,2592,2320,208],[0xcba9873546210],8192,0,999,49,0x1cd691b325a8d0f4310160f33200437a0e06274b0f3e1909a93394640c3b1bb2190a008019865112699b621069085b961900202420840c9d49058bb0783537091eb14d2e290e24653b70fd29cf4e4637455c4ea0e981f70f1001442c4416256224056d5f1924a24690000040030007e30e01d40e00c9e6408410840a05758389aa16a064a00840248d852333096847c0869902d7e408d040ef9082203d400a2586e460569027f632fc5acb43a0c51894322f⟩,
  ⟨[7168,4480,2592,2320,196],[0xcba9873546210],8192,0,999,44,0xa27d62acefc40000ba20323f64844d1cc3e2db70acaeaf0b2b9317140800221600a72ca0c686807239042036941a50608006a41a38a3a0355f86605188a4a421e4d3633cb49070740962802214c53163dd6854636ca060184f381a9c2bc20402002801da3f1fbc0d2d035c5900cc0202049c17a2082b0085800618070680c98214af2273c4073ec465e80020805c4073e5c1383988049a6384ea15a9c455238⟩,
  ⟨[7168,4480,2592,2320,176],[0xcba9873546210],8192,0,999,21,0x1e9f91c402404be197180768f8f440c011e168ee8d2138c5a238177cf6db3202a700c2209571cc9402eafac18b4005007894c9d2a6010592201904d1243640348d31082040a0e517c1a2e2124⟩,
  ⟨[7168,4480,2592,2320,164],[0xcba9873546210],8192,0,999,21,0xe27f9a8a01a00f7333f3b1d93b003003f42791b1be424b086023a1bb2c4e4e4847440c84b57195293484bd0c310c10701d2b348269840e0000430989cc200da7e26110402130298daea392a0⟩,
  ⟨[7168,4480,2592,2320,148],[0xcba9873546120],8192,0,999,19,0x3da21882484f005096ea041b608123a498084b24401a23d849920e8bec278a8048e9ddaa0171e37e9010011de36b9f82b5c300005395438ba8668f890b00ce15038157d5b9⟩,
  ⟨[7168,4480,2592,2320,134],[],8192,0,999,13,0xdcdc1d051115517a118412a1130c828a976cbc1a55d8a35929271e50011652c1024d0114574b39b7820c441a3eeb27⟩,
  ⟨[7168,4480,2592,2320,112],[],8192,0,999,3,0x7ab515ab6e4c15410398a1⟩,
  ⟨[7168,4480,2592,2320,100],[0xcba9873546210],8192,0,999,3,0x643518a847ed6115c0114c⟩,
  ⟨[7168,4480,2592,2320,84],[0xcba9873546210],8192,0,999,1,0x1744c58a⟩,
  ⟨[7168,4480,2592,2320,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,52],[0xcba9873546120],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,38],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2320,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : ∀ P ∈ p16.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p16 (by decide +kernel)

def p17 : List Part := [⟨[7168,4480,2592,2128,2060],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x98b654ca73210,0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x9b8c546a23710,0x6b5c429a83710,0x9b8654c2a3710,0x6b5942c8a3710,0x98b6543a2c710,0x6859a43b2c710,0x68594a3b2c710,0x98b65432ac710,0x6859423bac710,0x6853a492bc710,0x68534a92bc710,0x6b5c743a29810,0x6b5c473a29810,0x6b5374c2a9810,0x6b5347c2a9810,0x9b8c546a23170,0x6b5c429a83170,0x9b8654c2a3170,0x6b5942c8a3170,0x6b5c423a19870,0x6b5342c1a9870,0x9b8654321ca70,0x6b5942381ca70,0x6b5342918ca70,0x9b8c546a23107,0x6b5c429a83107,0x9b8654c2a3107,0x6b5942c8a3107,0x6b5c423a19807,0x6b5342c1a9807,0x9b8654321ca07,0x6b5942381ca07,0x6b5342918ca07],8192,0,999,356,0xdbef64c77c2872184d77b674abd567dfabaef27e36462f7c88d946181400677d0a023515d55f6415526180080d045302d7c05a140c0544a529411f11026978092230041098d3c041441460815c8c33a29442446810df3aa09229b80f408198403a032b15090a800242d108542d80d2b8367200a9eb2c9030880208c59432590934020c15f6151a5c83a7f03409fe7ccad0c16cc22f9f9f2e39b543b6c73b70eeb31c727e0c7c18f8cdcdcd42b64566ad02f42652212a36a3fa48a828195a157f1146e693bdeaa9dcf47782c25bde7db28e75288cdb806eac1762732797af5000020a0012000963010cc0d510201020912043a08200182c101594044080c3c000808010c4080110000004202f91011faaddba20c80833528404585856202284545d822126faa60500631240f846b0b8c12d5a02f581a7b16fc52505214c9cd298fa61172aea89a3c42a43185834fa67504e2203c82b0020316d305c041377a88aa60e9a5960cf08e6508fbe08804401c20020808fa4a4222aa1c120110020203092303100050477020122926c02b00e10f8d00e600825040251622123916946140534ac0c41a24d1a6e696830609020eb0b2c2082dd0c820827902404c06682fc71725ee484839b62c2137682af23c8cb920d174a62bc73e6d8ba1473f3cc813efc11dcf89642629fbf0791051089cdf02537ce1b7c8d78407a9e57dc65db13939e03ca42acdcf7382931f4e6479b041a02ff3ea5bf83d44f32a282218fa4a219083708f208fc38b802a38cd9e8a86188556233877126e0a005804e0897efa22e0ec7e08c2208d59a491a28d74ba561b0a9d0259c4bd1c030403078775f41a78c8332941fc7bed4b290c905994202104c7552055a0627a3b5a0d0d4d30f2027b5529db05263ea2ea682800c4a11a97b3d972c6b71564c35257bae814c13c015deb5b24dc47894dafadb20bd3951fc96790414fd1266f24f561f22c91aac7d3b81c9106a17fd28b74f2f216d32db87e47f9ece800b597c4d189b162f269f90182b8f4f2ce52f40e554ff7fccd4b162179157c8c575982404000422840000000200100044804b000100000805080000000000020840082000129003c008405200800078aa034024940b3f8e8895d205bb95f30a9acecd6b718a6319a2f278bc4e092749c9fe425fc2015152d7d654e349cbdc6a10334be50165c3efaa8142a4fdfec208005817c566a4c033f80788a4d0f3e94f4425b7bd24072a164431120715d227cc2c554b605a6826124b2d09598240820ed65bb66c1c077bb249b052062a439b09a04282f964188000180c240058000120c0820070909a020c010b443039410212000b6a9288010214b1c02a2450000011012c5350f4063432680dd8a0e0a1c56034f2185c12a74b90184baf5ad2ff0150470925ce3063145510771dd6cd40e10a8ce682cba88050c24732441b0a216075d078f41908049ef46552a4106c05c6ac084a0e5419a259bd4ad494fa59a45718a1cb3b53a1411e8b866ad6fea3964873c01a316784b3e3af83df33496f6226584ffba8844ff17286aa7083b401021018604e0204282603201c14110008680853c1b0020502830c4913060484aa0110100240a21411107100bdaa12ec713908c31538808ddc1888427b595900c3e4b79e2010c32064079593351e8c86e781f1566e89efbc80e4b4a27342f03dc0c250246ea49946f5fe087cb0eb4e0b52fa3c21085683505011200de264290693832934027ac42daad3b99453b2d4e1984496266d6f2c4e76b342c683124355e87e1b40454c842d50d6a0d3c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : ∀ P ∈ p17.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p17 (by decide +kernel)

def b18D : Nat := 0x264f5a2ec6fd1284542116b8868af6d59b8d95b148f7ad5f9d500333f6012dffedefac1bbe6220258a1b30e00281e5199411282980a2088100a1091b708310b181653e02066000b0101100fc10514548008043acac420c48088a628c0a9ee44babde18014d8480ce5050061330694020f9526035550220199895dc6d1be75fdc7fca79a3aebf3eb41d53f1db4a8564fc90e89e9fb6c220392d27132ffba4d4607d6cd46733ddaeeb91dd1c5de719d40d7d591c96b7d0e644de246ee9262ddaa9e2e72f833014010144b200802100080240220000806041c40100a040000140418401dd220230010054000048ac505ed2483a2860085246165b3063ac03900405c0a93372909014012a0402aa995758a5298cc06b85b9184030c8b513a20a602a062ee01600086f4a2418ca996ad068a5900250d33d11b68293000925d8860eb2063126a080c0c802503c85b200250a0903861822a8e122000249f0a586a40c40000880448d18012d0801022165808cb0e8644093ba5cbc000034e0a8c2d23d81b0c04b490362100b4844c12de42845b002ac2c337abd826747aeb73f71162f1064ce638c3e90a4c571ba48ee370158c4d002a9e909e162b2862746f5ee2ba2de67df173e0002fa6a8b8e7a1ebac588470f348046b9808363e3e207884b47552b8981af1930078b991b1d597fb9a55f8168961241b59cf21f2a987b707128d383d2c95d24de140bef412a2c10fc4a0a6c1b66955870544b908b248355c0d08493a1ce84b9a3f0e37000bef1692a14dea9d62825c421911495d8e9ffea0615cc0f6e4a6d6264f082008569efd92a66d94b6c30a9d118278ed17457f71c992dbfa4d3a861f548dcce11633cac2638e028441180de3893f47ea37ff9c2c28e51f5941ae288ff46b8452bdf919fa2fa3b6c312c6e5a99ed7c821271ff3e90043080009102000080001c2200411000080122001000002020000082001000000040202084032282018115c958003180431418299480825827c1961976725998d742c6aa48a22b37a64a1b686b108bb6f8011519f1c68066700851ea2184e3dc2011a0164b320778e214a330b8d6a5466e0d648ac344f2789faf2618ebe01b2941e88d8e406bb9a32c9a07146e246c0807ac4513e3c83a52846725960a0c0300040010402170060102001001044003441000fc447000a4a90b80442021c860600408000440000c90645527a941db2bd4b8288f890067967067a034711889088407b6021b8473d24474382827d13dc7a2dea6306022c18077d931aa0050206cb14c0e80124444128134e56b58181c1f24823b2e15294fdb5169594a541a49292b766c733229da2267637f9624343f09c6eeb9d92046a57e969747e8d7b0d08100300082430486249803580dad61002000611282302103304a19500110e462850005801856c5e287d9e52006024b09242f043402120d81baa04d0e00438c80f01015b3c000208c572f0bd811033747ad128dccbd6eda3dd822baa67ab6395da77a69a5c9b9f376344aa4e4182559186e6ee43e61051f7c59fa8ea47510b03472080b21410bc19581e207e7eb3ec018320c2c77fa5a8c69800c9ab1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_0 : Between 10 [7168,4480,2592,2128,2054] 8192 266 :=
  part_spec 1 10 ⟨[7168,4480,2592,2128,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x98b654ca73210,0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x9b8c546a23710,0x6b5c429a83710,0x9b8654c2a3710,0x6b5942c8a3710,0x9b5c726a13840,0x9b5c276a13840,0x9b5672c1a3840,0x9b5627c1a3840,0x9b8c546a23170,0x6b5c429a83170,0x9b8654c2a3170,0x6b5942c8a3170,0x9b5c726a13480,0x9b5c276a13480,0x9b5672c1a3480,0x9b5627c1a3480,0x9b8c546a23107,0x6b5c429a83107,0x9b8654c2a3107,0x6b5942c8a3107,0x9b5c216a03847,0x9b5621c0a3847,0x9b5c216a03487,0x9b5621c0a3487],8192,266,38,315,b18D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18_1 : Between 10 [7168,4480,2592,2128,2054] 266 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2128,2054],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x98b654ca73210,0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x9b8c546a23710,0x6b5c429a83710,0x9b8654c2a3710,0x6b5942c8a3710,0x9b5c726a13840,0x9b5c276a13840,0x9b5672c1a3840,0x9b5627c1a3840,0x9b8c546a23170,0x6b5c429a83170,0x9b8654c2a3170,0x6b5942c8a3170,0x9b5c726a13480,0x9b5c276a13480,0x9b5672c1a3480,0x9b5627c1a3480,0x9b8c546a23107,0x6b5c429a83107,0x9b8654c2a3107,0x6b5942c8a3107,0x9b5c216a03847,0x9b5621c0a3847,0x9b5c216a03487,0x9b5621c0a3487],266,0,34,315,b18D⟩ rfl (by decide +kernel)

def k18 : List (List Nat) := [[7168,4480,2592,2128,2054]]

def b18 : ∀ P ∈ k18, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b18_0.join b18_1) (by decide)

def p19 : List Part := [⟨[7168,4480,2592,2128,1312],[0xcab6873459210,0xcab6789543210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0xc786ba3459210,0xc789ba6423510,0xc786ba9423510,0xcab6873429510,0xc786ba3429510,0x6b5c429a83710,0x9b8654c2a3710,0x6b5942c8a3710,0xc789ba6423150,0xc786ba9423150,0xcab6873429150,0xc786ba3429150,0x6b5c429a83170,0x9b8654c2a3170,0x6b5942c8a3170,0xc789ba6423105,0xc786ba9423105,0xcab6873429105,0xc786ba3429105,0x6b5c429a83107,0x9b8654c2a3107,0x6b5942c8a3107],8192,0,999,240,0x8e332783347b4f87ca0f34aa027deec92fc8a8cc6a1022d4afb6c21f4d7102b4c0273380aa611f06a3ee993827a42842502c8bb5304b00479c2355044d4b07c0cc264198802100106645100352a886d210408c141a1020d822cdd0989c4a084d31d8bcc1ede44d576287d71334194d3e87ea8ff9a69f97b9679881760b275184d68fb85c907f5bb6fd823e3515d981e4f759e9c6e3024010200000ac85000040610a08b0409c0900900840844000040082020c419e4751c8b0110a77659112e013490b6330ce4ac5b14bbe2cb8da11acd010088e4ca98d103097ce131495b24db761e6da2cc396791ef67a771cb103ba83000000034820048c4790008800029702641c3112c30c10bd084b0814040067f04b84331a2a6310081c00bf1448ec10c1ceec18e269006590f6a8328765014f9302691e873b9fb9e40022c9f4416174e20d1b1ebdff4d1fcca4454dc029cac582a2e2e628df8a4fcbb251f07bcdbbfa114c10e1109cdabfbcb00895b512e42b34a9e05135220044193d0a5a6900d08e24bea06a6798a265ea9e0d111bdddb5803a222dccbb28083701586f68e109f5e70562403e8e20d5111678d7d880a591e46927b09811736031a5a2b80b4eb86174b6bff484bb34b47edbfab297bec65d0f0b1c7fb9994f7570d58ae9b99b118be66368f6824d5c645028f28436ca1c4d1eb4b8287271b9fab6fa2416af5c119188800460034000000104000000040884020600082000008024100011242833063b01e81cefc8948b971056c19668fd298261d64fac389a64fae8cc220437031e3c196e23d0b220256013d059a11182c44955607d426b7d04c04801770b8f981bf2eb40aa1199eb80d7739c7092d11599f87dc802fe4018003149200800068e201010600400020002e2208a1044d0008104120493c2bacc86ddb14ef030c649841edbb011953d084c10af080b6a7e3a0d180867650232cc96a6e041d5e2a5050aa4802ea50d1f61ad1b2d8c6482e1a32845000d413277983abf0b6c8069f8e8b1678aeb07f33301d866b63815969f01d0400898142012040200222094051000420401021222830420024014980a210a1047438c647019ab19460a208656a1036a7089c118d8830ca0e062189c581ed40687831c48005a69b0bd99806dbd13a5b7d0df18a0a049c5646f0585a001317e60e810889c92477261d0a6f9f0cea41f40b1de6b02197f⟩,
  ⟨[7168,4480,2592,2128,1284],[0xcba6789453210,0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0xcab6783549210,0xc786ba3529410,0xcab6873259410,0xc786ba3259410,0x6b5c429a83710,0x6b5942c8a3710,0xc789ba6213450,0xc786ba9213450,0xcab6873219450,0xc786ba3219450,0x6b5c429a83170,0x6b5942c8a3170,0xc789ba6213405,0xc786ba9213405,0xcab6873219405,0xc786ba3219405,0x6b5c429a83107,0x6b5942c8a3107],8192,0,999,219,0x73df2ee6b4bc17968421c496179d553c540e04706014228d386469a0a30004250a482034a553c09984a0051048800649b3024ec0115364eb9138630622e2096a558780c20b7d1cb0081134010030206555100642f36bb2caf4e515b4d82361059e55dd9ac35620eb26e3ab5a40379b25e057fc0370c52071d082202bb1e6ce59dc47bd98ec19c0e2790102741508028888404614a02980880808800100904c0b21c10502e1819024468e8aeeb2850460f08ce8bc648ab089c1327c0a82055223006208aad451985808608472180dda90495369248249c050298384085283812a0ccb402822ec007182744042083209e798e1cc2258468a35800b1214409728ab0062204e8063e126b93ec20c61c25a90f424e5fb2c92c172671003db6410cab8197538c2687ec82301ba3b707d14406193b74d2179f118d211c32b5dd8525f1a12800f67b22d65e9a069fa495b3231f0754ca6b5869a58603555a6332c4221490e290c416232e3e19a03416961af31b33d46e3821681a696c6c832d968627d37b2b15f6d94e4770100299a98d26177923138d8fcad7c53b0e08793f7fbc51ced9b2ef7a5a8d76d986abf82a8acd2828ec337c6874ea92556ac9fd2d60d1d94020eaa91411c4873db52a4e609e376f79763e4010000000008120000501000000100010040a040100c00004300717304d986cfd2a50593d02960e884d41b0f774ba71c5e6eea2110b0e2339c3f1fefd11655e2ae101e5471820acc393695810f5f5201ce2569075ee5f25212eea20282e5282514c013caa24985b0440fda0643002a01010480030203082200006000008249009202a8400c01840267108088514802000594b92a264147326624cc0c052085661483762051474a398c29106232cb57d684319b55c61b4997c51c0b403081924ee9a0b54a90ae588d2a20c2b2277cecf9c8a03e34721a4747edfc6200646a0cf2614860184187444436a10234300e44084010a28210c1972312be013382433814c700520809c89919da2610b378200899e44c6c346047922748dc54820123297461bd165e805effdcf9337b3892ba3c912a8c9118a8d60b25008c449922ddc421c08904b547bc9121⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19 : ∀ P ∈ p19.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p19 (by decide +kernel)

def p20 : List Part := [⟨[7168,4480,2592,2128,1072],[0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x6b5c429a83710,0x6b5942c8a3710,0x6b5c429a83170,0x6b5942c8a3170,0x6b5c429a83107,0x6b5942c8a3107],8192,0,999,233,0x16aa47beaee3613c1ee06577d97a7baf148d700b8ba2073a483f748d7330668aca811949b499004e043000413b9612d1858011a06551610001f8224c8292b2104a24b002103d43b31f6224e2143c3c070f4c174f1dc6026b6c3a984e44c13950fff409ad89c0511bb8c44b428f50168ec85d94a18a4a7b29f59ad20d3f54f69f58065227fee998b5ebbb0f7839334b86d89692019000000208481000b9002818300a0a4a30c0601041054280120023028620e28912d958a44d81280b1305ea72d0e41f0cd25924028d26c7e6425211238dd528c103e0919cd0b1017404642381c04268268743ba6c84107b4d9518090044048c4081d044f300a22448057249100324e80c0248a400101063e24908759155881485046c040908b040805560050350e098078ef022b6cac3da0ffd7024760e4fc39ac49ed73d9eb9a51d2afaef4589604288d1a4873ec8be732018921b37222c460ab85b7c36df5920ff164c0d5a7d92205060b5210a77c1b07d902e42fb4981ab33c6300a49900658f4641da1558cff41ea6a71df84a921178ecc735c230072631a7d870ce3e73f3fc8032bd6abbdbddae0c3249021a8782138f383d216bd987875a0572c8201973731153b772a76fd14762e988984038c77ab43357da1c84aeb9f7c20e88c4ebcea99a4fd76e87f5c99d343f0443f7dcb7e48a52cb5c000001000006000002141030008400000080082000041260000001002024a1fa35883875c32eb5c7c6be1c39a8462148265cf4f40cf395f922a54fa97a857e82292aee22d93194861711804c14e70266a12258b68235362d02c6db2333100239157530c1c63f41474968dbe2a608a2a5e808818113080863140c0d804010016220804a314ad00454000401028b0011000604795a025441a13fcde44b4ca191d0405894e054729d5d028818e208404c0dc96210cc6898a613062100dccd53280be0e87c62c7225d3ccb992046e3b10a6717e5dccf52a72a1ec1ae867a55242ab28c0bd488fb98898712410101128530406b402e2018004b26204481a00a42100d8620d800c445580314220d61c18019a80cd00b10040a1810079a1ad6000c87820281844136124980a1c54a71ac8a6014884b5311cc04085d85da28834cb91268ef2c5a4c8b08b0cac2d39a1d030e58369317bab5f584aec6bb588472c58⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : ∀ P ∈ p20.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p20 (by decide +kernel)

def p21 : List Part := [⟨[7168,4480,2592,2128,1064],[0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x6b5c429a83710,0x6b5942c8a3710,0x6b5c429a83170,0x6b5942c8a3170,0x6b5c429a83107,0x6b5942c8a3107],8192,0,999,261,0x18c93394951b6bdd25b7d9fea7bf6749c37455b10c4656cb9e0b7ca09fa2b2542802cc7464c1489841c8ae685b5402688530200386005e1a6689214405df9291086bc9980011a4331111b28c8d2555281bc04a8780cc81082ccb12c045d1002817bc9424ac10a77d6d14b1f8c2507b5dc4fc915e9d04ac770d8bac1712db8206e231a007fdc9a51af51fd5cfba35d52e5331d0f9ca573a878c36d32b3902a704103686f001201096c45204801100024d000a026000110093940000c4000106181029088052761c7900c06b50465747a89128a7c8e0a32409424dc958041e13c50972311b38ef07fa904469749f1a21e504386844404042945b12e11480f008041879040416cd0060401265003c0100639363952a69068180f864e44e0c70d0102009005446f0848c3d2b48d4c80701e06004e0460ca5c341e038c08d8c10007a767836bc45486398ee12b5d000242fb75656599f187244276e15af2d67a29db156cab593082fb58d21432538590d7d5528022c4e945a0e8243af0f34d6b6c1889e0948ba8c42177697e5d498b138b6103ab78a9c67fc8ac9c9613762414d4c800e82504ba3e5f55042816774b8179eea1e3828d518d868bd226f94580124030d38904cf8a154c9612d0d9306078f674625050faa4893e54e793df70df0dcc439a29b2e44487ee9aee0a9a703c517825cdfa9df31cd83d3083abae50a366f5b18232a526d67d38cafc16d0b4fbda91141e660a8634850f5afe6d4334a38f705bb795b76288e611a239a81460040200c0000101400200000001000004000000208010400202a001400010040012408f298f3b16d11d20aea59cc15d2a9a81933669870d44a68a0071c2a010c4732c4d40c9bc71a9895e6242858cac2c2c2812a7f1c6d1810f1d410c88d1885837b9048b626c876589420ba76b7bc0a60bd10a332612a14c755050aa08281505a36711210000ace0006010200021c000648947000410021712a10204008088804086a22253ffea182890820080cac183f8c1b1c7cc8b33ea0140354c06f8a191d8020a730236dad0c32a623bc6a59581b544dcaa35de90db4232452878c7425c9f6b1c45851dd99e5a2d9ba0733280d8fd7cfcfe86e3f91d53d506cf1f8588b79301af58a08604b01113d42080010880208644c4108810000084181141121000401efc21442001402e304144b89ad30adaea8d009e0813529ec9532044670430e87e0004b113d4a4e86ab491611220b64983083514a6220000cd457b8c7c71222c04f0173a42617a8c2c50d8567e9ea582e2ca7724065ee03976aac7ab9029a583970073459c71⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : ∀ P ∈ p21.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p21 (by decide +kernel)

def p22 : List Part := [⟨[7168,4480,2592,2128,1060],[0xcba6879453210,0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x6b5c429a83710,0x9b5c726a43810,0x9b5c276a43810,0x6b5c429a83170,0x6b5942c8a3170,0x9b5c216a43870,0x6b5c429a83107,0x6b5942c8a3107,0x9b5c216a43807],8192,0,999,212,0xe63783dd30541eba0a25f3f4b340dd270a16212cfc93f2cefe83ba00b821801a000827308b00e00220383d088908d010003647302c552010a15e4c993988e74300d6547414044462029029b40b00d525c2244eed4f76a63cfc9a93cff57d261e2224d2ec52c5371b2cef0d3898d21e01b93d2b4ff7b00148d6a7061db287d300226a4edb828000210040040a840c61b1464000209807203028078208c1086242ea51c42219a4020229406301e35090540c30d101831c1200704d0c08c86425c0a420218606189a8c0121d0c10952183c970432118a01821fe0b14200b201017b18960576200e1c31c100524d2029244ac55401c401c4001d0740402283888582002ce28840c82c480d84db3226d2fc4c453620ac0b3e7483d57f874ee9a652957f4bf8b3aa2596b2d2fd6a3460bc259a62e70f834a54d4510e74e824041183e8720d3ce41f13083cfcc0080b55223a42826a7f034744eb78ce55faff4d0934860b6f21a8469b12f55c334ec056c7ca0c1931e80a4817034b8e5acc3f3a8ab4e842dc4546d73e0e3334d7780c497e5aa2f6996b44b33b4c901b12f95ce96493143bd871ddea1b6ee8e953f5f7e88f9a05977dbcf593deeddc08744e1673c83c019b779004200041020080d0000005000000004101260101190a06010000460cf9824f5c2380f235160ac74748f921a4912164005d8085a94ce30dd18ca81534239e40a20fd4c31eb482992a6080f02152ca34b43cc4cb4b4b105215fe7ea4d75773d38a8100ca60045096e50e400020821140c56850010e40400b0228034010020441000c0103c07761d282c211a810776018a92c47005081024d1b1bcea3050b0157cf18156c2038158498d18990c0c1c140a74f90c3bca18196d4046e101ced1caee5da44992e8e73cf44119d72fd657819ef91810a90229b14820104c82449574080249e102022e91a9000229302000020d002a0caef322d3a6a8b35d1b00e912c4002009169804bd387eb004644f7e86f066cb2a69ccc054a98a894c6294edf5905a8005f97c18f838d2d32d42f0d087583a350c4e5f2f1467e1b298937022⟩,
  ⟨[7168,4480,2592,2128,1036],[0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x6b5c429a83710,0x6b5942c8a3710,0x6b5c429a83170,0x6b5942c8a3170,0x6b5c429a83107,0x6b5942c8a3107],8192,0,999,228,0x4d51aa877cae286f27449fdbcb61c7e2580881a45e42e99c2374a4a9a7e4dd0f22ac01f06443099c58105e099488e6ca09a84a4788c824f1e40000090dc413c0c982c362181248050290108342244b13067058a060294da652a988903d3ceafe1487c2f0a5d790182f259bc5b45d7b7c2594791d8d7a0b559f4d096ac2d9b98456ddd5265d9991e21c3e521f6b2f4202080062a8001023004288b12000d00040308e0080200340040a41488a5f5491d1569c09806ac46088d520eb8044720120ace8826c0a4a0b7154945d184227a00c9d00344e150a2f808bce00443c1a1c1c51452e2479d8306c804acafecc1905514242022c5b98e13a0661508940f2585400206cd9345b534000222b08c08952c0080451881318c86043c0880a37cee6686fa43aa9338f67a0d5aafaac54ab4c9c5e35fb2b279d6d080ac4cb408a8d9552be086c8b00c9583b25ec0486783b0bd628195d0e325ab6401c6122f0c08f32035fc2421d7dc976e2b3799b8c12c824ba9018188c4e09b3423e81bf8486d7c769a8a35be1c48364e235452c0667c5e3c593498f08ef0bc194333c58c5693593aed17e26467cae158dc8a3c4e7956bbbbd0e6616c1a554a6701fe0912b321f25d1fdb0b2a187f19b8a7372513fdf756f891e2c3855902a75e6be6fa08636fe09a3c17604c0b000000004008100501120021040000100820c0c424000094020000100d214a261a0762d187ae1c540004ce801b29200184956946819c01685b2f15a4319ba689a28e295adcf9408282c44112388ac2e64b5015a1cf4ee0cf59eabc50d328208b3c4d29cf50f6183381091402500513197e404208640030642c28019010000c041019a900a0020118404145a0e4000386699458b91c2d7906a633632d22d0402f10718aec4a3b49851091f335538209869a13d6e443cf66b039c80444bb58d9da2290242a4c1a4ef74efa518de5b53011b7b12de1b18f59a9a6514b848e34c7e805e5869fc040c003423024816608c2840113c2c2108e48450808008828210492338250c2c39c9c96e0805356212800104c100a380e640de249048b82ccba120a8129d301232451102a5d9a14818ccc4ac0c0b146ae3cc22a15503522e88a40112dec982c4da2e4dc40e98332706467a22649068ca8a0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : ∀ P ∈ p22.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p22 (by decide +kernel)

def p23 : List Part := [⟨[7168,4480,2592,2128,1030],[0x6859a4cb73210,0x68594acb73210,0x6b5c749a83210,0x6b5c479a83210,0x6b5c429a83710,0x6b5942c8a3710,0x6b5c429a83170,0x6b5942c8a3170,0x6b5c429a83107,0x6b5942c8a3107],8192,0,999,192,0x17297e02bcb0c94fdb7319bcb754ea70d74d5ac3a53b75917ca80e00824b605404ed662d5f90f5dc040ec2e030d2c384011201516d9011a9b20290400069082300a129088f213068939a916f2b7421a6568a32453c83983bc4c82e4b6eefccdeccfa2d388f0f009328090d7b0733f62a638be20e5a87427d601020282806000004000003c40800120010210474411c22954390d4c028c73a0b19066c0b00b12cd3e84683889a631c02401a438430841572490648296596c01146ca6a012c414804d3f2008340a908089016420802682a2067840827641a408224018f689e0017734f8008155100818b9043c5088160a47def9470fac75e4716516c76e9c0eb452c7ae63bd5c07d7be8366921b8a30134c0cc94ea63b075bdb87e03353b73a1f87ab94d806704f4853b216d33b18e8a0d84009081600cdc01844a068c4de1dd6a5258a04d086691706ee755081a793d237bac62a1de99b52643c69122f445c2c8a2d40e775ec73a5676b04dc4eb4e5272feedd8e34a65e6e757bf657827f85f2c36eaec4c22e26b9f5855f670c06b75b50d931cb43c185c30004080000800080900004202a10180000000000080cc120484bd7b1f073e25a045cc04590e3851e7fc8ad625642220ba1d165cd604c80286b110a9884abc600cc7ef70130711cd827b0e06b73646d070e4090c9d121075e3f9754f391f0065d1001161618100048a49000200004102921341082080840004036c101840824864a6237cc9a9960c65c00c8113165896a1a1ae060a0667b214a01019c91504c12548a86614021a0faa6028e41dc9b1edaabd88ed31dbfb2a5a8b333cc3a1b5e92580858482071800000860200b810206000391c010080a22111f2a790d38638d61d60c50006cada86b500012c60674914acb192a9cebb5bbc43d569df7094562f651a2a7aefb6f667a20945310ec20fd72138b0df01210818ffe6d27f846711ca9⟩,
  ⟨[7168,4480,2592,2128,772],[0x9b5c826a43710],8192,0,999,46,0x1105b8fa93fe808071000468b8e411ce2656a2ec6833ea78145b57c28d10006000408aa99c62c8ad9ac0d9917902004bbe486d05768000da42828e59f9a4223a1f4a60c4a58694d57530691827d298a401ae643334ffe5a4bb95255e375cd288d28700004800142079460d8f8f27b0230cdcb4184bc430125529511a0002280882172c970c48840321cd5ac6b1650caf3011810106172b3003b206a08c529de0d536842cbf30c2⟩,
  ⟨[7168,4480,2592,2128,518],[0x6b4c219a53870,0xcba6879453210],8192,0,999,12,0x9ed00cd31e220401008f84f70028e5acfe4e9a135e193591ab3082b2c40df6d81022f641aae18e431f7d440⟩,
  ⟨[7168,4480,2592,2128,304],[0x68594acb73210,0x6b4928c5a3710,0x6b5942c8a3710,0x6b4928c5a3170,0x6b5942c8a3170,0x6b4921c5a3870,0x6b4928c5a3107,0x6b5942c8a3107,0x6b4921c5a3807,0x6b4921c5a3087],8192,0,999,57,0xbb478370e3cb564b80040ea10136420ce480a9414470d82588670458bb3435298e007480840080542088061cb0b3d5e638898c1c4ba0c49405400c04b000b5385d399c01c8a0428fe24fed48658612c907da261dfd15516800a5c7f908480c796a780164786d3da03cc8948cf2136ace391256f3290e6fccd00421000002004009843400827adf54919ddaa90c8bbb1890848cb165b001030002511455a70a740ed05593718f3a5a031062fbc057ab7a1b1f1801a089280100b258248808fd3f9e832b2c003dfa24374105e33a5aa⟩,
  ⟨[7168,4480,2592,2128,296],[0xcba6789453210,0x9546b83a7c210,0x9546b83a2c710,0x9546b83a2c170,0x9546b83a2c107],8192,0,999,38,0x5731fda7e5089e22c201c4043083fbc56d28f63de3ed3b505242830034840501d282cb8788a468d6552c004806294c9b875532ff38811e732a1109a788ed04d11848070452a9873fdd3229a4450f11e49100000000091189a8d7a074c5e4662e7069fd83462840400085563af6801121d8c028b6e5918a0241041913d0c96b828b6240c8090f7e80afe⟩,
  ⟨[7168,4480,2592,2128,292],[0xcba6789453210,0xcba9786543210,0xcba6879453210],8192,0,999,42,0x8345769ec100105ac84914e34945017432e039e44e9757407ec04091104827ce4218c9e2c33008801d026a2db89000402081d11b083d52354d079f88dcd6ec90294b22021d44b13130076a88b4d6345c5a8e85d4c981b2fb7100044008038e9ea245484bd883571489010859d5a820d84c4021b7486420b164a0100a7c6ad9d45559f22002800a41475d1de8403e80e024c4154664eacc1⟩,
  ⟨[7168,4480,2592,2128,268],[0xcba6789453210,0x9546b8321ca70,0x9546b8321ca07],8192,0,999,5,0x1e2800f0e2c80b360cb516162ac20f321d108⟩,
  ⟨[7168,4480,2592,2128,262],[0xcba6789453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,56],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,52],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,44],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,38],[0xcba6879453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2128,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23 : ∀ P ∈ p23.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p23 (by decide +kernel)

def b24D : Nat := 0x164d2ff38db93919ae2d63b0bdee7785cb0067f14c372e2d34e635901cdf9dfbf87d0508d089404a04d004240804311421c9c08044223031040270201089400043942412a00bc100462fb5a209a90b1631042012363e0d9b9948cce1ed04c16b6686b61c62022945c00e301f58dc8e50eece088a959f3b7ecc6de93278f9a31b14b96b9d4703fff42b23f92bd51f6355b33c5304859c111a43b5e9e4686121fc17a553d26228fbe9d9217e20cea23a004814110090884002090020100000a00020800100000020001000242060000004024055b5810a8a2a51ad4542378823cf4810c40a3050ace6e7d9f98bebc08785ff3dc2bc8b83236ba20165753439145895ea9f331402cd05986557ea94fb6cb78a9b8843eeab61ae0328c841501820018009980344288982808610a10282c4112a023a815a1229204aa8fbf494312a87c45de065166654299350654c49e54a2965230cd1edc556a4c9d643a055047f1443a7cfbf0f9e9c74a973edf6773c1033270bff4a0b484e475162cb1680d73112171237111bc034715027030b7dea0437c234113424a412e420823e9b7ee93004e15202ca8120ba2658d9acac017c9a811659481d4bbea08918c70a2d654160055a43301c1dad277784856917a147a8fe2a6104750a148364c91988eca86b152fc956e0350e6f2a0e7b68fd299c32bad7d0d2234fc2960260c6e626985601239372e1610c42d721b53e56ce112d3dba51b03b3cb80a2f8133c27433bf5c0ca3a26bf7ee97b0a2e3ad6bae3a89a0dbe3e30b02f21f4fd12f7db8f08d73a17fc013f1186ebaea1a0c8dc564655401e9f3d10e744400100000100000020100001000000000000000000100000000002040000002040200009f02e92c8db506e9bc109a2ae453cdf008b7869eaa46964b7344de285b453d221debd3bde43d6feab25175b009f6cc942652677cdcb061c0c751b3dc9b0017850afdd32490dc51ce4571e600599846fee327e7ee7401a139758de6690d36876a9f3bf4557c90203acd61408808c0201006800c0803212201000088020002801432490100050a016000140030062326172746cd001e62f0148a4558385f02f81ff54c60409098440a34bc991a81e044148627a4074d6d9074c115c4885978a4442645dd3d48aa842424eb8a81f014f549b587ca35fe35b65570ead31879f13c255b165035a872e40da39b3cf1e94ed7de1a823b88db4cc0642924084a28640884249800019108060080200284920069010002e70020402822a01883c691c6a50691f078da422bee2ea729da29c7d85a657280faa6cc0817531386dd413290d6d38ed102e813459d47598c2476f83748dea22258938754e3c218a25a01471d07858f57a7e5a2101fef089ab651eca237e04b4e3d5decc4271660f8f80bf4acb775da

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_0 : Between 10 [7168,4480,2592,2068,2051] 8192 1120 :=
  part_spec 1 10 ⟨[7168,4480,2592,2068,2051],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b5c726a83410,0x9b5c276a83410,0x9b8c546a23710,0x9b5c726a43810,0x9b5c276a43810,0x9b8c546a23170,0x9b5c216a83470,0x9b5c216a43870,0x9b5c726a13084,0x9b5c276a13084,0x9b8c546a23107,0x9b5c216a83407,0x9b5c216a43807,0x9b5c726a13048,0x9b5c276a13048],8192,1120,11,280,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_1 : Between 10 [7168,4480,2592,2068,2051] 1120 292 :=
  part_spec 1 10 ⟨[7168,4480,2592,2068,2051],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b5c726a83410,0x9b5c276a83410,0x9b8c546a23710,0x9b5c726a43810,0x9b5c276a43810,0x9b8c546a23170,0x9b5c216a83470,0x9b5c216a43870,0x9b5c726a13084,0x9b5c276a13084,0x9b8c546a23107,0x9b5c216a83407,0x9b5c216a43807,0x9b5c726a13048,0x9b5c276a13048],1120,292,25,280,b24D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24_2 : Between 10 [7168,4480,2592,2068,2051] 292 0 :=
  part_spec 1 10 ⟨[7168,4480,2592,2068,2051],[0xcab9876543210,0xcab6879543210,0xcab6873549210,0x9b8c546a73210,0x9b5c726a83410,0x9b5c276a83410,0x9b8c546a23710,0x9b5c726a43810,0x9b5c276a43810,0x9b8c546a23170,0x9b5c216a83470,0x9b5c216a43870,0x9b5c726a13084,0x9b5c276a13084,0x9b8c546a23107,0x9b5c216a83407,0x9b5c216a43807,0x9b5c726a13048,0x9b5c276a13048],292,0,48,280,b24D⟩ rfl (by decide +kernel)

def k24 : List (List Nat) := [[7168,4480,2592,2068,2051]]

def b24 : ∀ P ∈ k24, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done ((b24_0.join b24_1).join b24_2) (by decide)

def p25 : List Part := [⟨[7168,4480,2592,2068,1312],[0xcab6879453210,0xcab6873459210,0xc789ba6453210,0xc786ba9453210,0xc786ba3459210,0x9b5c276a83410,0xc789ba6423510,0xcab6879423510,0xc786ba9423510,0xcab6873429510,0xc786ba3429510,0x9b5c276a43810,0xc789ba6423150,0xcab6879423150,0xc786ba9423150,0xcab6873429150,0xc786ba3429150,0x9b5c216a83470,0x9b5c216a43870,0xc789ba6423105,0xcab6879423105,0xc786ba9423105,0xcab6873429105,0xc786ba3429105,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,178,0x229c6c5cd16a69dcbd4d679be17c0ac4039b5388f6a2c29050184c45e60096788d034802c2d5aa05206061730f03aa200cec80758260143125ec004015228381602120a249feee11886078eadd1762d486bf14b1dbb07a9a2528025fa2e7371f3ec1467d06e808eca97d7628f64388b018459000000470020028001010c0d004858008000181290c01f8c34643ba2035f90ac201cb1a8087c8089895e859a6222d74105009a475b028f0b072a60309205664840202102c09c02056002157049418280420a4432a0810802851b4158f77c2112700269a48152487424f115028f0eab61e6c27f83dce2c47d571cb848d746a439681be807f902b0b90bdeda623048341842f502241022b2a6a2fc75872217b561014405897254c8600e66f811700eb43f800e5504120730734a9f4e9aa88278c8e057d7a0d6d4d94e0fd263170921f78667549a54edbebe363abcd41fda098955217b838ec081b2ff40c3ce3f4cc54738c3665506c42e411befc4a1d3f6e6be3517f799756767297d08428840800004100440008002000020400001000400290d0c824864bae3e26cf3ccf94312804701159c32786b63d13ab0148816e43a5b02b28a374099dd60c5a0bf3990f1c48533d76b96049ab16ba1472b58f3c500726268048020106040c184800208200240028000846060080012c516a263a740104cc024862f6e934a3c46c2e795652636641c21fa8321b3fb4114ce9a9485cc8388f13c1b630b9416bc93aa579fb1c651012cd9995285414b8e4d8512a44314542580011801604a44b41004b42380c4300c73020a32a832865539040668244002d4d0a51f8263ac2d18b245e96986eaf0f3465a2794e2ec4015d044288e99198ff0078ed919d3c3204a8666e5c947edb25e579542⟩,
  ⟨[7168,4480,2592,2068,1296],[0xcba9786543210,0xcab6873549210,0xcab6879543210,0xc786ba9543210,0xc786ba3549210,0x9b5c276a83410,0xc789ba6243510,0xcab6879243510,0xc786ba9243510,0xcab6873249510,0xc786ba3249510,0x9b5c276a43810,0xc789ba6243150,0xcab6879243150,0xc786ba9243150,0xcab6873249150,0xc786ba3249150,0x9b5c216a83470,0x9b5c216a43870,0xc789ba6243105,0xcab6879243105,0xc786ba9243105,0xcab6873249105,0xc786ba3249105,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,199,0x11d687598354bff7a702dad159d5185dbb1a243e6812cb47760090214410c488184c8180998042534c60a8c89924088412122e4c1061de424a4c06bc3a847811410118a608052724b7d348353963bce774b71c48038367ea0fe6301f86dda3185ac982804b50eadc7710ce90d007d61aa31cbd5a55917f20d9daac6f5104052080320000000a4a422a6041ca10161150a3a481000039f6018ed60102a4722a4002a9351c211c83494c38a0c420088ae4c01c9222698f1f8404d4546e90428ca6a029510001b0e9000c330c401004c4409988914ab8008a28202000a06041a288118180833747b4065a4080cc60066203af088af83d3420b840cf70243757e2f95c025f07b180fc926e272aeaafd368f31583480ae8469b10d0c7d7c48689fc0c84010238a5adce372408300ba40b0081d2905390a4644a0dec2aafe4d8a0054006cce2bfc9773d7d233e0400d404e7220b812c889701cc01f1430ef31a04d907bc59de90960d50fce9388e3a1c569496c76285602c54fb2eee39a1f09d49a161d71f429c18a3171f8776b81037c2231969cc0a8dca239f64b1e28ccc7c39717bf5c79e01e3390a040120000000c0008080208102a0000000040208021022000155858f51fdb616a2c08aa834b82f2d37c935c3278b0d2b9de10ac17d14ad7841dc0d592da39020a45388210393702d736696cf522d05db69f20b0bc0c2d68846379c4d160b17022201e5b100120174100011000a6c00a1c15440080382008cc0c4045e8072c3bc0457f3814ac1252a18404009eb482bb2e478706600a88f82ca28113308f81042b1383802e758c17281402441a6858d3cb5ab93ac82a991dac4bca5299c9dd23816bdde8053ab5381870e01171101400008200074401880d312160002156100b6f0a10188c1093c61c8cbbdb910220e1e48c2433533100d3c00dda2666d338bd20fe8eb46ecad4d1ccd455d805d8412461c2077ba2677dc6612d5b7a1d6c49402ba10030e785c578b31f86⟩,
  ⟨[7168,4480,2592,2068,1282],[0xcba9786543210,0xcab6789543210,0xcab6783549210,0x9b5c276a83410,0x9b5c276a43810,0xc786ba9523140,0xc789ba6253140,0xcab6879253140,0xc786ba9253140,0xc786ba3529140,0xcab6873259140,0xc786ba3259140,0xc789ba6213540,0xcab6879213540,0xc786ba9213540,0xcab6873219540,0xc786ba3219540,0x9b5c216a83470,0x9b5c216a43870,0xc789ba6213045,0xcab6879213045,0xc786ba9213045,0xcab6873219045,0xc786ba3219045,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,164,0xb08495881ed6b51be8a78fbc27c63daba300f8434f1064210601da2940e71230768b4a880621c6400202f8a8ec12c21c02518a84508102407d95e0107d4b75aba9c58f6926f5db76d17fd7b5ae5f1ec727aef573c0499147f114c8c98d27220b2c0cd04b8a5220400318000d0190800840028a001003d840023050b9e5cc425c000031982a951453006d8250e498080f26bca224f250441fd78910408786d8220a810125c461c442031b90e6260272a61088a1121651210a1190603b18824061141a10518897602a481acca45e0d3fb002b0e801a1cbb9c32510c6c040450217f9287ea262bd4c5092e1c960f5114801715dfd8441fbec0d2980093816c4b2609e4d6aa8a89227060750230d29d5099e6802067c84122643979a1209f3a82cd19508d954ad67a4d2aaff72792442347749070e3d52dafcca77c2aeae7c4da7ea51c53b6fa70795fdc959a07af18af2d6dbf1bc70659a14e2048beb78800020000000002012001008084010003010000200b4d886b011163c424ae258350b10caa0c6f4a40f71ebd6655ca2380348b6442574968b2dc70fe15453e6e96f76f636547a19687a4e321ce1386ac22515206030c004882910300010606108042005271030c05090b2cd07250c78f17cb9896d1d3417080e3491cc0288361312d68b0cb12d9600436958a0800d0c25c7abcf2b97db55e448e36b063531b152871c94c00806a0f0c0b80845ab432808861a411403039005007100c09200247a0041893976024a280c4380420c116d9304d4207022dc5401e340e105f61a2c4c5ae93114340128845bb6093ab7d452122e8ac7370aa74⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : ∀ P ∈ p25.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p25 (by decide +kernel)

def p26 : List Part := [⟨[7168,4480,2592,2068,1120],[0xcab3879546210,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a83470,0x9b5c216a43870,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,225,0x1c30f41b6715de5d7030f844738cd322b6142c83e2f93203d52bce548a908a61a8026b2489445b90a9022a21f01323a4502910dcca83041a929438072b7e022899091026220ac28003044a2c4300160012327482304c3153bf62e1851f5402019ee1dbb6506424daefab69563fb4b3ae9ea09fcbd0bb4835c15f9d284e2304cd2b8a1b088080ca1910332d1f0000ac06023040200440108203202109001406422280000221000005086b287868e40e0b1dc910a872672e593be19480a2a116a2a822b7306100401a6200c2461c02c90a1f04c60c94e0a26064128764350b9c9ca12a085a010c170952050d824289784cf44150389840260c098f021408c02090fb28d0195641703c8a0040c8800652613118ac087b0878d1c39f8798b98b2589c639b374c2d96ed2c5d1c350937bd556a23a7d6f0b709b21499954f09550523ccad3c8b0c0186b09d6e6ea0bf198140e05f3f606cbb618269b41552503826b6ad3e2448848e41cd0875240da452c058fa1b07389f035e87daa4f8f1398f8fc984a01450cbb89af702da9a5fcd87e058ad6b08b13434946e6105b94a5f166fccda9a996e6c83faf91daad16e531483a841d78dc9dd3b3d7dfcec91bcda51c76bf5d109ef234b3641cc0e9058f1278a42bafd4a9808e9404ef84d29a44fdc1c80040024018004002000400402109000080880010003000200000008baf05d89893b50612a7c5b19e06736d2f02038bf0afc4112beceffab97500826ef0e0015439c2a4c20181a0f8d8c450601f00aea50d1abb94d772cb254066c34f9f641a56b91a8408c0cea21849c15793d527278600020280111822001105a0254c0090220046011080200270b0004840115cd41042304882b32d02205103820cb298ec50120dfc8021750a967bc23153c910c03c50a200e080d4ca871e8447a300c21e21c3436c065d2e5871e72b34d98cf78f8025ff42cfdeaa71cbb5f1857d4edca335c140300040416a1b20a8618d04589602054a105486e40148204661220f0e8059415008c00e0041213910343e045a2710b404af5864c04a466b227d831e4373a3643a230bce89f2b641e398286b24434d4028e4b545d2c15a65f04210d6a22e8c089327848c121672296ad8992aa784b1a4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : ∀ P ∈ p26.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p26 (by decide +kernel)

def p27 : List Part := [⟨[7168,4480,2592,2068,1104],[0xcab3879456210,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a83470,0x9b5c216a43870,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,242,0x133a48637a4745a88cc62b9a18af8b15412d31e030bdaa53fe668f7de7aca896011a473940068328f2421820254bb2e1094892b002081e0749520828400838a8620024c80215c32f082202a11003158011431c743054202234418dba1f25c4af26b9eab306c5735f584ce3653bb24f85572fda538c78809548ee11b8188e5d141a56074006e6fec1be1ec9b2bee255e79c9a9d4f3417a630012212000080a8630610326480244508090cc19400804a0009a00000023be535627350c290e012681160d310eab06d2008825f57480ec9921a901971884c00801fa085018c98188037fc30a6242120228016035144442e4ca144488856c404d90030818063122850b0e050c14c2238140667292101d3d80a259488084a4911411391643b616091c2888684f00178526011a68f0a090855c884674021f673ed078c7b121664ae7fa9b9d34cc11bc5786aa44b3d17523acb6b69da0c4d862da24c36c4761817349890372438a0005a40db019427fc6566679c58259cd521290784a20ce458431b0ab304f29367cfb85582f70cf22d41625209949e17002c0186625c017a7170590c75962c5611af13c690f1f1e69add2f6869443858125133f360ae85c86d4d0a93e76a9fad3b84f2a821cdae564923b57a7fb22c56c11d8c85907fe8ca2d180ab22fbbe3404125333c16bcca8acec4ea7652183b93ae4b0bc65f1029f65d39c3f6f7b919e00012f0004010480450040002088080000200004000000024000120008408ca9041a88dc82198a9f434f02cd9c6957829a048d8fd03844870b3a7c0d4ea7a80bdc31eb9480076149d4537d4ab0697d5ead576b624abcc00bc93af6d932425f6e90694cc95c3af2518881945b23fcc9538293b6864d27db1e2c290001000201000890808100a05c220881730e00844005029204090140406031a6bc4c4334b9921618b31428054c88013c530e4b64310240d0278b48a8236f48f7594da472f702480580151b63e04a192790e520505100074900e0ff6663204bed940e498673aedd40b6c727b00b1c8e67aab874687b4a342d055848584e00108084200a3840000072a80011864120301c4040d010a909540984410838080940c2494003e71b6115b0c00860b3e29884078b70d1a82809565c166df64fb8594912c8d7850c8d92680d1f804c22fbd1e0afa246c8afa6849802942930e257525f62052efd8f4a7cd0f40df5c375ef738f1fce⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27 : ∀ P ∈ p27.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p27 (by decide +kernel)

def p28 : List Part := [⟨[7168,4480,2592,2068,1090],[0xcab3879426150,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0xcab6879423150,0xcab6879413250,0x9b5c216a83470,0x9b5c216a43870,0xcab6879413052,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,204,0x921b76dde6898cecd52aab4930840ced1d1de73e7523016875e6280010800a11aaa071720cd4b520602c1004564adc1030441310775aa6b304e44568005230b4a4685d00492090502848e0160864e4aa50dc43aaf98dc12fbdeddc75f43adf29e52fb5d38b6b492261bfc0d37d592c228cd44a822b5c417c9dbab2d3cb8562710a8833502150040410000009080004c08008e2438c0ac000006f5448c02122f38c98057b8a2a0e9e90d54b709b461550383290943788244080e87207021844a718b8072e35080413f5310cd50909620c044583d406a245700b010190318310650010024a00372760180d8b0200a99513a0e70864e0d8c44299a13e70015970316b584dde893ffb0ae6dc2ee335c617e2c5c0f39647470452d280148f505ae25180119c4b28b3bd2040f18128b46c48047803fec0e10af2c2459097245812a4a110738ca4c809d8926c281e8c47e02753a3842c7745e320c09d44b8923a77500330fcd6ae38e74c8e3200cd4b0467ebe63d99e5afe1a2cb65d16e893fe8304be0c9f7a0e57aafc97035170aa02373b3e690c142f526a055fdd6c9cb15393a0c820673bb8ca716bed125d13c10295064e6557402000008400c0000901880008000a0000004200000800a0000271b9fc778a20fbe142c72e994fd40fda10931653503c054baa3c5530ac22771aabe46445741118d093497f9186f1b6a81bc2d9b5514bc19913c128462120224ee34a0bd911d282615ae0fc33404110007a40004200110a0308340102210468420034294004013800c388534f80db662f11cd209103dd2331501eb48d2b7db59f9a43288192468d6d6e24e006c2f0c58ca2860186c114b772792a24960461fce1014c8454b9e821ecd6df8d0366272aea62d960e271100110a00038c205232040c40216908414c20414008100b0d844172e14fb280186a5c8f241ae9e90b2a211041682c3022b282401cd0f53be0c1cd5edd408810e3a5afbd5809f083ab0c8116809132bd8eb007dae85c2dea7ed501c954237f01074a4e4⟩,
  ⟨[7168,4480,2592,2068,1072],[0xcba9873526410,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a83470,0x9b5c216a43870,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,199,0x41dfb4868bdecfdbc448582561491ca3ee2fe62df27b07a34d0030fec6c021f03838492e801610e428aa920209c28e50a409d514003066100781884580825152232a0052110c08811890cd9489afc337e7f7e0e7a73acb0cf396824a46a50f014823862052f7e6f483e04dd811cc17958248a4dca68dcda250363e7a6041000004080e06100140253404200a104142a404000008002508fa6071e621d09358653100418042073d00354110c90de4b4118219e91d00862752ba22290802468c726040a6a5950d8c716ca0f55c4111561c310e345014a80230281700ab6028a2470d20980140049c000511200404508512882411c8081d263b20f5216e80f2d9252ed9c00140287b3f908a59f7be3c8733672180f8a1cf0a1012368a7ec1206c68b158221500788584d962509c4bacc0eb4a1556669c6cfb012ad56b2898dbb65008650b0ed724401c04af2046e08705047626330cec6acc88218232aee94a00c5e23d4aca47a977a0e0f0f360351384c23dba332633694ed9cdf0ec8164b45bd9c8807babb5809bc967ec7c7c7c231f361d100e256e205cc1c3a446bad3f738fab34eb383a579980800000002c0c2004008000001000408404840040800000001c7e16afda83c68ea366ba64a6d7255e44f0274c5a03b05ee4a583cb119305c67ec58403e34330547869c067dc7d41aeb0d6f0290658360390415639e11971636dbbc1c218b81326f927378490829128441010900003c40475800c102411a41000c00008621808898d678792c30a2825320487a49b848c235edc0e41c8e0bda138188b80890b35600520018882be60214d3d74056c42b64771db13116532756ca792996523d144ab107b7355d7e6fa2168a0102e8a94098c00c4b01048c240011848802100001420000637ce02625480e49e249ccc0c430654c74672112c828684277957aa4362aa3ae8976eb07e84c54c601efb0640ce3c93a1a0bad3d749111528aa08daf0464bc89d84450b8fab8daf56⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : ∀ P ∈ p28.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p28 (by decide +kernel)

def p29 : List Part := [⟨[7168,4480,2592,2068,1058],[0xcba9873546210,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a83470,0x9b5c216a43870,0x9b5c716a43280,0x9b5c176a43280,0x9b5c216a83407,0x9b5c216a43807,0x9b5c106a43287],8192,0,999,167,0x3b47e21fbbc1efe42b6f640979498a06948684133022de054104816255b2413960222482001409408602ba402140845d02541b258533b3b07a8201ac72f22831bf25bb4af59922e166901d7701996b151dd73e51d50be3dfde593ad8e1dc08129f494f40300b07126080805210a842001024000000c4400420300000c056021053d8033214ce044a5072021a432297933255398972339c0cf542ab244f6ad8c291a20d1ba8d84ec0010c1a83b0120005410356098cc2c86035a8e0991498a3ca5082436b8551811060a610292594ae1ec1b038227e3cbc66b811296622c3b82bd3b3096cfebbbf82866f304153ba007d76e888b742220221882c083c33d073b1a9d0498a9606daa8c12a30ea1b061c2600b442539212ab699e992614df2f6bd6dd31d80ce1583045e47ba6c5872270a2a9d8ec0958a7fcbbf6224d38c6b33e4b8ee63dca53861ecd3bda3a6b57983c0a7fd59bfbfb769e6dde9551b677a4d920ac3d1b001400210200000000000005000050040042cc00101993f3bc7216c26f4d374c0474454f116c0201810a12a17d5353bc1a8353a6cbe3b83e2c803ae48ff6984c0d9e52ef3f3bbbbf9fc5d34dd55dc44da98860524200c40840c80000101230010a604099220450021103a4756c1603096591c083a1a930428da1751780a254aca78cf0ce004194863da3c462d18317262de08a3565a6a122ac0b004b0837d55a4e0806274f7c4baa21b440102c81c189002250055109410920003508288093639ea46c3c249431540401490064088010a7f15b32822ade93b8122a0534483b1214299fc42682b4134c291041c8fb9936d138046f1d2032553597a⟩,
  ⟨[7168,4480,2592,2068,1042],[0xcba9873526410,0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a43870,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,187,0x5972902731d12d69e6417db3da3ceb68fe72528515677b20a8b8150b1946408030c21004402b08700c23284c2001112020801c041422ccb8478cbd52600a81c4598226622f102ac9d3378d75d9fd9266a936f3140c15c5123c5490ab571ae2743b2f079aa860c6427274ce8313234aee71a030a26f10130804c0000000c4d4802024010826108c0020006410b1bc02bb422eab634300028a794bd2b11006733a2652150207b205440182157c840006300a00c16135c0883532049100252a221811a0561cc1111a245200001a90944502d0380d70522820144a541046d490ba65aa9788286c150785f868844ca1ea7a1ca56edcfd3d4255ec2c29b57fb86eecf5a492894b7048274142262722876d01221cb184c47983252ee0871732d6910b207cbd347147896ae02005372426830903dd83c283178230d5410961624b3a84729db5986275099b382f59643db887b520270a075697e95110becee447e403c82d0dcf17957d4f70ab029f94399f7b2485e83d32259152089d2fdd94d15637f0824c9c3f58ea8b53127ea28d1c3204c702500140002101018404aa2140c02006000000280201401db0aec385514f41437248a042050b3229f21ea2b29fc0a3e29dcab69458fb90ade91378808855664e4e3111f421907c044f1eb541642e184d88c7498bc7700cd635c14a550008c806040001263060114402d41a0840c2430801c00113b242e40263311920c1c0c045213832d6e08100a645220b39444d47edbb28240c7628cca08a941a3482f053006e2802618a67b890fa2f048922135414533d4d5d9a64593a20620050000a0a10b41030080800140002e04850209a002044b4240a90a225e90df0cafedd3d3c7723e66483602ca916542cb550f28925010e9b5ae680731b4cd4c6ff4b33f91d285343ba59ae93a0f60b01282e85aaf0efa173fd31795d86⟩,
  ⟨[7168,4480,2592,2068,1027],[0x9b5c726a83410,0x9b5c276a83410,0x9b5c726a43810,0x9b5c276a43810,0x9b5c216a83470,0x9b5c216a43870,0x9b5c216a83407,0x9b5c216a43807],8192,0,999,158,0x1a11e1db4d5f114521da22df638e7cfccd065135229054c2553cc19c9d4402c003200c1258003d2800a2a8a0a200800000e100a6b028c294016508103c4c5ec354715e05d618ecef00e73b62b9984f2b2040082fd1228ff9a334254bb6566a6d858c1700800a0404041043000011190400000000004001ad2094cfae8eb433cbcb2903e4b09f9d99acbf1a52e60ebb2f96a8cb4462a26e8f21f434ea6ac3c699e4046503100a8c0349aa5008600088440b41e1180cc649038785c3f2d942b98c67fcc6ef92703d27a53175c1b50d39e44698c9ee509575290328126aa62214245534c682831b6153419bb9984e3f30220521018da34ca4e4c3983bd2e9901bc687667d57302079f044543f214745eabda745f47bdc45c03c78561d91ac8d03293b02c836aa1885e961d64b8c01e54834114b2d992114ea215644404c28bbb04a2f2f3f6b7f7fe70857061c849a76aa590208000100810000000800100000200401000002a31f4cd219e83677edc8af96689764cce23ddc4fd06a4e47752e373f2c0664763bcdecbbe5118104197fd7961a225774adbd7be4de12ac163b6db6020120080080500100211880c12008000000980212705448695c3949ae221d0c3b6a9ebb7eb51ab7518dc6737682af657dec14616c733a8aafc2078d39db167ff2b14b6a74b6cb2f390c80fc15889e106424883906109003210c2c1602d05010184436aa0e001301a0b1b543504a4025248e1c918a8a2e7b9790312e97b2fe0e53bdbeceb0daf806af8cc90703f7b23c0a486a71a9d1ea05091994b94b4e⟩,
  ⟨[7168,4480,2592,2068,770],[0x9b5c816a43270,0xc879ba6243150,0xc879ba3246150],8192,0,999,21,0xef216ce533984020764a15c74655008d56292814540c0cc89c88b283f82895169105a3520cf6807b4374d034e48000516c321770d6f0800a90862259b902449be9891430841a701ca0db90e7⟩,
  ⟨[7168,4480,2592,2068,515],[0x9b5c106a43287],8192,0,999,35,0x53615f5123822ab206853081391ea2e403879a09f4f34006005182962d300c92e2d43844c3637091671290083f63f24686e265231303b2598536058cd51e99bb69be95721f64f8faef32f4082000026880e545090d35d8f4f34976680100900858172998f23a6d2a4a7f5250fa805428410f7448f1c40ee2d4e5dd50c73158⟩,
  ⟨[7168,4480,2592,2068,352],[0xc873ba9546210,0x9546b8ca73210,0x9546b8ca23710,0x9546b8ca23170,0x9546b8ca23107],8192,0,999,76,0x40857ace3ae3b177fce6200006091c2836019191a38f04622d7816e2c1fa4f344b4fc28fa3b426d33203c4d7d3ab635c40409002080189082d2baba48edb75650a0020241e0c7d17cc6676403e56008110502c16cb04101cc4ac20251e0343bc6a6e2fd1ed83932a8aea08711ca12d16180200541ae73bb631be45407e57db4608460849b0fcc7e81fa55163fcba2b7002aef52accb51bd82821fb7f1c96262827f0011004002104900003d84ab22ed9c592e75e01f68988a18e09631a00714cd5091448a452030022a9580184048808025d442a636117303445530c1205884b0227117c255c1c9001bbcb6eec213e242a42480a0210008c093550c83e0c56ddbc9c880b223b011ec4478803755d1528a802016⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29 : ∀ P ∈ p29.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p29 (by decide +kernel)

def p30 : List Part := [⟨[7168,4480,2592,2068,336],[0xc873ba9456210,0x95468bca73210,0xcba9783546210,0x9546b8c2a3710,0x9546b8c2a3170,0x9546b8c2a3107],8192,0,999,82,0x3fac92a88d452edec3b62444d1da00672b5b4760984c80093ec215292e2701b1369d0fc480befc88ecbd707961e616bb65361f082400b8874150408151014679414804014adfa2bc698b902103aa81f3606603241e42946a290416f33c20804e1804543e700003240b244048d7c8f6596f68e81803c9c2e8027bc5c885e08e2aca91a70b28f4e7a039d66390004d15a28ec5977c97b63d2899e507ad24a27a6c956174f79150c97ce624a6702272601000000004000004200109e77eb78cdd95c6d00e0a8a7fa54190c1651dee5f8afa0b13e237b8cb2bd00080010408a2a415028353d98d824cc60448b31a71031aa8b84484b02416551bf35bfe7012e476749098e83280c000a000002951c0924288dc0580a604f5521563872af1cc0365bfaa7b95c8143e0da154c⟩,
  ⟨[7168,4480,2592,2068,322],[0xc873ba9426150,0xcba9783546210,0xc876ba9423150,0xc876ba9413250,0x95468bca23170,0x95468bc2a3170,0x95468bc213a70,0xc876ba9413052,0x9546b8c2130a7],8192,0,999,46,0x13fddacfbe15730983c654541151e0c20ca4200eac760750d48c47098d400850a041100408a050d209fd3a40e2e460849928220c5c458a0672887495a8c36d9d929ea73f222c3414884a920f80205e801cf6c6652f10dc934cb439afaefca4d399350002100a04873a949c474c03ddd02f4bb4807b60fd6a58000040100042c60281b3a6e35a4a585398395adaadce3324209040142f4070b6bd8300bb3509812418c3d3592350⟩,
  ⟨[7168,4480,2592,2068,304],[0xcba9786543210,0xcba9783546210,0xcba9873526410],8192,0,999,33,0x1a8a2c795e6d6b3308c1400411fc09230b50410eff41c000169d02dd44028381aa04018d48c0e011128fd476db128c025a24629850a4d00cf8c20caed72b0a92c2dda086a7f3e0420040158af714c02629c263671f47cc84910401042025c84e8308193647975cf0093082076201186cd9885e1871e94407⟩,
  ⟨[7168,4480,2592,2068,290],[0xcba9786543210,0xcba9783546210,0xcba9873546210],8192,0,999,29,0x1cd50ee8860060e2450c80d4274e1d0f836bd2811340403600524eb12c30c80202109da80ac8477f59e61c511d11440896000488f44523558cf7ed56b9b30140000385e302d8a72ad1e91e8dc8348d4228400160e098ac7f613797da00dc200501088a9c4b93805ce5d⟩,
  ⟨[7168,4480,2592,2068,274],[0xcba9786543210,0xcba9783546210,0xcba9873526410],8192,0,999,20,0x2fad080916042c1b1741b90f1890885415720f746014d0ce82263f9b4a634af90bb1b6529f807d7b52fe740000867e9939e52ce1700020ff595412d4f286c0b400702d9e2ba6cccf4⟩,
  ⟨[7168,4480,2592,2068,259],[0xcba9786543210],8192,0,999,4,0x784498341c163ca220bbb01c51e0c⟩,
  ⟨[7168,4480,2592,2068,112],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,98],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,82],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,67],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,50],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,2068,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1312,1168],[0xc786ab9543210,0xc789ba6453210,0xc786ba9453210,0xc786ab3549210,0xc786ba3459210,0xc789ba6423510,0xcab6879423510,0xc786ba9423510,0xc789ab6243510,0xc786ab9243510,0xcab6873429510,0xc786ba3429510,0xc786ab3249510,0xc789ba6423150,0xcab6879423150,0xc786ba9423150,0xc789ab6243150,0xc786ab9243150,0xcab6873429150,0xc786ba3429150,0xc786ab3249150,0xc789ba6423105,0xcab6879423105,0xc786ba9423105,0xc789ab6243105,0xc786ab9243105,0xcab6873429105,0xc786ba3429105,0xc786ab3249105],8192,0,999,123,0x4b676f2401883e3e82cf42aed964dc70120104464908505c4815091403432660a95533121a80e0524c04155a178b13d1b19ea174ec3cd8f1374753348fccf018eeb2ad298fad4172c1b3814642045400090050420108102190008431b13504225c85403346a99901e4002883a8256e02b490c5c89c0519052545283c04ee0a29f356045bf00b220c12a3887f422a884080375481c8831805a98924e588cb352b52cf2f8f1ef7295a8aa1340d42870112484d9e7c03ee220e44f8a51682b6131c5e4e107e8e107c115886c84ecaa624865996052a4126a25449f480e7070b16f2605c039a45dbea509e17e514fe9d6115205d23d33c4a2eb05340f99d26d5d0f9e19c1048fec0940801002204002080000140040001cd361dcf801a77c0228bccc57267334c8283830525e675552444c2622a232d244bb41508fcc96aa3a45d5e883b0b92220200481601d00284024189005001209ba6827d1c800d8c53930c15754ca566072ec1a3602695ecf0e9d326b4ea25eb015a87b38c913a482f844d0ec490050240582117c88920980000880020d61684c06919060e19009ddca41f20d23079b00617b620eb101cc991f4e4814c7ec3056a2132ba3fd68a2a3893⟩,
  ⟨[7168,4480,2592,1312,1044],[0xc789ba6453210,0xc786ba9453210,0xc786ba3459210,0xc789ba6423510,0xc786ba9423510,0xc786ba3429510,0xc789ba6423150,0xc786ba9423150,0xcab6873429150,0xc786ba3429150,0xc789ba6423105,0xc786ba9423105,0xcab6873429105,0xc786ba3429105],8192,0,999,168,0x9c2cd0f5db91ce0bc9f9be171aecb7143e1beb2ca48300211b8840800474a450d5643a6c02442a14341f184e1220302371f1030906000245822c1b51c282a0a9d87f132592ed06515d63760a0ef13c0adc008c01e1d0539568d3f938163593159a5085a24887d40cb704044504418042a2040a18a20108008800842000003212b231287f094579716700ca065114f67a161d6d3bc1a8998429b81ca04026157a1392348b2018c484f18c09d29c260023c888444340080949200198395c0a70d22863c1c750074723b42620a4849e182044a1df5f535987fb874bd9c4671d26410ec7496b6823a6a0ba9bae82ecf6590a37a49c3ea102c8142c21584e060835dd543d0f6734e9596be5375dbf24822c33704651e26183c1989a19981914d25c5e13f30308cc06f440f4d7568d0ac832c503dbf90855f5a76f4abf1a8279727a4d27cce268f9247c1ec051d74c747036828d8bd32eb82becc0481b38679a1b50b6197cee1b791040a0144020004001100000101800008220000000a6a6044aab1052818e8c29582561d8a321c1d467be2e11196b299a031068cd9ed44800f49f411a2087bb829005c23b85148208e7886ce247df2a608a57dd56481090840000000881000220808081e81a000086049488695895043d165040b9c3083e5612e114b92113048746020ac19e14508cf09071170611a009300999e9ae21e8194d748e4b47656cfca218c79068505b46c0830521181d04006e1ac988ac430cd62801103261224cc20c86c0d9b191c1240141008021c2cced418c4145bfbf0cda22b40d25125046ca1b2963b84e59ccb040925cb043a434f3e0f701599964b9c6cb926097⟩,
  ⟨[7168,4480,2592,1312,656],[0x972c5b68a3410,0x6a2c483b79510,0xc786ba9453210,0xc786ba3459210,0xc786ba9423510,0x6a2c489b73510,0xc786ba3429510,0xc786ba9423150,0x6a2c489b73150,0xc786ba3429150,0x6a2c483b79150,0xc786ba9423105,0x6a2c489b73105,0xc786ba3429105,0x6a2c483b79105],8192,0,999,20,0x1424af11330aec0fdfab949de00606091205d8f81ccc0c112394266f109177b50022c059eeb524f7b896b40280a8c7d3f90b9c50f000041529a1300b0d40d01a446418042526ad87b⟩,
  ⟨[7168,4480,2592,1312,532],[0x6a2c459b83710,0x6a2c453b89710,0xc786ba9453210,0xc786ba3459210,0xc786ba9423510,0xc786ba3429510,0xc786ba9423150,0xc786ba3429150,0x6a2c419b83750,0x6a2c413b89750,0xc786ba9423105,0xc786ba3429105,0x6a2c419b83705,0x6a2c413b89705],8192,0,999,75,0x6eebda2040efb441446a63630b090a705412eaa010088a0820714022980b3845be44c7521d759036cdc5d068328095027000281808e408809e91754aec4e233826cfc225e00a1f480c0579889182834503400221146cc829964a937083c9a7b16f1cd1fe43007fcf47f702455f408291b81705174acd11e110695a1665d4cc144e05808a8eaceac6564477899ec811703469ae2d0cc813fe3c109985a06c73a602010400830020450114100208638dd0f710e4d111a4ac82a77808f028bc10dba45a4394621c400840415101210210352847514050cb080788808e860823bb22469a6cbc7f6379b6fc3da0560c9b8c2013a000081022080433888027540c8cf5a1496135c0bb7aac89ca328a0166deca⟩,
  ⟨[7168,4480,2592,1312,276],[0xc786ab9523410,0xc786ab3529410,0xc786ba3429150,0xc786ba3429105],8192,0,999,96,0x6e9f345be9faa56191c98a168042648801284b042552840c733592267842241ac8044b52b7c2705599b88dfaa1858c19b7286ec5e30b4670a576b30f4085690240f000890400000109388264860d355448ad441c1c020648870bd400a294c79814c0100540ccab5824104506ab22a542a50110228be9b0b922c12b7858113bd046704b59328e0260eb1004b42136f909d60c054f94d40d01bc520ab04cc140a441a8f2d79e89f08640f6bee12a76240f9e213bd955531a875f39726915894b651abed2affaa006422988740c000284010042000300000040469922aeb5b07074c33b941fa32012188a005420f2e4382501001a7c388d1588e0a88ba70c143088280c02a4422204019089c701c6c3990a944c3b3882c04c57c200144bb108c2ee12bd15efdda482034cbd2ed406510054411a88800144230618802c8b8825727fd0338829a00cf334eb20e7e00d3d1cac14f06daa967f563bb86a46c8⟩,
  ⟨[7168,4480,2592,1312,224],[0xc873ab9546210,0x65294acb83710,0x65294acb83170,0x65294acb13870,0x65294acb83107,0x65294acb13807,0x65294acb13087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1312,208],[0xc873ab9456210,0x652948cb73a10,0x652948cb731a0,0x652948cb7310a],8192,0,999,7,0x5194844c08890f119b143639114bd14c1a90a0a47b70460065⟩,
  ⟨[7168,4480,2592,1312,176],[0xc876ab3249510,0xc876ab3249150,0xc876ab3249105],8192,0,999,24,0x4cff6c094580241a12bb0e5a5c8d21103000a147b3e4cc792483238148d46b247033525241a4170ea00d9eb2967953f4af8782000000c9af6fc3ec0f9e1d01c80e8117106035b114c29ed5b15000008c38b451fb098613⟩,
  ⟨[7168,4480,2592,1312,148],[0xc876ab3129450,0xc876ab3129405],8192,0,999,16,0xc24c3045c300b91a5b1f800a34c122059202219d2f2c5248b4b4000b506fcf5fa1ba03000416ac9fa4b91020c08d208b60920072600569984608⟩,
  ⟨[7168,4480,2592,1312,112],[0x652941cba3870,0x652941cba3807,0x652941cba3087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1312,84],[0xcba9873546210],8192,0,999,2,0x9c3032a60a3cc3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30 : ∀ P ∈ p30.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p30 (by decide +kernel)

def p31 : List Part := [⟨[7168,4480,2592,1312,52],[0xcba9873526140],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1312,22],[0xcba9873516204],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,1156],[0xcab6879543210,0xc786ba9543210,0xcab6873549210,0xc786ba3549210,0xc786ab9523410,0xc789ab6253410,0xc786ab9253410,0xc786ab3529410,0xc786ab3259410,0xc789ba6243510,0xc786ba9243510,0xc786ba3249510,0xc789ba6243150,0xcab6879243150,0xc786ba9243150,0xcab6873249150,0xc786ba3249150,0xc789ab6213450,0xc786ab9213450,0xc786ab3219450,0xc789ba6243105,0xcab6879243105,0xc786ba9243105,0xcab6873249105,0xc786ba3249105,0xc789ab6213405,0xc786ab9213405,0xc786ab3219405],8192,0,999,123,0x745b129262555a9b9fca37b18143685e08410a0d64e534c2010939e19320343612082e53000040a50a18c0c98a6958805a8974aa0246ecc2a18ec6e20fb784f384a8d71837f21e197904c5a899800100200109484654608310a0000583e95e80780a84a41060a104c1c5b10db4cbba0bb0080240862cf30800bce98dc01e45c6dc8a26dc445a012088c44841dc2143004c800423301148a8c5646a82bb63180ac4357486014387cfedca253f10bd18841960185304bf91469a131a1dc05c8f97c0ec9107a25da4bc196ba11ea513a08c1f69d14c04228015a1655c820820ded7c471000d17c225673f6d4b8fa0130771f5a48270a38186b783a48e056e18bf1dabcb7b46cc82000004000001281880160010000200b2b82b0eb94442242b6c1719cdfb8977340c6310c59b4f0959a00512e8e02a099fb8fa87b4200188846541dd425389081454080421844202004000040004947d300297520f25090d668efd61f149842404cb6059c652501411068260cf0a70eaafc6efbdc31995817c20264144d7515989543210482c802400203340250410c8c430a4b22a0d6a6810e1944460f84a534e65538a86160cf2113625703647aa9022a5cb2d011b1b97e3⟩,
  ⟨[7168,4480,2592,1296,1060],[0xc786ba9543210,0xc789ab6453210,0xc786ab9453210,0xc786ba3549210,0xc786ab3459210,0xc789ba6243510,0xc786ba9243510,0xc786ba3249510,0x9b5c476a23810,0x9b5c426a73810,0xc789ba6243150,0xc786ba9243150,0xcab6873249150,0xc786ba3249150,0x9b5c426a13870,0xc789ba6243105,0xc786ba9243105,0xcab6873249105,0xc786ba3249105,0x9b5c426a13807],8192,0,999,144,0xd0aa3be0edcc06169466bec34ecb599447126112534523a08408206e8811c010816aa13908cd24ba144659514e1155c20b02301112c2593e4c1906909538b850f940878a7735c199c3bd047a8deba380cdac14ba7f7837f81cd90a404a34001094104700830194000020110221ad9008c44a68cb089b38784a0203934cbd0494a18a78852349985f60a8408df8814448b059919289090420183984c884c6068580400306482d46c46a11a04272345908c81a43b5fa32ec11ff7dfd02a84326f5bc921c476197066247595b5ac877690d13ad2016c81205bd997b0fddc6af34a6863c28030b2a2ee56a400a14402485354941d06135ec394127788027d0ab27c23576326c42a414a6b90a51447aa1a2fae22664f92a619a42f349845201520a16d718b9122074fbd8829311d2e44ce495141a004414002001040c000000400000101000048fb0a99d9c06e3b3ae216b8c9109470b41d2d22962bf8e8e839038ca33b53fee0062d1b1531049c6d98cb3022d8831b362c9ea404413010034700100209820d40a08580000001802a885c389fe38850008028185073037e1459860b18b0246b518020700a0b2a3362f2f84182e5bc8bd22c407ae2794975363f6e45dc425140090a6080111f2048000125414c9e480c04a382841251c280cfa343c6d82c012083b1b564e2d2ce0f72800d64383b00eb49ebe5e0529f0965a7c7aad06194c34cb536b125b6495⟩,
  ⟨[7168,4480,2592,1296,1030],[0xc786ba9543210,0xc789ab6453210,0xc786ab9453210,0xc786ba3549210,0xc786ab3459210,0xc789ba6243510,0xc786ba9243510,0xc786ba3249510,0xc789ba6243150,0xc786ba9243150,0xc786ba3249150,0xc789ba6243105,0xc786ba9243105,0xc786ba3249105],8192,0,999,145,0x7522034bf55012d87952e3b7bc191fee0ecf78847000c51f8502217a22291510230609c94128017219602540040062234505e800f8091e8693ea54d757e5d4b052a071143c04ab4ceffe4a3600e2b75b468b5f745221d8ed77ccc2020080600a0000b40120438626c890200000de54120548d02ca13002522c0c88a1a8d40d340d48a14038ead2e683e7005008d1b110d2858a812a408cfcb910060002130b00800c003d38302096180022472c30bed0304108c846a1e1a93b8092783647538158ae428eac7bdf0cd0bc21ad4a803789a296a5742355e81aa129c3632e0abbdbf23056d40917780d0af14d91481678660917f2dcd6061cc6e47291611e0524fdbab39701350e02a985567c4292856850bb2bc2cf2d4a335b260190484cb72965afb31302488a2b83db52c56582d91480c42ac17712000000000000020220000000000000000010a6bd6714d4be6258c63a7d0d2fe02018b0124a03d98158a4517f62e4d6d5b01c60e56001135184210b64498c89c0ab4cefcbde02e0f0410014000486a04002300040000000222006466ea42371302a9a5844d417b7a185a007f0a9886a921e864387a7734b6963ce9991029031510a2868d8260c4823178bc79edded50851080018912da84e190170a04088402850103d437920a52102d0e0220281540052888325c0b9e91cf892dcddbf6c827ddef02eae8ff390306038abb25a4214cd74c327a6f7f811a48d⟩,
  ⟨[7168,4480,2592,1296,644],[0xc789ab6143520,0x6a5c489b23710,0x6a5c483b29710],8192,0,999,22,0x2bfd90039090710ca2ea14530d9c000012bbffaa621e91108eba88456ee57975e2b5660948e34d988b14805171585e04001423668da848b8399aa227e02740004481b4cd960729724008139f9a0f0191⟩,
  ⟨[7168,4480,2592,1296,532],[0x6a5c429b83710,0x6a5c423b89710,0xc786ba9543210,0xc786ba3549210,0xc786ba9243510,0xc786ba3249510,0x682c4597b3a10,0x682c4537b9a10,0xc786ba9243150,0xc786ba3249150,0x682c4197b3a50,0x682c4137b9a50,0xc786ba9243105,0xc786ba3249105,0x682c4197b3a05,0x682c4137b9a05],8192,0,999,81,0x16b490d4df1b646f5e6b10051400b0461a4449106f601471260c02999351432fe64ad63f605294a646e7a9814b431ae9d5a9bb400c8121800840110202cc209e452b381ac778cc05344105816d89a83260542885c0304aa4c5982100cbbd08e64a2005230617334b3f24dabbaf4fed9947b4403096430aa3f0204d06d02e82d164631dbd770a9e18148e2847726763d3473220e1d3ca5f9c7a138a05e06c05e9c8bc00394908d44b8c16ac2bf12031400500001800000943455094642042cf3023b3128f223e70f0c0a4bd493800e45d714ce792cc001008840426214029202951409500ac2a51c02e090b9500722461057426277b99c63c7720974c1314411811014090025140804010d0175e36c2d151072ddcb3abb57eb796c41b465c050780edb8941890⟩,
  ⟨[7168,4480,2592,1296,518],[0x9b5c426a13870,0x6a5c423b19870,0x9b5c426a13780,0xc786ba9543210,0xc786ab9453210,0xc786ba3549210,0xc786ab3459210,0xc786ba9243510,0xc786ba3249510,0xc786ba9243150,0xc786ba3249150,0x9b5c246a13870,0x9b5c246a13780,0xc786ba9243105,0xc786ba3249105],8192,0,999,73,0x105caa4b8f6f2f74d54b1080a443a48321441031aa019a0008010156827cd562cd4458a56ded8aac0ac3b9c52c01400c544028188409001411900081c22ca1094500a846615014e83d603183f03076832016bac63c0105009202d487a9da49beffb0917b3c94a928c0627fa9170ad4f47ec9a2c82aac8ecad0b0d589381eb13d5724aa996c329052e6a877cbd961c949718fa0173220f74462371320000300204420004106d48e7fcf5108a68a565bb205926eb4bdc1bb572685582431afb18300c000a60008180100228e55a01859212234fa868582700030479cbaf0999ccd687d8a434d401a5c88280002700048c0501b20898000717af42b5967012bcad20759507ca6114e9a2f⟩,
  ⟨[7168,4480,2592,1296,292],[0xc786ab9543210,0xc786ab9453210,0xc786ab3549210,0xc786ab3459210,0xc786ab9243510,0xc786ab3249510,0xc786ba3249150,0xc786ab9143250,0xc786ab3149250,0xc786ba3249105,0xc786ab9143205,0xc786ab3149205],8192,0,999,55,0x15570acc304a2500ca4206a61544e82812b03005515449e3a02b6ce3adbd5ec29a14c10260a824a00055a90427043840faf2080d2569a2a9f04130c80b00881a55824b292b6d87e0dc10dfa1e2d856ee2c802412aec243278a31c618a10d5d0fb0e6d5db87d5d03ac73768e392d1bab19eabd414508000000000181062180d854c02f4808d0ce2da10c8c10fbc64e01682040009402000ba65b8cd5b1cf4262b0e40f9364e3cc954de334ab404223a184900031201880a448dd57230113b2597529ecaad9d05d5⟩,
  ⟨[7168,4480,2592,1296,262],[0xc786ab9453210,0xc786ab3459210,0xc786ab9543120,0xc786ab3549120,0xc786ab9143520,0xc786ab3149520,0xc786ab9143250,0xc786ab3149250,0xc786ab9043125,0xc786ab3049125],8192,0,999,51,0xa9a59d70c7cc883186208aaa8e30491b0c280e5faa0e356e1dd7390fe8a26561000414100003d760546044dc18bc458738c3810416c0000512d02826102e0ca6712e1ba7365e524b8aabcc362f076be0a96da206401030166b695c3fcb2cdfc4374d3ca0769aae742c609c5d000810100080282009944d2a52211b3920e07c71f8f5d47b8ce31000001389021dcb9584085ba00654bc3152a099f01dcdadf518180c0104400c4cea4c0743ef30eac7ce22f94b807a5706914⟩,
  ⟨[7168,4480,2592,1296,224],[0xc786ab9543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,196],[0xc786ab9243510],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,176],[0xc876ab3249510,0xc876ab3249150,0xc876ab3249105],8192,0,999,23,0x43cf900304117812079430a522f4e6800010850a24055e818100fc0c23175b00402014475018a77337291c3b8b23f1664d0004893ac0c057acde060320c4000615c8e06196cec27144a00034b80713e34898ee6⟩,
  ⟨[7168,4480,2592,1296,164],[0xc876ab3259410,0xc876ab3219450,0xc876ab3219405],8192,0,999,24,0xf43fb14002a605d107a97f1453a18042012e9d32ca988ec01cf20b020dee03cb4104802583292e1a8e4800c5c8645a20096374420401bd01b980f9ea2cd0104ca02e031848a01856c00c7081414b540ca01c7009c69f1⟩,
  ⟨[7168,4480,2592,1296,148],[0xc876ab3129450,0xc876ab3129405],8192,0,999,17,0x1e6aa640dcc4920088acba26480c82b0617d4711402000d4444b25ca0a0cff22a0bfc63fb000019678835c496e4c8048a8e88513ba420002b03c48cac7fb⟩,
  ⟨[7168,4480,2592,1296,134],[],8192,0,999,13,0x1153f1786011ab1280121902596120028ba713a1666ad14832f7aac38001895042b08208a7985c19d230f2286eaf980⟩,
  ⟨[7168,4480,2592,1296,112],[],8192,0,999,4,0xb925d904283a0126a240c413ba45c⟩,
  ⟨[7168,4480,2592,1296,100],[0xcba9873546210],8192,0,999,2,0x934b1e31350c91⟩,
  ⟨[7168,4480,2592,1296,84],[0xcba9873546210],8192,0,999,2,0x63936dc2a912c⟩,
  ⟨[7168,4480,2592,1296,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,52],[0xcba9873546120],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,38],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1296,22],[0xcba9873546102],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31 : ∀ P ∈ p31.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p31 (by decide +kernel)

def p32 : List Part := [⟨[7168,4480,2592,1296,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1120,784],[0x6a5c749b83210,0xc879ba6253410],8192,0,999,25,0x5d525c4c005001c6c41908f69709681320c6d205840510844014601cb109a1ee19ba40c0851ab144614ac16934d5956f582f4b421900009050f3025e3612d50589b804148320b01d52608398fb17c4d0080110589204c326bd267⟩,
  ⟨[7168,4480,2592,1120,532],[0x6a5c429b83710,0xcab6879543210],8192,0,999,19,0x75202c865008208c8ab6c4740aa0200b6314015000800d0cc45c6652fab3da0d3481823ca950a698000015dffa412e2164b02651fa254e4602339b700071b60018d07da56⟩,
  ⟨[7168,4480,2592,1120,304],[0x65a947cb83210,0xc876ba3249510,0x65a928cb43710,0x65a942cb83710,0xc876ba3249150,0x65a928cb43170,0x65a942cb83170,0x65a921cb43870,0xc876ba3249105,0x65a928cb43107,0x65a942cb83107,0x65a921cb43807,0x65a921cb43087],8192,0,999,43,0x4b5c89c10c988970e2b4208a01c0a079e8143936ea15498f59a44d8c118000440445c529927402196d0483510b3a4101c112083190c6b528843103e8a0860e25308eb90c3248bc2d3626d6562bdc67d10e4d804ffc77afd5c74baf5200202104038e5968cb3f12591631851088c48c110c5090108600912c65261d0ca8a32142f41ce3fc63940a18268219808c8921a0c887984f539e9299e03a420f⟩,
  ⟨[7168,4480,2592,1120,296],[0xc876ba3529410,0xcba9786543210,0xcba9786523410,0x35a942cb86710,0x3549a26b8c710,0xcba9786523140,0x35a942cb86170,0x3549a26b8c170,0x35a942cb16870,0x3549a26b1c870,0xcba9786523104,0x35a942cb86107,0x3549a26b8c107,0x35a942cb16807,0x3549a26b1c807,0x35a942cb16087,0x3549a26b1c087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1120,280],[0xcab6789543210,0xc876ba3159240,0x3549826b7ca10,0x3549826b7c1a0,0x3549826b7c10a],8192,0,999,3,0x4e391e4620f2318f1fb153⟩,
  ⟨[7168,4480,2592,1120,276],[0xcab6789543210,0xcba9786523410,0xcba9786523140,0xcab6879523140,0xcba9786523104,0xcab6879523104],8192,0,999,9,0xc314d02ea0d034c5d02a60a16573408c498c7210022ad05504722dc04ac00a266⟩,
  ⟨[7168,4480,2592,1120,56],[0x3549216bac870,0x3549216bac807,0x3549216bac087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1120,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1120,28],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1120,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,784],[0x675ca498b3210],8192,0,999,26,0x3072750b9a9101015b3e41caa6fbc4af21010881aa1000eb4870e48081049b45a13c6a16551da2c850911a86e001e5520e2b1cad98f3e21040020185800070b21708ce51712a0112000cb84c522615612cc000b515f382183c984b10184a8⟩,
  ⟨[7168,4480,2592,1104,772],[0x974cb56823a10,0xc879ba3426510,0xcab6789453210],8192,0,999,60,0xa91b749d9c2ab51f640d5b2e74411108b3284d002882a1abf0af6253703760eb4738f5ef52180482820820600a7ea0c6054de19854a8144d159596a10d50016a84a502092ae56956008f969ff11531ba443a1ec85001628c8d520104283acfbf0612bc02405c10038e3463b90f221ad1c90f2869d0022ecd90238e8809992360009c001000200aade606269879025a8660c1e3ddd28444741c4495b1ba502231892040251164808204617d26e99c4c545c9ed0c2fe25bed0f4ad5b2c102503200ad070287129403812d8cbf89fa542f8474e5272a8656c7be0e⟩,
  ⟨[7168,4480,2592,1104,532],[0x675c4298b3a10,0xcab6879453210,0x6a4c219b83750,0x6a4c219b83705],8192,0,999,21,0x16ee0e0a1dcea7118868b2b7692001803042c7621e80c24930e532a3598e79ed7468902c3b6627504fed07288b044094453a5c6591d108d4200c48210a22001257c005163050425598c033710⟩,
  ⟨[7168,4480,2592,1104,518],[0x9b5c426a13870,0xcab6879453210,0x9b5c423a16870,0x9b5c243a16870],8192,0,999,55,0x31a1d51d4feba22062420680b1f28d331aa0029c036f52174bcb756f0ca6f15fe3ddb7c19814202200107808533b306a80110caf356441c0409419a02422020a9088031681b13eea5a740cec2b010249ab0e463afbe784e4a12f4859024657a0a92073008e82b1b158d29bd12b83b1636db6e9647700021850001010bbc0c64e35589dc93604ae7ea90065070040526b4d180426080004840a72932234e6499ea70500fd2c5a05ed29bb34a30509007a00804001a52f0042c016bbe068d6d5fa48163b027f533b2⟩,
  ⟨[7168,4480,2592,1104,304],[0xcab6789453210,0xc876ba3249510,0xc876ba3249150,0xc876ba3249105],8192,0,999,47,0x6861c58c85601760e6a80472c1301206f00b5d59ac335ceb772968e2a6ba080204004060ea7214e12604da62c102624002025649481edaf001202a4c2e5389afd85cb8d8cb8447e4148368cf9cb158bd6e684837d2708da88ccb3f243a2dedff56b4558900002120004140d5158cac05f56d41167ee6e216501728f06021001008522a3d805f4f00675ace9188103fa47a0dfb709108a2002b1205a8b81928e082d3cc5f5611caeaade35⟩,
  ⟨[7168,4480,2592,1104,296],[0xcab6789453210,0xc876ba3529410,0x9426b53a8c710,0x9426b53a8c170,0x9426b53a1c870,0x9426b53a8c107,0x9426b53a1c807,0x9426b53a1c087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,292],[0xcab6789453210,0xcba9786543210,0xc876ba3259410,0xc876ba3219450,0xc876ba3219405],8192,0,999,37,0x5f38be08b1838c1920f1a21a2632b024b7918c9f0bc497010202420b41484049392b62634443102916c9e52c01487fae2eb3eec0c10fe5c1f79f82da77863e0f8279c74d989fe938bbba245083e908280000012a939295e170706ed70a8f2e132d80246418ba08d0923010b486f810e9345f46e001016004f501a448d960e42ac44478598cd5⟩,
  ⟨[7168,4480,2592,1104,268],[0xcab6789453210,0xc873ba6429510],8192,0,999,2,0x3f1679783a1b0d⟩,
  ⟨[7168,4480,2592,1104,262],[0xcab6789453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,56],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,52],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,44],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,38],[0xcab6879453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1104,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : ∀ P ∈ p32.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p32 (by decide +kernel)

def p33 : List Part := [⟨[7168,4480,2592,1072,1030],[0x9b5c746a83210,0x9b5c476a83210,0x9b5c426a83710,0x9b5c426a83170,0x9b5c426a83107],8192,0,999,174,0x382764ab5f7aa7c317180eecb28413198bdfa8b8a9a64620541030ef365c504333d10405256c11091fc082a4257025a41c41240c8823300b65c9680a028300e8010d4a4e7bd16ad4813a67495d6b167e744b3d809d99bea2d231cc2a08e0bf9d89ecd747a8bdeab6743bca8a3fa40800084de4014482a1140040640c014902a0220d086584434ac80c9a6d2500072a704080524b457b210b04954e343200b88b8641c420b3002813086545ac940644a304143e04078088e0000c9088f30c005ccf1a50084c724e26040060dc186900c9a99032076e084310a840df978967548f789ad17249eef8239a67e49008958fa9acc550860d0752fb8008a08489e035a9af14a9551e68112c00b721ab1633e8858a0899e10ca456c5b1e9b0610b8cebac519b1135137036c2f1d289418280426425220cb0223ce56b7039dd7fb8c3aeda03af4af41a5073a9cc6e848f383ba8277a8f8fabced3d6f0244eb7fb5ea26a12cc79a5ff3f59fd3cfb779b2a68d60039cdff000404808020802000000200000000402070000000010d4fe1e8f270c017df63b6ca3d9710754c23560cde3b7fb010167d62fca40e114a483798b241d81f93c7ee7da070cf8d71d2d77ed8e77939f027c086234c8ef567200a0098a0004a01000890103000a0812018420881024286cd8945bad6b306c01d8b3a20053139801144d889651cc2043701160de37494acb60562847c3ad032281414c56f6f730f7cc7088eb18c47ff332f108a8f9a4122010f20380450a002826500637008420400cab820403173c30b064a813cb494080a520b5c872e28c00b223a14f6cb5f1700c9ea422415f1e3a36c9d7a7b48f4b5b69a80e0d28f57883466220bbd03e787a8618d5cc74f⟩,
  ⟨[7168,4480,2592,1072,772],[0x974cb56823a10,0x9b5c816a43720,0xc879ba3426510,0xc879ba6423510,0x982cb53746a10],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,518],[0x9b5c106a43872],8192,0,999,70,0x2f4a807484568a5d4516033b4e09d4001808a1c202c00805cb1706bcb8f1b57e2b280a00a1ca6e32623cd6910412c0001021210312241079cc93091a439524103ad200018e8840b00c0460471896e3e82f0f4626e31820614b8476d24825ba1a49000c186d31d518c2b07f4d4b11c82374db361a08aa8817805952a0edc2f4c8d44120108b59a1df002dcbc2f1f0b188f92fb97134808008020000880001ad1016b3380082141186aa758650801be08c92e59155cf54e31702834c6004d8840042f1628c418891e73ef6900b0141b02713c27cbf650b4bd3a89a9d051049022102200167e18cd16170f3476a2d3c93122324f5f3936db1009820f55b3b14⟩,
  ⟨[7168,4480,2592,1072,352],[0xc873ba9546210,0x6549a2cb83710,0x6549a2cb83170,0x6529a1cb43870,0x6549a2cb83107,0x6529a1cb43807,0x6529a1cb43087],8192,0,999,13,0x15cb0c02961fa3b0e050bd506a48a198856cc2266e2bc00ff9f604dd002132e894c08009501540bb0740182f10960d4⟩,
  ⟨[7168,4480,2592,1072,336],[0xc873ba9456210,0x654972cb83a10,0x654972cb831a0,0x654972cb8310a],8192,0,999,28,0xca25fe641d20018e2c6d8a2d78463138dc9a82009005897454546d661ea36d84150803db27d688136401fe93dd001049ba988c31cf425ea4ca5d78600800101d5c20d7a6524c52591466108004922201b0ab4b01d896325404904289360344048a2c919251b⟩,
  ⟨[7168,4480,2592,1072,324],[0xc873ba9426510,0xc876ba9423510,0x652981cb437a0,0x652981cb4370a],8192,0,999,21,0x15753d4420d55ee02e2fbf2aab9012e03a48aafb47c129de8430086e7fe900b39534e47c5199528dd5bc021affcc00019c2b0cf8a863b36060002c9e1080ce43f157004083a55096a08aea9a5⟩,
  ⟨[7168,4480,2592,1072,292],[0xcba9786543210,0xcba9783546210,0xc876ba3259410,0xc876ba3219450,0xc876ba3219405],8192,0,999,37,0x21299257b220b0a8086eca12b9b7d57f0603da0378b9a026808020d683aba6f0500497100020956c8c0c9004891e39ad7b72e62aa5d70b44623064b5dd246c810d8d1627f2683c6c068c97ec82ec9000100000608a41e9864ad14ba0ce304867cdc0500400c0646c0bf1ccc1c00a05469de3f14003001e01f1a3bf07b3a271011a2c293462e6⟩,
  ⟨[7168,4480,2592,1072,276],[0xcba9786543210,0xcba9783546210,0xc876ba3129450,0xc876ba3129405],8192,0,999,22,0x23b61160400066922eba59acbcc482f2c05004011000088a111c80928e6ebaac46b093aa5db80778ffc4bded9f7a46080003ce01a71620c839fe0400828b58152d94e37ae6b423200c7301d39d3ad79d⟩,
  ⟨[7168,4480,2592,1072,262],[0xcba9786543210],8192,0,999,11,0x1638086da725948524a590fc41685005ef19997687d25a00195300bdc40640c0e271804dabf212⟩,
  ⟨[7168,4480,2592,1072,100],[0x654921cb83a70,0x654921cb83a07,0x652910cb43a87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,84],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,38],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1072,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : ∀ P ∈ p33.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p33 (by decide +kernel)

def p34 : List Part := [⟨[7168,4480,2592,1044,1027],[],8192,0,999,177,0x1429a97c4d1c13290656f82f9de285d680b4d4b1dc4d98c0990a3c7487954a40134840e58182bc020982c1006108120aa184a0214895a4180588141820fae12a025b83bd99358a6be400e8073985afb4a92adad3590cbaa926003aa766da24ffdbbc625d43438a26bfe4f689861d2e10000a8088a00602008261180151218201800040804801ffca2b8a08acbc24ba86712b5347386e29239bb54afb6441091c07b0276f8304803da1b3957f8de76b07ed0c27400a800508014104c809a402d1100ab3d172105100ec09fa336d53a20e7c01da24ce94674aa41200778558d9bbbc0be6d18eb3946912ee5d0132cc6b42ad416be29260af2640450a3355438d28d2ee1d62e4288b6980fe96acaf0c8ff53652141019cbc425ac2f6ccfca0a0de2f20e8c19e308b8730bcf490d05cc71a3408d0e630208f431a6b41871837d01df34bb009b3159c7f3059d8334350d90c477a80f137d50c0af1e334aa0a86cc826ba0021b92a1bccdf7be1f92a3d0e32c914eadb291dc8f095a020020008000000001000008808100160002000000017481627a0ae5a3f5c473962aa80331b4c77635fe113b7b4ea5841299f6ca93a73d748ddeb90875d05e6753161e8f9b1a2401e8cbfa0c1f5c40ec8e7c1d05a79f7fbf148024600124007000200448890102004c0142004a8881af2dc785081402eb688c530a0e60d749511a558a323ccff2614eb68e02efb7baa59d938948cca385024d5c030a9ec382a32e340313ef2257d9d374164c67aa75bc0ea13290d810a00220200c4006d02282042884219822288f068203b00c360f2668816c124a08e9422dc2228aaa92b351ca2102e5f514fc52002361726cb95a4290f10b0887ffaec0b5fe13b0d9732da980ab4578fd5f5e0670f⟩,
  ⟨[7168,4480,2592,1044,784],[0x974cb568a3210,0xc879ba6453210,0x9b5c826a73410,0xc879ba3456210,0x9b5c823a76410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,770],[0x982cb567431a0,0xc879ba6423150,0x9b5c826a13470,0xc879ba3216054,0x9b5c823a46170,0x982cb537461a0],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,530],[0x9b5c426a83170,0x9b5c423a86170,0x682c5197b34a0,0x682c1597b34a0,0x682c5137b94a0,0x682c1537b94a0,0x684c2197a35b0,0x684c2137a95b0,0x682c1097b34a5,0x682c1037b94a5],8192,0,999,35,0x4af6ef3f70c080151ca5abc944063502e94d494c98d9284010000ae7b0156218b5028a04c1af201a630a18d854329ed4d890c409ac48d217c475417f9437e286204a6b8cbcc0c348990f90210400002a516e45c03a63b5ad8f655ac391811801888008ea0d38cb0d9815e755bd4002010120f6aad95986bf4a0ea1d86bb265⟩,
  ⟨[7168,4480,2592,1044,515],[0x9b5c416a23087,0x9b5c213a06487,0x9b5c146a23087,0x9b5c146a03287],8192,0,999,36,0xeb9a452d086609832f191e000d02234d956fed289db6b001044004c2ef0a882bfc5b39b95c8071a1021230a0ca8647c6521e67db442d0754620c071a3dd0474d7de8c2bd19f16e1098c118caa0000008049965bc7eb00db1c53a39f5d665100100c02aeecfc05c1fa4c303c4d0b876440024c20c0089a38916b8338befeff4315f169⟩,
  ⟨[7168,4480,2592,1044,352],[0xc873ba9546210,0x9426b5ca83170,0x9426b5ca13870,0x9426b5ca83107,0x9426b5ca13807,0x9426b5ca13087],8192,0,999,5,0xe346862217036892ccc77102bd83ce344981⟩,
  ⟨[7168,4480,2592,1044,336],[0xc873ba9456210,0x9246b5c7a3810,0x9146b5c8a3270,0x9246b5c1a3870,0x9146b5c8a3207,0x9246b5c1a3807,0x9146b5c0a3287],8192,0,999,5,0x98bb693e20aac8188a82205c46025822051c⟩,
  ⟨[7168,4480,2592,1044,322],[0xc873ba9426150,0xc876ba9423150,0xc876ba9413250,0xc876ba9413052],8192,0,999,10,0x3585809a11f70a001e18e324249011699fab83eec9b003d5c01a99b8004433f428e465041⟩,
  ⟨[7168,4480,2592,1044,304],[0xcba9786523410,0xcba9783526410,0xc876ba3249510,0xc876ba3249150,0xc876ba3249105],8192,0,999,39,0x4a3fdec58f532050780c51940401c7bf21f788e0dcc50e1021021811005553c544772a5502a11c631588a148391042bd0dd99615a85cdf1aed28565142a5b03d0b16038f3e1d23502809abd8a5868b62d2151010040800015ac0eb13e1120ed7b6253e803438030080c18948ae3a3ca171c53028ca28e5dea72a420080601c43860d1544253869ec973c6e6895c⟩,
  ⟨[7168,4480,2592,1044,290],[0xcba9786543210,0xcba9783546210,0xc876ba3259140,0xc876ba3219540,0xc876ba3219045],8192,0,999,29,0x16ae967c50cc484d0018311325452e58b081614852003021485b8ca01b9541900540030354c4aee0ce9495e30a45774e0a0242196c6dae101f2326bcc80e000100028844f6928c1678d20c95f150804624727c8f21d8003fc0908c0214a3102e40a03b82c22d9bb959d⟩,
  ⟨[7168,4480,2592,1044,274],[0xcba9786543210,0xcba9783546210,0xc876ba3129540,0xc876ba3129045],8192,0,999,20,0xd8dcb06204808300e875f5e5800210ba5abd8d895248081223263ec98a5a1a640e08042bc10f31f78d905000004ecd0a79198f84628343010388603c6481f851200a6d4f23444284b⟩,
  ⟨[7168,4480,2592,1044,259],[0xcba9786543210],8192,0,999,4,0x25a530e490d106efc0f4e01dc25c5⟩,
  ⟨[7168,4480,2592,1044,112],[0x654921cba3870,0x654921cba3807],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,98],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,82],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,67],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,50],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,1044,19],[0xcba9873526410],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34 : ∀ P ∈ p34.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p34 (by decide +kernel)

def p35 : List Part := [⟨[7168,4480,2592,784,70],[0x9b5c726a83410,0x982cb537a6410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,784,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,532,336],[0x672c5498b3a10,0xc873ba9456210,0x9b5c243a86710,0x9216b5c0a3487],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,532,322],[0xc876ba9423150,0x9b5c246a83710],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,532,274],[0x9b5c246a73810,0x9b5c246a83710,0x9b5c243a86710,0xc876ba3129540,0xc876ab9243150,0xc876ab3249150,0x682c4137a9b50,0xc876ab9123045,0xc876ba3129045,0xc876ab3129045,0x681c2037a9b45],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,532,259],[0x9b5c426a83710,0xcba9786543210,0x9b5c426a73810],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,532,67],[0x9b5c423a86710],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,352,56],[0x3529416bac870,0x3529416bac807,0x3529416bac087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,352,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,352,28],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,352,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,56],[0x3529416bac870,0x3529416bac807,0x3529416bac087],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,52],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,44],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,38],[0xc876ba9453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,336,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,262],[0xc876ab9543210,0xc876ab9453210,0xc876ab3549210,0xc876ab3459210,0xc876ab9213540,0xc876ab3219540,0xc876ab9213450,0xc876ab3219450,0xc876ab9243105,0xc876ab3249105],8192,0,999,25,0x11f87c0838a04b430a13b15cea4884cb0110007461c55a0188f20120c4f3431f1262a141c2226300c36be5d00fdc03a076d45f4e7c914040021b9dce0000d60140e900502b5515a03420d0340625e84a0051909357e81a640a0068⟩,
  ⟨[7168,4480,2592,304,164],[0xcba9786513420],8192,0,999,5,0x820a9300c4c94613787be2293b2421c02311⟩,
  ⟨[7168,4480,2592,304,148],[0xc876ab3129450,0xc876ab3129405],8192,0,999,8,0x6992459b94084597004647b14214374ae211ce6e0c059240632c5001d2⟩,
  ⟨[7168,4480,2592,304,134],[],8192,0,999,4,0x8218a28d125439c090de2a0584043⟩,
  ⟨[7168,4480,2592,304,100],[0x652941cb83a70,0x652941cb83a07,0x651920cb43a87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,84],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,38],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,304,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,259],[0xcba9786543210,0xcba9786523410,0xcba9786523140,0xcba9786523104],8192,0,999,16,0x2eca8b1204c8a3c9b65400852f0a510862c019041809ea4811479c8a132a79cf8bb100205f92ff5a5ec750388ac10a02f5d05f50802f00420817⟩,
  ⟨[7168,4480,2592,276,146],[0xcba9786543021],8192,0,999,5,0x19704d7456805a8e07093900997047cf04dc0⟩,
  ⟨[7168,4480,2592,276,131],[],8192,0,999,4,0xd0d16284c16ef0cb60a924a2c0601⟩,
  ⟨[7168,4480,2592,276,112],[0x652941cba3870,0x652941cba3807,0x651920cba3487],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,98],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,82],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,67],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,50],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,276,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,70],[0x652910cba3874],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : ∀ P ∈ p35.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p35 (by decide +kernel)

def p36 : List Part := [⟨[7168,4480,2592,112,44],[0x6543219b8ca70,0x6543219b8ca07,0x3529106b4ca87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,38],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,28],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,22],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,112,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,67],[0xcba9873546210,0x654321c0b9a87,0x654321c0a9b87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,50],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,35],[0xcba9873526041,0xcba9873506241,0xcba9873526014,0xcba9873506214],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,26],[0x65432190bc8a7],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,19],[0xcba9876523410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,84,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,52,35],[0xcba9873526140],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2592,52,19],[0xcba9873516240],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2192,2054],[0xcab9876543210,0xcab6873549210,0xcab6879543210,0xc879ab6543210,0xc876ab9543210,0xc879ba6453210,0xc876ba9453210,0xc876ab3549210,0xc876ba3459210],8192,0,999,169,0x441d7c42388f307aa63ec8d1fdf4e09b3c8222f699225245c3431642a78698224380405d0cc1ac66513702121d001810c00c208120180490003101088890207b5bc2da437866183c59c3b500dd77a32c518bff249c978acbfdac965809d1987c08971c77292b6da03f90b40118080a00092326110011801c0e0a600120005225a761926a53120a68f57092068090a8c19f6e15c2c27b28f86534bd80026339539cd8405943ec21efeb054101c84ec11814960398de7e08021180081365104c0c5011d80b203504f421100073c4f727bbd00114581f691229aa2decb977065a3780d58ef7fd69e7ad0ae0bd55d257a268a4021d84031f3d0080fcc66430de053c1246106249ed963dec8b62912fbe4a0cd42e1919018e12c6dbf59fc4b898771496b777da31575820c5f7efca513f80cbbc8eaf2b7ff43038cadf46369bfdd71718cd2ab07e9a1c42cb2c5024ee735b9e6667207bdc64fc53ec9310a06891cba5ddfc476148f5f84040001010882600002814004800000000820000000b1c4627c68ac43f5a0290161b5a524dcd9add6878840019930a84d0421141b8b9a1080609425c1a80ef6500a900c0a0e2336162d54db4e1cf8b836db8c72e920006005040140003000142c080838488446304092cf864b20504b1464e3a970a07883c08aa514e5013210ab06f8aeac2c94416a7244c18cc0859cc83201535f30003f572ea477756b256b880586401e95f46296f0036205104122818c09130000140080d08f6048080de846280657682a1170161d60c1472280204e428a518f21f8bcfa862d587d293d6ea2cd129ea424ededda82e40b306741255706b92e66dc283b71e7c0c55c46⟩,
  ⟨[7168,4480,2336,2192,1296],[0xc879ba6543120,0xcab6879543210,0xcab6873549210,0xc876ab9543210,0xc876ab3549210],8192,0,999,157,0xd434a1fd4a1368fa37c14a5b527d9208f650fbd833a174c0ad024189853ebf8a0270daa0006a003e60c050d082813222540203aa8418282f2c06e1832b3838d8ab24928ce403b6bec2502e28d7343cc01874093a43176226415bc47be8279fa153590cd209514088f100010020011840009501380006096a8430a11062295770ab421c040256122fedd48120a3294c03b933a4f4c598c8674223b193710084172504c0140110426e34040209ac90064006c9120215c0765d2310040402c8e0829949c115a1a36ded6ce7f9e1dcb1dbb3a2818664a2b20019c641c7b21e54ffd94954d38254189c11dc640bfd67a05a4d0d38cc1da890e26d553916fc054be81a8903225b5280933800435c67fe199b10a69138a324661f8958d9623eb3d4a54e94da6fab42f676432ca75803254908eb7c194bb683c1440937ff627514295c7a7c310eddd42f435dd7116363ec680c4060010024004444400000820120002100081d9dd44331165d8495c872e6db2c4042e6d07e05f8a0041f10326b4ce861d721533e211da593fd6e65662e70170748624269380c9915a60638a4ec0cc502808515254008622400d08800ce4848820519824383574451cc2c8e10f873ab79848599662008ac160e08960521c512b9c0016e0409c19652b7e6e06916706bc26a0008ad675052338d11e5e001080401fc4c447064980521004100002920010cc42c889018005414ca1204b1c8800206146b80350c515a3a45aa10c935065b127085a840b5f8f3507fc2e62c172540a6097ca25543445491c6e8⟩,
  ⟨[7168,4480,2336,2192,1284],[0xc879ba6513420,0xcab6879543210,0xcab6873549210,0xc876ab9543210,0xc876ab3549210,0xcba9786453210],8192,0,999,144,0xd164b1a15069434445af0ce676f711ae715e284108640160830420802ae8577910aa7060c526c100561e54484b36940000068214040d536193475cf9a642b13a6cd47a56500f28c5991e4966099276112155ceaf74f790ee53fa02240080201800000068000010824084602001c1590fc2a2d2e79a82b9e428610f698fd29081363e1b86f241e797dcd5af0db1429a1c6884c002015282d4250328acf072d1c50a3c134a29c100817003d2805351008d0c0a80c0347b56d9eb72512baa07b14d70db6e80ef7ab0e261592220c9b97b818d0294c0e4e8e440691c6493f2584ca544062f2d7bf60dbeff0a80c0138604d4a0121bdc224de330bb5312df385863302d876787505c929a19da62e62f93f5ea9056608d3231697f98a091128057ab8af9426fdaf81ec749045a90ecbe05426331e20000004214014082001028000e0000201001d4c53a89618e2741d74cc3fb11f6ddcd81d253302588ea640c50b066420941fb9e07e53a4f75ae85e204934c358892fdb1b14a8f40d441480081004000408480920000c81aa1000034842442d29e561c7065218e6f15050032103c31045ab10e472e603724040c03e01418000a5bb0910728ebc1af2dfa01e4060ac8372b428706430f902422206680062012c2646e79ac60b814f00c99505e905ea080c0310b01066e59409688d36b909b119d3d7abd0e6315438d76f2b5a40fd59fbd00635314afd8060902⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36 : ∀ P ∈ p36.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p36 (by decide +kernel)

def p37 : List Part := [⟨[7168,4480,2336,2192,1072],[0xc879ab6543210,0xc876ab9543210,0xc879ba6453210,0xc876ba9453210,0xc876ab3549210,0xc876ba3459210,0xcab6873429510],8192,0,999,93,0xd3ad210d3f603cf1bf8b5c7801b3e06a89ce85802301422b02003c82000812dc0424898d9a70a026dd3b511c0a38c300ef310d16ccc390fcdc4e87604120940011084208270180dd60b1451531ada914801a2625b1c89b238ccd74742d42924003c840c8b5928014c4032cc820b9c0b2004aad1192e065307a226070fe26e7c180aacc6186826127c4e56632c2529948209fc53cd2144cffec2d441eb843101a888b86eb84d4b0ebbebe3bec1cc620c6922a642d3d567127a7da141265bf20848ff334860440008000100000000029002013302a0d50fc8245623710f7914f15d155c774dff11e51f88882f248e80aae858c559288090a59085034188040424338a6000188460b02b004619880b9212d4a805811654909d0eb2fd191151bd92594a4a084001000009090400206081886ed20a48a490088280a200ea438c7f8a535151c760ff71fd50f0340d4440038f943⟩,
  ⟨[7168,4480,2336,2192,1060],[0xc879ab6543210,0xc876ab9543210,0xc879ba6453210,0xc876ba9453210,0xc876ab3549210,0xc876ba3459210,0xcab6873459210],8192,0,999,102,0x4389c7b88519ba2ea268f6627a95624cc22e0e4092440290081582248c474480dd322e119c80ba6d9bb53c0477b3849861a7b6b3b6d3946a4a4ec52a59efb610c421a1091880848ac08002d49ca219725015386c4480ac1425e3b5c1c80247628151e222c0b4690080c44803645950c4ed620659c924cad0702682bccc0277c21f03a46dddcb61f6c3edfab37163285c517a204939c0a041512e89c68c0a88607f966e8ee01b810040fc909b4c29e151f3b42649705d662703a34a20767a8d55968193e6b45df052356bb8bcec837827e56c4c6ac6fa545d08000048200800020002200000077c4e443948472503776b231a45bfe22c195f309445497ee33c01bd4475281957507c7247cc216010080210116082a340001b38248b1ad6843221900061cc0309742b7a82a68084c4026600066f170a956ecc14b55c2a9909d04ca24c9c021a00000000021074c874cd03050283ca883a069ca4a70994891457e0903ce417a8c1a689a05e0fc6534d724f52b⟩,
  ⟨[7168,4480,2336,2192,1030],[0xc879ab6543210,0xc876ab9543210,0xc879ba6453210,0xc876ba9453210,0xc876ab3549210,0xc876ba3459210],8192,0,999,88,0xf97aa2c643803b683b016c340148112ac780021868048876a4ae401031f5468418cc9490323cd92523c870828468dde857bc18156e1bb8846010030016800403c5e07009cea0066024ab6418014b8e035039890c639020000d55a4212c02270b48621ab2021a5050f898c0918481141604216f24ef7f7898183a0a42448580c09206c8c1407230002085b36f3827b8e3c1c109243c0fe9b9920f801475fcbf890f6fbd1998249d105bcbaaad936982d161c09f87e9e87026481509208c0040140000808000009b617094e95f3a6d2f85349163828781e4da08721cd08f414a26c819005f3272e600429000040000240002007219004bab2264501b480ca9b9482d7827eb009475e219603261c882dbe966291d48810700d0080401906d20a064c08800a5008004024b068ec68bd8efe0324c8741191cb9740390fd3fa34287⟩,
  ⟨[7168,4480,2336,2192,560],[0xc876ab9543210,0xc876ba9453210,0xc876ab3549210,0xc876ba3459210],8192,0,999,61,0x6307cf0c6d0cdff89c046be21904100a011400e6019c7e6e0de462b47c023ed8a0c35fc92db90b022000301850de220443dc140d0824023668621880408000082002804b30233d0e76a82c8429f12bc7be2537e2791306cf8b0212320114e449a6161907544ec4150730629cf65145958f89cb6bf35f05104f26e82897b756f397e0100000201110085a5189eaac503c9a90af1e3312a1583bd865ca3408d1231080044802000084497cd080ee00a1ea8e4444e66c5bc7ac89b46dbcf0d31b880906432100c4011fb04c42c6b0816b4ac365023dae6c008d259dd8c49b⟩,
  ⟨[7168,4480,2336,2192,548],[0xcba6879543210,0xcba6873549210],8192,0,999,50,0x2eab219dd6515905ae6a8820253090015d5660cbeb536113405ea6e07b4743512420401222d03422afaa200b6d18004e9482131f182c0144893039d46baa5d7e0c173870bec4078c1020f0c9f558bb7b82029fa5ddbdf9afd70e001a2522cdac3b3a9f708e4a1c2350e1e0208c80008001e794435342f580c2068627ffaa50c983d83aa8908041800101c15fce1e77882237c1a2360a5d9143a6d13fa0624e01010002a60820bb2e09e368b36048e5f77156fca32df⟩,
  ⟨[7168,4480,2336,2192,518],[0xcba6879543210,0xcba6873549210],8192,0,999,7,0x5fa801a138a4080fa03ca5f11f821001bc735019460f3015ec5⟩,
  ⟨[7168,4480,2336,2192,276],[0xcba6783459120,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2192,262],[0xcba6789453210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2192,52],[0xcba6873549120],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2192,38],[0xcba6783459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2192,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,2051],[0xc879ba6543210,0xcab9786543210,0xcab6873549210,0xc879ab6543210,0xcab6879543210,0xc876ab9543210,0xc876ab3549210,0xc876ba3459210],8192,0,999,116,0x87d767ba18f305abc6289eb48758d150000844e1040042004104008c10ca00cc5b91aeb29a5fdbae87742c7c766015763ee21242e1cb2ccce01c73908a2d7fe28dfb31d7e7d2ac91b000010c281c209001e1662088181c1f2083050401560d80818cb328321edb3a0355a3d76e2e04015304c1608ae412881c1611b06a0912020cc306113e8738228264500c2a9ac000017b6edc3e9d53a75eb080362dea0e00ddb1e924b5f230b680a4402956786f058925bcb8996207f7bc95609a6f050d52f00c298559358e0a6a6a12f673590e6eea71ae1602161a81d6c4d6fa479b28db24b7044164b130f291ec4de1cba159868fdfe1946f79402040004000000240000040000200e103c41394339edb56b141e2678a4315828d0aa7f7f126f3eb864a2dad2d2a400909dcd219b0fb6213d5d3a90a400000008180458001009200802e533fab8fe6c192a5d62676d0c0e6500e9739767c20a0225cf8293108367ca4454ee9f4109010521c0317d820102084403401a20240025040547170248480243dc4cf8bdc58e18807814bcf41afcbe6494dfe7cb6d40b65b68e71357854f0b488479632b59⟩,
  ⟨[7168,4480,2336,2068,1184],[0xc879ba6453210,0xc879ab6453210,0xcab6879453210,0xc876ba9453210,0xc876ab9453210,0xcab6873459210,0xc876ba3459210,0xc876ab3459210],8192,0,999,104,0xe0e43b22c5f20a657bdf83b48f0085114902b48f098050810b633348c83284427070470b66f084ff551d2b5de40da787222c40870c1037e230b83b7ced59a43b8a82700050c404924004606c6052450a39af21c96094420d130ba440016507292204ab6a9380880c813182802d4a25ce230489c0125848391892a5c21094e8542581eb695862a9259737db61b2e6ae0061c9658885025cb3cc72242a0390112456f2b323505b03df57f7fa08108717d1c74933f1b1715d2a621740d2b55483f00933d9af15eb8d40dc13299e30051743cfc705568aa42387b486e494a840080c910800000320000008001646002631535f045a799be4953e20306071ea17dcd1f706549da7378048a23edb6807d8f1a022002200102000e2040048022000b39850e3dc7804cae0332119c4909c632806420dfb4381185e596f688c2d8cb9126c9842ae90fb0011a1448a18001e92070803423ce2422b61a348c1441871dcb4f82ad4c37059c57a401a44ecac762652accbe5e804c98c93ac9c⟩,
  ⟨[7168,4480,2336,2068,1168],[0xc879ab6543210,0xcab6879543210,0xc876ab9543210,0xc879ba6453210,0xc876ba9453210,0xcab6873549210,0xc876ab3549210,0xc876ba3459210],8192,0,999,110,0x3fb894b13835e750bc2e55feb37dc0000c1401c821c0074953e519a0602803ad5094200062d0900b08297c9fa22f1149a43cf3507f7c455bd09b15d92165d0db36fcd8a6d342004800e0208a8245803215480200f200f8634d4154410e23029832191073c0f141528ba3acdaa91e14d910193005c4e0d904128003042c10ac8829a04c7c99c7206a804771005ee283af70bf7c3ac9e0ec5060639810a97591b57d0a9181cc1404144efb1308806ce82773788e09928496b7ca54ca80730061e4b06cdc5bc428262959de2e0ec3c0b122d9e6c1dec53c3c5457cd453bf2337bd1ecf19e143f5bdee005b11008090022000000802200100002a299830200c4d3ada872dfaa41ee411f4021051c4951a899c4b9afb025a9a0a74ca59757e779a9ab568012108404e1003500080402000d1a90902f80401b0a5e8f2bd6f4c5e20c87a031e3a40450370044c524e101130d102312cfcfd35e249b8001523000183d00600240ae44042892932e541601240c747444a92f46eaf04b07590a1a5089434c308aaa3a0287f1ca88d259c0202d3f⟩,
  ⟨[7168,4480,2336,2068,1154],[0xc879ba6523140,0xc789ab6423150,0xcab9786423150,0xcab6873549210,0xc876ab3549210,0xc876ba3459210,0xc879ba6513240,0xcab9786413250,0xc789ab6413250,0xc879ba6513042,0xcab9786413052,0xc789ab6413052],8192,0,999,65,0x1fb64759deca2f37e400444a11400408c59a05da11596182946ec67c57ddf1c63c64fad3b316e26686000d0250080000006b1138419a929291f64016000587ee2c215a3c07f298007c3a122120068354c002bfba3a2fe69db7945873f1ba095e641bb5123ca4eb62e360c50162999b8ac227ace9fffbc56ebfcecba8612f156014ba789d2a48ae940f684080000010020200049ee58c24ee1895ce1a195490f2160d33245bc234002b93fd00104c41224124058ff3980d64c2200c380044833707a2b293bce8cb45e3026e4c82c804a000903138ba99b50caf34a761941a49a5d2f2238177c0922cc58880c8⟩,
  ⟨[7168,4480,2336,2068,1072],[0xc879ab6543210,0xc876ab9543210,0xc876ab3549210,0xc879ba6453210,0xc876ba9453210,0xc876ba3459210,0xcab6873429510],8192,0,999,78,0x2d2370914a09f6cfa9dc002460083d254822f4055c0c7adc0b00dd6408ac5444956434e7fa87c280c90caf179257d89b9d42010100020800000208007992f75754285713101f6224b99079f274d60d0c31d600300000c440894420226c148a70e2811caadc0f173270061b031b4a7100e9013701243a724a184c6fda058301505417a1b72b01a72420ae6f1642ba4cda3cf3e7934f5b187c3ad56b745b318fba533e3bc20637c02008400000420000009f0c5eea3a2607a0a4b2514458182d79c63cbbcc324d099a6b6972bcf927020005800c080160a161f38a40cc8a01621c31805624a1203a0661b53ac28c6e0c1b2ae69ec882078001f1202902002cb460c878300d0aa0a0009234ee458cc4611dd526aa072bc1e14d940140⟩,
  ⟨[7168,4480,2336,2068,1058],[0xc879ab6543210,0xc876ab9543210,0xc876ab3549210,0xc879ba6453210,0xc876ba9453210,0xc876ba3459210,0xcab6873459210],8192,0,999,78,0x1f73f95814658811ca362004a0f6892200a0b1516d2d08251b56d1291a8fd45785c21526c4cd6c98672d2510e5cf71fa760cc2002008118c4a5123ccd3ca274fb186d0837512cfa18264813a0865c410100082008c60c0022a0ab2a5013dce1880748197f07b833fea86fdf832dd5658219197b091656aa04b16184e8b54044e90324b0d48e25200cecb8ba160bd27837919d2eb9ee71e39114785f53bd0fa862e7e93dc2997a040000000420000000076ae99b14673ca9683612363d86b6252afea6e14ce275313a167396f5b440182425500000440e8a041d082020eee8a64409f6212180201a62a813b918384acac526be167809e410a80001280194170068144e99311650a376493af95b59696264b54e00f012a4452ad2fc4⟩,
  ⟨[7168,4480,2336,2068,1042],[0xc879ab6543210,0xc876ab9543210,0xc876ab3549210,0xc879ba6453210,0xc876ba9453210,0xc876ba3459210,0xcab6873429510],8192,0,999,73,0x1255a1baec9ad28ac92464204010eb6a4db3444c215e260a4a18262ced510f182f2a476571bf5e9f991018ca07d040405208a000010022c993021aa73fe742aec608637882d0bc8ed2ea0087000a0e521c098293004570c056e0796b40192f9d9bd4dee2f54a18144401f1355648d0c2b89004b4b3815092bdcb2cba24a4365baa17c7e08a19fa918dfb8454f10ef55274263b037017cc56ba89c049064040400608800283709b5751b8512752250620038bd06c990640442382365506a7d52302028489022203004660729032500ec233421e6552c18c2544066a0fd8dc2e9edf8b40f70c0027161000010080a0bfe074e1a7da781bb1e9d404396be905149a3cc70d37451cf3fb4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37 : ∀ P ∈ p37.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p37 (by decide +kernel)

def p38 : List Part := [⟨[7168,4480,2336,2068,1027],[0xc879ab6543210,0xc876ab9543210,0xc876ab3549210,0xc879ba6453210,0xc876ba9453210,0xc876ba3459210],8192,0,999,67,0x67b43c1c1f4cfa3980d3a692d8a1e04094400121040981c30d654b2904123617c9a2f698cc3fa6570238200410100000022011667da4622d9533d55e0896124a2962792a3051e85c4488401890d0405045685398d62ceed18a986697adad0eb0c7683420572a27adb6064130b31a138555e05cfab9251bf1dceb2e48bebd5425872370108653e18965fb83920fe4f100010000000000019412d3bcc50f50c2f2f13bc7a775a6efbe3ac50d0fd7ad72700408b4000a10c00f6a7021023288a0c400aed9210a461851004691c80476c4cfba62a00410c440810221aaa844a6242149013d796f2c82f92ec30c2ecf839817d5691a⟩,
  ⟨[7168,4480,2336,2068,560],[0xc876ab9543210,0xc876ab3549210,0xc876ba9453210,0xc876ba3459210],8192,0,999,48,0xb2867f49703bc4188c33141009c061006821295cdc3bd170ce221fd1f6ff0650002200402821d14c9e30f9051241c489600aa7c40d8d9be4480b72502d8f72e1f8ae04002aa22ee7719e0510ed0aeef0e81ed239e5fadca8db12ac9b46ca26b4d1686c701371005800000000fe806084411ab3855dce662d11014a1040430020504510042e47a338e4f0c69c23000c589452acff043bc105822348872060699c91700041edb028162b4e0b8f9688⟩,
  ⟨[7168,4480,2336,2068,546],[0xcba6879543210,0xcba6873549210,0xc879ba6523140,0xc879ba6513240,0xc879ba6513042],8192,0,999,24,0x6b454a62e428980a46fc69258b074d693040024584120228c12124164e587d68e486450089a2563c1f4c572d60b2a696fb412d100001ea7dcea5c668ecdf5e020c3a24b28094934049de5f05a928ba16d62a16d5dfb0d2⟩,
  ⟨[7168,4480,2336,2068,530],[0xcba6879543210,0xcba6873549210],8192,0,999,16,0x796040062149cceee4a90009afb09cc602ca21216cc662919d8c87307cd3f9485176000261d5b2c899b4202601c89e904da7082cf39311429b91⟩,
  ⟨[7168,4480,2336,2068,515],[0xcba6879543210,0xcba6873549210,0xc879ba6523041,0xc879ba6503241,0xc879ba6523014,0xc879ba6503214],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,274],[0xc876ba9523140,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,259],[0xc876ba9513042,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,176],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,162],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,146],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,131],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,50],[0xcba6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,35],[0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,2068,19],[0xcba6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1184,560],[0xc879ba6523410],8192,0,999,24,0x65330b92b6f20c010cc1f33dfcb749808020152dcb730544a9949012402b12411a91ab0930469180786e929b76533c810fdbb560281215416c1200c586126d18118025c002c7065981dcc00204e05d190d4e404741d139⟩,
  ⟨[7168,4480,2336,1184,532],[0xc879ba6523140,0xcba6879543210,0xcba6873549210],8192,0,999,6,0x396061c600b8988dca241dd5d7240c2621457040d238⟩,
  ⟨[7168,4480,2336,1184,52],[0xcba6873529140],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1184,22],[0xcba6873519204],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1168,560],[0xc879ba6523410,0xc789ab6253410],8192,0,999,23,0x1f9ef70a6062202b1351b029777163a8801008eb6141655d0800006f6ea0dbd74d9e5755caa311e6b5115babcf0864d154040440d7f7700264d644c4908010ae4050919ea50986a2048a2162eb0792e30109a13⟩,
  ⟨[7168,4480,2336,1168,548],[0xc879ba6523410,0xc789ab6253140,0xcba6879543210,0xcba6873549210],8192,0,999,19,0x47fd5c03605a03d1f87e0cdac0260609040a03d426445a3625c786800ccabd03b682eaffbcc71926120000927f85c0da21040520055984a30907837084e8862004782059fa⟩,
  ⟨[7168,4480,2336,1168,518],[0xcba6879543210,0xcba6873549210,0xc879ba6523410,0xc789ab6253410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1168,52],[0xcba6873549120],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1168,38],[0xcab6783459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1168,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,1030],[0xc879ba6523410,0xc876ab3549210],8192,0,999,53,0x12c26ae404427c024a0a35683437e027ac14a6402de5bb24091e6d8500148dd03130eabc92150284200a192e1569de0540d35a3a4a500260100215204e0012280e44296f5030ed9e7e228e7e52c0dd83b3a9b408f476114ee2579688c6208109a5a9551e5811a38199c513f563b0022391102000402000046679400a23bd988030aa3468f187384b57a41864490008010f005c83dbbb35843a00a0441a2c3b7612a077ad2e523802085c2e001821a98d00013d35cd7d7ad5731395963f010655a⟩,
  ⟨[7168,4480,2336,1072,548],[0xc879ba6523410,0xc876ab3549210,0x925c416b83a70,0x925c416b83a07],8192,0,999,35,0x437523e37b284bc09c00b0078c0963b62d48d973c0dc3403b00509438861450d712309c4118a00c66dcca245ec7ded83ac10469770eb3f23912d148d821fbf8cf2d6253df8eae7fccca2b000010000aa6cd7544b3ce0835275ab66411018401519d0e4e811ae820028e96c58755c5e29f070300881a005a4929862d0ec8103⟩,
  ⟨[7168,4480,2336,1072,532],[0xc879ba6523140,0xcba6873549210,0xcba6879543210],8192,0,999,14,0x1931183b911bc2c921003adcc5f1902921219e71b162baa1a0f87d003d9000283d9103b26220235ad59d56a58b01c1a20dad3⟩,
  ⟨[7168,4480,2336,1072,518],[0xc879ba6523410,0xcba6873549210,0xcba6879543210,0xc879ba6523140],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,164],[0xc876ba9513420,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,148],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,134],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,38],[0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,22],[0xcba6873549102],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1072,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,1027],[0xc879ba6543210,0xc876ab3549210],8192,0,999,40,0xedcde0dcff20cf2a0607131041c90890d149405ffb3251fe80c041801280353052c17721b864c170060d0311507970300c07c6e1c39d6f49416e0157b7a81103c848882410396020169f93e5ccaccdfc0e9e33200b0801000080d31861f653f2e880f678c4b67d5c370f00120000601d89c2f8d0e8a8446b18d01c7953851114918c6ac6c12e53b2c50322a85ab22f1354⟩,
  ⟨[7168,4480,2336,1044,560],[0xc879ba6523410,0xc876ab3549210],8192,0,999,24,0x18ebe0b0ab804500157f8bc0cbacd4d4020008f47c0071cf71d2050029f829f2de0485a6e2611b616cd9c5e953e9aaaad74e4e341480c96921cac13900ca24401058366b049084007b0449ca0e0605b0811e20b945f716⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38 : ∀ P ∈ p38.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p38 (by decide +kernel)

def p39 : List Part := [⟨[7168,4480,2336,1044,546],[0xc879ba6523140,0xcba6873549210,0xcba6879543210,0xc879ba6513240,0xc879ba6513042],8192,0,999,4,0x1867c045852a2d6f38427142943d0⟩,
  ⟨[7168,4480,2336,1044,530],[0xc879ba6543210,0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,515],[0xc879ba6523140,0xcba6873549210,0xcba6879543210,0xc879ba6513240,0xc879ba6523104,0xc879ba6513204],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,146],[0xc876ba9523140,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,131],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,50],[0xcba6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,35],[0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,1044,19],[0xcba6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,518],[0xc879ba6523410,0x642c109ba3875,0x642c109ab3875,0x654c213ba9870,0x654c213ab9870,0x921c406ba3785,0x921c406ab3785,0x642c109873ba5,0x642c103879ba5,0x642c109873ab5,0x642c103879ab5],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,100],[0x654921cb83a70,0x654921cb83a07,0x642910cb53a87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,84],[0xcba9873546210,0x642910c5b3a87],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,38],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,560,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,515],[0xc879ba6543210,0x654c2190b3a87,0x654c2130b9a87,0x654c2190a3b87,0x654c2130a9b87,0x642c1095837ba,0x642c1035897ba,0x642c1095837ab,0x642c1035897ab],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,82],[0xcba6873549210,0x654921c0b38a7],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,67],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,50],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,532,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,52,35],[0xcba6873529140],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2336,52,19],[0xcba6873519240],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,2054,1060],[0xc879ba6543210,0xc879ab6543210,0xc876ba3549210,0xc876ab3549210,0xcab6873459210],8192,0,999,64,0x711a295e544e4d6d5d21a1106c000000808a462402523199be9c04e9b7a4c74430fb38ef57f0f065440a0000800000258101f94c5884dd52302461540cbe0502c0e0458a431e148634171a113801e848ed76fd56015a50ca20a350a05405009cdf8866d69630452f120a0d09e3f707c0456864b997af7a688cbd9da468b06cc70958803cf08091be80000000800080006f5306d671ee00f820901f2a048d6e4d010c91f17c4b1bbe000208044884244d02188728021a4820c4f0528ba23848928aedf35816f9ba7f169f542005940980612029d37229725da8678aa2eb138296b178069472448444⟩,
  ⟨[7168,4480,2096,2054,1057],[0xc879ba6543210,0xc879ab6543210,0xc876ba3549210,0xc876ab3549210,0xcba9876453210,0xcab6873459210],8192,0,999,56,0xb1f58ed9d7035507020424890829b04d61d0705014736b25d1c9d0571fba041c06325720148890286808898243479217d59e883463811503a0e10563c2011d5a1612801444c23165ce6a6d8025c9660423ed41501bb3ce179e723110150830439d003a2715c4b4f7c60e298527b1ec18d3d0f8d2c39bc18120000000040028cc82f77f8bc648c0969773d3bf42d38ef37f31f80026c6e0a00381ca593013500c3c75c911050628202be38e76845e985a08002802340884b21a032d0a21a777f5d6e5cad7f02406c69971ae⟩,
  ⟨[7168,4480,2096,2054,548],[0xc876ba9543210,0xc876ab9543210,0xc876ba3549210,0xc876ab3549210,0x954c216b83a70,0x954c216b83a07,0x954c216a03b87],8192,0,999,34,0x3580ceb57200584b011a288534d25b37e43ad68cbd5003800083a212798813c6bc31173610358a025b308eb04948ed63711ad0141215313030c0c0853d054f01023d924c71b69f6ee1048029402418a4864fb664087384421ae201000050383ab38adec589e8dbddca31a00090d2a52dc003028250d35c1f12b8bdc⟩,
  ⟨[7168,4480,2096,2054,545],[0xcba6879543210,0xcba6873549210,0xcba6879453210,0xcba6873459210,0x954c2168b3a07,0x954c2168b30a7],8192,0,999,13,0x13f204a8408f8885417a24292165c850b9835ea0b60a140ffb0a47a10801b9149e6fc20c201e0490d02c0088315f354⟩,
  ⟨[7168,4480,2096,2054,292],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,2054,289],[0xcba6873459210,0xcba6879543210,0xcba9786543210,0xcba9786453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,2054,37],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,546],[0xc876ba9543210,0xc876ab9543210,0xc876ba3549210,0xc876ab3549210,0x954c2168b3a70,0x954c216b830a7,0x945c216b038a7],8192,0,999,38,0x3b3f0c12270800cc80075d9005bc28b90cd36bdbff6f04a90018000002659eca18dbae2bb1a0c62a01126e211340a2430ddbe9751883821aa15d3c34d929900f788a4bff018dcdd7d56a3a271e3445930420820000c055f777f8cdd3c6b712e1514027c78080512001c4d4ba35f3e0b02437f0214e880b2200a60002746d479af5db0e52b71afa8031f4⟩,
  ⟨[7168,4480,2096,1060,532],[0xcba6879543210,0xcba6873549210],8192,0,999,27,0x171ebb382665082220408c5ac06ce145e31448000864d30d828d66205534cb3109464395a79871858c58a37acc6080f5266070e266a837fa21e000000088a5e2a77393d4713526420089d50e86c016a950208a03f0488000222ee99c5487ab68cb4d⟩,
  ⟨[7168,4480,2096,1060,530],[0xcba6879543210,0xcba6873549210],8192,0,999,22,0x2cf1492004803ba13d6c3848bc8d100814b907a8d61e8458c2cc880683bdba30ab44e854182c091e1f40421f976eb7092200db15f9091715832a08801b459180340c2531ed02f021542c5d43af8c11e2⟩,
  ⟨[7168,4480,2096,1060,515],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,290],[0xcba6873549210,0xcba6879543210,0xc879ba6513240],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,276],[0xcba6873549210,0xcba6879543210,0xcba9786543210,0xc879ba6153420,0xc789ba6143520,0xc879ba6153402,0xc789ba6143502],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,274],[0xcba6873549210,0xcba6879543210,0xcba9786543210,0xc879ba6153042],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39 : ∀ P ∈ p39.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p39 (by decide +kernel)

def p40 : List Part := [⟨[7168,4480,2096,1060,259],[0xcba9786543210,0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,35],[0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,22],[0xcba6873549201],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1060,19],[0xcab6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1030,548],[0xc876ba9543210,0xc876ab9543210,0xc876ba3549210,0xc876ab3549210,0x954c216b83a70,0x954c216b83a07,0x945c216a03b87],8192,0,999,39,0x7e2ae42c5e48068212810d4062da095189b4528c67d9c39660200010a0078d6f0882ce256681688091490a207c4c4cc9353e89c136d64270c73a88cb719466d4b0188304ca2080d7df0f481e606cee7d5017080000040000b50230f10dc194080930d0f51f98850c04828110a6026269c3c36df5a3343c6c0fbf05b2290242441389d82982af3b3f364aa9bcc19⟩,
  ⟨[7168,4480,2096,1030,545],[0xcba6879543210,0xcba6873549210,0xcba6879453210,0xcba6873459210,0x954c2168b3a07,0x954c2168b30a7],8192,0,999,15,0x11fb080b49c092ba5310000f91e1470d96c0d0dee9a1d6281a1e2b20548253db40020da829b027a0068320e52434a512185b42bfb88fb⟩,
  ⟨[7168,4480,2096,1030,292],[0xc879ba6423510,0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1030,289],[0xc879ba6513204,0xcba6879543210,0xcba6873549210,0xcba9786453210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,1030,37],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,515],[0x941c206b53a87,0xc876ba9543210,0xc876ab9543210,0xc876ba3549210,0xc876ab3549210,0x642c1098537ba,0x642c1038597ba,0x642c1098537ab,0x642c1038597ab],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,290],[0xc879ba6513240],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,276],[0xc879ba6153420,0xcba6879453120,0xcba6873459120,0xcba6879453102,0xcba6873459102],8192,0,999,2,0x2cd2120da1e1d20⟩,
  ⟨[7168,4480,2096,548,274],[0xc879ba6153240,0xcba6879453210,0xcba6873459210,0xcba6879543120,0xcba6873549120,0xcba6879453012,0xcba6873459012],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,262],[0xc879ba6123540],8192,0,999,2,0xce844e1b2a2e4a⟩,
  ⟨[7168,4480,2096,548,259],[0xc879ba6213054,0xcba6879543021,0xcba6879453021,0xcba6873549021,0xcba6873459021,0xcba6879543012,0xcba6879453012,0xcba6873549012,0xcba6873459012],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,98],[0x654921c8a3b70,0x642910cb835a7,0x654921cb038a7],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,84],[0xcba3879456210,0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,82],[0xcba3879456120,0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,67],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,22],[0xcba9873546201],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,19],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,548,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,518,289],[0xc876ba9413205,0xcba6873549210,0xcba6879543210,0xc876ba3419205],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,518,69],[0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,518,37],[0xcba9873546120],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,292,35],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,292,22],[0xc876ba3419502],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,292,19],[0xc876ba3419520],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,262,37],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,2096,38,21],[0xcba6873549012],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,42],[0x65492138bca70,0x6549213b8c0a7,0x6543219b0c8a7],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,35],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,28],[0xcba9873456201,0xcba3879426501],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,26],[0xcba9873456021],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,22],[0xcba3879406512],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,100,19],[0xcba6879523410],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40 : ∀ P ∈ p40.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p40 (by decide +kernel)

def p41 : List Part := [⟨[7168,4480,560,100,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,70,37],[0xcba9873456210,0xcba3879106452],8192,0,999,0,0x0⟩,
  ⟨[7168,4480,560,38,21],[0xcba9873546012],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2096,1408],[0x9b765ac843210,0x9b5ca76843210],8192,0,999,204,0x1b3294b4e4cf458923c319c9e3643341441e853a7ce5b1c42fd3c5d14009720501a0400a1020014a844dcb2020b1704188808243028b6f408da64568dc0295282840a00249e8a440784721d10576facdd624ac58abdfbe3da630fd00f410d8cc0beb7e2e1feb8a76c93a0fef2ea98bb385bcf403ca0b633a9f7f7026fc79844100420129020038800b0001203c2802083c0a8401012064c2098ac00e05685c9036140de30028255019003902b148c8a8a14a0c97b10e0081fc8145d091ee804205000203f4404c8e941b08801dc4ce915602402513c41a001c220e04461ccc648003a003080e0082142093db5826820c11200d4c12831a23101617c1d64868e64631705e1bb021f75e9ff9a1906616d3c25943446cfed3f193ea78233721501ca4898c30011502541f640800706195e05f6925082c258d1f543686030417b2a877ec40f63e98d9e040d67b78bf2b2d01308a8b8b8f21d276a6110040d39cf1dffa1b2f18da81b7e70d7061be59159a61359fba9888ea67939adaf6017485c98f6037f0c8aea1117215f324b212381f7a25e5e5745bcbaa634d41b720560bdaa5633b17402b21a0819c5a3c5f4254b4cbb83200020004019842000050100044006180050002000000004408192ec092b2c0184bf162a043918ef805a50ea2c10ba2ab3b11514081d980e206186e28ac4464230c1a41b212c9f950116e13a2cf3911641a003396ce2ac68a309358c3608c5f8522a110923b2cc00000008244c422a0682c208060860c62000012c866010102017efc9197c1b0159550101446218104090b328291300364c6813517de124cba390c4685c1ca131420c0059532cc2680921c4ca3e511fab5bed1996b0254c0b6cbce715112638f5e83d475c06028022000c54404c685004c000422013100020002064d222e80355c4934700233a181811a23e404d7cccb2e4b1c150901451729ac594c631cf60b4979c6694978b626a0059cb9bdee10600eceb80756768faa1d6a8481a0162ae185312f71b9470f852de4068⟩,
  ⟨[7168,2816,2240,2096,1312],[0x9b765ac483210,0x9b5ca76843210],8192,0,999,240,0x4a57c2e9501376868ad90cc64cdd8a39c63e1c3d556c5e53735ebb5b9d308143314c3358b3248891914a425026a520b6a028c06b02470329410780500218489240860c0354662211b52c1958c2005d971a109db888c690f078ab9ffe467f28a25ececc2b570babb995da67b9064d677ce22fabfe7fffefc340d761b3a0aa2634dfc36b2636a83903346782822b232877300690fa4dc02180c8a028270400600c194c100e080c02401808640004206001002a0254c6612119144810eb88116413c591f002cc0641959131388493aefd158c090a0a060e13c01baa0b40a202803105823c3a40b61a9b11ce952cb5c5e082612297401440607a271c98221e4201189154070004b00000178080f408c8920568bbe3839f85102265dcc1a10a620409386fa90b24bc604d340a74220db31cea91f9a8574516b2eecea28faa24fb43606ee6e0a8e79e98f2078dae8001859b9ad8280a3bda8989cd3d548a3e1d68c061810f42a9f99fa0ed0531f46524e826c2e0865d54ab90d0331ccda9132c031d01314f74208903e16300b2955767c8680d84d5163a2ae5a1722644dd36e4e4ce32067645547e6a60cebb76704b723bfb5db12810642e9d84c979965a0f905945146d1736e13c073300c055bf4c5116adde251d7f7c5fc51b76654cc4de45cf9b818936a14bea93f209e32b725c2f64651a06468cb24f17c65f29b3d9ac829b00c050480500802020c080400000602050004a0014801800260100801000d9268695c8bc094205280bb0e78c84dd04c0002d6277e0ff4870183341048813210560e564cccc3228264ce30e95863d04a18b2c0380197c26280f774e27a83320db4700c53656207ca31edea08d2418a31a8437990a2b3cec6b044a08120284000001c810230844508ac600006000008030000082021000fb95e5c130092b213232ef5c51120d711015c21724ca248216a339f92a916a0470a4a8020bcd60312510b3832b5500e3a506b24e39090efc44d809a399a8958480acb5dbc81f09fcecb7dba419b505288fdce2be06f88479fde608c80040989000850c545048040234005ba02c00116e6000108504c820c8d425330f6361670a02a2a0a0aa58c0d28015c2f70a11851ea9480a059e1582e1c14c5a8df89a48f93f28c23ee0e104959a93900e86f85022ec2b42822a0d61232639956942260f512560c0199a4415b64cf02ecd0be12a61f35f⟩,
  ⟨[7168,2816,2240,2096,1288],[0x6b7ca89543210,0x9b765ac843210,0x95b6a7384c210,0xcba6789543210],8192,0,999,117,0x964f56f0edc776e7aef41107ecb98a29438250c006123470c8414002002025e06c387b484c5869a5a07facdf5355fc99bae2c401dd51e62e2aeeee9ffc20bbcf5575f60338998c154a002420a1208c0150460a003801010d04d02822539a54088b824c0dc72681304500a390afa2820510a09dbe885005c0119a0006c91ca91106d02438245184130ab180830037154178407c6f98194ffb24204c992ad62418f1a81c85f85901a44f7ec5b92a0300a4480f809954819c562ed6364508f29d279578547ee33d66c6871d8908ce429e3cd1eecb8ab3f4733bd2f77741ccd47ab33ac62b29384e2cf9dab7054df65fe1015c4e08d755693ad8402800204050406000100600420000161ea231796134b5cf4c83150a9a894123e32a800a0219c0224b0c42454ba104186a5763032082620803731208006000900288668080110001221d02d48c984441a88a78b7101382e83474c3b1d03d49665e9e918f5f9639532aa0c1233ea43679c03047ac6ec94021e00c441a91590a0120002510811a70e110872100162d70d0ca13211011560b2fee0120015086424c447f2c190f007684ebff1ed14022098a⟩,
  ⟨[7168,2816,2240,2096,1284],[0x6b7ca89543210,0x9b765ac843210,0xcba6789543210],8192,0,999,167,0x69b0bb97e16f91eb04726076a28c328eb61a8be6c6640e48040ad7682a502680209cc485b0382700d20305624f0760410da15e0262ae8260d4870fa1384140d2b2ff3ba5db1c74866dec325a79aac719e872d99818a8dd9178c61043e2ced872cc7f82899ddaddddf6490e6103811022c10804140368440808300882c0332c6131182d5b9a1dc066101904070142982e023f0610c22391f89c4473516309121ecb49cb06d400f51119102079484b2d687082422b09801f0f2a103a20148c942d080121a500127a61088ce381600b8f010a047ca4b533fd0e492f25cbec8f3a9ec72661e20768fa70223064d6a9c0c9314d8fe1be8e58d06712867e1016e21d1e5e81fb060184b87c00632b811d4223088167215cc486e45873b6ed4f02554fb4d34320f840cd95c25bad865ba321dbf6f52eb41922cf49520eb496f37780b4d20fc3b9150127eb30421b017059b02d3e2f39332b2c27d47665c7d61873c56ac6ad1aa11128000c0000800038000040002010000000000800c1007425ef3eac6089535d2f78af476296f501a4a82a532b0cb43015ce0d2a8284cc100dce073518d02e641e82185641aba402a8d5cc46a148e63a30211bf030000a215840600800209632c051812420000204631f89031046401c248194009a615879a02249431425242d817a8c7c1948c31d0614a60059413c612202580882d88ca3f244599e8907b4338fd8fbeaa4190940414000890a1a0100087003a846212104401c02ce1765232ce84040e1b6440808a263303d2509444002d319410dc5414701e14e7f1d433de67398081ec9a878b1bc628419204137673821ad8c255894efd0048⟩,
  ⟨[7168,2816,2240,2096,1064],[0x6b7ca89543210,0x95b6783a4c210,0x9b567ac843210],8192,0,999,50,0x3892a72e7c06604a514040a0c3602ba409c486ab0fce53b2a1b71374e9efb8422c0405364a4b508854906c09081c36288a5162b009145a630112f922404520f059e90ca610b425edc418d698742b260c8a4856b00378019b96e6e09b924d3221147aa7beb0c747aacd956a4000000040016677ac1640bc0813eca7b261421d8619c660d004b081a220d11a508584368b1980b38158e0275feaf879703a00023080ac0078a1519e5002126f64343158aeaa41cfaee52⟩,
  ⟨[7168,2816,2240,2096,1060],[0x9b8ca76543210,0x9b867ac543210,0xcba9876453210,0x9b8ca76453210,0x9b867ac453210],8192,0,999,92,0xeec6ac3c364a04fa009d56d002c840ac1a031291968012b3420010285bc600e2873c8ee02a76fe79d26b52e458a4d06cc9f971bfd4373c08139800f02001000009114084681960748dab0e8500c8f599136003ca021ef6664894490224a4aa4ec882814409cccc4531115b10670723b5411119cd39c6e84063b9586ebcf15dcfbd4b4c4debdba807785d31cb442c0f2211463f981200d149880d8490c8dc962034cc9af18a5ed99c663c6412622403e09fded3326070a940107d207c3135e1adba8f92e080120000000008020000c047b6c31f7e7e0c1385644360730580c8ada592d0aca91313ca5ead5da42f271697019144080040630325260440ac4a87010a790b80a00a0bd028aba13b169c5c1249491011060fad75212f9d9c01adfc3542068c9400800818f0b0a4a89000242b13f97820e085bd080789c3b11a45409e8282a11b800021c85cbec0c5c27⟩,
  ⟨[7168,2816,2240,2096,1036],[0x9b8ca76543210,0x9b867ac543210,0x95b678342ca10],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2096,1030],[0x9b8ca76543210,0x9b867ac543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2096,44],[0x9546213b7ca80],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : ∀ P ∈ p41.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p41 (by decide +kernel)

def p42 : List Part := [⟨[7168,2816,2240,2096,38],[0xcba9876453210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2096,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2096,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,2088,1408],[0x9b765ac843210,0x9b76543a8c210,0x9b5ca76843210],8192,0,999,119,0x27d539255963b44f59a2085db7b077924b11874010654e10c2408842018001209c70309901000218204f10cc3961697ae8d77ca9bc260d844a487262d3c18ecc6f8008fb2e6a437ac8cfd108008918100014801014040008830cab6e458dc517c06c1093a2a18881a9d10cc89e3bd0008f2f03840f8092513060d820cba48e0c029582408da50d06160a9c48b0a2c6aa906228408419990309d7d03178deabda01e21c395771492f465910b98b9060952387145049c56161150382210a86d16ac11cef5c987f3f45c568c0fa5d5969c14437a173ddbfa195fc596b3dca649cd3034889c7fec92144ae9604a184a64e315d1584f5d18744b2136efaca1801c8320000001511201000820000a13c2009a88faa111c9319c80a2d9a21f00733809181a19952a2193463997ae1966b8785854716bd767a4d2712f14920012481810009010860200008116495713484453704150837a2c7ed6099681b61006a7b0ba2de2662b40c49579b0a0a459ce533f7c42de685c4802201802088ab800c40a20c9d0400ee832c342c2e28f8075e90e601330285cb149f8c336780832156e8156690002af7c4768aa2c8fdf565bfd479e⟩,
  ⟨[7168,2816,2240,2088,1296],[0x3b5ca89746210,0x9b76583a4c210,0x9b765ac843210,0xcba3589746210],8192,0,999,99,0x7722c274026565a524357c3b98202230b6f402c25408b025da61ebb1282018842104691000007fd0299d84f13bb12a312a66f05d4087f2ad8805fd0fb7db048180c903210b03040404c0124042a00e198a828a372960126048405252004200edc62cab6022010209599b3b958048c4e38a3c932810c8888001b4e3221511a13a6916af7e825a83b45860c0b7b075e29d5b4a577ad066c8c8c5e0c92cdd02947600f22496e20cc898ce899e30186e609c07430a5c0e75dc57e4ca83a36ab60c766da46ed1962911779d0d631720b646dc963ef210100044c010000950004aa0356029a54135d3d8d158a082b73a25f60003b1389a8c2e4418c7e012dd0830ee7945419a851012040c484c201022900c001de8084a4044637ca188c61c612fa26088908c0e1f01a5433d62f3c756a48e47cfbbe270bbd021c100200c10001604a144836b4586e07a71cf600861d003298c969da8e4e4d2f2007d12394f74442e0b73d285dae1480e⟩,
  ⟨[7168,2816,2240,2088,1044],[0x3b5ca89746210,0x6b735ac849210,0x9b56783a4c210],8192,0,999,7,0x47cc20fbb01984622aae78c00d1527024a518b20934c0213440⟩,
  ⟨[7168,2816,2240,2088,22],[0x9b56423a1c708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1408,1072],[0x9b5ca76843210,0x9b567ac843210],8192,0,999,146,0xca9ca65787b39bd585178daade062a4cb3b6684408081992821911409a51b040a210904e0160f194488342582b80194b9266406b492c4828db57bd16f7291c93ef71adfea8631549af8ba5300efef2395ae597b52ddeb6a46d70b9042080c89001120640b0600688000600102018f4c1c55b0992160d92c24e41ffcc3911a47d3c7102503ea44488e4117a012a2b052e3d7f0814400002c4132e220188180089742f610031b82d77360e7114665f94195191a0f4263110538362078cccffc88d8eb03477b6e09f1b12c96852f0b55a4f46eedec0ee91006b2cc6023f60aec71a955602c7d2c921080a2428546f8142c40a3d526b1095020a551fd3f148632205a1d74b903327a82d088a5241c3bd1cd1f29e3c916df534fa1ebb6a1db6fc528afe95624aab870ab00cfe76ce12964de327aa3fe49fc94000010080040011000204a0230000220a0024a5b427866808e32ac46ac420113af421649ac98304443702b6a40bcc1160cc000d83567cd6c002105c41b12b6ea7844c2301633193e1080114408030049041e010845200181e004a484aa80ed0122edbce0549180b29a81812846b27203816a089066aa182d482c8704e02290978feb684ac34664a575a74006e2e905784dc41c8822024048224004502423110110409708e801620b2bcda7640ea000c52992000a0011c282200a2894df19a33d13535936700460818cd4eec4978acd1c7ab4046b0a138be0fa67d⟩,
  ⟨[7168,2816,2240,1408,1064],[0x9b8ca76453210,0x95b6743a8c210,0x9b867ac453210,0x9b8ca76423510,0x9b867ac423510,0xcba9876243510,0x9b8ca76243510,0x9b867ac243510,0x9b8ca76423150,0x9b867ac423150,0xcba9876243150,0x9b8ca76243150,0x9b867ac243150,0xcba9876213450,0x9b8ca76213450,0x9b867ac213450,0x9b8ca76423105,0x9b867ac423105,0xcba9876243105,0x9b8ca76243105,0x9b867ac243105,0xcba9876213405,0x9b8ca76213405,0x9b867ac213405,0xcba9876213045,0x9b8ca76213045,0x9b867ac213045],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1408,56],[0x9546213bac780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1408,52],[0xcba9876423150,0xcba9876243150,0xcba9876213450,0xcba9876423105,0xcba9876243105,0xcba9876213405,0xcba9876213045],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,1168],[0x9b567ac483210,0x9b5ca76843210],8192,0,999,153,0x1aa3331e9a2565d4c0038783fe9be9341ab746718923300c0a9ac40407489303052635021d00f1284e45b0403201edb403b61a11488104b10582a6145923896bb0b01e586e7d595d4f1ff5f5efa45b825cd5174a42e6a145f3f792fa610a702808256484046000006800080804083200260008a0cd4128018734980ba93b092c23001c0c58bbbd2680047081992681856d2146a96331923b5d02c0318e2816c464041b80020e01e0c91a1864008fa118cbe009843dc013ae0812011272400cc848c3e039b58e063f4ad0e233e1418942b647d24433156a76628012e1dc060b503c2660809394464670096046e8520e08db6867cf67e025a2456678d00961dfc276e8ab265823882447685a8bbfda86ec8a5c02751c9315d0408f4853323e8911197340b52dd84596efcbca7cf0151ffde855cca29234cbca6ea28b6f4b6ead6fc67ae2ca69e000040002005008002048000000400044804004db10a50e3095113c4b9a933b2150c848a3145a7ce4c5dd26c8540057cc525b9cc621acc021696fab113893f06c9e014052648992b3b027340c048a70a2490000153000000010400040001032513243ac8861b18020062045c7c7c503ed33a07e940047280ba1488116c56500a3fa4c74434362fedbd5bcc704de8cdde47532cabcec727fefb2d0017486a0800000a90022d0585449a101490614c740b00a99a1302b6e4c0040d1410e1101142c18d511252d21d1b68a46009239a9e64137c2cc94d06a68cb54a4ac7ea86474536d4b11a685⟩,
  ⟨[7168,2816,2240,1312,1160],[0x9b765ac483210,0x9b8ca76543210,0x95b67a348c210,0x9b8ca76523410,0x9b8ca76523140,0x9b8ca76523104],8192,0,999,51,0x348f84722e8c9921798009405281800bae0205b1c39cab61efd8a00c1d311ef3600804001801803e49197ca98e7b0700d491492920529666015a18b50c3326d107b38463ba5dc9e049944529104127fd04792450828122e358dcacd5ec6e3f01203cfc9ac339ec9cc7e182841800002040410010a96a40c1928112c77ada5b389dc1650ccc614621a040180814094b70ac7e2663291e1d93d678c2ee1e5da880000481010414fc27054306712d20d9e0e59da15c39cad638bb⟩,
  ⟨[7168,2816,2240,1312,1048],[0x9b8ca76543210,0x95b67834ac210,0x9b567ac483210],8192,0,999,36,0x86ccea0555000bc83b202c41580c73fa798e0af0f913323124200244c894724408529c9038c05305004312828a4d174b3ec957ac3a2cb918aa5512ea01d61c12fd646ecdab5a2be6f2bcecda34000814041f221ab79399f4e0b80e416ca7a0440084012b2417990e187d23feddb3c375c248220082d92947224cb5247542f8bcf8919⟩,
  ⟨[7168,2816,2240,1312,1044],[0x9b8ca76543210,0x9b567ac483210,0x9b8ca76523410,0xcba9876523140,0x9b8ca76523140,0xcba9876523104,0x9b8ca76523104],8192,0,999,75,0x66f2bec8ca2edd147eb0418c62300489d815db82447300e4684471042fc8e519ce4d6efed942f5dcba0592fb43756b91250040a600084a02018952e1613a9ee4bc998a22824907bcc2d7920924623c2c560580244c9952b01a641c4fbb27af5199cba2ec9acd48ca70e41698d67548956620c1f501a194162041ec4e665958c8765e43f2c36e009ab7c2dd35c667481de338eb18293b5a5e0a4ac507778532581000a0008004000020c14143a426104a9693c614dc389cab07b87f0b66c8205f0c016e35ed2030085080450e00860811ca2446b44a0cec1c070582a886a1871c67e45e048698190f98a0a020c46a00c109004005634540928502c287cb320a0e10a41d42df0068132de95d456fe9865e⟩,
  ⟨[7168,2816,2240,1312,176],[0x9b564ac723810],8192,0,999,6,0x35089ea0030e0441646e1b3fff0093243020a2911462⟩,
  ⟨[7168,2816,2240,1312,168],[0x9b564ac783210,0x95462b3a7c810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,152],[0x9b564ac783210,0x95462b37ac810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,148],[0x9b564ac783210,0xcba9876523140,0xcba9876523104],8192,0,999,2,0x2383923d71813cc⟩,
  ⟨[7168,2816,2240,1312,56],[0x9546213bac780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1312,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1288,1072],[0x6b7ca89543210,0x95b6a7384c210,0x9b567ac843210,0x6b7ca89423510,0x6b7ca89423150,0x6b7ca89423105],8192,0,999,32,0x3864622a580c534aa7700cb554f64ff9524716f6416840a48a8600000a0286532802602894e081c51f1af750e53058088ac40c9677386380fe90abd71f0387fe4af423930280000c995d0cb1a06f4050ad361703880049007402b29777f306ccd6d7eaf351231e00021c60d615c2c08248486183⟩,
  ⟨[7168,2816,2240,1288,176],[0x95b6a7342c810,0x9b564ac723810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1288,52],[0x95b6a4372c180],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,1036],[0x6b7ca89543210,0x95b678342ca10,0x9b567ac843210],8192,0,999,25,0xdf4cbc504009445410453bf29c2ca6513d00172028a2001a42f000528523442096a88d309a79c6623a0dd5863564b571eaa9f74bcd0c00425078d6785f622e558622080402d32dbd40fa12a7870c01250029012bb4093798eb598⟩,
  ⟨[7168,2816,2240,1072,1030],[0x6b7ca89543210,0x9b567ac843210],8192,0,999,86,0x3f1b1fd2cf95dba32096ed813cc2580a88365110c2bcc308d49d0587222318150daf0c80614cd9c35ccb52a4ff425b83a7963c5c9ea200189cc42200201b490603d60c84e1269121028965a1b2063180c300244146150840840040aca41293010014b0ef6041404f14a38ab24c79032bb31bb4207b9828061338582c46e588a7612624f854856b2468de2e0038b80c69fe039242e749170f60361ab1203183045eae538ab912c851f11df1e03000a6044bbca2a4e76e4c0220020000100000220100507d550ecd17e0bb57d1f48526d4800096ac5c4fc1805452172c93b3197579a0810011244008c942002200982a2940880c1220cc01a0819aed12842028073854dd25a9c430e85aed6b62cc40d011a56550889640049a489a100868098420246511b4ca36192f710a86b0728f87141211cbefd6cef448⟩,
  ⟨[7168,2816,2240,1072,296],[0x9546b73a8c210,0x9b564ac723810,0x9b8ca76253410,0x9b8ca76253140,0x9b8ca76213540,0x9b8ca76253104,0x9b8ca76213504,0x9b8ca76213054],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,292],[0x6b7ca89423510,0xcba6789543210,0xcba6789453210],8192,0,999,10,0x3e7562858605302313901c00925a0a85df82096b2a8422f7a9816840cc53e46a144060e52⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : ∀ P ∈ p42.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p42 (by decide +kernel)

def p43 : List Part := [⟨[7168,2816,2240,1072,268],[0xcba6789543120,0x9546b7382ca10,0x6b798ac213540,0x6b798ac213504,0x9b8ca76103254],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,262],[0xcba6789543210,0x6b7ca89213540],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,44],[0x9546213b7ca80],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,38],[0xcba9876453210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1072,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1064,52],[0x95b6423a7c180],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,1064,22],[0x95b6423a1c708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,56,38],[0x9546213bac708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,56,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2240,52,35],[0xcba9876243150,0xcba9876213450,0xcba9876243105,0xcba9876213405],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : ∀ P ∈ p43.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p43 (by decide +kernel)

def b44D : Nat := 0x34a0235a1a75b799d112af36397a74c973654c747ae8a5da75b779541bfe6c5138a9680de0928a8068640086a82201a0220890c3401a40220530a5806f254211d505d4061b0d5a41c01d04404628964365894b0ea948467e210411c014aec43d36b3d89cffef5ec48976e13d070a00764fa677d1efe4116b444097f4c28e4a2fdf70a1a7df9379d0d08aee56459ba0261098ef06cb173b066e72d2fd7042c228804020088091000148c000208461040042045018e600010200803005cf496097ad0458c951bba02dc5b672dc0412ea4e6c68418635ec9c318991a28b01c433b2bdbc506202236870149d4519461c33c00af26018b30ac36420a391912041d402a18046200aa149643b0d820806a1098a15e18a406350c009115908254f02595494a0768517a420701c80302a431c806000190bc423040c02899828e03b06f5e3bf6d3b3e2b467a012afd3c33a8852111fd77f292c52b199911215710d763a208a83277c7d04104f64c81ab634b045aa2a87955b5a2d942202b16381b83bc6f0ca32626972e1c99045d121a4f145dc0f4b1c372d68a911021e2ca231bd1d765d470f59a6d3c1833018209ef156a5241a02aa70d4e121c4d6993e943bef3122ee4ff6abc1e1346c1187e8fa1028d6dc81df0a9b2e492515c82719a3e3bf6d376dd4d4a76d2123d3858c49f52e9d21aa2e805342b02911411fbf4ef945d62214a73e42b35924ca189c1246d39dcdc97af0e97bcc99100c0604008020000c400800040888205083000041021100000000008a002130a0207e6d4d40da3cc2b9ddd29d98e0aa9e26b10c15481d048630375142f1a8c8240b94053dd0f723dc1b28895205b0538990212d1a00c6a07942e51d29489202a2c705095cb688f88e6700108e361501694c087730be09f21fad44aa228c60020440020c02d108800021124834080a06c020080442a010015000080014a3a2384f23481803b0474893210c80f1197447810026255788eca2a704c23411a608291d023c00ec1271e408087003670d00d86f1f1084128a80fc417b6c321d49134af7a786916b5bb53d27b31779001ea7d775e9c4ea9d79ba2739820d2051140000408a04010402510500850401e63084c04e8549700380110081b412a3286de98d851201b23a291a04542e830030988b205c04221917c82a4a048a4840eeab3895acdf6b4242b4f079ea44d373e73d80922e56391650e58026997af94db130b350ce618b6bd968dda62b7007362cda5454923ab8e7d729ad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44_0 : Between 10 [7168,2816,2208,2068,1408] 8192 321 :=
  part_spec 1 10 ⟨[7168,2816,2208,2068,1408],[0x9b5ca76483210],8192,321,24,250,b44D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44_1 : Between 10 [7168,2816,2208,2068,1408] 321 0 :=
  part_spec 1 10 ⟨[7168,2816,2208,2068,1408],[0x9b5ca76483210],321,0,52,250,b44D⟩ rfl (by decide +kernel)

def k44 : List (List Nat) := [[7168,2816,2208,2068,1408]]

def b44 : ∀ P ∈ k44, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b44_0.join b44_1) (by decide)

def p45 : List Part := [⟨[7168,2816,2208,2068,1344],[0x3a8cb79546210,0x95b6a7c483210,0xcab3879546210,0xcab3859746210,0x3a8cb59746210,0xcab3859476210,0x3a8cb59476210,0xcab3859426710,0x3a8cb59426710,0xcab3859426170,0x3a8cb59426170,0xcab3859426107,0x3a8cb59426107],8192,0,999,166,0x18d6911ca13394e2a4287f904e0cc1682ecca1e02dc2bf0010e5808a0e07402010400032097102318e1424026380600805c7407e368eb83e0582311130852662db5db3818fc1fa20e63decf1192e0b6dbadca66d763f51176b457c14f5b50cf33e7fa34a3578eef250800a0241202a00020930200044000080010828201de61100ab4c05fc875020548ca61dc9f159084c725101009084d416b713205ce78003f045e6e30d21c23100248814085ca28af00a01460330085ec230035312e36d100d400c718013400022713f02043330001a3e23571f86236042c58404b32cb3d80592172d52736cc01639e8dc84912ca61830d0ea509b6491f598e6807086305c864ca071a59b1c2ee36dd478dde9004c5ecbdb459933b65405c9c2bee4725c448468c4a555d33a4f1c36a0c0601f0be8d7edd2523b5e4f9b7f2ff6fd98eac7a33d9f5daa6e0e2fde0f6d43b46e5ffd0028efe5b57de2117f0b05a7de81af33a1c71100182001012000e210849a0a0488010800008050b827995241f378c8263c0d900384ca3b9a0559f2a0af8a4860e50558e0c830b015408332c0162ef08a62ae309521928233836b00d00540c9af993d96980014908094008750000000ca002840081e2b038080a020a5a501e520a966e3c4114412b85007501038ac26a6c206204300abe62e830a4d521b3a104707a2c43e3f9762712d39eff60225d8225017cead387030310bc002088811086111224882811a8102a09c096b089007b748d4b3d452994055106b9503c45c865053166e64cbca6b1de2941c20c4276a582d0eb0a661fc8d07eaa8d1abb8a69f146cf506d6d870c45465483c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b45 : ∀ P ∈ p45.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p45 (by decide +kernel)

def p46 : List Part := [⟨[7168,2816,2208,2068,1282],[0x9b5ca76483210],8192,0,999,219,0x19ed5fe039cea3b9224296da52d27af6d765005c20c03cf8f06f2231083160200e0d45180381a460058c28002a68160cc92c204c1816d480995112ea004018c40e0a231e0c02209210342e029210e24c84256dfcc3d05a1441842718ee5dd7c7f1a6883da78d9a2bc0d8ec7059f86e0245bc15c46c5911e95b04d6ea397d9b591d0c5f378f92e5f184011148100af0894238aa8c4140c80201d4326022a8c209800e20201d40923cce008044a80a20425282a40f405020e220e4300dc638c0060aa801b18039d2831511c68a68d071888306542448d0180880060f8002da0330328401526d09002628919180c20989c16a41080060a8df40842089192757011246cd6a286dc54e44b28a854212ca26a0c2a1d8b0a20e1de242c40d350dec43d2ae81402260199438a127cb2277511308424c8d9434427f0021219c0abe042a009479d0821c23280b969db4fa91234d5011141eec8d4fe28214543689c8c6aeb0221a8a959be21a2a98d09fcebe454a0f7089e5072a76d382b407e88d020ce881d37c35a15e25b40843cf33d4de7613b38f4fc9f26de0600e87eceb41a846934c9347047e44411a5b44bb7bd023008595142feb162adb4444a8aa51d4b60b96019221c51bc71e20c5e74cd3309de15cf4f0a10009c10500100000200000108000000042080810200a8000000001cb1e46d908cdae7fa0f8265c6ed864044630e0f9a81ca13961ed95aa5288ca69b0112c7e064a0ab1918d6b46b7938b3a12157f618b05f462621f30032290ffe0c01cd0a05884fc1cb8304760882b043bc4298400600584a0a40120048910600010020402146880041008044010005e41544a42a11a98614849712b10ab1f71bc40c35a2988bb24d1812ab252c06d48439978018b005ff6a7912ee68640d08fb88ea05fabd55c98b6a8a5385e133ea96c0d7d4f255ca0094eae4a4f9e3ffea3c44080023a824640b201180919049e53a00411402009348800c30801122b4390083017c91e509e8848681182e04495a3561868804488566bc811961d64e699b838028b0a31c040d9f111ec41ae8d559d240d065d0e0c02c67501003b8360337976c2211d5f526558225c60d7700f⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46 : ∀ P ∈ p46.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p46 (by decide +kernel)

def p47 : List Part := [⟨[7168,2816,2208,2068,1216],[0x95b67ac843210,0x9b5ca76483210,0xcab3589746210,0xcab3589476210,0xcab3589426710,0xcab3589426170,0xcab3589426107],8192,0,999,173,0xba77132670af36053899dde2af16fc4cbb71fc874442492cc8410099922a4504c11a16347c8288b8109a8a442488a8a271012a094288650e484400cb903350008c880f7070efbdb8f64efd933555a03648d9fe58501462f44a31bae3c085cd54fd4e6f0590739668f7da6fe70c804d200010b290011020288858512001a093042aaf8acd84399c786a09f240e618ac283291727b47968814c24c97b2c1d31a3418f5449c216b25c297821cf5412183271c0812b43b9040e2020c20cc08e81463802252d1668703252814220880086c16211138165041a00d425b95ae00f0be40b1a2a026b732e65797836e674a372826bae834d626231005448288a8b4e7021fe2496b2639eaaaa6de78b4ca7052d061328c90d80a0639ec16a8c24acf6800347cad8b05477f1c00fd14ed8c51211d6031a007213221e7bbb5863980e58632829b605e8f613625fd2998ee09443afcd2deeb905f6439401db42dc5ac56a10d5fa568d198653fc068ce9284dbe40390c0002200002480060c000001000820000421000e800019f80a91004b550c9fcdb1b43d04a80f4473b40b17ca90445b95d60710285d3c04292450332e42bde44674c3910bdbec248451e20a09ed15e49032308081a29a03020e280310008140c25404d08403200c6c00040c93210c0e24c06d1ba141ec4500104200189495a3879040015c155b104109a5460246c1dee221242066dc40412725fa1fba7426757cc301109aedc3fd0cdaa738a4a565a8e8021d4a0ac0d0a20270b1000b9102088c00050c1238136d058d0911502d6478012ea0228ca8106b130504809721861c79207caf0d9059805b888350ff9b11c707c841b3ce2404100153958835adc3b28c77261675⟩,
  ⟨[7168,2816,2208,2068,1168],[0x9b8ca76543210,0xcba9856743210,0x9b8ca56743210,0x9b8ca73546210,0xcba9853746210,0x9b8ca53746210,0x9b8ca46273510,0x9b8ca43276510,0xcba9846253710,0x9b8ca46253710,0xcba9843256710,0x9b8ca43256710],8192,0,999,188,0x973daa6382f960ad6b738be398c638d0f1e1f0dec031f070059982501722d022238c224544010902058649128525427c8467ca9c8c40ec9dc7255a2b0ca80f1f87012a56ad299baa50c266fad1c8a7c1417e3eaa3c24f5d7a015ec375d3906a985caef3bceb0acaef8c69608da06c41ed52b6ea11ff080c1010041001020004121101202400418021300042028a4f2402d50a4de793d6a4cac4c8f82521a581a41a919d0013310503690a40e13ad0e0aeb0414350320d0e4ada3d5d021244240540481d424a245c4048c001c2ac41ca0b0f4424441a0197a3eb0402c1552a1122522943103b021a07010889f8a5cefbcbff020398135afcd753fdc85ad9368d81a730eb640c073a24ec4545ad44e8f10631159218198e9a4401d656081191562492a099ca166b8c70b9048a5e0432594a839c85821e0d883034a413d08d02b9a2e87f000779e52bac00d432a93e6ca5af3a1783051c43dd62855304a0f6575248c85fbbe0d6b67eaf21e754326a7ff10df46f381f4beab58e25592efeff476ee7debf34c534cb11070c1c6aea085ead10004008400010880000000008180000000000000a50000a7898af4a6692d67f5617289e267091427fb0dca940c930cda620723e5b2c438708c351e7c4dbde297502f155a3977cb5aa890bd7eea65b2a8af2722440409ac083cc3c520ef9000a4011021900942a0488000014000410401201c0219002d058da84dc68963c528679234ca7ef1e904cdf40b582bf0221976498e00209518376e5ca4926e0e2036174210a42673f9e442b41cb8306f86e7b753343dbbb14d350b44a9c77800246415c4a889348a10024c2c02111a0030c301863003526091b48385306897423c8a142a00681fa4000ec5906146f3e88320903d6b8c50ba85c4d092ac685b13a1bce71cc135e5821277a020670b3e766334d0c4fb350601c3828aa60⟩,
  ⟨[7168,2816,2208,2068,1154],[0x9b8ca76543210,0xcba9856743210,0x9b8ca56743210,0xcba9846273510,0x9b8ca46273510,0xcba9846253710,0x9b8ca46253710],8192,0,999,116,0x8b1094ac1157452df980517816251008109c8445072d41518048034400106a9430132a8808aaa2f9208132b8bed2412e30a017cb3ffb690dd88900391252617a0a380c14da8d3962a009000010000130a00004088025021825ee9c8aa9cc2024f6383324a81166087fe031ae465325a10448023d0297aa2651a093200041128a5015de54004118c550882f89408140a400e983f5ef5ab9b4bdc14295e31f406595858042345aa7e09b64414a3ddcb0a368f616f025c4741d92c84e064e4ffa1b1a42d10a37108e73da85335d8eace8df9a874e9c30095c1842c19592c5cca6f374fe7833f3dd52757b39242891a6ea02607ed4f2b675900408000000a028410108000010109c0e5f21e7e0c56923e845d9a05a7dd2553d907c59c530bcb1a6108f02283e2298a305105a414c39a0b40ed012c411544024040580240441062824503e623a8096b0833dba23c79c5aad10ac221a8113f245d0c82c08d4689e30b8eb5b6ca0d99419fc0726001040206800080891c36a03619520224349e17ad05732a0804541a680ac9b1d4e894a8075658c4884260afdf66a765c23287a2085f0783cd901f⟩,
  ⟨[7168,2816,2208,2068,1090],[0x9b8ca76543210,0x95b678c4231a0,0x9b8ca53746210,0xcba9856743210,0x9b8ca46273510,0x9b8ca46253710,0xcba9846273501,0xcba9846253701,0xcab3549216087],8192,0,999,28,0x475d7ad722612a8950c518a4af762f6b35790008880137412273f504356007a8a0550405d176516ffa92d80c40146b08e88bbfae5f49a7e5b63d152020441049d13cd98203825d109a68020000101c1a7050cb35a9d60582518c23c2c234c7ff323b5a24bd0⟩,
  ⟨[7168,2816,2208,2068,1027],[0x9b8ca76543210],8192,0,999,36,0xcb7f87e842820536ef409608800b0472f0fb46f98588040008100017f17e8d0306e5ae2ec200a6a011d715851ee7c25947e22c513172d534e448941003e3a50e1ee55b6044f363c0976edba8900000000006678035c33afaf07dec97f87f78c0a680107080020e932e09114b60e19cf0e8029010101e4480a8e2cd87ee29c943a7f6b⟩,
  ⟨[7168,2816,2208,2068,208],[0x95462bc7a3810],8192,0,999,6,0x15b0076f00e31037fe2c54bfe603094304c0a103cefd⟩,
  ⟨[7168,2816,2208,2068,194],[0x95462bc7831a0,0xcba9873546210,0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,2068,146],[0xcba9856743210,0xcba9843256710,0xcba9853746210,0xcba9846253710,0xcba9873526410,0xcba9846273501,0xcba9843276501],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,2068,131],[0xcba9856743210,0xcba9846273510,0xcba9846253710],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,2068,67],[0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1408,1120],[0x9b5ca76483210,0x95b674ca83210,0xcab6759823410],8192,0,999,140,0xc20031ad41342010ff0a3bee2e009c946a283316658a261173290921504a051ac50b0a54c80087419468c02a69ca231f2651894304367c5734b7a4175e5e2b23664c71d846b22a38394de57d2ec9bb275ba62539514fbb608420001104461046000609842100080000e6b010d4abaa04e297311a271d2fe2174128419504c63098022068490420801802c54d9612770686190a09142a0a0240e2300942440ac806901c615a0ca50e10d2a1c8cd41d35b5b22421a121582488f942ac5ae744ff0e73919dfb601a60e2c6280b1c084924d0a028e2f4b84cc25585cbf8244049ca8149d832810cd0403165901740a469287050a9680c1dd78097efe58d09d16d3d9911fe9c3354e9b13a0834e38459f038b74272398fd1ea288646dc4678a0678744999cc423715cc6caf9004080000040022289000004000000800428d1d0ce032b49840542c7cc8cc303c65e80728050753aa8a1cd00200a8300936300f84b82b575dbaa43580462f5302dfb41f0762406812280a50204080010914948c51870824212ac8601a4982546fa60c941422220d310d00acd16526d591065a342263520c68361141a9e54f25b49e2d41c3d3cee9ad559f17610245c02818046018c42a1003208a81935142892259684ba01251a512c108931600880bd01fb0e97897ec12278d659d589be0560943f884496c0ea16443ac0ec3cf5240ec1f8⟩,
  ⟨[7168,2816,2208,1408,1104],[0x9b8ca73546210,0x95b674c8a3210,0xcab6759283410],8192,0,999,132,0x34c1c89f4b3097f78c68df1510c462f4ed0c12e6182270049466265735ad4904eb0e38918814d05314a08c9080a5284701066266310d803cbc9e2a7030825477bd9382fb6cd11727fd1af597677d5f75c648f44e0001210020a12444883241840808192914b7e14c8884a903832480833b7a102b10843a1e07d05249221301a260f030e604b0a100c51390001801485044904418c124318b400086afba66a82a88028ab4204275614a626677d125d079cda41696c5ed848183140ddf030fa51096ca24846a9ce378b0909fa32822a22a511364294940504a7a82be8780edf5cefa49a571201dc36878fc2d11243e6e40ae1137cccf572f11c0152d419f4cc305f15e0045aa72e6199df1939018fc4c03180529d5f9cb62f130004000000100d4002140438a00003000957143d300c110bdac42534017a474fed772b22208d27108d98a10bc2514f70499c1199941b026a09a1981f8c2422e54a71514a0109140160488048000122054c88280159444cb5e1f35640656aa14e82045c04147c10a2ce150031b3adeed520226585ffdf3d547786d4d1195cc7d68a874e2378201881213841006108682c402430602829e80609081806c9c9312922acb839651bff34e6930113498718758a615815b1e830aad2a20c80e63386010068b7d8c570⟩,
  ⟨[7168,2816,2208,1408,1072],[0x9b8ca76543210,0x9b8ca73546210,0xcab6753249810,0xcab6753249180,0xcab6753249108],8192,0,999,133,0x13e788efcb8d23e477e1aac12d525e743e02e4554705142e366041402879124c8642e8d44146c65c0a4c51755634162d00cd694e1a96f055f85fbfd564ad9b939665cc6ef0ff7f12b23f1555ab2b5fb6189dd245802a0c0062548d880c9a20e84000000410880b09048451031311046818f4a34f4c86a458d886008c1064d877c4a9254fe6c8100f0009024245003507a0b80a0326091d500256260528d58e0240680aad42cd32429dfd4973db4b31bc7626ab4c9fcf740246bc2048f2d491a483c4361c98a4209dca688060e9605c9889f94a1c11a8787982e8aba701a392599b60271436b3d4f0d258fe9f378663f6f686a05c89fd9309319fa01b4045afa880011e888baaf71f967b23a7b876c04f469d560a9a922582aba53a00100130400244021000800000008000094139527991690980474831f63940063d8c3b139123232a5c7207c7798f51d80455b493991229a172220a1a8c2455ded0a1c4001020300084380290009900025409158752185e0ca94806220c4903c8a95720021720f33364925194482510813268ad9a128a1c803cbf60efa626ec0c13c0d8e2d55201618024700506581400c744038d80610d6451c24005060c19021100c24092a037616e01d1966258b6863c75cc2263113c46100933801f04d803c0e231a30820013⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b47 : ∀ P ∈ p47.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p47 (by decide +kernel)

def p48 : List Part := [⟨[7168,2816,2208,1408,1044],[0x9b8ca76543210,0x9b8ca73546210,0xcab6753129480,0xcab6753129408],8192,0,999,96,0xf8ac053a01b6477ae7366da9194c1acda091b4783b95b24ac0828422430e43068008058071a2ae011e83b4f327d140cab055e4db51a282b666a0aead41806621a2410000c800404a9e6110ce500eae02325b9084a024094e1ca07fb3065b2b90d4061088c88c100284e098830380e92214738cf9231c4040afe5492e7bb2d528f2fc8f352a05432400e602561a0b60418d6a29c7f31d049b44fc050c36e26623bffa14c463904fa860f04a37039967a903966788a26210103f1ed7df349e3d78b43688d03e54fb4fa6876ba0004042400000200000000040350c0d992835cd0d00411f33ed9a24356adc822ba873ca90b48c9138d20a5d94e2d5253560840c08042c002021028a94182333b4d301e908c8a5740a875832d6db11bcc0c851300293745653186d3487d2f6cc4aa249a10420240070452ce4301084540901c05704901003037903c62300cae944cbd387c140203534893b700d9a1b0245⟩,
  ⟨[7168,2816,2208,1408,208],[0x67234bc5a9810,0x67234bc5a9180,0x67234bc5a9108],8192,0,999,8,0xf11b84bad86310805204ee651c397818ba20120c995401830a2106fcc3⟩,
  ⟨[7168,2816,2208,1408,148],[0xcba9873526140],8192,0,999,18,0x1c2fcc1120582124b786f4a8501049f368c6e1484729c387cd742218d1700a2a12708605411de030810318e0366230a4070296120c80482c910340a6040db99fa1b⟩,
  ⟨[7168,2816,2208,1408,112],[0x954621cba3780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1408,84],[0xcba9873546210,0x954621c0b3a78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1408,52],[0xcba9873526140],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1408,22],[0xcba9873516204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1344,1168],[0x3a8cb79546210,0x95b6a4c783210,0xcab6879253410,0x3a8cb59746210,0x3a8cb59476210,0x3a8cb59426710,0x3a8cb59426170,0x3a8cb59426107],8192,0,999,99,0x3ce26a8a15e13f2980e73503d2006c0840233c13f110182290061256c743005d011994ab8ca5b914ae53afd527f3114c2ebab7dd6cb513fcd8f0b5014b6840000d0005ac2886240851601178d859870a7840030425523235c0c240800318806308803a2713c8760318c82669321410780880903810829330c18c5501ab6e5170066beca0e5b86b6945f9d48e930b2cf80788900ec82048298ba45c2ef404a9f8a67af0f44682b51a28076db6888179ccd96c0694b8000adfc1635d815fff605c46ed69a34b2cd19e39acf4fedb3d2cb7d92f440081108c09c00200090040003606446842c651abc297e232caf08385c798a3b6411304af0173020390720694a9c201d3610400400022b382b32000a4041b0610a8e18188a989906b4274ae1edded601081113b8468e2b1eb1d97a10367c8e6646252a112c4026840206000aab0809404a04922e7bb0052a200810c40ad03050398c739424b7f4fd48043615d48c85e5996329c91⟩,
  ⟨[7168,2816,2208,1344,1044],[0x98b6a2c173540,0x9b8ca76523104],8192,0,999,20,0xf3182911016a2ac7ec81b2525c884b01200016948de84601620660e6a49212d50941aa61218b992387a52005043e0698da789c023002083d84113406a2556419902e249240017f6ea⟩,
  ⟨[7168,2816,2208,1344,152],[0x95b6a4c783210,0x95462b37ac810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1344,148],[0x95b6a4c783210,0xcba9856743210,0xcba9856723410,0xcba9876523140,0xcba9856723140,0xcba9876523104,0xcba9856723104],8192,0,999,2,0x341cacce362281⟩,
  ⟨[7168,2816,2208,1344,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1344,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1296,1216],[0x95b67ac843210,0x9b5ca76483210,0xcab6789253410],8192,0,999,124,0x1923d998cd530f21da7ed0046ff3800088b01320c484b9730044908469900023105885031490600bd22666a1465c666fcc09a025e1190a96950ca68a182a147c40a6f20fa30af385ef3171ea12600a41000008080800210801808220206811e91590136e38fc6a40c4f49d609040a2082813c034d65446220031ca1d69c0212e492192300079b09176ec604141b16c0a4d8204fd486450808009f966bcae57c637087b1fef8d53c182ed0d6207e4291501215054f084e65702aa1c00ec8c41f98579fa1748047a8a8236a089129fa8892ea09e007281ef55c1d3eb350d10f650cba83017f87cf7d729cd099f2b8b4918499ab9a73c609ca1746a55c393579a650db0889d520b8e001080800080040028010000002440000211627b44f0371419c192152193a10826296d476d23804702ce8a56518c1cb412b7d29623bd803360adb8b080566040c02448040840f084023244071441ba3229134e126320e28d4843a48603a48038412208f3320f31d90921608a02333fca472159c5ed165ab3af3bbec710001500c32cb4a05044282840800600959c0fb3cd2400e0718d5843a78a8386328b0b200202689f4158a9f0679620508fce19e9f78d2af8ae1c10af0e010⟩,
  ⟨[7168,2816,2208,1296,1156],[0x9b8ca76543210,0x9b8ca56743210,0xcab6729853410,0xcab6723859410,0xcab6729153480,0xcab6723159480,0xcab6729153408,0xcab6723159408],8192,0,999,165,0x1d21dff7563accb885cbcb1ac5585be5b886a718a8cb92fd0a04840c06312ba01c1d30960e4089429f80230812249906818a6400c81116180c84c301c0003fbd989a8a6eafc8d11f39118d861fcec44563b6a073d3c195e7e5eb909dba5518783b491c6fd39100c0004480b1028020410200120091043129c020824236a890b25649fafd34408c4168238e66805691848f5f80c510270131c61b19f07a402ca2808e06436a642a53743c18045d3955380702870185884694104a8a20205c1c30051415000647c345b312b54147408177d1cdf48aa1ffa225c66cbb376b1ed6a9ec98d6444c064e2419400a4a780591a688cd03ac9918fc84ed1fd5c7265551c2543362742fa4ed62fba5369982743e30e0a9bc08e9319a51160cd0a0849aed88c9c888192427095195ee1461d7653ac86fe6e913f08adea2415ca5abda1b87e8331e2ce1d0f3a12ed9c820a70664e7155118619f2aecf977c2f3ea4940dd96800400501004400002280082001080440000480203f349a5160f88c219ce14cb40845a51954585118659a89e698a322acf7d15021979891c26aa4325b81a0381281c5ea20653c8a8aefa07cc35040d1b2601215c2000690822426b402560355060222806020008e5182400b3864cac0514d0e8444870e23709a42f2000725a0029040644034201d22302f301486700988d1aca7b6b3f8d590b2ad8e2ea7d791d668abc33a600015002a29802009830364c5192d408448621590300554c00c20523e1180c4c0d30281da18a8c34278750095210b633ff4ee86c30cedaccf76d423c323fd802d7d6228cd85c4584902301f2c30a873da962f⟩,
  ⟨[7168,2816,2208,1296,1092],[0x9b8ca76543210,0x95b678c423a10,0xcab6719253840,0x9b8ca56743210],8192,0,999,67,0x5ffe18b123e0ffdf07dc82b8012e1041230060a86a4a09f7d00354388e14743a6a3e14ab241b4ddc4b2904842941b28a01800e263046818e1e4879cc4b48b00444a1012898204948334510e880487444b9844c62eae5b786c5a0bc5ee13df50f676c3bc542034ade7334eaa446978e2a21db2fb29d35d166847572f602cd033c8fdc8036db602277cd5e2e0a93fa4004004000010100832466b6549985dcaf104082a80f29029d8314870e8508270436202880000452046039b802a36900aa63106f4906300e8780297ff3aae16e41ac39f0115090408ac002985d04c412e001b60ca094139a403ab45222f967151488a46e21⟩,
  ⟨[7168,2816,2208,1296,1030],[0x9b8ca76543210],8192,0,999,79,0x772d074eff4541c85a14c8403854069041082cac005b075710c1444c0204ffd2b63787f59445b04bea11ad9d9f99439d5f005108014a8252910823f7040819020810c1e6881a82d14241d29513461000c689a04a2549011a14e02028a943914c1d8a04f442dd8122361bb0ec9cc4454a01a898d854653372f0a074064607220588b8e60a2364bda5bc219aca3d90b816297d824d6d9ccda2779b9c1450154e19e34e83cfef084dad03410000001000000401b96cccfb068163ca414b102b32168eb84e1f627f6594ad94565695724f5101c005100599a002e0888c16c1cea48ca0383a02988c8a24e8010c341dde6985c61c0bf2b4a659048ac40086142191d21426c0644a3315a44018564ddc6ffcc59ddcc84df161c427628a809373044⟩,
  ⟨[7168,2816,2208,1296,208],[0x95462bc7a3810],8192,0,999,16,0xeeb7372400103af6cff800060a59e4910844703041eac94c849a3d126fda1e69fa3e0404bab3392a29338200215864b628dd80100584902744c0⟩,
  ⟨[7168,2816,2208,1296,196],[0x95462bc783a10,0xcba9873546210,0xcba9853746210],8192,0,999,12,0xa530015a6ffc92b01a8e0dc131a8c0b8d8c9420c38ba7b0152f0006863c6e56409330950606044a0b80c623⟩,
  ⟨[7168,2816,2208,1296,148],[0xcba9856743210,0xcba9853746210,0xcba9873546120],8192,0,999,5,0x15e88553230c066e015e010683e3242216293⟩,
  ⟨[7168,2816,2208,1296,134],[0xcba9856743210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1296,84],[0xcba9853746210,0x954621c0b3a78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1296,70],[0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1296,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1296,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,400],[0x67a32bc549810,0x6a4cb73859210,0x67a32bc549180,0x67a32bc549108],8192,0,999,45,0x12250180470f4464444c2f019cc1c19c01f702c0564bbfc3daf98ec64031a0288bc01c10b48aa1bc930560cc0cd980fa12518021682a44315b6ecaed727640376ad033e4f70155968176e084585aa69454d464b4675d04236f1d6dbe5319c959000280050184538baac642df6b461a8301ca400f55b46c90000210488a6a8206082010466f40ed4c43069ed15fa049e104700890909604713b883140cb28a814344c8fb⟩,
  ⟨[7168,2816,2208,1216,392],[0x67a38bc529410,0x6a4cb83759210,0x6a4cb83729510,0x6a2cb83479510,0x6a4cb83729150,0x6a2cb83479150,0x6a2cb83419750,0x6a4cb83729105,0x6a2cb83479105,0x6a2cb83419705,0x6a2cb83419075],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,304],[0x95b64ac723810],8192,0,999,40,0x7e1e52879d011a6007033a400e10702140e4bd5be7dff68f469400089019005dd645260a6f1141c400a408b70af5488348b108690f22bb7048f8697d04e440191a8500abb68681802ea5d286f95a26e611075b42a490830840504068d03587691c852a86405cc12a851200904008a49a208b1049e92f3663f3d0dfeddf900072d8620b7e8c03848c204a15891bdf34857a⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b48 : ∀ P ∈ p48.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p48 (by decide +kernel)

def p49 : List Part := [⟨[7168,2816,2208,1216,296],[0x95b64ac783210,0x9546b73a8c210,0x6a2cb43879510,0x6a2cb43879150,0x6a2cb43819750,0x6a2cb43879105,0x6a2cb43819705,0x6a2cb43819075],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,280],[0x95b64ac783210,0x9546b732ac810],8192,0,999,4,0x6e08985520b8821f707f306da0009⟩,
  ⟨[7168,2816,2208,1216,276],[0x95b64ac783210,0xcba9876523140,0xcba9876523104],8192,0,999,21,0x178b020090cb4a01b4a32ca7f8a4423045e41ccd12a93314a0204fc261b043197ce70356155963878fd5d7631900200420f3e4e33ec63711086561a850212206030414200b469e9244d432a29⟩,
  ⟨[7168,2816,2208,1216,152],[0x67a32bc589410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,148],[0x67a31bc529480,0x67a31bc529408],8192,0,999,2,0x2cc267e0e1a4943⟩,
  ⟨[7168,2816,2208,1216,56],[0x9546213bac780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1216,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,1092],[0x98b347c256a10,0x9b8ca73546210,0x9b8ca53746210,0x98b345c276a10],8192,0,999,112,0xe268003a62ea5db04f426c151ad9240ac0028100292a408c88462e21c34414d962c280109230342011ce1ad06c5253a5251b40611e8e592529f88ad6be0a00f44482155704822600213248018001083440880003985f94c183ca0be8d1c93566dfa8d1c2164c84081f0c83c8144532e404029400050455590c82c8c148b6f011409a38308000f024321eb60806a9facbf22f40dcc2e0eb65ca6a153a3bae716dc127b9b2d81c108202a7f4ed00b2a094e40c0ba088d4a4d14811228f1dd34f5427fbd40e722e0f2e482cebae808d0d55f27074390d38f0bd703d6b852b1001bb29b9de6d175b33d8889b2f7394b1004000008002080000000000000159b5d29c7c84a386b200289e5ccc7f8f6d24379175c0a12934d12602c8b1d1b66fd0d087756e3b952ca40124228385a4448080009d2608003ada19583a03030e421a001807ddc450545c58489b293e626288d30558470c51f58746c52548ba65250b41a49102505000121400025811408e586045a327d64143d9c1a2a6a0506207450e10919c20c3cfa1043e188abe67978e79665b181d1b33ae⟩,
  ⟨[7168,2816,2208,1168,1060],[0x9b8ca76543210,0x9b8ca56743210,0x9b8ca73546210,0x9b8ca53746210,0xcab6173259480,0xcab6173259408],8192,0,999,162,0xb5f19c8b8c64c8476ce465f3dddaa0ce74fe5c502bad70018e0802420101453401e4a98191d024945014a30a9044702c4d9b2ab0a280448e8182a49043ce32addccb81abe5d0c6a4e0e6c142bb7807d5f26d7d8b530ff8aee159f191045bc827dc1f886919000034101041040003040c00001402030300244030f032939909266f410474249d08e2642a18342010552c1812c94d03188a140100283c52444c0c92feba089c5005d8d420013820318b4009d42c13d15801688088300142e27ea000109c23580844c001a0a90e4f2f75b2bc4f9bd68c0cc5d639b0c203fe4ae7426487592949205ef581591100128a224ae69218220640001552d96aa01987d1e7589b943d543768db175d4b334a0879520aea6805f70656c810002584f8a057276fc71f6e290702698f4f48398916131d0e56c8dae25caeb776df6eb1f14c79a822049258bf1e75c28b009def874ac1253901b3f3a06ec52c0841c0a10a1080400082a04000081000000800011402089085721bc133dc44e75aa413b39f1c023fbd10e2042e58905b57d4116bd1582c4c0f0406974280883549952c0ef8fc802ac61d1e1d485513574b1000884800001104101182100222e400c0b450862b56ccc96bb0500603b08959c971025148c2e1425487d22128883644aa2cc7c28e4001b08380baa512835c7ac93655d3535a7767cdc70a51ba34d7adcc8cc292d300013742105680c9da0240496e02210ac4c10a420246a000206a06c4880e4fe5041d22a803f360716190a9c868cab8e963c4c68bb806200348c01357a22b4f29953cd4c97419e078988e71be55⟩,
  ⟨[7168,2816,2208,1168,1030],[0x9b8ca76543210,0x9b8ca56743210,0x9b8ca73546210,0x9b8ca53746210],8192,0,999,148,0x5ccfc986c4aa50f04e7c1b88341ef939283f9a84b1c280a104921028940e6084a4232608004184019760cbb004e940851822210d09973cdf894a99e45d5973fd921be54ed87ff4087011cdabcef4f16f4885c29884167bc8b68344fc1a01000068828012104002aa098e30082087081b0e29200784c094d0708519611cc479d58370ee4a37844d088c821aa454806000b4c47084072f2010084008d05cc00b20953006441171a5840d18b702df7050013f40400809910688a1e66f6e53d775a19d911c19f262e07f904795de4d90e6f562ae4385bae00d82464c281643f21b346ab8f25183673458786b4d97f50b3cb1e5f2271d3843c4e476901f2b6990227f4d1ca541968f2cf495b401088cd6fcb006df5aae88a18441757b43da0b774bd9966acde948d01fc7884c6c3744148133deffb01bb4da24aecd69b3000602020108403012000001000004000200c9258b5182640100ccdb9152a959661d09c0f8aaa0715cbe2120cec811d4661216485d98b6cdbf10449f20434094ce80ea8927b215e097e00090101007000c0082001010140340000205359226da2d8a2f0ac354a2120c19886bb5d50ed72f28ab88986111496a040ae9240d52a52a84162b0781fc249ffb70fe777f626dc5a814c4a240029709a05a257c03040ac87107a188c1919a93d68f64c21da014c8115328ed00c773ab35d9b69c56ed685a47ee3a56e906f88bc2eb24d1d51038812b67b92f450210720bc6c1728⟩,
  ⟨[7168,2816,2208,1168,388],[0x9b8ca76523410],8192,0,999,50,0x1b9efccfca014034f18316004a42008d386a6d716bfb77155d0dd6f79ad1f1a8214ac0021900538148c03980480051a39a4c4830210f10a00c2086300a4103fd64fa7a75620816011a8811553139587adcb67005635012790da8d739d42ff6840ae2c564fe9a04bc483d1240900800000c0b8030ec031cd0f0591008f006459a0a887d880590a00220051093522834da7722806add171c02d2be1a06340000a4021066289c805e7aa44b09b4faa390046e0a6ee28c6⟩,
  ⟨[7168,2816,2208,1168,336],[0x9546b7c2a3810,0x3a5cb49786210,0x9b8ca56723410,0x3a5cb49286710,0x9b8ca56723140,0x3a5cb49286170,0x9b8ca56723104,0x3a5cb49286107],8192,0,999,30,0x3776a262080c6f438c4602c62e66068dc8e5890000210245511a42f5fd053c81846e08e9ca072372488b4284204a636256d9845780e4ca309e858b442810a82b080081c00c6190c80793e0418bd9030040461596d627298331169970142e6c04000001c48991f132fce8af5e34⟩,
  ⟨[7168,2816,2208,1168,324],[0x9546b2c783a10,0x9b8ca56743210,0x3a5cb49726810,0x3a5cb49276810,0x9b8ca56713240,0x3a5cb49216870,0x9b8ca56713204,0x3a5cb49216807],8192,0,999,26,0x28e5e654821900855082f823113573d9408004998dacd9705c043634092060b0334b28e16122a26693806bdf1e6a8027e5bf86ca667c0700112002f000e4a44cf069b06c30084401418a6eee3a3b1cd6f0e2001a01277135141475e81b621⟩,
  ⟨[7168,2816,2208,1168,304],[0x9b8ca53746210],8192,0,999,41,0x1fc35cf1d2d0088780d02b912424814090e8161c8aab03ec160d02d10200102e824cbae43a0bb7208be0083930e08a20626786b9ef1ea4099411402c87d6fa77261a62f98f98a448eeb8d0bceffacc9b42ac13c301cab5c20000000004b5ce2b82033bd83500ee32281468de82564c502a08d458c18a192240e02011dca20133aaa080094c2a062280188308771dd59af1a8860428⟩,
  ⟨[7168,2816,2208,1168,292],[0x9b8ca53726410],8192,0,999,48,0x1511a6834e730a4f115250b241308ca18500212718b095f10cc2bab50c905902c0692120a67c0b14da9e02e516809414e20401002e1200b864681141919d9cccfc86a3828cb309f26fce70d3971a046ca1241041c1e1da3b5718317a908b3880c6b6c614b3480812008280a104485d09110e5520fb447046b784953c04480000470940022804b82486ccc509b0140d792f06bfe9c1ec840024009669205303d169160323988d63480669bf51d904⟩,
  ⟨[7168,2816,2208,1168,276],[0xcba9873546120],8192,0,999,47,0x22fd96c61ebf152203a45b32d0009037409b5c14e9ab7bb4617aee2c8d40a0006e206006912823bb3f6c00aa467c05c88e1a072e0228e243e02332f62e376e479001040010422617d93f5bc02fd2aa943406b69e48973c5ec0478748c9d586df8ceab27404e00000000050079d17f63dcc02a0fea39010f0f96c27d0d8001540021a424d0079d8288a730044757a8f07801190022200090941a2034dc92c1080524792bbea903af7551c0⟩,
  ⟨[7168,2816,2208,1168,262],[],8192,0,999,43,0x67d784478d84c03104aa150491c942a0329ec3a20f06e4f88c2f5e0844004c8014556cd22eefccab18c1d982c01460b24221fc73c802bc831e73e94837bc50d1558c1546b39c10414f2c3a472d79798358ead82589ad8bd9ccfa3fe3204483000310454e1516021e850106360691b26076c64104842803231b4c78b4406088860b242f5df57ac1e8830c100100cb022c35600251491f5218099557ce⟩,
  ⟨[7168,2816,2208,1168,196],[0x67231bc549a80,0x67231bc549a08],8192,0,999,3,0x60841010e0e64083302422⟩,
  ⟨[7168,2816,2208,1168,134],[],8192,0,999,12,0x92112049084632ca015e2196645990aaccc040bb230ca76c377000d891327cc0830581480666400a1cbc8e8⟩,
  ⟨[7168,2816,2208,1168,112],[0x954621cba3780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,100],[0x954621cb73a80,0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,84],[0xcba9873546210,0x954621c0b3a78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,52],[0xcba9873546120],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,38],[0xcba9873546210],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b49 : ∀ P ∈ p49.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p49 (by decide +kernel)

def p50 : List Part := [⟨[7168,2816,2208,1168,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1168,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,1030],[0x9b8ca76543210,0x98b342c1a6750,0x9b8ca56743210,0x98b642c1a3570],8192,0,999,19,0x664e93445113408a4509e3165202059da813460c420050ac4f1c994482c322853f0ccf52e552685b443316499025118122740000a7e6883ff554f029320c11222e4dbb62d0⟩,
  ⟨[7168,2816,2208,1104,280],[0x95b647c2a3810,0x9546b732ac810,0x9b8ca73546120],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,276],[0x95b647c2a3810,0x9b8ca73516240,0x9b8ca73516204],8192,0,999,19,0x6eaa3923a4db802e0b9ba1140802027f83c832ce3ab6302075a93b57805c4476676af54c97179f51a180010f99918a5b333f20a7112309446021775e00a423ab6a78222367⟩,
  ⟨[7168,2816,2208,1104,268],[0x95b647c2a3810,0x9546b7328ca10,0x9b8ca73506412],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,262],[0x95b647c2a3810],8192,0,999,15,0x1c07ea0000be5551d2f0201b1f600636409377eca46d54ac400ab829ed10e832011128c3539e742220db22735c9231780309583af6838⟩,
  ⟨[7168,2816,2208,1104,152],[0x64832a97bc510,0x64a318c2b9750,0x64832a97bc150,0x64832a97bc105,0x64a318c2b9705,0x64a318c2b9075],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,148],[0x95b642c7a3810,0x6483279abc510],8192,0,999,2,0x230c260d2362614⟩,
  ⟨[7168,2816,2208,1104,140],[0xcba9856743210,0x95462b378ca10,0x95b642c7a3810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,134],[0xcba9856743210,0x95b642c7a3810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,22],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1104,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,1027],[0x9b8ca76543210,0x9b8ca73546210],8192,0,999,57,0x14f6a0977bff6c51c1b041122a10650e000926405406b72bcf88f510f7ff65e1baa8f5f4405443212810009800d06102b39c25a2490030fb42531c443b0296cd0671d1c26eb01829afbf7b46ca687e59a8688ca1703058a1f9832b282258a742a40d81feb70aa263c71cbb56412698b1f02a46d11ddf220d5329000410000000013784b027906e10a3dceb97f437ee8def6c9664a64f5908014d00008090433d0161281a28a464008c0c521dda91fe3bfecf6010128487029023a44491a42e1405727bc3122742e54ada933e13e26a⟩,
  ⟨[7168,2816,2208,1044,274],[0x9b8ca76543021],8192,0,999,46,0xaec7f1a11f012c541659ec700ca2048046d488414390c76af1e6c022b211000861320021c586630600254421ac9c3410c2e92c012138f441466dc43de89729d020ad67617e6b8106220464c59fee790670aa25a003a6816ac345a27556fe1d7686a108000400045a0a3aa869e40833383a6e8031fac42918200860000a801cc421ae4421ac50d7204601bc31198c9370d1001002406813258cf060d451408788aa83b59e46422⟩,
  ⟨[7168,2816,2208,1044,259],[],8192,0,999,32,0xd6dd0bff42140d2625c880c8121c0f6c0c14442a001819e481c1801990422000052340036a089f4c6ddc22f8b0100534964d52434835cd2fdaac6a5af6a2b79e215d532502000000a5d6afb5dca4da8ad87fa575090aa848c2b000a0b4050200f3245797000402006df3bda495d9cdae2255c953⟩,
  ⟨[7168,2816,2208,1044,208],[0x64732ac8b9510,0x67432bc5a9810],8192,0,999,5,0x1906378034f830ee7c03f90d20a1011490348⟩,
  ⟨[7168,2816,2208,1044,194],[0x95462bc7831a0,0xcba9873546210,0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,146],[0xcba9856743210,0xcba9853746210,0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,131],[0xcba9856743210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,82],[0xcba9853746210,0x954621c0b37a8],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,67],[0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,1044,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,140],[0x65432bc7a9810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,134],[0x95462bc7a3810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,56],[0xcba9853746120,0x64231ac8b9750,0x64231ac8b9705,0x64231ac8b9075],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,52],[0xcba9853716240,0x64231ac7b9580,0xcba9853716204,0x64231ac7b9508],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,44],[0xcba9853706412],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,38],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,28],[0x62130ac4b9875,0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,22],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,208,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,148,131],[0xcba9856743210,0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,148,82],[0xcba9853726410,0x954621c0b37a8],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b50 : ∀ P ∈ p50.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p50 (by decide +kernel)

def p51 : List Part := [⟨[7168,2816,2208,148,67],[0xcba9873546210,0xcba9856723041,0xcba9856703241,0xcba9856723014,0xcba9856703214],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,148,50],[0xcba9853726041],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,148,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,148,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,84,26],[0x95462130bc7a8],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,84,19],[0xcba9876523410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,2208,84,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,1072,1030],[0x6a5cb79843210,0x6a5cb79483210,0x6a5cb73849210,0x6a5cb73489210,0x6a5cb79423810,0x6a5cb73429810,0x6a5cb79423180,0x6a5cb73429180,0x6a5cb79423108,0x6a5cb73429108],8192,0,999,101,0xb3095daf5bb5005210e140b71410260cd2846385b3a4132002464c4e1908cca3c000516294e534f07375422760ec6937c10067bf450aa200bf9321891889600c18468080040ae010896010039c094808115a28b71880d8079439a415cc9600430b1000e138874098543530902200050413ab04581d4e163954ca5f425f425b0b1a99c5ce0306b12f14087830c88e9e49d80e31540e22c30860deeb030079a630a3884847aa081cd7a3b9f07708065ef0ed174b4eabf160819c71a27761f62cd849f8bd2ce9ed2cf8e73aabaeda4bddfaec60429511334480000480060000860010005148538d8110ca4a01459075d0268e275204c815191a2e1bc10aa01d7c224300bc3e62534ad11983200400001240404812811013a08ad4448261649da64b10344d33f0143ab0240c25f8499121dba562d932a5916a77e902cf3851594004023232d428019000292425d9dde82608528e524ef26ecfc77a7dd25eb2f236b7db8dcc0d0a3223521a61aeb8de8b⟩,
  ⟨[7168,2816,1408,1072,292],[0x9b8ca76513420],8192,0,999,78,0x1de2d097f0ff0f8628fb11be4f9362da8d8cc240180681822495c9cc12a5b3a1725901c0c49e9cc98788fe7c4e7a3f12300c003412604000c40000c33a07862ad4c8604f4e2b681c516a4ad2bdb0d2441002400a3f4089c810e28af4ad16008d88dd6de24211cdba82d017c40a04d8618e25b79105c64a6c371f4a57a031994a993870428b812f7013e97448cb75a5aca475d06f9d69f05fdd962caca631aa79629c220d93c80042040000320400000270e604536914090b21380242ac5d48169071cb54a70ec3ea320cf1e7a9208c02618020024244835d88c678de7136808451e501d8e02d200001045ceedbb047df78f26a1681401108c024004400c1eab182c40a0afc204c7ad96869cf1f4a6cec2816825b5c8d326fe829c1⟩,
  ⟨[7168,2816,1408,1072,262],[],8192,0,999,71,0x4280ef41ca1a80da6264110e6c44cc702823038103050264142cb3b80941dfab42f5d49fcd162bd2e5cbac03220240400040106008199112395f79cc2868c176ac564efd000d8fa21511a2180da61b04b38494aa0584b388c5d09f8f941f9956c16500179017b841108017b7bd68243be4f2b6f26ca59f0116c91409a1b75acc9574123c61b8e9cf5516e4f1eaafd931e6766c750df16d0000800024022a8011cdcc02d41493226f5167308ccb48e0405d806ec1143681a80800100088e0029c26c000235e202ce2813069d104d58413850840ce8c203aaceef6aacd281f05a22300a22160430000ab90b0a1941710f73cfbc6fc24aa59a50554cef7e46034c5e42⟩,
  ⟨[7168,2816,1408,1072,224],[0x64537bca89210,0x64537bca29810,0x64532acb79810,0x64537bca29180,0x64532acb79180,0x64537bca29108,0x64532acb79108],8192,0,999,3,0x6aa31451f71a507ec0f500⟩,
  ⟨[7168,2816,1408,1072,196],[0x64537bc219a80,0x64537b9a2c810,0x64537b92ac810,0x64537bc219a08],8192,0,999,5,0x18263e72091019aab13ca60aa4a22b1e0385b⟩,
  ⟨[7168,2816,1408,1072,164],[0xcba9873456210],8192,0,999,14,0x44f02041722d314d95200956208239e218145621123bc6fce263f6055310801408c09d422080099423d8220002b24539cf5a4⟩,
  ⟨[7168,2816,1408,1072,134],[],8192,0,999,5,0x5d052900740ef6951ccce0f14a02b7f808e9⟩,
  ⟨[7168,2816,1408,1072,100],[0x645321cb79a80,0x645321cb79a08],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,1072,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,1072,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,1072,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,224,148],[0x62435acb89710,0x62435acb79810,0x64537bca29180,0x64537bca29108],8192,0,999,2,0x31f131d96901a10⟩,
  ⟨[7168,2816,1408,224,56],[0x64231acb89570,0x9546213bac780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,224,52],[0x64231acb59780,0x64231acb59708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,224,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,224,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,176,134],[],8192,0,999,6,0x444043503cb627430dd8186102a4940a144e7a153f5⟩,
  ⟨[7168,2816,1408,176,100],[0x642315cb79a80,0x642315cb79a08],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,176,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,176,38],[0xcba9873456210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,176,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,112,44],[0x9546213b7ca80,0x642310cba9857],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,112,38],[0xcba9876453210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,112,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,112,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1408,52,35],[0xcba9873246150],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1344,176,140],[0x95b6a4c723810,0x95462b371ca80],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1344,176,134],[0x95b6a4c723810,0xcba9856743210,0xcba9856473210,0xcba9856103742,0xcba9856103472],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1344,176,14],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b51 : ∀ P ∈ p51.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p51 (by decide +kernel)

def p52 : List Part := [⟨[7168,2816,1344,176,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,416,276],[0x64a35bc789210,0x64a35bc729810,0x6a4cb53729180,0x64a35bc729180,0x6a4cb53729108,0x64a35bc729108],8192,0,999,9,0x1e142c6a7bcc0d3814112022829405a7d7219920018fc54b00c61a102066c36cfa⟩,
  ⟨[7168,2816,1216,416,56],[0x9546213bac780],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,416,52],[0xcba9876523140,0xcba9876523104],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,416,28],[0x95462130bca78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,416,22],[0xcba9876513204],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,392,52],[0x9546ba372c180],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,262],[0x95b64ac723810],8192,0,999,14,0x715700415e55a7aa020123f948c9210a1ab57fabef2b44404a75931f9d400204a3ccd56a4094182c762a52d80c124e1c1c5e8⟩,
  ⟨[7168,2816,1216,304,168],[0x67a35bc849120],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,164],[0xcab6789513420],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,140],[0x64a32bc109857,0x95462b371ca80],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,134],[0x95b64ac723810],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,44],[0x9546213b7ca80],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,38],[0xcba9876453210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,304,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,296,22],[0x9546b23a1c708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,56,38],[0x9546213bac708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,56,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1216,52,35],[0xcba9876243150,0xcba9876213450,0xcba9876243105,0xcba9876213405],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,1044,1027],[0x9b8ca76543210,0x9b8ca56743210,0x9b8ca56473210,0x9b8ca73546210,0x9b8ca53746210,0x9b8ca53476210,0x9b8ca56423710,0x9b8ca53426710,0x9b8ca56423170,0x9b8ca53426170,0x9b8ca56423107,0x9b8ca53426107],8192,0,999,85,0x17cf9418449f913774543111008c00fd1b89195c420454589d681203a21000e97d9b082b3fa6b2fa426f4a14771667bd96e88c5ad6b80800114c00236822808413077c258800801203d81469af2a08b54225f547ccf00880083800409c05a2800d3947923e58fb1d12e321e1d54e7dc371a4184e40c9602066400005bdbce04c31220ac5efde0696186174e19c8b9e2ffd8a571c3850793075fead52738633889bf1aed11a05742b8ef78f2c22e61d416b6dc9f525a21010808400028000000ae32b516a8a9808a0474b1279b1819a0a635ec3f6a422d256c8033fd8c140d0a0020908001082602001041005a725895ac4f256705e54041127ba9906854e823c8133a02386a88f1e77d54400b24c44030100082c30d0a2651c90a422cf840a0eb547683a360a2d82f4d4b3d395277614b560a0fc1⟩,
  ⟨[7168,2816,1184,1044,400],[0x6a4cb59873210,0x6a4cb53879210,0x6a4cb59273810,0x6a4cb53279810,0x6a4cb59273180,0x6a4cb53279180,0x6a4cb59273108,0x6a4cb53279108],8192,0,999,68,0xf72fa30c5e87a0aa44d38050002b10fa10a286c8fc854470544ebc17c3884b92ab2700482c57c493afa150082a0084408050400d7c5ee40823b069ddd4c52112955baa32c8cf0a8b0059909e31700012426044820407bec6df989a7772f1012203601048f8430b429dc798b6d08f1c98d72b8b9a20051442818c24705c9cd6a654874ca1d18e421c09652a967b52e76aa220111000240138909d8ea24f49310820f49aaeab3a8a44864a8540084390b1ac205402204402045206042888323692b2df0f8070952bdd03ad2919e6562427e5d6fd4ead961300030a02151126920dca4f19880ce68f4858b6b9091108969f144c9948f40fb⟩,
  ⟨[7168,2816,1184,1044,386],[0x9b8ca76413052,0xcba9856743210,0x6a4cb53289170,0x6a4cb53219870,0x6a4cb53219078],8192,0,999,50,0x3f6a44d7e745d00b2e7d980c558834601134a891d98ec3e0ab2b29ea5464171f004008810854240e909e0d820cd1f0514e423176c6dc298a21220e00058161aa1f7db8cce36491546f95eea4eaa4b16c871d669ee806e70bb7d68a666e346f4d9cb508e1edff4faa802872088900a0000145cca0507444cf6765616373b3815939143e5028811200b44501980251d2c6d524468fd4339db12252f3435320081019148221f0b010b80a51292d6eca387b3e802295b04⟩,
  ⟨[7168,2816,1184,1044,259],[],8192,0,999,38,0x2c53785ffc2aaab80c8440140b4c44982eae843980af0856de1802809001884430b2120f028420819205946c8105490df1e6efa6a058016a04091fe21ef273a55b103a5b74434cbad933ed834ed332cbf50400000045c94eedfe489e7bb898967713f94e24004000080758be29911931671377fb8262610425c4120208008123cd2d839c07eb3f9d6ece⟩,
  ⟨[7168,2816,1184,1044,208],[0x64532ac8b9710,0x64532bc7a9810,0x64532bc7a9180,0x64532ac1b9780,0x64532bc7a9108,0x64532ac1b9708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,1044,194],[0x65734ac8291b0,0xcba9853746210,0x64532b97ac180,0x64532b971ca80,0x64532bc7190a8],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,1044,146],[0xcba9856743210,0xcba9843256710,0xcba9853746210,0xcba9846253710,0xcba9873526410,0xcba9846273501,0xcba9843276501],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,1044,131],[0xcba9856743210,0xcba9846273510,0xcba9846253710],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,1044,67],[0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,400,196],[0x65734ac829b10,0x65437ac289b10,0x64532bc719a80,0x61732ac549b80,0x64532bc719a08,0x61732ac549b08],8192,0,999,2,0x33531964e3d0e35⟩,
  ⟨[7168,2816,1184,400,134],[],8192,0,999,13,0x41844c551737d4974004fae3a4126204ab76caaa6485963e70fea5d0443c018a5a378422d2185173140057433b46e8⟩,
  ⟨[7168,2816,1184,400,112],[0x645327cba9810,0x642357cab9810,0x645327cba9180,0x642357cab9180,0x645327cba9108,0x642357cab9108],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,400,100],[0x645327cb19a80,0x6453279bac810,0x645327cb19a08],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,400,70],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,400,52],[0xcba9873546120],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,400,38],[0x9b8ca73456210],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b52 : ∀ P ∈ p52.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p52 (by decide +kernel)

def p53 : List Part := [⟨[7168,2816,1184,400,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,276,208],[0x64235ac8b9710,0x64532bc7a9810,0x64532bc7a9180,0x64235ac1b9780,0x64532bc7a9108,0x64235ac1b9708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,276,194],[0x65734ac8291b0,0xcba9853746210,0x64532b97ac180,0x64532b971ca80,0x64532bc7190a8],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,276,146],[0xcba9856743210,0x9b8ca43256710,0xcba9853746210,0x9b8ca46253710,0xcba9873526410,0x9b8ca46273501,0x9b8ca43276501],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,276,131],[0xcba9856743210,0x9b8ca46273510,0x9b8ca46253710],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,276,67],[0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,134],[0x65734ac8b9210,0x65432ac1b9870,0x65432ac1b9780,0x61730ac5b9248],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,52],[0xcba9853716240,0x64231ac5b9780,0xcba9853716204,0x64231ac5b9708],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,44],[0xcba9853706412],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,38],[0x62531ac7b9840,0x62531ac7b9480],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,28],[0x61730ac5b9824],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,22],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,208,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,131],[0xcba9856743210,0xcba9853746210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,82],[0xcba9853726410,0x654327c1a98b0,0x642315c0b97a8],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,67],[0xcba9873546210,0xcba9856723041,0xcba9856703241,0xcba9856723014,0xcba9856703214],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,50],[0xcba9853726041],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,35],[0xcba9873546210],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,148,19],[0xcba9873526410],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,84,26],[0x654321c0b9a87],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,84,19],[0x654321c0a9b87,0x654321c0a9b78],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,1184,84,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,152,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,131],[0x65432acb89710,0x65432acb79810,0x65432acb19087,0x65432acb19078],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,50],[0xcba9856743021,0xcba9843076215],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,35],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,26],[0xcba9823076451],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,19],[0xcba9823046751,0xcba9823046715],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,224,148,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2816,176,134,37],[0xcba9843256170,0xcba9843256710,0xcba9843256107],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b53 : ∀ P ∈ p53.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p53 (by decide +kernel)

def b54D : Nat := 0x22f18bc008265f2264b7a03527410a1b7129703809a09c2c6ef0e63967962800020e010110004002e0c90aab0c0248401a521858420021a551005103a03aa4be88c024180510cc1008d880b7000b44e57be1d556349563c0061402184e140513532087918b8cb3f1691b986155b1d13f68644412cb63cf5f6daad68814b480ff0212400082500121089c000403a880800a40085200001040820021a48099c41c78118d8a54294151a0251614028250a08cd0a1201a484f9152b629e8343bde848000135b12d36ad2f1f6d3e21dc95d8b004cc26c401a1461004ac88600300b003780000081a8600b01c02208160c920008612a00c5218427c01220f226f589084b9093a09faef1d3465c272d220848e48e07ca4177295a8698903d0e25c4980980fa0229840327810c063fda0bc305e5283c2ebf4827034403e416b1a91364a1c2fb14ec9636825725002dc842004f7c218009635032da234fdc3753b800270b226be984481505bd9331a9002f6c1da2a3f730de792c61fcb3704f85de458226e9afb2c90e633b56a204a69c53eb502fc2eab8f883166ed5bf72a67ad13df8340b39cf8ef6bdcb9c747bb5cc6376373ec585133121270008000000010404280000000000008208410200020200822012a9124136e7d1acea104783a0ec60296040499658010314b7092e8577a69255433b9c26099b5a3d28d5c518c255538b5035944800e943b26a780a7c0120265e47612ed4114e2913c961278975834108ce0002a00a00280848030400100841880008322004004800cbd44231951d80300e0a51006c6f25d8e8c4305d14080f08dde34030153e9482582941680f029efe3d3822509e304ce4b38053b9ebc61e5a2043999f352c8deb4b8bfc8c859df45ad5db909737911016801401c04a03302c40262701022204829940000ae0a73db19a048282583c113100426660603977052da5808305042023033cdca2ad7eb4604cd25682d94726af2774a2501d7f333cae0dd20f8d3708dcac6f4420f0c9b8f6667651421583a6c7a9054310

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54_0 : Between 10 [7168,2432,2096,2054,1312] 8192 336 :=
  part_spec 1 10 ⟨[7168,2432,2096,2054,1312],[0xcab6789543210,0xcab6783549210],8192,336,27,206,b54D⟩ rfl (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54_1 : Between 10 [7168,2432,2096,2054,1312] 336 0 :=
  part_spec 1 10 ⟨[7168,2432,2096,2054,1312],[0xcab6789543210,0xcab6783549210],336,0,50,206,b54D⟩ rfl (by decide +kernel)

def k54 : List (List Nat) := [[7168,2432,2096,2054,1312]]

def b54 : ∀ P ∈ k54, Done 10 P := by
  intro P hP
  rw [List.mem_singleton.mp hP]
  exact Between.done (b54_0.join b54_1) (by decide)

def p55 : List Part := [⟨[7168,2432,2096,2054,1281],[0xcba9786543210,0xcab6789543210,0xcab6783549210,0xcba9216873540,0xcba9216783540],8192,0,999,154,0x27cd90294400a5356f020a0dc9c84a81c58e9720010040ab24b9d822012060a20bc00ea52000103e84cb85100180e25201a2842d030c52034262c5b27da471cdd9b33acd3ed6a5673b57e772cf6ded3efe31116734053a9704870d78b2e7de1380191a401002010b08020810822004021002144388112c09b707b80c4134e3494036fa5ba7502b4c20430e4dd6c4037a0538d7446bbc82a444b0c825698801200641000a99438c69e8c8880c170ca2858810a3fe682cac4126146400c54570c23192788e35537b64afaa0248dda21f9d1a0bd1b6841a4c8d7c64418df51469a372464ec2c0c46547fc078b2c446a684619d9026286cd47c48b046ebab80f2067de4526742090634e163095eb07c4716fbebdbdc8c37e2ceb0e32e12129962320857466cc565500840911e9abeeed2ac5e771c703cdc9d5e14555be3bbd8d36dd2fd1ed5cf008f5d1100811800800084018100180ea01000c8000100bed3307e8dc4ce260095a0f01622de0055e6000ff4061f45bc0680a065a46b054a46e1641c260209a8890d68e0e6291bec1cc42f2f401ae07048402740480c92110400894040020104a8e00800e2622bec64132a24cc44a02eff7f2040c77589006082c014228a4101132962210a4b9071796a5518c05aabf1e29bce88af63f22566b07949c09b266020200851000a44556851c1252113a6d6001407d443b9222930620881690b90951906025a0ae1bf7bce00ea5e5918282a23cc35cac0901d9763f70066ee9bd846093a3a0227eb8ee8e1b7⟩,
  ⟨[7168,2432,2096,2054,800],[0x675ca89b43210,0x675cb49a83210,0x675ca83b49210,0x675cb43a89210],8192,0,999,46,0x23c680ee1e9fa1e02069401c40516440640c650a078f6afbfc17bc5aa3024000000406621e569921e6415e02692e8ce0bc22800a846503141a153a2c6aeb030dc2f8634cc88250765f412b97b43d4009205953cbabb6805ae14721c64c7e715b693e0c1040004000419a612282403c89e631cdc4fb607ae66543a0098000806143911c610205652122e737ca1c7a0bb9ab0132048088531920c0885c8f5c4a31c6c5470571ab70⟩,
  ⟨[7168,2432,2096,2054,769],[0x675ca8942310b,0x675ca8342910b,0xcba6789543210,0xcba6783549210,0x675cb4982310a,0x675cb4382910a,0xcba6219873540,0xcba6219783540,0xcba6213879540,0xcba6213789540],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,2054,292],[0xcba6783549210,0xcba6789543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,2054,289],[0xcba6783549210,0xcba6789453210,0xcba9876453210],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b55 : ∀ P ∈ p55.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p55 (by decide +kernel)

def p56 : List Part := [⟨[7168,2432,2096,1312,1168],[0xcab9856743120],8192,0,999,204,0x2a8680c7670b1e35bc196c2fe58c441522cce6453102c11ac86480023a243524392083039087401440003c0a8470902801ac82b1b31c1484252849978d047682d08210ec3d15b090697b841704d0c253bd0c590a396a4513898d36089230e2177c58c805b7ce550687cdc451c715908218accfda65847054ef2ce101ac284a82c80a0a41020510000000281400840302a12001100012c40702934a1311cd55a6c9aa25b0228dd0378285e0d180d85c42840f0d26a02516b9a84e2896fcd782d278a4d5401ba2e876691248b02105005abeb40a0a160380862b250884e10e029060003818204064a4da4014ae595c1ac10699000f37808e0b824803f83c1941ba6054c923c56d66e4da504aa211766fa0c1fb20194b62be31d914062cd47073eecce4467c4560933411004ce23a83487d48476d4da19185798e92a20f20ae6c8420e86194816058676b6ecc0f20d5d16dae2e07a75c0db3ba8161aa44cab6cd14753a89a739d63acb86595c856d6324323fd7d8a382fdf691bc33e37f1e3d942b990fe2eb90ba23fbc3909793ff84872326d72e69d8dfa1b49637128243521c759bd1b92c1322913036e85d9f6da0dfc7a6a0040009000000400004001800200080040008a0308202080042d39a2f6a066249cd751f5a1c44a2a545223d01fc674f9d41fac15a96d4be88ee30825954441788ee6b3bd1470acb2951422d85a00be20d0213b20568b95e41356440c188c06188e68cd000c0d002810320d040e11110090a4eca0a9164701b084030010000f06d1189cdb248912226864903121b408188700643c0470a7ad027240eb8c2252d08040224f41100850a1b8a64b786404252620e0f351c01519fbae184f1cdb27917636d9f702c1e536ae70aa572a03288034005a18180048031030070020da20d62812ac011004094522fc1ca2502e5f6141cec82f8285005490006a002248b9a90e5bf5940a72d9039e40b49da2fa0c9b21b0f63430fa81121813d5565a38e84802478bc25ed903490edf6c909dcc645dacc3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b56 : ∀ P ∈ p56.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p56 (by decide +kernel)

def p57 : List Part := [⟨[7168,2432,2096,1312,1156],[0xcab9856713420],8192,0,999,183,0x7601272d6caa80080c94a6a23ac288ee143930329d531006080356e8518120082d800c05c91004215000658a0821d266f052061ce8a967005d80c42995871c10d20403ec287a6341436604bbacb5aa9a91c06653a8c417e044810b8244dddfe70b0c411acf7e4b722e2986a1e531437cd452004402210308128000648808a00100028088388202000003640284602e8095a5260082b53de8f81c4e04eb99eab3e0e76733b18b25401a6c99c070a85f00cd0a0d133008901f2186046d1f9888c20912aad0c41a4468930035dc8580013c22900500c624692998220a370a422a0861804074bee1e7df201123831e34514664e6b80a2bf3f8ae13be27436cd20604224e5443e340035dd69cd0cce145a399244f2d6c15d10580a5688420b2e0e9080a6430cb04472bc0640723578251b8f4a237ee4e80a4e780adde482a50b84176b53082e8a33d0bfdc72eecb10e8dbaf68d6ebcdff8909d9d2828c6b3afd309687f59f286e014dd674867c8f2646056ad47d274bde55fb4ab37991cb0976b9b0891e7efe1000200050c0400008000040220023020080203000000000dc14910e56611aec9e301da906907256a88d11cbc0f04e472ac2b0dc97f001d4a2a321f662d75c217d26750787045a0c7568a419a43be0acc62f6c0768bad26067c4a32fe014100854c3380010232841008d0660421c480d640c8031858f0b14598dde40a88e011045302f610665041360598b00264a2c5105f0bd705ca01448203e32080588280881191ee6840760960f05958869d79ddb5aacd8781575f9e22984a046400802c00244000080940010540c01108b0d800426ac4060887817f3157694b0c4c79157a3cd14c144435ea4d66413bec6de90f6418b0233f882efc78fe4d785e5b2322d75d806f9438881b9ab105cbb5028a663462543d3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b57 : ∀ P ∈ p57.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p57 (by decide +kernel)

def p58 : List Part := [⟨[7168,2432,2096,1312,1030],[],8192,0,999,177,0x18a0e9efd5a00d0d16156a999b5a50186b19872fe483308440551d13c426b04604c094a01200e088419c410c41910311217610e8a5907c838027544a0c895b305f385e5a3c82103a60e9d178c2b355498f202751d391d08c760c14ac14284608006457cb089fc52a80df8e545803d4400560182109804008140c8015075081005080008000084c0140495a0ac142f01814a514510f22133003396d2d6a240875b51845993064957aa80b92814301dc48040f5241a258296140e0c820b4e2a1ae617d083273e5270800100290e10b0c0c1b42a40c2c008a4042e402054c54a68e552daec1e6e641968ddb8648647bded7ebc13d90d40264e15d421a33c2f8098202210ac2129188ac53014aca9d6c09b2366e9030e11faa0bdd0c78b2f321600c0af8b4853b8975a0a065394b5082a051727593c0efa22c56f3218987a1807f7508e313491227f3263098509a6be48fd2283e04b1397a597d9092a34d9916418c38e95693ac572bd191f394645a2b6f9b1d732016ede5f1b5d0144000404810008000100902200040030c40c000000a250606d08112a29294b5e85ccea08b8c211e00ae731942e22e83c542745946f29d8f0431610738aa4c7b1f9c0516d587e625c48e7ff86657b26187bd0c4781699f5e10280800000021644d0000048000404c40200040480286210b0ad5c9050cd144b6c585618e41580d3d1e404413044cac5a6e51a260360b821e81c96c62f22021cccf5e092617156877e04515f0503af6cc2c7ff75bb6e846b4883b10214000002b9804081000280852058a0030c09d0a4056e71cabc420326443e452400082a9222a638ea25431a3642ce7dfe095e43836aac221eb365068108349a85e39600f86c18304fc4a8546286ab7460f410856e0⟩,
  ⟨[7168,2432,2096,1312,784],[0x984cb765a3210],8192,0,999,25,0x1a0d08b8100111d13b23d582558b031a8044203f9d075fcae13e74248045e02f526b800054e0ec84107ed8113683fcdcd9d1f3ef2d86000004a228e02353de3fde1e8900072170884013220550c226014c402410018f5c95280153⟩,
  ⟨[7168,2432,2096,1312,772],[0x985cb76413a20,0x675ca89423b10,0x675ca83429b10,0xcba6549873210,0xcba6543879210],8192,0,999,42,0x38b0ea1c7e020191d0c183721a838c14cdcadbcbf48d0ef39550a02400482065e6e865822431b4e04ce0b049841502028108988f222434c5db701024806a666ae65c99c0dfa8c3d89e1b82e1eafc9c94ae356b3d714ddbef4b8000100880238133b9081395008c51480fa81ed940500088d00053ae0c02284aabd152448816e2c3afb549c00e2251018788666916065c068cd0ea66de12f37⟩,
  ⟨[7168,2432,2096,1312,656],[0x982c7b65a3410,0xcba6873549210,0x982c5a67b3410,0xcba6879543210,0xcba6549873210,0xcba6543879210,0x675c4b38a9210,0x675c8a34b9210,0x982c7b65a3140,0x982c5a67b3140,0x982c7b65a3104,0x982c5a67b3104],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1312,644],[0x675c8a9423b10,0xcba6873549210,0xcba6879543210,0x675c8a3429b10,0x675c4b9823a10,0x675c4b3829a10,0xcba6549873120,0xcba6543879120],8192,0,999,11,0x50b18044ef4987002ae32428aa0b6de61c0a7131eff5b78001ce09ec7f028d285115b0916185e3a7⟩,
  ⟨[7168,2432,2096,1312,518],[0xcba6879543210,0xcba6873549210,0x675c849213ba0,0x675c843219ba0,0x675c849213ab0,0x675c843219ab0],8192,0,999,2,0xc33c1300803d96⟩,
  ⟨[7168,2432,2096,1312,276],[0xcba6543879210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1312,262],[0xcba6549873210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1312,148],[0xcba6543879210,0xcba6549873210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1312,134],[0xcba6549873210,0xcba6543879210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1312,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b58 : ∀ P ∈ p58.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p58 (by decide +kernel)

def p59 : List Part := [⟨[7168,2432,2096,1284,1058],[0xcab9806513742],8192,0,999,182,0x27981654d29b50d4326d2afee66c3264c404c4c4a0e55800a08067b148834e001a0806c51a802824041505300482f8517c6038559086460598c0480584590726a2e1338943b799c43fd6d3131ce2d986294026b6e74091413c4549bcde216ecd580dc9c1cbc4b7e82681a426c7cdc01cf97e44083001914c001200310800028090e404300144662102c35a1db92081ad96b50082fb213c3800603f728c6068ca283474422b0f7cded82d5c190062e095ac69ca2180cc4c6963100469803364dc2c0215a80907bb3084020c0928445241962c50cc0004014093005d0b2001214212c8594fb7c21b799ddf938bdae797782630e987fb2aa71be42af13850bef09292ba2555322044047c342033ba7dc6604f0c79b810a1a2951ef22c001b67e4a2a12410490a2428044e316a052a267dd199e6fbc90dcd44021aa801e3591c264a78161a0a99dab3cd9ef1a3dcfa51aa263798460cf6f2ed0d349d93e9b6de4f34047424067cbf51b2fbc6ea7d442c8b2d43271a501468c91c4e7fdd1c44c0fb9428fb4882244002400088000010408200e301000000c0000852c10324a4e4eb61c1a05dbcf0b2e40391c06e3c7916089057dc0a2a8a53445a15c2a145c5510162b268e2ba82528108304f0108b398426a6bab03110008af36c98f5e198b41000001001200046100484c30c000940a004c2d31888116378ae072035c884bf4ca892c8c200bd46e494829904a221d20c68c860810e293522cb18ac48149bb2d006321a80ee8f887c5f1548a09c60f01a212cac8d33e78de1d96b100114082547eb21c4968804120308846ac0000aa1091422d003d900200270ed20c086373194ce50796014500888d5ce131863862fd1a3127d8bdcc3322f92237d556bff8efadab9e80fa7453fcac99952c8850dc5e10bb401e1202⟩,
  ⟨[7168,2432,2096,1284,1027],[],8192,0,999,159,0x196e75c73a5cc6e522e9eaad986c06e8463df0244ba9c00b3368643a4cf4042fcfa7b2800201a5f620202429990f21832004670040201a1f18e43413948ee28b10652f76491c6261712934cd7c94e7084092baf92733a533bad67d673db119e041cfe0e1026829208101a08100081002080008000012001dfb2d048ad860b29057e69b9b059dae5bbf8b7988260e117969d8144852548b77d7ab8273ff31ffb854302004c00428a404b822943c685a004000c60d169c23567e8706a69607b25786084a776df460262d91bd74842cc965a97d85c41bd02218836c11a41be0a202686d2695e68c89e5720b4f8631849e96862a8ff827230a8212aca53d8763e1f714b6c036629e12e677592802ffce4ceac51ad1f169fde21de745187dca0c330b1f5d224f390d6e2d888932e70719a7a6a7c40d29d5951f5f3035528e56ab7353ee6a31e0511dd5bb3ce3a42763ab9ec2599f00002140000000000040200000c0000000000001e88f886b49d496170a52b23eae17a06cee1cbe51a3ef40eff1bd99ff96691facc8de6aeb70bfd28978d2d4abf46ad7cbacae7c8568b243e7580252a0042202202820880000180282808410042000101c42ab7aaa2cb48b223280fab8e2f45133a66202c6c157c6211d2dd27a4391d4215d43be8127419bfabf791abf2ccdce771b2cbe2aee6975d33be55f042809980a03700190004008404206428c12001264832c44e1791bec4fb27aac642a93504113d951a55df39bc1a01f00917f5640e3e226414516cd3355fea00133c7675720843d51b9ba1132fb34b39⟩,
  ⟨[7168,2432,2096,1284,800],[0x984cb76a23510],8192,0,999,27,0x4bf624704a121df4b5b034245b59dd70f750211415f2497abf20a5000583ee4d0b0357ed729e11093216f2e5a102ca6f416c0dc7107a96075c211002100409b4513cf32001bc64000854901e8465c1160492de10716b00005293a29b355011d27f80⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b59 : ∀ P ∈ p59.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p59 (by decide +kernel)

def p60 : List Part := [⟨[7168,2432,2096,1284,770],[0x974cb862135a0,0x675ca894231b0,0x675ca834291b0],8192,0,999,49,0x5d83ea8830d4e305c1522bc600001956ca14fae551790b70ecc2278289dce002200006304e2e857cdcc390b35634ac5384044022c90b2331da0088226452a3bf264718ea7886840e1103aa8c702229426b671304288bad6a4f5a5650e6d5a2e2db5805c6dd224c9408000404010c5b8521094461b9026a304e088c3493507318500311006040505a620bc687178c3937236fe8db15dcc17b9206a808728ac894a3a0022a099dafe49a7730c1205630e2a6b⟩,
  ⟨[7168,2432,2096,1284,672],[0x982c7b6a53410,0x982c5a6b73140,0xcba6873549210,0x675c4b3a89210,0xcba6879543210,0x675c8a3b49210,0x982c7b6a53140,0x981c7b6a23540,0x981c2a6b73540,0x982c7b6a53104,0x982c5a6b73104,0x981c7b6a23504,0x981c2a6b73504,0x981c7b6a23054,0x981c2a6b73054],8192,0,999,4,0x5a08c8554007f04800bfb0fe54b07⟩,
  ⟨[7168,2432,2096,1284,644],[0x675c4b9823a10,0xcba6873549210,0xcba6879543210,0x675c4a9823b10,0x675c4a3829b10,0x675c4b3829a10],8192,0,999,19,0x2432d0efa0a21e2bbc42726c01104cc24b18549905488e7f7c831b9608a5179ada4856933f66f6b000007a3ae2edeb1df10401123ed12020cdb9f6610a32d0ade0ea82b2⟩,
  ⟨[7168,2432,2096,1284,642],[0x675c8a94231b0,0xcba6873549210,0xcba6879543210,0x675c8a34291b0,0x675c4b98231a0,0x675c4b38291a0],8192,0,999,20,0x34804400411921aa40567d80211c4c0a3a10e3b1c0348368b2486c534128da08e808228fd53daf5822a8e3400040418c3ee74909d984202089f6789d52b211078940870c5655228ac⟩,
  ⟨[7168,2432,2096,1284,548],[0xcba6879543210,0xcba6873549210,0x675c489a23b10,0x675c483a29b10,0x675c849b23a10,0x675c843b29a10],8192,0,999,13,0x1e05854b45b7385e701c3014e0e4a0ca5c43c45cc742416873a69ff988112e4910678b0023c4095c9b145e41205d2b5⟩,
  ⟨[7168,2432,2096,1284,546],[0xcba6879543210,0xcba6873549210,0x675c849a231b0,0x675c843a291b0,0xcba6879453210,0xcba6873459210,0x675c849b231a0,0x675c843b291a0],8192,0,999,8,0xaf00598b0900588ac528f150a4e2b9aad51205ed0429c40651886366f0⟩,
  ⟨[7168,2432,2096,1284,518],[0xcba6879543210,0xcba6873549210,0x675c489213ba0,0x675c483219ba0,0x675c849213ab0,0x675c843219ab0],8192,0,999,2,0x2d011865382333⟩,
  ⟨[7168,2432,2096,1284,515],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,290],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,259],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,164],[0xcba6873549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,162],[0xcba6873459210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,134],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,131],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,38],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,35],[0xcba6873459210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1284,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1030,800],[0x982cb76a53410,0x982ca56b73410,0x675ca83b49210,0x675cb43a89210,0x982cb76a53140,0x982ca56b73140,0x982cb76a53104,0x982ca56b73104,0x981cb76a23504,0x981ca26b73504,0x981cb76a23054,0x981ca26b73054],8192,0,999,13,0x14f788a8023d949f90a908b715b4a84821ae28286725e17a59a637748002bb52c4cf6040e4000c9895b2420c9667896⟩,
  ⟨[7168,2432,2096,1030,772],[0x675cb49823a10,0x675cb43829a10,0x675ca89423b10,0x675ca83429b10,0xcba6789543210,0xcba6783549210,0x925ca86713b40,0x925ca86173b40,0x952cb46713a80,0x952cb46173a80,0x925ca86103b47,0x952cb46103a87],8192,0,999,16,0x82c60088d24794c5966a0948d6b190300801e73409b96c9502593b28b1fa7c4730981200a08249614d2b8d227008208508111231c904ab2815d6⟩,
  ⟨[7168,2432,2096,1030,769],[0x675ca8942310b,0x675ca8342910b,0xcba6789543210,0xcba6783549210,0x675cb4982310a,0x675cb4382910a,0xcba6549873210,0xcba6549783210,0xcba6543879210,0xcba6543789210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1030,517],[0xcba6879543210,0xcba6873549210,0x675c849213a0b,0x675c843219a0b],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1030,292],[0xcba6783549210,0xcba6879543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1030,289],[0xcba6783549210,0xcba6789453210,0xcba9876453210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,1030,261],[0xcba6789543210,0xcba6783549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,208],[0x67534bc2a9810,0x675ca83b49210,0x67534ac2b9810,0x982ca56b73410,0x982ca56b73140,0x981ca26b73540,0x98167bc2a3540,0x98162ac7b3540,0x982ca56b73104,0x981ca26b73504,0x98167bc2a3504,0x98162ac7b3504,0x981ca26b73054,0x98167bc2a3054,0x98162ac7b3054],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,196],[0x67534bc289a10,0x67534ac289b10,0x675ca83b49210,0x982ca56b73140,0x981ca26b73540,0x982ca56b73104,0x981ca26b73504,0x981ca26b73054],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,148],[0xcba9546873120,0xcba9873546120,0xcba9543876120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,134],[0xcba9546873210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,70],[0xcba9546873102,0x675342c189ba0,0x675342c189ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,800,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,290],[0x672cb89413a50,0xcba6783459210,0xcba6789453210,0x672cb83419a50],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,259],[0x672cb89103a54,0xcba6789543210,0xcba6783549210,0x672cb83109a54],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,194],[0xcba6789543021,0x675ca83429b10,0x67534ac8291b0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,164],[0x921ca86753b40,0x675ca43289b10,0x98267b35ac410,0xcba6459873120,0xcba6453879120,0x67298b341c5a0,0xcba6459873102,0xcba6453879102,0x921ca86753b04,0x921ca86703b54,0x67298b341c50a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,162],[0x675ca83429b10,0x675ca49823b10,0xcba9876453210,0xcba6459783120,0xcba6453789120,0xcba6459873012,0xcba6783549012,0xcba6453879012],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,134],[0x921ca86503b74,0x675ca43829b10,0x921ca86053b74],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,131],[0x675ca49823b10,0x675ca43829b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,98],[0xcba6549873120,0x675ca43829b10,0x675342ca891b0],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b60 : ∀ P ∈ p60.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p60 (by decide +kernel)

def p61 : List Part := [⟨[7168,2432,2096,772,67],[0x675ca43829b10,0x675342c8190ba,0x675342c8190ab],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,38],[0xcba9873546201,0x910ca26853b74],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,35],[0xcba9876453210,0x675ca43289b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,772,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,518,292],[0xcba6783459210,0xcba6789453210,0x675c489213ba0,0x675c483219ba0,0x675c489213ab0,0x675c843219ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,518,289],[0xcba6783459210,0xcba6789453210,0xcba9786543210,0xcba9876453210,0xcba9786453210,0x675c489213ba0,0x675c843219ba0,0x675c489213ab0,0x675c843219ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,518,261],[0xcba9786543210,0xcba6789543210,0xcba6783549210,0x675c489213ab0,0x675c483219ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,274],[0xcba6783549210,0xcba6789543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,259],[0xcba6789543210,0xcba6783549210,0xcba9546873210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,148],[0xcba6873549120,0xcba6879543120,0xcba9786453201,0xcba9546873201,0xcba9456783201],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,146],[0xcba6873549120,0xcba6879543120,0xcba9546873201,0xcba9786453021,0xcba9456783021],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,134],[0xcba9546873201,0xcba6549783120,0xcba6543789120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,131],[0xcba9546873210,0xcba6549783210,0xcba6543789210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,292,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,262,133],[0xcba6549873120,0xcba6543879120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,2096,262,37],[0xcba6543789120,0xcba9546873102],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,672,276],[0x982c7b6a43150,0x928c7a6b43150,0x9846b7352c1a0,0x9846b7352c10a],8192,0,999,1,0x19928299⟩,
  ⟨[7168,2432,1312,672,84],[0x928c7a6b43150,0x675342c1b9a80,0x675342c1a9b80],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,672,22],[0xcba9873516204],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,276],[0x982c7b64a3510,0x921c8a64b3750,0x9846b7352c1a0,0x9846b7352c10a],8192,0,999,2,0x31f0833df3bc10f⟩,
  ⟨[7168,2432,1312,656,262],[0x982c7b64a3510,0x675c4a98b3210,0x675c4a38b9210,0xcab6859713420,0xcab6853719420,0xcab6859713240,0xcab6853719240],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,100],[0x928671cb43a50,0x675c4a38b9210,0x675342ca19b80],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,70],[0xcba9873546102,0x675342c819ba0,0x675342c819ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,52],[0xcba9873546120,0x921c0a68b3745],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,38],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,22],[0xcba9873546102],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,656,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,274],[0xcba6873549210,0xcba6879543210,0x921c8465b3a70,0x675c4892a3b10,0x675c8432a9b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,259],[0xcba6879523140,0xcba6873529140,0x675c4892a3b10,0x675c4832a9b10,0x675c4892b3a10,0x675c4832b9a10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,176],[0x924c1768b3a50,0x675c4832a9b10,0x675c4298a3b10,0x942c1867b3a50,0x928674cb531a0,0x98267b345c1a0,0x9286743b5c1a0,0x942c1867b3a05,0x924c1768b3a05,0x928674cb5310a,0x98267b345c10a,0x9286743b5c10a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,162],[0xcba6873519042,0xcba6879513042,0x675c4298b3a10,0x675c4832b9a10,0x675c4298a3b10,0x675c4832a9b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,146],[0xcab6853729140,0x942c1860b3a75,0x675c4298a3b10,0x675c4832a9b10,0xcab6859723140],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,131],[0xcab9856743210,0x675c4298b3a10,0x675c4238b9a10,0x675c4298a3b10,0x675c4238a9b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,67],[0xcab9856743210,0x675c4238b9a10,0x675c4238a9b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,532,19],[0x675c4231a9b80],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,276,259],[0xcba6879543210,0xcba6873549210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,276,176],[0xcba6873519240,0xcba6879513240],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,276,162],[0xcba6873529140,0xcba6879523140],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b61 : ∀ P ∈ p61.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p61 (by decide +kernel)

def p62 : List Part := [⟨[7168,2432,1312,276,146],[0xcab6853729410,0xcab6859723410],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,276,131],[0xcab6859743210,0xcab6853749210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,276,19],[0xcba6873519240],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,176,134],[0xcba6879523410,0xcba6873529410],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,176,22],[0xcba6873519204],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,176,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,148,131],[0xcab6859743210,0xcab6853749210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,148,50],[0xcba6873519240,0xcab9856743021],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,148,35],[0xcba6873529140],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1312,148,19],[0xcba6873519240],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,208],[0x98267bc1a3450,0x928ca46b73510,0x92861ac7b3450],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,196],[0x98267bc143a50,0x928ca46b73150,0x67534ac289b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,148],[0x928ca16b73450,0x928614c7b35a0,0x98267b314c5a0,0x92861437bc5a0,0x928614c7b350a,0x98267b314c50a,0x92861437bc50a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,134],[0xcab9546873210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,70],[0xcab9546873102,0x675342c189ba0,0x675342c189ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,800,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,194],[0x98267bc4135a0,0x675ca83429b10,0x67534ac8291b0,0x672cb89143a50,0x672cb89103a54],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,162],[0x974cb86253a10,0x675ca83429b10,0x98267b34ac150,0x947625c8b31a0,0x94762538bc1a0,0x928614cb7305a,0x98267b341c05a,0x9286143b7c05a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,131],[0x982cb76403a51,0x675ca43829b10,0x982cb76043a51,0x982cb76403a15,0x982cb76043a15],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,98],[0xcab6549873021,0x675ca43829b10,0x675342ca891b0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,67],[0x675ca43829b10,0x675342c8190ba,0x675342c8190ab,0x650ca49713b82,0x650ca49173b82,0x650ca49713b28,0x650ca49173b28],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,38],[0x650ca43719b82,0x94762138bc5a0,0xcab6543789012],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,35],[0xcba9876453210,0x675ca43289b10],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,772,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,518,292],[0x942c756813ba0,0xcba6783459210,0xcba6789453210,0x675c843219ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,518,289],[0xcba6783459210,0xcba6789453210,0xcba9786543210,0xcba9876453210,0xcba9786453210,0x675c489213ba0,0x675c843219ba0,0x675c489213ab0,0x675c843219ab0],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,518,261],[0x921c846503ba7,0xcba9786543210,0xcba6783549210,0xcba6789543210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,274],[0xcba6783549102,0xcba6879543102],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,259],[0xcba6789453210,0xcba6783459210,0xcab9546873210],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,148],[0xcba6873549012,0xcba6879543012,0xcba9786453201,0xcab9546873201,0xcab9456783201],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,146],[0xcba6873549120,0xcba6879543120,0xcab9546873201,0xcba9786453021,0xcab9456783021],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,134],[0xcab9546873201,0xcab6549783120,0xcab6543789120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,131],[0xcab9546873210,0xcba6879543120,0xcba6873549120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,292,7],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,262,133],[0xcab6549873120,0xcab6543879120],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,1072,262,37],[0xcab6543789120,0xcab9546873102],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,208,14],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,208,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b62 : ∀ P ∈ p62.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p62 (by decide +kernel)

def p63 : List Part := [⟨[7168,2432,800,148,131],[0x982cb76a43150,0x942618c0b37a5,0x94261830bc7a5,0x942618c073ba5,0x942618307cba5,0x942618c0b375a,0x94261830bc75a,0x942618c073b5a,0x942618307cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,148,82],[0x942617c5b38a0,0x982cb76a13405],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,148,67],[0x982cb76a43150,0x675342c1890ba,0x675342c1890ab],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,148,19],[0x942617308cba5,0x942617308cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,84,19],[0x675342c1a9b80],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,800,84,11],[],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,292,259],[0x942c756ba3810,0x97468bc523a10,0x97468b352ca10,0x97468bc2130a5,0x97468b321c0a5,0x942681c703ba5,0x942681370cba5,0x97468bc21305a,0x97468b321c05a,0x942681c703b5a,0x942681370cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,292,134],[0x942c716ba3805,0x921684c703b5a,0x921684370cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,292,131],[0x942c716ba3850,0x921684c703ba5,0x921684370cba5,0x921684c703b5a,0x921684370cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,292,67],[0x942c716ba3850,0x675342c1098ba,0x675342c1098ab],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,262,133],[0x675c429ba3810,0x675c429ab3810,0x675c423ba9810,0x675c423ab9810,0x942675c1038ba,0x942675310c8ba],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,560,262,37],[0x942c106ba3758,0x942671350c8ba],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,262,164],[0xcba6873249105,0xcba6879243105],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,262,161],[0xcba9876453210,0x942681c7b3a50,0x94268137bca50,0x942681c7b35a0,0x94268137bc5a0,0x921684cb73a05,0x98267b341ca05,0x9216843b7ca05,0x921684cb730a5,0x98267b341c0a5,0x9216843b7c0a5,0x942675c8b310a,0x94267538bc10a,0x921684c503b7a,0x921684350cb7a,0x921684c5037ba,0x921684350c7ba],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,262,37],[0x94268137bc5a0,0x92168034acb75,0x94267138bc50a,0x942671350c8ba],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,164,35],[0x94267538bca10,0x94267138bc0a5,0x942617380cba5,0x94267138bc05a,0x942617380cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,164,22],[0xcba6873219045],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,164,19],[0x921608374cba5,0x921608374cb5a],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,134,37],[0x92168437bc5a0,0x92160834acb75,0x94267138bc50a,0x942617350c8ba],8192,0,999,0,0x0⟩,
  ⟨[7168,2432,304,38,21],[0x942610375c8ba],8192,0,999,0,0x0⟩,
  ⟨[7168,416,276,259,146],[0x954678cba3210,0x9546783bac210,0x954678cb23a10,0x95467b382ca10,0x9546783b2ca10,0x954678cb231a0,0x9546783b2c1a0,0x954672c183ba0,0x954672318cba0,0x954678cb2310a,0x95467b382c10a,0x9546783b2c10a,0x954672c1b380a,0x95467231bc80a,0x954672c183b0a,0x954672318cb0a],8192,0,999,0,0x0⟩,
  ⟨[7168,416,276,146,38],[0x95467231bc80a,0x954672318cb0a,0x954627318c0ba],8192,0,999,0,0x0⟩,
  ⟨[7168,416,276,146,37],[0x954672318cba0,0x95467231bc80a,0x954627318c0ba],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,2051,1168],[0x9876abc543210,0x9876ab354c210,0x987cab6543210],8192,0,999,10,0x2ec00c48914eb0073a531012b8a744e28c0686d855200127d4dc028047d21cf4ac4094093⟩,
  ⟨[3328,2208,2068,1168,1060],[0x9876ab354c210,0x987cab6543210,0x9876abc543210,0xcab9876453201],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1168,1058],[0x9876ab354c210,0x987cab6543210,0x9876abc543210,0xc7b95a6483120,0xcb795a6843210,0xcb795462a3810],8192,0,999,1,0x18611325⟩,
  ⟨[3328,2208,2068,1168,1027],[0x987cab6543210,0x9876abc543210,0x9876ab354c210,0xcb795a6843210,0xcb795462a3810],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1168,292],[0xcb492765a3810,0x9876a534bc210,0x987654cab3210,0xcb492a6873510,0xcb89a56723401,0xcb59786a23401,0xcb59726483a01],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1168,290],[0xcb492765a3801,0x9876a534bc210,0x987654cab3210,0xcb492a6873510],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1168,259],[0xcb492a6873510,0xcb492765a3810],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,1041],[0x9876ab354c210,0x987cab6543210,0x9876abc543210,0xcb89a76543210,0xcb89a56743210,0xc8b9a56143072,0xc8b9a76123054],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,290],[0x9876a534bc210,0x98765ac4b3210,0xcb89a56743210,0xcb795a6843210,0xcb59786a43210],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,289],[0x9876a534bc210,0x98765ac4b3210,0xcb795a6843210,0xcb89a56743201,0xcb59786a43201],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,274],[0xcb597264a3810,0x98765a34bc210,0xcb795a6843210,0x98765ac4b3210],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,273],[0xcb597264a3801,0x98765a34bc210,0xcb795a6823410,0x98765ac4b3210],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,259],[0xcb795a6843210,0x98765ac4b3210,0x98765a34bc210],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,2068,1154,19],[0x987654321cab0],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,1168,304,7],[],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b63 : ∀ P ∈ p63.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p63 (by decide +kernel)

def p64 : List Part := [⟨[3328,2208,1168,292,22],[0x987654321ca0b],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,1168,292,19],[0x987654321cab0],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,1168,262,37],[0x98765432acb10],8192,0,999,0,0x0⟩,
  ⟨[3328,2208,1044,259,146],[0x9876543abc210,0x987654cab3210,0xc1097a62834b5,0xc1a90762b3854],8192,0,999,0,0x0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b64 : ∀ P ∈ p64.map Part.P, Done 10 P :=
  batch_spec 1 5 10 rfl p64 (by decide +kernel)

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
  p12.map Part.P ++ (
  p13.map Part.P ++ (
  p14.map Part.P ++ (
  p15.map Part.P ++ (
  p16.map Part.P ++ (
  p17.map Part.P ++ (
  k18 ++ (
  p19.map Part.P ++ (
  p20.map Part.P ++ (
  p21.map Part.P ++ (
  p22.map Part.P ++ (
  p23.map Part.P ++ (
  k24 ++ (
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
  k44 ++ (
  p45.map Part.P ++ (
  p46.map Part.P ++ (
  p47.map Part.P ++ (
  p48.map Part.P ++ (
  p49.map Part.P ++ (
  p50.map Part.P ++ (
  p51.map Part.P ++ (
  p52.map Part.P ++ (
  p53.map Part.P ++ (
  k54 ++ (
  p55.map Part.P ++ (
  p56.map Part.P ++ (
  p57.map Part.P ++ (
  p58.map Part.P ++ (
  p59.map Part.P ++ (
  p60.map Part.P ++ (
  p61.map Part.P ++ (
  p62.map Part.P ++ (
  p63.map Part.P ++ (
  p64.map Part.P))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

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
  exact b64 P hP

theorem finish_up {l : List Nat} (hS : Shape 10 l) (h : ∃ P ∈ data3.map Prod.fst, P <+: l) :
    Painted (quad :: l) := by
  have e : nextKeys data3 = data4.map Prod.fst := by decide +kernel
  obtain ⟨P, hP, h⟩ := level (by decide) hS data4 data4_ok (e ▸ level (by decide) hS data3 data3_ok h)
  exact all_done P hP l hS h

theorem start_up {l : List Nat} (hS : Shape 10 l) (h1 : ¬ l.take 3 = [7168,4480,4144])
    (h2 : ¬ l.take 3 = [7168,4480,2816]) : ∃ P ∈ data3.map Prod.fst, P <+: l := by
  have e0 : [([] : List Nat)] = data0.map Prod.fst := by decide +kernel
  have e1 : nextKeys data0 = data1.map Prod.fst := by decide +kernel
  have e2 : nextKeys data1 = data2.map Prod.fst := by decide +kernel
  have e3 : ∀ P ∈ nextKeys data2, P = [7168,4480,4144] ∨ P = [7168,4480,2816] ∨ P ∈ data3.map Prod.fst := by decide +kernel
  have k0 : ∃ P ∈ data0.map Prod.fst, P <+: l := ⟨[], e0 ▸ List.mem_singleton.mpr rfl, List.nil_prefix⟩
  have k1 := level (by decide) hS data0 data0_ok k0
  rw [e1] at k1
  have k2 := level (by decide) hS data1 data1_ok k1
  rw [e2] at k2
  obtain ⟨P, hP, h⟩ := level (by decide) hS data2 data2_ok k2
  rcases e3 P hP with rfl | rfl | hP
  · exact absurd (List.prefix_iff_eq_take.mp h).symm h1
  · exact absurd (List.prefix_iff_eq_take.mp h).symm h2
  · exact ⟨P, hP, h⟩

end StarPairSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R2.H3 := by
  intro l h1 h2 h3 h4 h5 h6 h7 h8
  have hS := StarPairSearch.shape_of 10 l h1 h2 h3 h4 h5 h6
  exact StarPairSearch.painted_out _ (StarPairSearch.finish_up hS (StarPairSearch.start_up hS h7 h8))
